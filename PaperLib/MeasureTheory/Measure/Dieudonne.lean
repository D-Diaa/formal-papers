/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Dieudonné's Non-Regular Compact Hausdorff Borel Probability Measure

Constructs Jean Dieudonné's classical example of a Borel probability measure on the compact
Hausdorff ordinal space `[0, ω₁]` that fails outer regularity, weak regularity, inner regularity,
and Radon regularity. All results in this module are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, we wrap `(Cardinal.aleph 1).ord.ToType` in `MeasureTheory.DieudonneOrdinal` (so
order-topological instances do not pollute `Ordinal.ToType` globally), adjoin a top point
`MeasureTheory.dieudonnePoint` (`ω₁`) to form the compact Hausdorff Borel space
`MeasureTheory.DieudonneSpace := WithTop DieudonneOrdinal`, establish the club-set dichotomy on
all Borel subsets of `DieudonneSpace` using `Cofinality.Club` (`cof ω₁ = ℵ₁ ≠ ℵ₀`), define
`MeasureTheory.dieudonneMeasure` assigning `1` to Borel sets containing a closed unbounded (club)
subset of `[0, ω₁)` and `0` otherwise, show that every continuous function on `DieudonneSpace` is
eventually constant on a tail `[α, ω₁]` and integrates to `f dieudonnePoint` (matching
`Measure.dirac dieudonnePoint` on `C(DieudonneSpace, ℝ)` while remaining distinct from it), and
prove that `dieudonneMeasure` fails `OuterRegular`, `WeaklyRegular`, `Regular`,
`InnerRegularCompactLTTop`, and `InnerRegular`.

## Main definitions

* `MeasureTheory.DieudonneOrdinal`: dedicated type wrapper for `(Cardinal.aleph 1).ord.ToType`
  (`([0, ω₁))`) carrying its order topology and regular cardinal order instance.
* `MeasureTheory.DieudonneOrdinal.orderIsoToType`: order isomorphism identifying
  `MeasureTheory.DieudonneOrdinal` with `(Cardinal.aleph 1).ord.ToType`.
* `MeasureTheory.DieudonneSpace`: compact Hausdorff ordinal space `[0, ω₁]`, defined as
  `WithTop MeasureTheory.DieudonneOrdinal`.
* `MeasureTheory.dieudonnePoint`: the top limit point `ω₁` of `MeasureTheory.DieudonneSpace`.
* `MeasureTheory.dieudonneMeasure`: Dieudonné's `{0, 1}`-valued Borel probability measure assigning
  `1` to Borel sets containing the image of a club subset of `[0, ω₁)` and `0` otherwise.

## Main results

* **Carrier `[0, ω₁)` and `[0, ω₁]`**: `MeasureTheory.cof_dieudonneOrdinal`,
  `MeasureTheory.cof_dieudonneOrdinal_ne_aleph0`,
  `MeasureTheory.countable_bddAbove_dieudonneOrdinal`,
  `MeasureTheory.exists_gt_of_countable_dieudonneOrdinal`,
  `MeasureTheory.isClosed_iff_dirSupClosed_dieudonneOrdinal`,
  `MeasureTheory.not_firstCountableTopology_dieudonneSpace`,
  `MeasureTheory.not_secondCountableTopology_dieudonneSpace`,
  `MeasureTheory.not_pseudoMetrizableSpace_dieudonneSpace`.
* **Club dichotomy on Borel sets**: `MeasureTheory.isClub_Ioi_dieudonneOrdinal`,
  `MeasureTheory.measurableSet_coe_image_of_isClub`,
  `MeasureTheory.isOpen_exists_coe_Ioi_subset_of_dieudonnePoint_mem`,
  `MeasureTheory.isOpen_exists_isClub_subset_or_compl`,
  `MeasureTheory.exists_isClub_subset_or_compl_of_measurableSet`,
  `MeasureTheory.not_exists_isClub_subset_and_compl`.
* **Dieudonné measure and evaluation API**: `MeasureTheory.dieudonneMeasure_apply_of_measurableSet`,
  `MeasureTheory.dieudonneMeasure_apply_eq_one_iff`,
  `MeasureTheory.dieudonneMeasure_apply_eq_zero_iff`, `MeasureTheory.dieudonneMeasure_eq_zero_iff`,
  `MeasureTheory.dieudonneMeasure_eq_one_iff`, `MeasureTheory.dieudonneMeasure_univ`,
  `MeasureTheory.instIsProbabilityMeasureDieudonneMeasure`,
  `MeasureTheory.instIsZeroOneMeasureDieudonneMeasure`,
  `MeasureTheory.instNullSingletonClassDieudonneMeasure`,
  `MeasureTheory.dieudonneMeasure_singleton_dieudonnePoint`,
  `MeasureTheory.dieudonneMeasure_Iio_dieudonnePoint`, `MeasureTheory.dieudonneMeasure_Ioi_coe`,
  `MeasureTheory.dieudonneMeasure_Ici_coe`, `MeasureTheory.dieudonneMeasure_Iic_coe`,
  `MeasureTheory.dieudonneMeasure_isOpen_of_mem`,
  `MeasureTheory.dieudonneMeasure_isCompact_subset_Iio`,
  `MeasureTheory.dieudonneMeasure_isClosed_subset_Iio`.
* **Continuous functions, integration, and non-regularity**:
  `MeasureTheory.exists_coe_le_eq_dieudonnePoint_of_continuousAt`,
  `MeasureTheory.exists_coe_le_eq_dieudonnePoint`,
  `MeasureTheory.eventually_eq_const_dieudonneMeasure_of_continuousAt`,
  `MeasureTheory.eventually_eq_const_dieudonneMeasure`,
  `MeasureTheory.integral_continuous_dieudonneMeasure`,
  `MeasureTheory.integral_continuous_dieudonneMeasure_eq_dirac`,
  `MeasureTheory.dieudonneMeasure_ne_dirac`, `MeasureTheory.not_outerRegular_dieudonneMeasure`,
  `MeasureTheory.not_weaklyRegular_dieudonneMeasure`, `MeasureTheory.not_regular_dieudonneMeasure`,
  `MeasureTheory.not_innerRegularCompactLTTop_dieudonneMeasure`,
  `MeasureTheory.not_innerRegular_dieudonneMeasure`, `MeasureTheory.regular_dirac_dieudonnePoint`.

## References

* P. R. Halmos, *Measure Theory*, Springer-Verlag, New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`, `ISBN 978-1-4684-9440-2`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser / Springer, New York, 2013,
  `doi:10.1007/978-1-4614-6956-8`, `ISBN 978-1-4614-6955-1`.
* D. H. Fremlin, *Measure Theory. Vol. 4*, Torres Fremlin, Colchester, 2003.

## Tags

Dieudonné measure, regular measure, Borel probability measure, ordinal space, club set
-/

public section

noncomputable section

open Cardinal Order Ordinal Set Filter TopologicalSpace Topology
open scoped Cardinal ENNReal Function Ordinal Uniformity

namespace MeasureTheory

/-! ### 1. The Dieudonné Ordinal Space `[0, ω₁]` -/

/-- Dedicated wrapper around `(Cardinal.aleph 1).ord.ToType` representing the countable ordinals
`[0, ω₁)`, carrying its order topology without attaching orphan instances to `Ordinal.ToType`. -/
@[ext]
structure DieudonneOrdinal where
  /-- The underlying element of `(Cardinal.aleph 1).ord.ToType`. -/
  val : (Cardinal.aleph 1).ord.ToType

namespace DieudonneOrdinal

/-- The projection `DieudonneOrdinal.val` into `(Cardinal.aleph 1).ord.ToType` is injective. -/
theorem val_injective : Function.Injective DieudonneOrdinal.val :=
  fun _ _ h ↦ DieudonneOrdinal.ext h

/-- `DieudonneOrdinal` is nonempty because `ℵ₁ ≠ 0`. -/
instance instNonempty : Nonempty DieudonneOrdinal := by
  obtain ⟨x⟩ := Cardinal.nonempty_ord_toType Cardinal.isRegular_aleph_one.ne_zero
  exact ⟨⟨x⟩⟩

/-- `DieudonneOrdinal` inherits the linear order of `(Cardinal.aleph 1).ord.ToType`. -/
instance instLinearOrder : LinearOrder DieudonneOrdinal :=
  LinearOrder.lift' DieudonneOrdinal.val val_injective

/-- Order isomorphism identifying `DieudonneOrdinal` with `(Cardinal.aleph 1).ord.ToType`. -/
@[expose]
def orderIsoToType : DieudonneOrdinal ≃o (Cardinal.aleph 1).ord.ToType where
  toFun := DieudonneOrdinal.val
  invFun := DieudonneOrdinal.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Applying `orderIsoToType` extracts the underlying `Ordinal.ToType` value. -/
@[simp, grind =]
theorem orderIsoToType_apply (a : DieudonneOrdinal) : orderIsoToType a = a.val :=
  rfl

/-- Unwrapping `orderIsoToType.symm x` recovers `x`. -/
@[simp, grind =]
theorem val_orderIsoToType_symm (x : (Cardinal.aleph 1).ord.ToType) :
    (orderIsoToType.symm x).val = x :=
  rfl

/-- Applying `orderIsoToType.symm` wraps `x` in `DieudonneOrdinal.mk`. -/
theorem orderIsoToType_symm_apply (x : (Cardinal.aleph 1).ord.ToType) :
    orderIsoToType.symm x = ⟨x⟩ :=
  rfl

/-- `DieudonneOrdinal` is well-ordered. -/
instance instWellFoundedLT : WellFoundedLT DieudonneOrdinal :=
  orderIsoToType.toOrderEmbedding.wellFoundedLT

/-- `DieudonneOrdinal` has a least element `0`. -/
instance instOrderBot : OrderBot DieudonneOrdinal :=
  WellFoundedLT.toOrderBot _

/-- `DieudonneOrdinal` is a conditionally complete linear order with a bottom element. -/
instance instConditionallyCompleteLinearOrderBot :
    ConditionallyCompleteLinearOrderBot DieudonneOrdinal :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot _

/-- `DieudonneOrdinal` has no greatest element. -/
instance instNoMaxOrder : NoMaxOrder DieudonneOrdinal := by
  have hno : NoMaxOrder (Cardinal.aleph 1).ord.ToType :=
    Cardinal.noMaxOrder (by simp)
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_gt a.val
  exact ⟨orderIsoToType.symm y, hy⟩

/-- `DieudonneOrdinal` carries the order topology. -/
instance instTopologicalSpace : TopologicalSpace DieudonneOrdinal :=
  Preorder.topology DieudonneOrdinal

/-- The topology on `DieudonneOrdinal` is the order topology. -/
instance instOrderTopology : OrderTopology DieudonneOrdinal :=
  ⟨rfl⟩

/-- `DieudonneOrdinal` is a regular cardinal order of order type `ω₁`. -/
instance instIsRegularCardinalOrder : IsRegularCardinalOrder DieudonneOrdinal where
  type_lt_le_ord_cof := by
    have htype : typeLT DieudonneOrdinal = (Cardinal.aleph 1).ord := by
      rw [orderIsoToType.toRelIsoLT.ordinalType_congr, Ordinal.type_toType]
    have hcof : Order.cof DieudonneOrdinal = Cardinal.aleph 1 := by
      rw [orderIsoToType.cof_congr, Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord]
    rw [htype, hcof]

end DieudonneOrdinal

/-- The cofinality of `DieudonneOrdinal` equals `ℵ₁`. -/
theorem cof_dieudonneOrdinal : Order.cof DieudonneOrdinal = Cardinal.aleph 1 := by
  rw [DieudonneOrdinal.orderIsoToType.cof_congr, Ordinal.cof_toType,
    Cardinal.isRegular_aleph_one.cof_ord]

/-- The cofinality of `DieudonneOrdinal` is not `ℵ₀`. -/
theorem cof_dieudonneOrdinal_ne_aleph0 : Order.cof DieudonneOrdinal ≠ ℵ₀ := by
  rw [cof_dieudonneOrdinal]
  exact Cardinal.aleph0_lt_aleph_one.ne'

/-- Every countable subset of `DieudonneOrdinal` is bounded above. -/
theorem countable_bddAbove_dieudonneOrdinal {s : Set DieudonneOrdinal} (hs : s.Countable) :
    BddAbove s := by
  refine BddAbove.of_not_isCofinal fun hcof ↦ ?_
  have hle : Cardinal.aleph 1 ≤ #s := by
    rw [← cof_dieudonneOrdinal]
    exact Order.cof_le hcof
  have hlt : #s < Cardinal.aleph 1 := by
    rw [Cardinal.lt_aleph_one_iff, Cardinal.le_aleph0_iff_set_countable]
    exact hs
  exact hle.not_gt hlt

/-- For every countable subset `s` of `DieudonneOrdinal`, there exists an element strictly above
every point of `s`. -/
theorem exists_gt_of_countable_dieudonneOrdinal {s : Set DieudonneOrdinal} (hs : s.Countable) :
    ∃ a : DieudonneOrdinal, ∀ x ∈ s, x < a := by
  obtain ⟨b, hb⟩ := countable_bddAbove_dieudonneOrdinal hs
  obtain ⟨a, ha⟩ := exists_gt b
  exact ⟨a, fun x hx ↦ (hb hx).trans_lt ha⟩

private lemma isOpen_Iic_dieudonneOrdinal (x : DieudonneOrdinal) :
    IsOpen (Set.Iic x) := by
  obtain ⟨y, hy⟩ := exists_gt x
  let m : DieudonneOrdinal := sInf (Set.Ioi x)
  have hm : x < m := mem_Ioi.mp (csInf_mem ⟨y, hy⟩)
  have hle : ∀ z, x < z → m ≤ z := fun _ hz ↦ csInf_le' (mem_Ioi.mpr hz)
  have heq : Set.Iic x = Set.Iio m := by
    ext z
    simp only [mem_Iic, mem_Iio]
    refine ⟨fun hzx ↦ hzx.trans_lt hm, fun hzm ↦ ?_⟩
    by_contra! hxz
    exact hzm.not_ge (hle z hxz)
  rw [heq]
  exact isOpen_Iio

/-- In `DieudonneOrdinal` with its order topology, a subset is closed if and only if it is closed
under directed suprema (`DirSupClosed`). -/
theorem isClosed_iff_dirSupClosed_dieudonneOrdinal {s : Set DieudonneOrdinal} :
    IsClosed s ↔ DirSupClosed s := by
  constructor
  · intro hs d hds hd _ a ha
    exact hs.closure_subset (closure_mono hds (ha.mem_closure hd))
  · intro hs
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hx_not
    have hx_ne : (Set.Iio x ∩ s).Nonempty := by
      have hx_mem := mem_closure_iff.mp hx (Set.Iic x) (isOpen_Iic_dieudonneOrdinal x)
        (mem_Iic.mpr le_rfl)
      obtain ⟨y, hyIic, hys⟩ := hx_mem
      refine ⟨y, mem_Iio.mpr (lt_of_le_of_ne (mem_Iic.mp hyIic) fun heq ↦ hx_not (heq ▸ hys)),
        hys⟩
    have hx_lub : IsLUB (Set.Iio x ∩ s) x := by
      refine ⟨fun y hy ↦ hy.1.le, fun b hb ↦ ?_⟩
      by_contra! hbx
      have hIoc : IsOpen (Set.Ioc b x) := by
        have heq : Set.Ioc b x = Set.Iic x ∩ Set.Ioi b := by
          ext z; simp [and_comm]
        rw [heq]
        exact (isOpen_Iic_dieudonneOrdinal x).inter isOpen_Ioi
      obtain ⟨y, hyIoc, hys⟩ := mem_closure_iff.mp hx (Set.Ioc b x) hIoc ⟨hbx, le_rfl⟩
      have hy_lt : y < x := lt_of_le_of_ne hyIoc.2 fun heq ↦ hx_not (heq ▸ hys)
      exact hyIoc.1.not_ge (hb ⟨hy_lt, hys⟩)
    exact hx_not (hs inter_subset_right hx_ne (.of_linearOrder _) hx_lub)

/-- The compact Hausdorff ordinal space `[0, ω₁]`, realized as `WithTop DieudonneOrdinal`. -/
abbrev DieudonneSpace : Type :=
  WithTop DieudonneOrdinal

/-- The top limit point `ω₁` of `DieudonneSpace`. -/
@[expose]
def dieudonnePoint : DieudonneSpace :=
  ⊤

/-- Definitional unfolding of `MeasureTheory.dieudonnePoint`. -/
theorem dieudonnePoint_def : dieudonnePoint = (⊤ : DieudonneSpace) :=
  rfl

/-- Every countable ordinal in `DieudonneOrdinal` is distinct from `dieudonnePoint`. -/
@[simp]
theorem coe_ne_dieudonnePoint (a : DieudonneOrdinal) :
    (a : DieudonneSpace) ≠ dieudonnePoint :=
  WithTop.coe_ne_top

/-- Every countable ordinal in `DieudonneOrdinal` lies strictly below `dieudonnePoint`. -/
@[simp]
theorem coe_lt_dieudonnePoint (a : DieudonneOrdinal) :
    (a : DieudonneSpace) < dieudonnePoint :=
  WithTop.coe_lt_top a

/-- Every element of `DieudonneSpace` is at most `dieudonnePoint`. -/
@[simp]
theorem le_dieudonnePoint (x : DieudonneSpace) :
    x ≤ dieudonnePoint :=
  le_top

/-- Every element of `DieudonneSpace` is either `dieudonnePoint` or the image of an element of
`DieudonneOrdinal`. -/
theorem eq_dieudonnePoint_or_exists_coe (x : DieudonneSpace) :
    x = dieudonnePoint ∨ ∃ a : DieudonneOrdinal, x = a := by
  cases x with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

/-- `DieudonneSpace` is not first-countable (specifically at `dieudonnePoint`), because any
countable collection of neighborhoods of `ω₁` leaves a countable ordinal strictly above all their
defining lower bounds. -/
theorem not_firstCountableTopology_dieudonneSpace : ¬ FirstCountableTopology DieudonneSpace := by
  intro hfc
  obtain ⟨U, hU⟩ := (𝓝 dieudonnePoint).exists_antitone_basis
  have h_ex : ∀ n : ℕ, ∃ a : DieudonneOrdinal, Set.Ioi (a : DieudonneSpace) ⊆ U n := by
    intro n
    have hmem : U n ∈ 𝓝 (⊤ : DieudonneSpace) := hU.mem n
    obtain ⟨x, hxlt, hxU⟩ := nhds_top_basis.mem_iff.mp hmem
    rcases eq_dieudonnePoint_or_exists_coe x with htop | ⟨a, rfl⟩
    · exact absurd htop hxlt.ne
    · exact ⟨a, hxU⟩
  choose a ha using h_ex
  obtain ⟨b, hb⟩ := exists_gt_of_countable_dieudonneOrdinal (Set.countable_range a)
  have hnhds : Set.Ioi (b : DieudonneSpace) ∈ 𝓝 dieudonnePoint :=
    isOpen_Ioi.mem_nhds (coe_lt_dieudonnePoint b)
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hnhds
  have hmem_Un : (b : DieudonneSpace) ∈ U n := by
    refine ha n ?_
    exact WithTop.coe_lt_coe.mpr (hb (a n) ⟨n, rfl⟩)
  exact lt_irrefl (b : DieudonneSpace) (hn hmem_Un)

/-- `DieudonneSpace` is not second-countable. -/
theorem not_secondCountableTopology_dieudonneSpace :
    ¬ SecondCountableTopology DieudonneSpace :=
  fun _ ↦ not_firstCountableTopology_dieudonneSpace inferInstance

/-- `DieudonneSpace` is not pseudometrizable. -/
theorem not_pseudoMetrizableSpace_dieudonneSpace : ¬ PseudoMetrizableSpace DieudonneSpace := by
  intro hpm
  let _ : UniformSpace DieudonneSpace := TopologicalSpace.pseudoMetrizableSpaceUniformity _
  have _ : (𝓤 DieudonneSpace).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated _
  exact not_firstCountableTopology_dieudonneSpace inferInstance

/-! ### 2. The Club Dichotomy on Borel Sets -/

/-- Every open tail `Set.Ioi a` in `DieudonneOrdinal` is a club set. -/
theorem isClub_Ioi_dieudonneOrdinal (a : DieudonneOrdinal) : IsClub (Set.Ioi a) :=
  ⟨(IsUpperSet.Ioi a).dirSupClosed, IsCofinal.Ioi a⟩

/-- The image in `DieudonneSpace` of any club subset of `DieudonneOrdinal` is Borel measurable. -/
theorem measurableSet_coe_image_of_isClub {C : Set DieudonneOrdinal} (hC : IsClub C) :
    MeasurableSet (((↑) : DieudonneOrdinal → DieudonneSpace) '' C) := by
  have hC_closed : IsClosed C := isClosed_iff_dirSupClosed_dieudonneOrdinal.mpr hC.dirSupClosed
  have himg_open : IsOpen (((↑) : DieudonneOrdinal → DieudonneSpace) '' Cᶜ) :=
    WithTop.isOpenEmbedding_coe.isOpen_iff_image_isOpen.mp hC_closed.isOpen_compl
  have hdiff : ((↑) : DieudonneOrdinal → DieudonneSpace) '' C =
      ((((↑) : DieudonneOrdinal → DieudonneSpace) '' Cᶜ)ᶜ) \ {dieudonnePoint} := by
    ext x
    rcases eq_dieudonnePoint_or_exists_coe x with rfl | ⟨a, rfl⟩
    · simp [coe_ne_dieudonnePoint]
    · simp only [mem_image, WithTop.coe_inj, exists_eq_right, Set.mem_sdiff, mem_compl_iff,
        mem_singleton_iff, coe_ne_dieudonnePoint, not_false_eq_true, and_true, not_not]
  rw [hdiff]
  exact himg_open.isClosed_compl.measurableSet.diff (measurableSet_singleton dieudonnePoint)

/-- Every open neighborhood of `dieudonnePoint` contains the image of a tail `Set.Ioi a`. -/
theorem isOpen_exists_coe_Ioi_subset_of_dieudonnePoint_mem {U : Set DieudonneSpace}
    (hU : IsOpen U) (hmem : dieudonnePoint ∈ U) :
    ∃ a : DieudonneOrdinal, (((↑) : DieudonneOrdinal → DieudonneSpace) '' Set.Ioi a) ⊆ U := by
  obtain ⟨x, hxlt, hxU⟩ := nhds_top_basis.mem_iff.mp (hU.mem_nhds hmem)
  rcases eq_dieudonnePoint_or_exists_coe x with htop | ⟨a, rfl⟩
  · exact absurd htop hxlt.ne
  · refine ⟨a, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hxU (WithTop.coe_lt_coe.mpr hb)

/-- Every open set in `DieudonneSpace` either contains the image of a club set or has complement
containing the image of a club set. -/
theorem isOpen_exists_isClub_subset_or_compl {U : Set DieudonneSpace} (hU : IsOpen U) :
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ U)) ∨
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ Uᶜ)) := by
  by_cases hmem : dieudonnePoint ∈ U
  · obtain ⟨a, ha⟩ := isOpen_exists_coe_Ioi_subset_of_dieudonnePoint_mem hU hmem
    exact Or.inl ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ha⟩
  · let F : Set DieudonneOrdinal := ((↑) : DieudonneOrdinal → DieudonneSpace) ⁻¹' Uᶜ
    have hF_closed : IsClosed F := hU.isClosed_compl.preimage WithTop.continuous_coe
    have hF_dirSup : DirSupClosed F := isClosed_iff_dirSupClosed_dieudonneOrdinal.mp hF_closed
    by_cases hF_cof : IsCofinal F
    · exact Or.inr ⟨F, ⟨hF_dirSup, hF_cof⟩, image_preimage_subset _ _⟩
    · obtain ⟨a, ha⟩ := not_isCofinal_iff.mp hF_cof
      refine Or.inl ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      by_contra hnot
      exact (ha b hnot).not_gt hb

/-- **Club dichotomy on Borel sets**: every Borel measurable subset of `DieudonneSpace` either
contains the image of a club subset of `DieudonneOrdinal` or has complement containing the image of
a club subset of `DieudonneOrdinal`. -/
theorem exists_isClub_subset_or_compl_of_measurableSet {B : Set DieudonneSpace}
    (hB : MeasurableSet B) :
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ B)) ∨
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ Bᶜ)) := by
  -- Step 1: Verify the club dichotomy by Borel induction from open sets, complements, and unions.
  refine MeasurableSet.induction_on_open (C := fun s _ ↦
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s)) ∨
    (∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ sᶜ)))
    (fun U hU ↦ isOpen_exists_isClub_subset_or_compl hU)
    (fun t _ ht ↦ by
      rcases ht with h | h
      · exact Or.inr (by simpa only [compl_compl] using h)
      · exact Or.inl h)
    (fun f _ hf ih ↦ by
      by_cases hex : ∃ n : ℕ, ∃ C : Set DieudonneOrdinal, IsClub C ∧
          (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ f n)
      · obtain ⟨n, C, hC, hsub⟩ := hex
        exact Or.inl ⟨C, hC, hsub.trans (subset_iUnion f n)⟩
      · -- Step 2: Intersect the club witnesses inside `(f n)ᶜ` using `cof ω₁ ≠ ℵ₀`.
        have hcompl : ∀ n : ℕ, ∃ C : Set DieudonneOrdinal, IsClub C ∧
            (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ (f n)ᶜ) := by
          intro n
          rcases ih n with hn | hn
          · exact absurd ⟨n, hn⟩ hex
          · exact hn
        choose C hC hsub using hcompl
        refine Or.inr ⟨⋂ n : ℕ, C n, IsClub.iInter_of_countable cof_dieudonneOrdinal_ne_aleph0 hC,
          ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        rw [mem_compl_iff, mem_iUnion]
        rintro ⟨n, hn⟩
        exact hsub n ⟨a, mem_iInter.mp ha n, rfl⟩ hn)
    B hB

/-- No subset of `DieudonneSpace` and its complement can simultaneously contain images of club
subsets of `DieudonneOrdinal`. -/
theorem not_exists_isClub_subset_and_compl (s : Set DieudonneSpace) :
    ¬ ((∃ C : Set DieudonneOrdinal, IsClub C ∧
          (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s)) ∧
       (∃ C : Set DieudonneOrdinal, IsClub C ∧
          (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ sᶜ))) := by
  rintro ⟨⟨C₁, hC₁, hsub₁⟩, ⟨C₂, hC₂, hsub₂⟩⟩
  have hinter : IsClub (C₁ ∩ C₂) := hC₁.inter cof_dieudonneOrdinal_ne_aleph0 hC₂
  obtain ⟨a, ha₁, ha₂⟩ := hinter.nonempty
  exact hsub₂ ⟨a, ha₂, rfl⟩ (hsub₁ ⟨a, ha₁, rfl⟩)

/-! ### 3. Dieudonné's Measure and its Evaluation API -/

private def dieudonneSetVal (s : Set DieudonneSpace) (_hs : MeasurableSet s) : ℝ≥0∞ :=
  by classical
  exact if ∃ C : Set DieudonneOrdinal, IsClub C ∧
    (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s) then 1 else 0

private lemma dieudonneSetVal_empty : dieudonneSetVal ∅ MeasurableSet.empty = 0 := by
  classical
  simp only [dieudonneSetVal, subset_empty_iff, image_eq_empty, ite_eq_right_iff, one_ne_zero,
    forall_exists_index, and_imp]
  intro C hC hCE
  exact absurd hC.nonempty (not_nonempty_iff_eq_empty.mpr hCE)

private lemma dieudonneSetVal_iUnion ⦃f : ℕ → Set DieudonneSpace⦄
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    dieudonneSetVal (⋃ i, f i) (MeasurableSet.iUnion hf) =
      ∑' i, dieudonneSetVal (f i) (hf i) := by
  classical
  by_cases hex : ∃ i₀ : ℕ, ∃ C : Set DieudonneOrdinal, IsClub C ∧
      (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ f i₀)
  · -- Step 1: If some `f i₀` contains a club, disjointness forces all other `f j` to be `0`.
    obtain ⟨i₀, C, hC, hsub⟩ := hex
    have hlhs : dieudonneSetVal (⋃ i, f i) (MeasurableSet.iUnion hf) = 1 := by
      simp only [dieudonneSetVal]
      split_ifs with h
      · rfl
      · exact absurd ⟨C, hC, hsub.trans (subset_iUnion f i₀)⟩ h
    have hzero : ∀ j ≠ i₀, dieudonneSetVal (f j) (hf j) = 0 := by
      intro j hne
      simp only [dieudonneSetVal]
      split_ifs with h
      · rcases h with ⟨C', hC', hsub'⟩
        have hsub_compl : (((↑) : DieudonneOrdinal → DieudonneSpace) '' C') ⊆ (f i₀)ᶜ :=
          hsub'.trans (hd hne.symm).subset_compl_left
        exact absurd ⟨⟨C, hC, hsub⟩, ⟨C', hC', hsub_compl⟩⟩
          (not_exists_isClub_subset_and_compl (f i₀))
      · rfl
    have hi₀ : dieudonneSetVal (f i₀) (hf i₀) = 1 := by
      simp only [dieudonneSetVal]
      split_ifs with h
      · rfl
      · exact absurd ⟨C, hC, hsub⟩ h
    rw [hlhs, tsum_eq_single i₀ hzero, hi₀]
  · -- Step 2: Otherwise each `(f i)ᶜ` contains a club, whose countable intersection excludes clubs.
    have hzero : ∀ i : ℕ, dieudonneSetVal (f i) (hf i) = 0 := by
      intro i
      simp only [dieudonneSetVal]
      split_ifs with h
      · exact absurd ⟨i, h⟩ hex
      · rfl
    have hcompl : ∀ i : ℕ, ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ (f i)ᶜ) := by
      intro i
      rcases exists_isClub_subset_or_compl_of_measurableSet (hf i) with hi | hi
      · exact absurd ⟨i, hi⟩ hex
      · exact hi
    choose C hC hsub using hcompl
    have hC' : IsClub (⋂ i, C i) := IsClub.iInter_of_countable cof_dieudonneOrdinal_ne_aleph0 hC
    have hsub' : (((↑) : DieudonneOrdinal → DieudonneSpace) '' ⋂ i, C i) ⊆ (⋃ i, f i)ᶜ := by
      rintro _ ⟨a, ha, rfl⟩
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨i, hi⟩
      exact hsub i ⟨a, mem_iInter.mp ha i, rfl⟩ hi
    have hlhs : dieudonneSetVal (⋃ i, f i) (MeasurableSet.iUnion hf) = 0 := by
      simp only [dieudonneSetVal]
      split_ifs with hpos
      · exact absurd ⟨hpos, ⟨⋂ i, C i, hC', hsub'⟩⟩
          (not_exists_isClub_subset_and_compl (⋃ i, f i))
      · rfl
    rw [hlhs, tsum_congr hzero, tsum_zero]

/-- **Dieudonné's measure** on `DieudonneSpace = [0, ω₁]`: the `{0, 1}`-valued Borel probability
measure assigning `1` to Borel sets containing the image of a club subset of `[0, ω₁)` and `0`
otherwise. -/
def dieudonneMeasure : Measure DieudonneSpace :=
  Measure.ofMeasurable dieudonneSetVal dieudonneSetVal_empty dieudonneSetVal_iUnion

/-- Evaluation of `dieudonneMeasure` on any Borel measurable set. -/
theorem dieudonneMeasure_apply_of_measurableSet {s : Set DieudonneSpace} (hs : MeasurableSet s) :
    dieudonneMeasure s = by
      classical
      exact if ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s) then 1 else 0 := by
  classical
  exact Measure.ofMeasurable_apply s hs

/-- A Borel measurable subset of `DieudonneSpace` has `dieudonneMeasure s = 1` if and only if
it contains the image of a club subset of `DieudonneOrdinal`. -/
theorem dieudonneMeasure_apply_eq_one_iff {s : Set DieudonneSpace} (hs : MeasurableSet s) :
    dieudonneMeasure s = 1 ↔
      ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s) := by
  classical
  rw [dieudonneMeasure_apply_of_measurableSet hs]
  simp

/-- A Borel measurable subset of `DieudonneSpace` has `dieudonneMeasure s = 0` if and only if
it contains the image of no club subset of `DieudonneOrdinal`. -/
theorem dieudonneMeasure_apply_eq_zero_iff {s : Set DieudonneSpace} (hs : MeasurableSet s) :
    dieudonneMeasure s = 0 ↔
      ¬ ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ s) := by
  classical
  rw [dieudonneMeasure_apply_of_measurableSet hs]
  simp

/-- An arbitrary (not necessarily measurable) subset `s` of `DieudonneSpace` has
`dieudonneMeasure s = 0` if and only if its complement contains the image of a club subset of
`DieudonneOrdinal`. -/
theorem dieudonneMeasure_eq_zero_iff (s : Set DieudonneSpace) :
    dieudonneMeasure s = 0 ↔
      ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ sᶜ) := by
  constructor
  · intro hs
    obtain ⟨t, hst, ht_meas, ht_zero⟩ := exists_measurable_superset_of_null hs
    rcases exists_isClub_subset_or_compl_of_measurableSet ht_meas with hclub | hcompl
    · exact absurd ((dieudonneMeasure_apply_eq_one_iff ht_meas).mpr hclub) (by simp [ht_zero])
    · obtain ⟨C, hC, hsub⟩ := hcompl
      exact ⟨C, hC, hsub.trans (compl_subset_compl.mpr hst)⟩
  · rintro ⟨C, hC, hsub⟩
    let t : Set DieudonneSpace := (((↑) : DieudonneOrdinal → DieudonneSpace) '' C)ᶜ
    have ht_meas : MeasurableSet t := (measurableSet_coe_image_of_isClub hC).compl
    have hst : s ⊆ t := by
      intro x hx hmem
      exact hsub hmem hx
    have ht_zero : dieudonneMeasure t = 0 := by
      rw [dieudonneMeasure_apply_eq_zero_iff ht_meas]
      intro hpos
      exact not_exists_isClub_subset_and_compl t ⟨hpos, ⟨C, hC, by simp [t]⟩⟩
    exact measure_mono_null hst ht_zero

/-- The entire space `DieudonneSpace` has `dieudonneMeasure Set.univ = 1`. -/
theorem dieudonneMeasure_univ : dieudonneMeasure Set.univ = 1 :=
  (dieudonneMeasure_apply_eq_one_iff MeasurableSet.univ).mpr ⟨Set.univ, IsClub.univ, by simp⟩

/-- `dieudonneMeasure` is a Borel probability measure on `DieudonneSpace`. -/
instance instIsProbabilityMeasureDieudonneMeasure :
    IsProbabilityMeasure dieudonneMeasure :=
  ⟨dieudonneMeasure_univ⟩

/-- `dieudonneMeasure` takes values strictly in `{0, 1}`. -/
instance instIsZeroOneMeasureDieudonneMeasure : IsZeroOneMeasure dieudonneMeasure where
  zero_one₀ s hs := by
    rcases exists_isClub_subset_or_compl_of_measurableSet hs with h1 | h0
    · exact Or.inr ((dieudonneMeasure_apply_eq_one_iff hs).mpr h1)
    · exact Or.inl ((dieudonneMeasure_eq_zero_iff s).mpr h0)

/-- An arbitrary subset `s` of `DieudonneSpace` has `dieudonneMeasure s = 1` if and only if
its complement contains the image of no club subset of `DieudonneOrdinal`. -/
theorem dieudonneMeasure_eq_one_iff (s : Set DieudonneSpace) :
    dieudonneMeasure s = 1 ↔
      ¬ ∃ C : Set DieudonneOrdinal, IsClub C ∧
        (((↑) : DieudonneOrdinal → DieudonneSpace) '' C ⊆ sᶜ) := by
  constructor
  · intro hs h0
    have hzero : dieudonneMeasure s = 0 := (dieudonneMeasure_eq_zero_iff s).mpr h0
    rw [hs] at hzero
    exact one_ne_zero hzero
  · intro hnot
    rcases dieudonneMeasure.zero_one s with h0 | h1
    · exact absurd ((dieudonneMeasure_eq_zero_iff s).mp h0) hnot
    · exact h1

/-- Every singleton in `DieudonneSpace` has `dieudonneMeasure`-measure zero. -/
instance instNullSingletonClassDieudonneMeasure : NullSingletonClass dieudonneMeasure where
  measure_singleton x := by
    rw [dieudonneMeasure_eq_zero_iff]
    rcases eq_dieudonnePoint_or_exists_coe x with rfl | ⟨a, rfl⟩
    · refine ⟨Set.univ, IsClub.univ, ?_⟩
      rintro _ ⟨b, -, rfl⟩
      simp [coe_ne_dieudonnePoint]
    · refine ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      simp [(mem_Ioi.mp hb).ne']

/-- The top limit point `dieudonnePoint` (`ω₁`) has `dieudonneMeasure {dieudonnePoint} = 0`. -/
theorem dieudonneMeasure_singleton_dieudonnePoint : dieudonneMeasure {dieudonnePoint} = 0 :=
  measure_singleton dieudonnePoint

/-- The open ordinal segment `[0, ω₁)` has full `dieudonneMeasure`. -/
@[simp, grind =]
theorem dieudonneMeasure_Iio_dieudonnePoint :
    dieudonneMeasure (Set.Iio dieudonnePoint) = 1 := by
  refine (dieudonneMeasure_apply_eq_one_iff isOpen_Iio.measurableSet).mpr
    ⟨Set.univ, IsClub.univ, ?_⟩
  rintro _ ⟨a, -, rfl⟩
  exact coe_lt_dieudonnePoint a

/-- Every open tail `(a, ω₁]` above `a : DieudonneOrdinal` has `dieudonneMeasure = 1`. -/
@[simp, grind =]
theorem dieudonneMeasure_Ioi_coe (a : DieudonneOrdinal) :
    dieudonneMeasure (Set.Ioi (a : DieudonneSpace)) = 1 := by
  refine (dieudonneMeasure_apply_eq_one_iff isOpen_Ioi.measurableSet).mpr
    ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact WithTop.coe_lt_coe.mpr hb

/-- Every closed tail `[a, ω₁]` above `a : DieudonneOrdinal` has `dieudonneMeasure = 1`. -/
@[simp, grind =]
theorem dieudonneMeasure_Ici_coe (a : DieudonneOrdinal) :
    dieudonneMeasure (Set.Ici (a : DieudonneSpace)) = 1 := by
  refine le_antisymm (prob_le_one) ?_
  rw [← dieudonneMeasure_Ioi_coe a]
  exact measure_mono Ioi_subset_Ici_self

/-- Every initial segment `[0, a]` for `a : DieudonneOrdinal` has `dieudonneMeasure = 0`. -/
@[simp, grind =]
theorem dieudonneMeasure_Iic_coe (a : DieudonneOrdinal) :
    dieudonneMeasure (Set.Iic (a : DieudonneSpace)) = 0 := by
  rw [dieudonneMeasure_eq_zero_iff]
  refine ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  simpa using mem_Ioi.mp hb

/-- Every open neighborhood of `dieudonnePoint` has `dieudonneMeasure = 1`. -/
theorem dieudonneMeasure_isOpen_of_mem {U : Set DieudonneSpace} (hU : IsOpen U)
    (hmem : dieudonnePoint ∈ U) : dieudonneMeasure U = 1 := by
  obtain ⟨a, ha⟩ := isOpen_exists_coe_Ioi_subset_of_dieudonnePoint_mem hU hmem
  exact (dieudonneMeasure_apply_eq_one_iff hU.measurableSet).mpr
    ⟨Set.Ioi a, isClub_Ioi_dieudonneOrdinal a, ha⟩

/-- Every compact subset of `DieudonneSpace` avoiding `dieudonnePoint` is bounded below `ω₁` and
hence has `dieudonneMeasure = 0`. -/
theorem dieudonneMeasure_isCompact_subset_Iio {K : Set DieudonneSpace} (hK : IsCompact K)
    (hsub : K ⊆ Set.Iio dieudonnePoint) : dieudonneMeasure K = 0 := by
  have hrange : K ⊆ Set.range ((↑) : DieudonneOrdinal → DieudonneSpace) := by
    simpa [WithTop.range_coe, dieudonnePoint_def] using hsub
  have hK' : IsCompact (((↑) : DieudonneOrdinal → DieudonneSpace) ⁻¹' K) :=
    WithTop.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK hrange
  obtain ⟨a, ha⟩ := hK'.bddAbove
  have hKIic : K ⊆ Set.Iic (a : DieudonneSpace) := by
    intro x hx
    obtain ⟨b, rfl⟩ := hrange hx
    exact WithTop.coe_le_coe.mpr (ha hx)
  exact measure_mono_null hKIic (dieudonneMeasure_Iic_coe a)

/-- Every closed subset of `DieudonneSpace` avoiding `dieudonnePoint` is compact and hence has
`dieudonneMeasure = 0`. -/
theorem dieudonneMeasure_isClosed_subset_Iio {F : Set DieudonneSpace} (hF : IsClosed F)
    (hsub : F ⊆ Set.Iio dieudonnePoint) : dieudonneMeasure F = 0 :=
  dieudonneMeasure_isCompact_subset_Iio hF.isCompact hsub

/-! ### 4. Continuous Functions, Integration, and Non-Regularity -/

/-- Any function `f : DieudonneSpace → E` into a first-countable `T₁` space that is continuous at
`dieudonnePoint` is constant on a tail `[a, ω₁]` for some `a : DieudonneOrdinal`. -/
theorem exists_coe_le_eq_dieudonnePoint_of_continuousAt {E : Type*} [TopologicalSpace E]
    [T1Space E] [FirstCountableTopology E] {f : DieudonneSpace → E}
    (hf : ContinuousAt f dieudonnePoint) :
    ∃ a : DieudonneOrdinal, ∀ x : DieudonneSpace, (a : DieudonneSpace) ≤ x →
      f x = f dieudonnePoint := by
  obtain ⟨V, hV⟩ := (𝓝 (f dieudonnePoint)).exists_antitone_basis
  have h_ex : ∀ n : ℕ, ∃ a : DieudonneOrdinal,
      Set.Ioi (a : DieudonneSpace) ⊆ f ⁻¹' V n := by
    intro n
    have hmem : f ⁻¹' V n ∈ 𝓝 (⊤ : DieudonneSpace) := hf.preimage_mem_nhds (hV.mem n)
    obtain ⟨x, hxlt, hxU⟩ := nhds_top_basis.mem_iff.mp hmem
    rcases eq_dieudonnePoint_or_exists_coe x with htop | ⟨a, rfl⟩
    · exact absurd htop hxlt.ne
    · exact ⟨a, hxU⟩
  choose a ha using h_ex
  obtain ⟨b, hb⟩ := exists_gt_of_countable_dieudonneOrdinal (Set.countable_range a)
  refine ⟨b, fun x hbx ↦ ?_⟩
  rcases eq_dieudonnePoint_or_exists_coe x with rfl | ⟨c, rfl⟩
  · rfl
  · have hmemV : ∀ n : ℕ, f (c : DieudonneSpace) ∈ V n := fun n ↦
      ha n ((WithTop.coe_lt_coe.mpr (hb (a n) ⟨n, rfl⟩)).trans_le hbx)
    by_contra hne
    have hopen : ({f (c : DieudonneSpace)}ᶜ : Set E) ∈ 𝓝 (f dieudonnePoint) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨n, hn⟩ := hV.mem_iff.mp hopen
    exact hn (hmemV n) rfl

/-- Every continuous real-valued function on `DieudonneSpace` is constant on a tail `[a, ω₁]`. -/
theorem exists_coe_le_eq_dieudonnePoint (f : C(DieudonneSpace, ℝ)) :
    ∃ a : DieudonneOrdinal, ∀ x : DieudonneSpace, (a : DieudonneSpace) ≤ x →
      f x = f dieudonnePoint :=
  exists_coe_le_eq_dieudonnePoint_of_continuousAt f.continuous.continuousAt

/-- Every function continuous at `dieudonnePoint` into a first-countable `T₁` space is
`dieudonneMeasure`-almost everywhere equal to its value at `dieudonnePoint`. -/
theorem eventually_eq_const_dieudonneMeasure_of_continuousAt {E : Type*} [TopologicalSpace E]
    [T1Space E] [FirstCountableTopology E] {f : DieudonneSpace → E}
    (hf : ContinuousAt f dieudonnePoint) :
    f =ᵐ[dieudonneMeasure] fun _ ↦ f dieudonnePoint := by
  obtain ⟨a, ha⟩ := exists_coe_le_eq_dieudonnePoint_of_continuousAt hf
  have hae : ∀ᵐ x ∂dieudonneMeasure, x ∈ Set.Ici (a : DieudonneSpace) := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ mem_Iic.mpr (not_le.mp hx).le) (dieudonneMeasure_Iic_coe a)
  exact hae.mono fun x hx ↦ ha x hx

/-- Every continuous real-valued function `f : C(DieudonneSpace, ℝ)` is
`dieudonneMeasure`-almost everywhere equal to the constant `f dieudonnePoint`. -/
theorem eventually_eq_const_dieudonneMeasure (f : C(DieudonneSpace, ℝ)) :
    (f : DieudonneSpace → ℝ) =ᵐ[dieudonneMeasure] fun _ ↦ f dieudonnePoint :=
  eventually_eq_const_dieudonneMeasure_of_continuousAt f.continuous.continuousAt

/-- Every continuous real-valued function `f : C(DieudonneSpace, ℝ)` has Bochner integral
`∫ x, f x ∂dieudonneMeasure = f dieudonnePoint`. -/
theorem integral_continuous_dieudonneMeasure (f : C(DieudonneSpace, ℝ)) :
    ∫ x, f x ∂dieudonneMeasure = f dieudonnePoint := by
  rw [integral_congr_ae (eventually_eq_const_dieudonneMeasure f), integral_const,
    probReal_univ, one_smul]

/-- Integration against `dieudonneMeasure` agrees with integration against `Measure.dirac
dieudonnePoint` on all continuous functions `f : C(DieudonneSpace, ℝ)`. -/
theorem integral_continuous_dieudonneMeasure_eq_dirac (f : C(DieudonneSpace, ℝ)) :
    ∫ x, f x ∂dieudonneMeasure = ∫ x, f x ∂Measure.dirac dieudonnePoint := by
  rw [integral_continuous_dieudonneMeasure, integral_dirac]

/-- Although `dieudonneMeasure` and `Measure.dirac dieudonnePoint` define the same integration
functional on `C(DieudonneSpace, ℝ)`, they are distinct Borel probability measures. -/
theorem dieudonneMeasure_ne_dirac : dieudonneMeasure ≠ Measure.dirac dieudonnePoint := by
  intro heq
  have h0 : dieudonneMeasure {dieudonnePoint} = 0 := dieudonneMeasure_singleton_dieudonnePoint
  rw [heq, Measure.dirac_apply' _ (measurableSet_singleton dieudonnePoint)] at h0
  simp at h0

/-- `dieudonneMeasure` is not outer regular: `{dieudonnePoint}` has measure `0`, whereas every
open superset has measure `1`. -/
theorem not_outerRegular_dieudonneMeasure : ¬ dieudonneMeasure.OuterRegular := by
  intro hor
  have hmeas : MeasurableSet ({dieudonnePoint} : Set DieudonneSpace) :=
    measurableSet_singleton dieudonnePoint
  have hlt : dieudonneMeasure {dieudonnePoint} < (1 / 2 : ℝ≥0∞) := by
    rw [dieudonneMeasure_singleton_dieudonnePoint]
    norm_num
  obtain ⟨U, hsub, hU, hU_lt⟩ := hor.outerRegular hmeas (1 / 2) hlt
  have hmem : dieudonnePoint ∈ U := hsub (mem_singleton dieudonnePoint)
  rw [dieudonneMeasure_isOpen_of_mem hU hmem] at hU_lt
  exact hU_lt.not_ge (by norm_num)

/-- `dieudonneMeasure` is not weakly regular. -/
theorem not_weaklyRegular_dieudonneMeasure : ¬ dieudonneMeasure.WeaklyRegular :=
  fun hwr ↦ not_outerRegular_dieudonneMeasure hwr.toOuterRegular

/-- `dieudonneMeasure` is not regular. -/
theorem not_regular_dieudonneMeasure : ¬ dieudonneMeasure.Regular :=
  fun hreg ↦ not_outerRegular_dieudonneMeasure hreg.toOuterRegular

/-- `dieudonneMeasure` is not inner regular for finite-measure Borel sets with respect to compact
sets: the open set `[0, ω₁)` has measure `1`, whereas every compact subset of `[0, ω₁)` has
measure `0`. -/
theorem not_innerRegularCompactLTTop_dieudonneMeasure :
    ¬ dieudonneMeasure.InnerRegularCompactLTTop := by
  intro hir
  have hlt : (1 / 2 : ℝ≥0∞) < dieudonneMeasure (Set.Iio dieudonnePoint) := by
    rw [dieudonneMeasure_Iio_dieudonnePoint]
    norm_num
  have hne : dieudonneMeasure (Set.Iio dieudonnePoint) ≠ ∞ := by
    rw [dieudonneMeasure_Iio_dieudonnePoint]
    exact ENNReal.one_ne_top
  obtain ⟨K, hsub, hK, hK_gt⟩ :=
    hir.innerRegular ⟨isOpen_Iio.measurableSet, hne⟩ (1 / 2) hlt
  rw [dieudonneMeasure_isCompact_subset_Iio hK hsub] at hK_gt
  exact (not_lt_zero hK_gt).elim

/-- `dieudonneMeasure` is not inner regular. -/
theorem not_innerRegular_dieudonneMeasure : ¬ dieudonneMeasure.InnerRegular := by
  intro hir
  exact not_innerRegularCompactLTTop_dieudonneMeasure inferInstance

/-- By contrast with `dieudonneMeasure`, the point mass `Measure.dirac dieudonnePoint` is a
regular Borel probability measure on `DieudonneSpace` inducing the same linear functional on
`C(DieudonneSpace, ℝ)`. -/
theorem regular_dirac_dieudonnePoint : (Measure.dirac dieudonnePoint).Regular := by
  refine { outerRegular := fun A hA r hr ↦ ?_, innerRegular := fun U hU r hr ↦ ?_ }
  · by_cases hmem : dieudonnePoint ∈ A
    · refine ⟨Set.univ, subset_univ A, isOpen_univ, ?_⟩
      rw [Measure.dirac_apply_of_mem hmem] at hr
      simpa using hr
    · refine ⟨({dieudonnePoint} : Set DieudonneSpace)ᶜ, ?_,
        isClosed_singleton.isOpen_compl, ?_⟩
      · exact subset_compl_singleton_iff.mpr hmem
      · rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        rw [Measure.dirac_apply' _ hA] at hr
        simpa [hmem] using hr
  · by_cases hmem : dieudonnePoint ∈ U
    · refine ⟨{dieudonnePoint}, singleton_subset_iff.mpr hmem, isCompact_singleton, ?_⟩
      rwa [Measure.dirac_apply_of_mem (mem_singleton dieudonnePoint),
        ← Measure.dirac_apply_of_mem hmem]
    · simp [Measure.dirac_apply' _ hU.measurableSet, hmem] at hr

end MeasureTheory
