module

public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.FormalTopology.ConvergentCover
public import PaperLib.Order.FormalTopology.InductiveCover
public import Mathlib.Order.Nucleus
public import Mathlib.Order.UpperLower.CompleteLattice

import PaperLib.Order.FormalTopology.Neighborhood
import PaperLib.Order.FormalTopology.PositiveTopology
import PaperLib.Order.Frame.Nucleus
import PaperLib.Order.Frame.Presentation
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Closure
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Sublocale
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.UpperLower.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Basic, Convergent, and Inductive Formal Cover Frame Bridge

Connects the formal-topology cover hierarchy (`BasicCover`, `ConvergentCover`, `IndCov`) with
closure operators, saturated-subset lattices, frame nuclei on powerset and lower-set frames,
universal minimality of inductively generated covers, and distributive-localization stability of
`coverDown`. All results are proved under standard Lean axioms.

## Main declarations

- **Part 1 (Cover saturation, `SaturatedSet`, and `IsJoinSuplatticeOp` unification)**:
  `coverSaturation`, `coverSaturationClosure`, `SaturatedSet`, `SaturatedSet.instCompleteLattice`,
  `coverSaturatedRep`, `saturatedSetOrderIsoCoverQuotient`,
  `coverSaturationClosedsOrderIsoSaturatedSet`, `joinSuplatticeCoverQuotientOrderIso`,
  `joinSuplatticeCoverOrderIsoUnivBase`.
- **Part 2 (Frame nuclei from saturated subsets and lower-set sites)**:
  `IsMeetLocalizedCover`, `isMeetLocalizedCover_iff_coverSaturation_inter`,
  `basicCoverSaturatedSetsFrameNucleus`,
  `basicCoverSaturatedSetsNucleusRangeOrderIso`,
  `basicCoverSaturatedSetsFrameNucleus_discrete_eq_bot`,
  `CoverSite`, `coverSiteSaturation`, `isConvergentCover_iff_lowerSet_inf`,
  `convergentCoverLowerSetFrameNucleus`,
  `convergentCoverLowerSetNucleusRangeOrderIso`.
- **Part 3 (Universal minimality of `IndCov` and discrete collapse)**:
  `SatisfiesAxiomSet`, `indCov_satisfiesAxiomSet`, `indCov_le_of_satisfiesAxiomSet`,
  `indCov_leastBasicCover_iff`, `indCov_fixedPoint_leastBasicCover_iff`, `indCov_tfae`,
  `indCov_iff_forall_basicCover`, `indOpenOrderIsoCoverQuotient`,
  `discreteAxiomSet_indCov_memIff_simp`, `discreteAxiomSet_indCovOp_eq`,
  `discreteAxiomSet_coverDown_eq`, `discreteAxiomSet_coverSaturation_eq`,
  `discreteAxiomSet_toBasicCover_eq`, `discreteAxiomSetIndOpenOrderIsoSet`.
- **Part 4 (`coverDown` meet stability and positive/negative witnesses)**:
  `convergentCover_coverDown_meetStability_simp`, `convergentCover_cov_coverDown_iff`,
  `convergentCover_coverDown_saturation_left`, `convergentCover_coverDown_saturation_right`,
  `convergentCover_coverDown_assoc_subsetEquiv`, `convergentCover_coverDown_idem_subsetEquiv`,
  `convergentCover_coverDown_univ_right_subsetEquiv`,
  `convergentCover_coverDown_sUnion_right_mk`,
  `isConvergentCover_iff_coverDown_meetStability`,
  `finTwo_discrete_frameNucleus_witness`,
  `iciInt_lowerSetNucleus_not_setNucleus_witness`,
  `finThree_nonConvergent_not_meetStability_witness`.
-/

public section

universe u

open FormalTopology

namespace Order.FormalCoverContactInterop

/-! ### Part 1: Cover saturation, `SaturatedSet`, and `IsJoinSuplatticeOp` unification -/

section CoverSaturation

/-- The cover saturation `sat(U) = {a | 𝒮.cov a U}` of a subset `U` in a basic cover `𝒮`. -/
def coverSaturation (𝒮 : BasicCover.{u}) (U : Set 𝒮) : Set 𝒮 :=
  {a | 𝒮.cov a U}

/-- Definitional unfolding of `coverSaturation`. Intentionally not `@[simp]` so higher-level
rewrite lemmas on `coverSaturation` stay in `simpNF` normal form. -/
theorem coverSaturation_def (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverSaturation 𝒮 U = {a | 𝒮.cov a U} := by rfl

/-- Membership in `coverSaturation 𝒮 U` is equivalent to `𝒮.cov a U`. -/
@[simp, grind =]
theorem mem_coverSaturation_iff {𝒮 : BasicCover.{u}} {U : Set 𝒮} {a : 𝒮} :
    a ∈ coverSaturation 𝒮 U ↔ 𝒮.cov a U := by rfl

/-- Every subset is contained in its cover saturation. -/
theorem subset_coverSaturation (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    U ⊆ coverSaturation 𝒮 U :=
  fun _ ha ↦ 𝒮.mem ha

/-- Cover saturation is monotone with respect to subset inclusion. -/
theorem coverSaturation_mono (𝒮 : BasicCover.{u}) : Monotone (coverSaturation 𝒮) :=
  fun _ _ hUV _ ha ↦ 𝒮.mono hUV ha

/-- Cover saturation is idempotent. -/
@[simp]
theorem coverSaturation_idem (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverSaturation 𝒮 (coverSaturation 𝒮 U) = coverSaturation 𝒮 U :=
  Set.Subset.antisymm (fun _ ha ↦ 𝒮.trans ha fun _ hu ↦ hu) (subset_coverSaturation 𝒮 _)

/-- A subset equals its cover saturation iff it is closed under `𝒮.cov`. -/
theorem coverSaturation_eq_self_iff (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverSaturation 𝒮 U = U ↔ ∀ a : 𝒮, 𝒮.cov a U → a ∈ U :=
  ⟨fun h _ ha ↦ h ▸ ha, fun h ↦ Set.Subset.antisymm h (subset_coverSaturation 𝒮 U)⟩

/-- Cover saturation of `Set.univ` is `Set.univ`. -/
@[simp]
theorem coverSaturation_univ (𝒮 : BasicCover.{u}) :
    coverSaturation 𝒮 Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ 𝒮.mem (Set.mem_univ _)

/-- Subset covering `U ◁ V` is equivalent to inclusion of cover saturations. -/
theorem subsetCovers_iff_coverSaturation_subset (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    SubsetCovers 𝒮.cov U V ↔ coverSaturation 𝒮 U ⊆ coverSaturation 𝒮 V :=
  ⟨fun hUV _ ha ↦ 𝒮.trans ha hUV, fun h _ hu ↦ h (𝒮.mem hu)⟩

/-- Mutual covering equivalence `U =◁ V` is equivalent to equality of cover saturations. -/
theorem subsetEquiv_iff_coverSaturation_eq (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    SubsetEquiv 𝒮.cov U V ↔ coverSaturation 𝒮 U = coverSaturation 𝒮 V := by
  rw [subsetEquiv_iff, subsetCovers_iff_coverSaturation_subset,
    subsetCovers_iff_coverSaturation_subset, Set.Subset.antisymm_iff]

/-- Cover saturation absorbs saturation on the left of a union. -/
@[simp]
theorem coverSaturation_union_left (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    coverSaturation 𝒮 (coverSaturation 𝒮 U ∪ V) = coverSaturation 𝒮 (U ∪ V) := by
  refine Set.Subset.antisymm (fun a ha ↦ 𝒮.trans ha fun u hu ↦ ?_)
    (coverSaturation_mono 𝒮 (Set.union_subset_union_left V (subset_coverSaturation 𝒮 U)))
  rcases hu with hu | hu
  · exact 𝒮.mono Set.subset_union_left hu
  · exact 𝒮.mem (Or.inr hu)

/-- Cover saturation absorbs saturation on the right of a union. -/
@[simp]
theorem coverSaturation_union_right (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    coverSaturation 𝒮 (U ∪ coverSaturation 𝒮 V) = coverSaturation 𝒮 (U ∪ V) := by
  rw [Set.union_comm, coverSaturation_union_left, Set.union_comm]

/-- Cover saturation of an arbitrary union absorbs saturation on each member. -/
theorem coverSaturation_biUnion_coverSaturation {𝒮 : BasicCover.{u}} {ι : Sort*}
    (f : ι → Set 𝒮) :
    coverSaturation 𝒮 (⋃ i, coverSaturation 𝒮 (f i)) = coverSaturation 𝒮 (⋃ i, f i) := by
  refine Set.Subset.antisymm (fun a ha ↦ 𝒮.trans ha fun u hu ↦ ?_)
    (coverSaturation_mono 𝒮 (Set.iUnion_mono fun i ↦ subset_coverSaturation 𝒮 (f i)))
  rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
  exact 𝒮.mono (Set.subset_iUnion f i) hui

/-- Cover saturation bundled as a Mathlib `ClosureOperator` on `Set 𝒮`. -/
def coverSaturationClosure (𝒮 : BasicCover.{u}) : ClosureOperator (Set 𝒮) :=
  ClosureOperator.mk' (coverSaturation 𝒮) (coverSaturation_mono 𝒮)
    (subset_coverSaturation 𝒮) (fun U ↦ (coverSaturation_idem 𝒮 U).le)

/-- Application of `coverSaturationClosure 𝒮` equals `coverSaturation 𝒮`. -/
@[simp]
theorem coverSaturationClosure_apply (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverSaturationClosure 𝒮 U = coverSaturation 𝒮 U := by rfl

/-- Closed elements of `coverSaturationClosure 𝒮` are precisely cover-saturated subsets. -/
theorem coverSaturationClosure_isClosed_iff (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    (coverSaturationClosure 𝒮).IsClosed U ↔ coverSaturation 𝒮 U = U := by
  rw [ClosureOperator.isClosed_iff]
  rfl

/-- The subtype of cover-saturated subsets `U = sat(U)` of a basic cover `𝒮`. -/
abbrev SaturatedSet (𝒮 : BasicCover.{u}) : Type u :=
  {U : Set 𝒮 // coverSaturation 𝒮 U = U}

namespace SaturatedSet

variable {𝒮 : BasicCover.{u}}

/-- Arbitrary indexed intersections of saturated subsets are saturated. -/
theorem coverSaturation_iInf_eq {ι : Sort*} (f : ι → SaturatedSet 𝒮) :
    coverSaturation 𝒮 (⋂ i, (f i).1) = ⋂ i, (f i).1 :=
  (coverSaturation_eq_self_iff 𝒮 _).mpr fun a ha ↦
    Set.mem_iInter.mpr fun i ↦
      ((coverSaturation_eq_self_iff 𝒮 (f i).1).mp (f i).2) a
        (𝒮.mono (Set.iInter_subset (fun k ↦ (f k).1) i) ha)

/-- Arbitrary set-indexed intersections of saturated subsets are saturated. -/
theorem coverSaturation_sInf_eq (ℱ : Set (SaturatedSet 𝒮)) :
    coverSaturation 𝒮 (⋂ U ∈ ℱ, U.1) = ⋂ U ∈ ℱ, U.1 :=
  (coverSaturation_eq_self_iff 𝒮 _).mpr fun a ha ↦
    Set.mem_biInter fun U hU ↦
      ((coverSaturation_eq_self_iff 𝒮 U.1).mp U.2) a
        (𝒮.mono (Set.biInter_subset_of_mem hU) ha)

/-- Binary intersection of saturated subsets is saturated. -/
theorem coverSaturation_inter_eq (U V : SaturatedSet 𝒮) :
    coverSaturation 𝒮 (U.1 ∩ V.1) = U.1 ∩ V.1 :=
  (coverSaturation_eq_self_iff 𝒮 _).mpr fun a ha ↦
    ⟨((coverSaturation_eq_self_iff 𝒮 U.1).mp U.2) a (𝒮.mono Set.inter_subset_left ha),
     ((coverSaturation_eq_self_iff 𝒮 V.1).mp V.2) a (𝒮.mono Set.inter_subset_right ha)⟩

/-- Complete lattice structure on the saturated subsets `SaturatedSet 𝒮` of a basic cover. -/
noncomputable instance instCompleteLattice : CompleteLattice (SaturatedSet 𝒮) where
  sup U V := ⟨coverSaturation 𝒮 (U.1 ∪ V.1), coverSaturation_idem 𝒮 _⟩
  le_sup_left U V := Set.Subset.trans Set.subset_union_left (subset_coverSaturation 𝒮 _)
  le_sup_right U V := Set.Subset.trans Set.subset_union_right (subset_coverSaturation 𝒮 _)
  sup_le U V W hUW hVW := by
    change coverSaturation 𝒮 (U.1 ∪ V.1) ⊆ W.1
    rw [← W.2]
    exact coverSaturation_mono 𝒮 (Set.union_subset hUW hVW)
  inf U V := ⟨U.1 ∩ V.1, coverSaturation_inter_eq U V⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hWU hWV := Set.subset_inter hWU hWV
  sSup ℱ := ⟨coverSaturation 𝒮 (⋃ U ∈ ℱ, U.1), coverSaturation_idem 𝒮 _⟩
  isLUB_sSup ℱ :=
    ⟨fun U hU ↦ Set.Subset.trans (Set.subset_biUnion_of_mem hU) (subset_coverSaturation 𝒮 _),
     fun W hW ↦ by
      change coverSaturation 𝒮 (⋃ U ∈ ℱ, U.1) ⊆ W.1
      rw [← W.2]
      exact coverSaturation_mono 𝒮 (Set.iUnion₂_subset hW)⟩
  sInf ℱ := ⟨⋂ U ∈ ℱ, U.1, coverSaturation_sInf_eq ℱ⟩
  isGLB_sInf ℱ := ⟨fun _ hU ↦ Set.biInter_subset_of_mem hU, fun _ hW ↦ Set.subset_iInter₂ hW⟩
  top := ⟨Set.univ, coverSaturation_univ 𝒮⟩
  le_top _ _ _ := trivial
  bot := ⟨coverSaturation 𝒮 ∅, coverSaturation_idem 𝒮 ∅⟩
  bot_le U := by
    change coverSaturation 𝒮 ∅ ⊆ U.1
    rw [← U.2]
    exact coverSaturation_mono 𝒮 (Set.empty_subset _)

@[simp]
theorem coe_top : ((⊤ : SaturatedSet 𝒮) : Set 𝒮) = Set.univ := by rfl

@[simp]
theorem coe_bot : ((⊥ : SaturatedSet 𝒮) : Set 𝒮) = coverSaturation 𝒮 ∅ := by rfl

@[simp]
theorem coe_sup (U V : SaturatedSet 𝒮) :
    ((U ⊔ V : SaturatedSet 𝒮) : Set 𝒮) = coverSaturation 𝒮 (U.1 ∪ V.1) := by rfl

@[simp]
theorem coe_inf (U V : SaturatedSet 𝒮) :
    ((U ⊓ V : SaturatedSet 𝒮) : Set 𝒮) = U.1 ∩ V.1 := by rfl

@[simp]
theorem coe_sSup (ℱ : Set (SaturatedSet 𝒮)) :
    ((sSup ℱ : SaturatedSet 𝒮) : Set 𝒮) = coverSaturation 𝒮 (⋃ U ∈ ℱ, U.1) := by rfl

@[simp]
theorem coe_sInf (ℱ : Set (SaturatedSet 𝒮)) :
    ((sInf ℱ : SaturatedSet 𝒮) : Set 𝒮) = ⋂ U ∈ ℱ, U.1 := by rfl

end SaturatedSet

/-- Canonical saturated representative map `CoverQuotient 𝒮 → SaturatedSet 𝒮`, sending `[U]` to
`⟨coverSaturation 𝒮 U, coverSaturation_idem 𝒮 U⟩`. -/
def coverSaturatedRep (𝒮 : BasicCover.{u}) : CoverQuotient 𝒮 → SaturatedSet 𝒮 :=
  Quotient.lift
    (fun U : Set 𝒮 ↦ (⟨coverSaturation 𝒮 U, coverSaturation_idem 𝒮 U⟩ : SaturatedSet 𝒮))
    fun U V (hUV : SubsetEquiv 𝒮.cov U V) ↦
      Subtype.ext ((subsetEquiv_iff_coverSaturation_eq 𝒮 U V).mp hUV)

/-- On quotient classes `[U]`, `coverSaturatedRep` yields `coverSaturation 𝒮 U`. -/
@[simp]
theorem coverSaturatedRep_mk (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    ((coverSaturatedRep 𝒮 (CoverQuotient.mk U) : SaturatedSet 𝒮) : Set 𝒮) =
      coverSaturation 𝒮 U := by rfl

/-- Order isomorphism between the saturated-subset lattice `SaturatedSet 𝒮` and the quotient
suplattice `CoverQuotient 𝒮` of any basic cover `𝒮`. -/
def saturatedSetOrderIsoCoverQuotient (𝒮 : BasicCover.{u}) :
    SaturatedSet 𝒮 ≃o CoverQuotient 𝒮 where
  toFun U := CoverQuotient.mk U.1
  invFun := coverSaturatedRep 𝒮
  left_inv U := Subtype.ext U.2
  right_inv x := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
    exact CoverQuotient.mk_eq_mk_iff.mpr
      ((subsetEquiv_iff_coverSaturation_eq 𝒮 _ _).mpr (coverSaturation_idem 𝒮 U))
  map_rel_iff' {U V} := by
    change CoverQuotient.mk U.1 ≤ CoverQuotient.mk V.1 ↔ U.1 ⊆ V.1
    rw [CoverQuotient.mk_le_mk_iff, subsetCovers_iff_coverSaturation_subset, U.2, V.2]

@[simp]
theorem saturatedSetOrderIsoCoverQuotient_apply (𝒮 : BasicCover.{u}) (U : SaturatedSet 𝒮) :
    saturatedSetOrderIsoCoverQuotient 𝒮 U = CoverQuotient.mk U.1 := by rfl

@[simp]
theorem saturatedSetOrderIsoCoverQuotient_symm_apply (𝒮 : BasicCover.{u})
    (x : CoverQuotient 𝒮) :
    (saturatedSetOrderIsoCoverQuotient 𝒮).symm x = coverSaturatedRep 𝒮 x := by rfl

/-- Closed elements of `coverSaturationClosure 𝒮` are order-isomorphic to `SaturatedSet 𝒮`. -/
def coverSaturationClosedsOrderIsoSaturatedSet (𝒮 : BasicCover.{u}) :
    (coverSaturationClosure 𝒮).Closeds ≃o SaturatedSet 𝒮 where
  toFun U := ⟨U.1, (coverSaturationClosure_isClosed_iff 𝒮 U.1).mp U.2⟩
  invFun U := ⟨U.1, (coverSaturationClosure_isClosed_iff 𝒮 U.1).mpr U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coverSaturationClosedsOrderIsoSaturatedSet_apply (𝒮 : BasicCover.{u})
    (U : (coverSaturationClosure 𝒮).Closeds) :
    ((coverSaturationClosedsOrderIsoSaturatedSet 𝒮 U : SaturatedSet 𝒮) : Set 𝒮) = U.1 := by rfl

@[simp]
theorem coverSaturationClosedsOrderIsoSaturatedSet_symm_apply (𝒮 : BasicCover.{u})
    (U : SaturatedSet 𝒮) :
    (((coverSaturationClosedsOrderIsoSaturatedSet 𝒮).symm U :
      (coverSaturationClosure 𝒮).Closeds) : Set 𝒮) = U.1 := by rfl

end CoverSaturation

section JoinSuplatticeUnification

/-- Order isomorphism `CoverQuotient h.toBasicCover ≃o L` identifying the cover quotient of a
join-axiomatized suplattice `(L, join)` with `L` equipped with `h.toCompleteLattice`. -/
noncomputable def joinSuplatticeCoverQuotientOrderIso {L : Type u} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) :
    let _ : CompleteLattice L := h.toCompleteLattice
    CoverQuotient h.toBasicCover ≃o L :=
  let _ : CompleteLattice L := h.toCompleteLattice
  { toFun := Quotient.lift (s := h.toBasicCover.subsetSetoid) join
      fun U V (hUV : SubsetEquiv (JoinElemCovers join) U V) ↦
        joinLe_antisymm
          (h.join_joinLe fun u hu ↦ (h.joinElemCovers_iff u V).mp (hUV.1 u hu))
          (h.join_joinLe fun v hv ↦ (h.joinElemCovers_iff v U).mp (hUV.2 v hv))
    invFun := fun p ↦ CoverQuotient.mk (𝒮 := h.toBasicCover) {a : L | JoinLe join a p}
    left_inv := fun x ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
      refine CoverQuotient.mk_eq_mk_iff.mpr ⟨fun a ha ↦ (h.joinElemCovers_iff a U).mpr ha,
        fun u hu ↦ (h.joinElemCovers_iff u _).mpr ?_⟩
      exact h.joinLe_trans (h.joinLe_join_of_mem hu)
        (h.joinLe_join_of_mem (h.joinLe_refl (join U)))
    right_inv := fun p ↦
      joinLe_antisymm (h.join_joinLe fun _ ha ↦ ha) (h.joinLe_join_of_mem (h.joinLe_refl p))
    map_rel_iff' := fun {x y} ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
      obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep y
      change @LE.le L h.toCompleteLattice.toLE (join U) (join V) ↔
        SubsetCovers (JoinElemCovers join) U V
      rw [h.le_toCompleteLattice_iff]
      refine ⟨fun hle u hu ↦ (h.joinElemCovers_iff u V).mpr
          (h.joinLe_trans (h.joinLe_join_of_mem hu) hle),
        fun hcov ↦ h.join_joinLe fun u hu ↦ (h.joinElemCovers_iff u V).mp (hcov u hu)⟩ }

/-- On quotient classes `[U]`, `joinSuplatticeCoverQuotientOrderIso h` evaluates to `join U`. -/
@[simp]
theorem joinSuplatticeCoverQuotientOrderIso_apply_mk {L : Type u} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (U : Set L) :
    joinSuplatticeCoverQuotientOrderIso h (CoverQuotient.mk U) = join U := by rfl

/-- The inverse of `joinSuplatticeCoverQuotientOrderIso h` sends `p` to `[{a | JoinLe join a p}]`.
-/
@[simp]
theorem joinSuplatticeCoverQuotientOrderIso_symm_apply {L : Type u} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (p : L) :
    let _ : CompleteLattice L := h.toCompleteLattice
    (joinSuplatticeCoverQuotientOrderIso h).symm p =
      CoverQuotient.mk (𝒮 := h.toBasicCover) {a : L | JoinLe join a p} := by rfl

/-- Unification of `IsJoinSuplatticeOp.toBasicCover` with `BasicCover.ofBase Set.univ`: their
cover quotients are canonically order-isomorphic over `h.toCompleteLattice`. -/
noncomputable def joinSuplatticeCoverOrderIsoUnivBase {L : Type u}
    {join : Set L → L} (h : IsJoinSuplatticeOp join) :
    CoverQuotient h.toBasicCover ≃o
      CoverQuotient (@BasicCover.ofBase L h.toCompleteLattice (Set.univ : Set L)) :=
  let _ : CompleteLattice L := h.toCompleteLattice
  (joinSuplatticeCoverQuotientOrderIso h).trans
    (@completeLatticeCoverQuotientOrderIso L h.toCompleteLattice).symm

/-- Explicit action of `joinSuplatticeCoverOrderIsoUnivBase` on quotient classes. -/
theorem joinSuplatticeCoverOrderIsoUnivBase_apply_mk {L : Type u}
    {join : Set L → L} (h : IsJoinSuplatticeOp join) (U : Set L) :
    joinSuplatticeCoverOrderIsoUnivBase h (CoverQuotient.mk U) =
      let _ : CompleteLattice L := h.toCompleteLattice
      CoverQuotient.mk {a : (Set.univ : Set L) | (a : L) ≤ join U} := by rfl

end JoinSuplatticeUnification

/-! ### Part 2: Frame nuclei from saturated subsets and lower-set sites -/

section PowersetNucleus

/-- A cover relation `cov` is meet-localized on raw subsets if `cov a U` and `cov a V` imply
`cov a (U ∩ V)`. -/
def IsMeetLocalizedCover {S : Type*} (cov : S → Set S → Prop) : Prop :=
  ∀ (a : S) (U V : Set S), cov a U → cov a V → cov a (U ∩ V)

/-- Definitional unfolding of `IsMeetLocalizedCover`. -/
theorem isMeetLocalizedCover_def {S : Type*} (cov : S → Set S → Prop) :
    IsMeetLocalizedCover cov ↔ ∀ (a : S) (U V : Set S), cov a U → cov a V → cov a (U ∩ V) := by
  rfl

/-- Characterization of `IsMeetLocalizedCover`. -/
theorem isMeetLocalizedCover_iff {S : Type*} {cov : S → Set S → Prop} :
    IsMeetLocalizedCover cov ↔ ∀ (a : S) (U V : Set S), cov a U → cov a V → cov a (U ∩ V) := by
  rfl

/-- The discrete membership cover `memCover` is meet-localized on any type `S`. -/
theorem isMeetLocalizedCover_memCover (S : Type*) : IsMeetLocalizedCover (memCover (S := S)) :=
  fun _ _ _ hU hV ↦ ⟨hU, hV⟩

/-- Any meet-localized basic cover is convergent (since `U ∩ V ⊆ coverDown cov U V`). -/
theorem IsMeetLocalizedCover.isConvergentCover {S : Type*} {cov : S → Set S → Prop}
    (hbasic : IsBasicCover cov) (hloc : IsMeetLocalizedCover cov) :
    IsConvergentCover cov := by
  refine ⟨hbasic, fun a U V hU hV ↦ hbasic.mono ?_ (hloc a U V hU hV)⟩
  intro b ⟨hbU, hbV⟩
  exact ⟨b, hbU, b, hbV, hbasic.refl b, hbasic.refl b⟩

/-- A basic cover is meet-localized iff its cover saturation operator preserves binary
intersections on `Set 𝒮`. -/
theorem isMeetLocalizedCover_iff_coverSaturation_inter (𝒮 : BasicCover.{u}) :
    IsMeetLocalizedCover 𝒮.cov ↔
      ∀ U V : Set 𝒮, coverSaturation 𝒮 (U ∩ V) = coverSaturation 𝒮 U ∩ coverSaturation 𝒮 V := by
  refine ⟨fun hloc U V ↦ Set.Subset.antisymm
      (Set.subset_inter (coverSaturation_mono 𝒮 Set.inter_subset_left)
        (coverSaturation_mono 𝒮 Set.inter_subset_right))
      (fun a ⟨hU, hV⟩ ↦ hloc a U V hU hV),
    fun hinter a U V hU hV ↦ ?_⟩
  have ha : a ∈ coverSaturation 𝒮 U ∩ coverSaturation 𝒮 V := ⟨hU, hV⟩
  rw [← hinter U V] at ha
  exact ha

/-- For any meet-localized basic cover `𝒮`, cover saturation is a frame nucleus on `Set 𝒮`. -/
def basicCoverSaturatedSetsFrameNucleus (𝒮 : BasicCover.{u})
    (hloc : IsMeetLocalizedCover 𝒮.cov) : Nucleus (Set 𝒮) where
  toFun := coverSaturation 𝒮
  map_inf' U V := (isMeetLocalizedCover_iff_coverSaturation_inter 𝒮).mp hloc U V
  idempotent' U := (coverSaturation_idem 𝒮 U).le
  le_apply' U := subset_coverSaturation 𝒮 U

@[simp]
theorem basicCoverSaturatedSetsFrameNucleus_apply (𝒮 : BasicCover.{u})
    (hloc : IsMeetLocalizedCover 𝒮.cov) (U : Set 𝒮) :
    basicCoverSaturatedSetsFrameNucleus 𝒮 hloc U = coverSaturation 𝒮 U := by rfl

@[grind =]
theorem mem_basicCoverSaturatedSetsFrameNucleus_iff (𝒮 : BasicCover.{u})
    (hloc : IsMeetLocalizedCover 𝒮.cov) {U : Set 𝒮} {a : 𝒮} :
    a ∈ basicCoverSaturatedSetsFrameNucleus 𝒮 hloc U ↔ 𝒮.cov a U := by rfl

/-- Membership in the range of `basicCoverSaturatedSetsFrameNucleus 𝒮 hloc` coincides with
cover saturation fixpoints. -/
theorem mem_range_basicCoverSaturatedSetsFrameNucleus_iff (𝒮 : BasicCover.{u})
    (hloc : IsMeetLocalizedCover 𝒮.cov) {U : Set 𝒮} :
    U ∈ Set.range (basicCoverSaturatedSetsFrameNucleus 𝒮 hloc) ↔
      coverSaturation 𝒮 U = U := by
  rw [Nucleus.mem_range]
  rfl

/-- The fixpoint frame `Set.range (basicCoverSaturatedSetsFrameNucleus 𝒮 hloc)` is canonically
order-isomorphic (hence frame-isomorphic) to `CoverQuotient 𝒮`. -/
def basicCoverSaturatedSetsNucleusRangeOrderIso (𝒮 : BasicCover.{u})
    (hloc : IsMeetLocalizedCover 𝒮.cov) :
    Set.range (basicCoverSaturatedSetsFrameNucleus 𝒮 hloc) ≃o CoverQuotient 𝒮 :=
  let e : Set.range (basicCoverSaturatedSetsFrameNucleus 𝒮 hloc) ≃o SaturatedSet 𝒮 :=
    { toFun := fun U ↦ ⟨U.1, (Nucleus.mem_range).mp U.2⟩
      invFun := fun U ↦ ⟨U.1, (Nucleus.mem_range).mpr U.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  e.trans (saturatedSetOrderIsoCoverQuotient 𝒮)

@[simp]
theorem basicCoverSaturatedSetsNucleusRangeOrderIso_apply
    (𝒮 : BasicCover.{u}) (hloc : IsMeetLocalizedCover 𝒮.cov)
    (U : Set.range (basicCoverSaturatedSetsFrameNucleus 𝒮 hloc)) :
    basicCoverSaturatedSetsNucleusRangeOrderIso 𝒮 hloc U =
      CoverQuotient.mk U.1 := by rfl

/-- On the discrete basic cover `BasicCover.discrete S`, the powerset saturation nucleus collapses
to the bottom (identity) nucleus `⊥`. -/
theorem basicCoverSaturatedSetsFrameNucleus_discrete_eq_bot (S : Type u)
    (hloc : IsMeetLocalizedCover (BasicCover.discrete S).cov := isMeetLocalizedCover_memCover S) :
    basicCoverSaturatedSetsFrameNucleus (BasicCover.discrete S) hloc = ⊥ := by
  ext U a
  change a ∈ U ↔ a ∈ U
  rfl

end PowersetNucleus

section LowerSetSiteNucleus

/-- Preordered observable site associated to a basic cover `𝒮`, with
`a ≤ b ↔ 𝒮.cov a.toObs {b.toObs}`. -/
@[ext]
structure CoverSite (𝒮 : BasicCover.{u}) : Type u where
  /-- The underlying observable of `𝒮`. -/
  toObs : 𝒮

namespace CoverSite

/-- Preorder on `CoverSite 𝒮` induced by singleton covering `a ≤ b ↔ 𝒮.cov a.toObs {b.toObs}`. -/
instance instPreorder (𝒮 : BasicCover.{u}) : Preorder (CoverSite 𝒮) where
  le a b := 𝒮.cov a.toObs {b.toObs}
  le_refl a := 𝒮.refl a.toObs
  le_trans a b c hab hbc :=
    𝒮.trans hab fun _ hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]
      exact hbc

/-- Characterization of the preorder on `CoverSite 𝒮`. -/
@[simp, grind =]
theorem le_iff {𝒮 : BasicCover.{u}} {a b : CoverSite 𝒮} :
    a ≤ b ↔ 𝒮.cov a.toObs {b.toObs} := by rfl

/-- Equivalence between `CoverSite 𝒮` and `𝒮` via `CoverSite.toObs`. -/
def toObsEquiv (𝒮 : BasicCover.{u}) : CoverSite 𝒮 ≃ 𝒮 where
  toFun := CoverSite.toObs
  invFun := CoverSite.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toObsEquiv_apply (𝒮 : BasicCover.{u}) (a : CoverSite 𝒮) :
    toObsEquiv 𝒮 a = a.toObs := by rfl

@[simp]
theorem toObsEquiv_symm_apply (𝒮 : BasicCover.{u}) (a : 𝒮) :
    (toObsEquiv 𝒮).symm a = CoverSite.mk a := by rfl

/-- The lower set in `CoverSite 𝒮` generated by a subset `U : Set 𝒮`. -/
def lowerOfSet (𝒮 : BasicCover.{u}) (U : Set 𝒮) : LowerSet (CoverSite 𝒮) where
  carrier := {a : CoverSite 𝒮 | ∃ u ∈ U, 𝒮.cov a.toObs {u}}
  lower' := fun a b hab ⟨u, hu, hbu⟩ ↦
    ⟨u, hu, 𝒮.trans hab fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hbu⟩

@[simp, grind =]
theorem mem_lowerOfSet_iff {𝒮 : BasicCover.{u}} {U : Set 𝒮} {a : CoverSite 𝒮} :
    a ∈ lowerOfSet 𝒮 U ↔ ∃ u ∈ U, 𝒮.cov a.toObs {u} := by rfl

/-- The lower set of all observables covered by `U : Set 𝒮`. -/
def saturatedLowerOfSet (𝒮 : BasicCover.{u}) (U : Set 𝒮) : LowerSet (CoverSite 𝒮) where
  carrier := {a : CoverSite 𝒮 | 𝒮.cov a.toObs U}
  lower' := fun a b hab hb ↦
    𝒮.trans hab fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hb

@[simp, grind =]
theorem mem_saturatedLowerOfSet_iff {𝒮 : BasicCover.{u}} {U : Set 𝒮} {a : CoverSite 𝒮} :
    a ∈ saturatedLowerOfSet 𝒮 U ↔ 𝒮.cov a.toObs U := by rfl

/-- Image of `saturatedLowerOfSet 𝒮 U` under `CoverSite.toObs` is `coverSaturation 𝒮 U`. -/
theorem toObs_image_saturatedLowerOfSet (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    CoverSite.toObs '' (saturatedLowerOfSet 𝒮 U : Set (CoverSite 𝒮)) = coverSaturation 𝒮 U := by
  ext a
  exact ⟨fun ⟨_, hb, heq⟩ ↦ heq ▸ hb, fun ha ↦ ⟨⟨a⟩, ha, rfl⟩⟩

end CoverSite

/-- Cover saturation operator on lower sets of `CoverSite 𝒮`: sends `L` to
`{a | 𝒮.cov a.toObs (CoverSite.toObs '' L)}`. -/
def coverSiteSaturation (𝒮 : BasicCover.{u}) (L : LowerSet (CoverSite 𝒮)) :
    LowerSet (CoverSite 𝒮) where
  carrier := {a : CoverSite 𝒮 | 𝒮.cov a.toObs (CoverSite.toObs '' (L : Set (CoverSite 𝒮)))}
  lower' := fun a b hab hb ↦
    𝒮.trans hab fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hb

/-- Membership characterization for `coverSiteSaturation`. -/
@[simp, grind =]
theorem mem_coverSiteSaturation_iff {𝒮 : BasicCover.{u}} {L : LowerSet (CoverSite 𝒮)}
    {a : CoverSite 𝒮} :
    a ∈ coverSiteSaturation 𝒮 L ↔
      𝒮.cov a.toObs (CoverSite.toObs '' (L : Set (CoverSite 𝒮))) := by rfl

/-- `coverSiteSaturation 𝒮` is inflationary on `LowerSet (CoverSite 𝒮)`. -/
theorem le_coverSiteSaturation (𝒮 : BasicCover.{u}) (L : LowerSet (CoverSite 𝒮)) :
    L ≤ coverSiteSaturation 𝒮 L :=
  fun _ ha ↦ 𝒮.mem (Set.mem_image_of_mem CoverSite.toObs ha)

/-- `coverSiteSaturation 𝒮` is monotone on `LowerSet (CoverSite 𝒮)`. -/
theorem coverSiteSaturation_mono (𝒮 : BasicCover.{u}) : Monotone (coverSiteSaturation 𝒮) :=
  fun _ _ hL _ ha ↦ 𝒮.mono (Set.image_mono hL) ha

/-- `coverSiteSaturation 𝒮` is idempotent on `LowerSet (CoverSite 𝒮)`. -/
@[simp]
theorem coverSiteSaturation_idem (𝒮 : BasicCover.{u}) (L : LowerSet (CoverSite 𝒮)) :
    coverSiteSaturation 𝒮 (coverSiteSaturation 𝒮 L) = coverSiteSaturation 𝒮 L := by
  refine le_antisymm (fun a ha ↦ 𝒮.trans ha ?_) (le_coverSiteSaturation 𝒮 _)
  rintro _ ⟨b, hb, rfl⟩
  exact hb

/-- For any lower sets `L₁, L₂` of `CoverSite 𝒮`, the observable image of `L₁ ⊓ L₂` equals
`coverDown 𝒮.cov` of their observable images. -/
theorem toObs_image_lowerSet_inf_eq_coverDown (𝒮 : BasicCover.{u})
    (L₁ L₂ : LowerSet (CoverSite 𝒮)) :
    CoverSite.toObs '' ((L₁ ⊓ L₂ : LowerSet (CoverSite 𝒮)) : Set (CoverSite 𝒮)) =
      coverDown 𝒮.cov (CoverSite.toObs '' (L₁ : Set (CoverSite 𝒮)))
        (CoverSite.toObs '' (L₂ : Set (CoverSite 𝒮))) := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
    exact ⟨a.toObs, Set.mem_image_of_mem CoverSite.toObs ha₁,
      a.toObs, Set.mem_image_of_mem CoverSite.toObs ha₂, 𝒮.refl a.toObs, 𝒮.refl a.toObs⟩
  · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, hxa₁, hxa₂⟩
    have hx₁ : CoverSite.mk x ∈ L₁ := L₁.lower' (a := a₁) (b := CoverSite.mk x) hxa₁ ha₁
    have hx₂ : CoverSite.mk x ∈ L₂ := L₂.lower' (a := a₂) (b := CoverSite.mk x) hxa₂ ha₂
    exact ⟨⟨x⟩, ⟨hx₁, hx₂⟩, rfl⟩

/-- `coverSiteSaturation 𝒮` preserves `saturatedLowerOfSet 𝒮 U`. -/
@[simp]
theorem coverSiteSaturation_saturatedLowerOfSet (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverSiteSaturation 𝒮 (CoverSite.saturatedLowerOfSet 𝒮 U) =
      CoverSite.saturatedLowerOfSet 𝒮 U := by
  ext a
  change a ∈ coverSiteSaturation 𝒮 (CoverSite.saturatedLowerOfSet 𝒮 U) ↔
    a ∈ CoverSite.saturatedLowerOfSet 𝒮 U
  rw [mem_coverSiteSaturation_iff, CoverSite.toObs_image_saturatedLowerOfSet,
    CoverSite.mem_saturatedLowerOfSet_iff]
  exact ⟨fun h ↦ 𝒮.trans h fun _ hu ↦ hu, fun h ↦ 𝒮.mono (subset_coverSaturation 𝒮 U) h⟩

/-- A basic cover `𝒮` is convergent iff `coverSiteSaturation 𝒮` preserves binary meets on the
lower-set frame `LowerSet (CoverSite 𝒮)`. -/
theorem isConvergentCover_iff_lowerSet_inf (𝒮 : BasicCover.{u}) :
    IsConvergentCover 𝒮.cov ↔
      ∀ L₁ L₂ : LowerSet (CoverSite 𝒮),
        coverSiteSaturation 𝒮 (L₁ ⊓ L₂) =
          coverSiteSaturation 𝒮 L₁ ⊓ coverSiteSaturation 𝒮 L₂ := by
  constructor
  · intro hconv L₁ L₂
    ext a
    change a ∈ coverSiteSaturation 𝒮 (L₁ ⊓ L₂) ↔
      a ∈ coverSiteSaturation 𝒮 L₁ ∧ a ∈ coverSiteSaturation 𝒮 L₂
    rw [mem_coverSiteSaturation_iff, mem_coverSiteSaturation_iff, mem_coverSiteSaturation_iff,
      toObs_image_lowerSet_inf_eq_coverDown]
    exact ⟨fun h ↦ ⟨𝒮.trans h (coverDown_subset_of_basic 𝒮.isBasicCover _ _),
        𝒮.trans h (coverDown_subset_of_basic_right 𝒮.isBasicCover _ _)⟩,
      fun ⟨h₁, h₂⟩ ↦ hconv.convergent h₁ h₂⟩
  · intro hinf
    refine ⟨𝒮.isBasicCover, fun a U V hU hV ↦ ?_⟩
    let L₁ := CoverSite.lowerOfSet 𝒮 U
    let L₂ := CoverSite.lowerOfSet 𝒮 V
    have ha₁ : CoverSite.mk a ∈ coverSiteSaturation 𝒮 L₁ :=
      𝒮.mono (fun u hu ↦ ⟨⟨u⟩, ⟨u, hu, 𝒮.refl u⟩, rfl⟩) hU
    have ha₂ : CoverSite.mk a ∈ coverSiteSaturation 𝒮 L₂ :=
      𝒮.mono (fun v hv ↦ ⟨⟨v⟩, ⟨v, hv, 𝒮.refl v⟩, rfl⟩) hV
    have ha₁₂ : CoverSite.mk a ∈ coverSiteSaturation 𝒮 (L₁ ⊓ L₂) := by
      rw [hinf L₁ L₂]
      exact ⟨ha₁, ha₂⟩
    refine 𝒮.mono ?_ ha₁₂
    rintro _ ⟨b, ⟨⟨u, hu, hbu⟩, ⟨v, hv, hbv⟩⟩, rfl⟩
    exact ⟨u, hu, v, hv, hbu, hbv⟩

/-- Unconditional frame nucleus on `LowerSet (CoverSite 𝒮.toBasicCover)` induced by ANY
convergent cover `𝒮`, requiring no raw-intersection localization hypothesis. -/
def convergentCoverLowerSetFrameNucleus (𝒮 : ConvergentCover.{u}) :
    Nucleus (LowerSet (CoverSite 𝒮.toBasicCover)) where
  toFun := coverSiteSaturation 𝒮.toBasicCover
  map_inf' L₁ L₂ := (isConvergentCover_iff_lowerSet_inf 𝒮.toBasicCover).mp 𝒮.isConvergentCover L₁ L₂
  idempotent' L := (coverSiteSaturation_idem 𝒮.toBasicCover L).le
  le_apply' L := le_coverSiteSaturation 𝒮.toBasicCover L

@[simp]
theorem convergentCoverLowerSetFrameNucleus_apply (𝒮 : ConvergentCover.{u})
    (L : LowerSet (CoverSite 𝒮.toBasicCover)) :
    convergentCoverLowerSetFrameNucleus 𝒮 L = coverSiteSaturation 𝒮.toBasicCover L := by rfl

@[grind =]
theorem mem_convergentCoverLowerSetFrameNucleus_iff (𝒮 : ConvergentCover.{u})
    {L : LowerSet (CoverSite 𝒮.toBasicCover)} {a : CoverSite 𝒮.toBasicCover} :
    a ∈ convergentCoverLowerSetFrameNucleus 𝒮 L ↔
      𝒮.cov a.toObs (CoverSite.toObs '' (L : Set (CoverSite 𝒮.toBasicCover))) := by rfl

/-- The fixpoint frame `Set.range (convergentCoverLowerSetFrameNucleus 𝒮)` of the lower-set
nucleus is canonically order-isomorphic (hence frame-isomorphic) to
`CoverQuotient 𝒮.toBasicCover`. -/
def convergentCoverLowerSetNucleusRangeOrderIso (𝒮 : ConvergentCover.{u}) :
    Set.range (convergentCoverLowerSetFrameNucleus 𝒮) ≃o CoverQuotient 𝒮.toBasicCover where
  toFun L := CoverQuotient.mk (CoverSite.toObs '' (L.1 : Set (CoverSite 𝒮.toBasicCover)))
  invFun := Quotient.lift (s := 𝒮.toBasicCover.subsetSetoid)
      (fun U : Set 𝒮 ↦
        (⟨CoverSite.saturatedLowerOfSet 𝒮.toBasicCover U,
          (Nucleus.mem_range).mpr (coverSiteSaturation_saturatedLowerOfSet 𝒮.toBasicCover U)⟩ :
          Set.range (convergentCoverLowerSetFrameNucleus 𝒮)))
      fun U V (hUV : SubsetEquiv 𝒮.cov U V) ↦ by
        apply Subtype.ext
        ext a
        exact ⟨fun h ↦ 𝒮.trans h hUV.1, fun h ↦ 𝒮.trans h hUV.2⟩
  left_inv := fun ⟨L, hL⟩ ↦ by
    apply Subtype.ext
    have hfix : coverSiteSaturation 𝒮.toBasicCover L = L := (Nucleus.mem_range).mp hL
    ext a
    change 𝒮.cov a.toObs (CoverSite.toObs '' (L : Set (CoverSite 𝒮.toBasicCover))) ↔ a ∈ L
    conv_rhs => rw [← hfix]
    rfl
  right_inv x := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
    change CoverQuotient.mk
        (CoverSite.toObs '' (CoverSite.saturatedLowerOfSet 𝒮.toBasicCover U :
          Set (CoverSite 𝒮.toBasicCover))) =
      CoverQuotient.mk U
    rw [CoverSite.toObs_image_saturatedLowerOfSet]
    exact CoverQuotient.mk_eq_mk_iff.mpr
      ((subsetEquiv_iff_coverSaturation_eq 𝒮.toBasicCover _ _).mpr
        (coverSaturation_idem 𝒮.toBasicCover U))
  map_rel_iff' := fun {L₁ L₂} ↦ by
    have hfix₂ : coverSiteSaturation 𝒮.toBasicCover L₂.1 = L₂.1 := (Nucleus.mem_range).mp L₂.2
    change CoverQuotient.mk (CoverSite.toObs '' (L₁.1 : Set (CoverSite 𝒮.toBasicCover))) ≤
        CoverQuotient.mk (CoverSite.toObs '' (L₂.1 : Set (CoverSite 𝒮.toBasicCover))) ↔
      L₁.1 ≤ L₂.1
    rw [CoverQuotient.mk_le_mk_iff]
    constructor
    · intro hsub a ha₁
      have ha₂ : a ∈ coverSiteSaturation 𝒮.toBasicCover L₂.1 :=
        hsub a.toObs (Set.mem_image_of_mem CoverSite.toObs ha₁)
      rwa [hfix₂] at ha₂
    · rintro hle _ ⟨a, ha₁, rfl⟩
      exact 𝒮.mem (Set.mem_image_of_mem CoverSite.toObs (hle ha₁))

@[simp]
theorem convergentCoverLowerSetNucleusRangeOrderIso_apply (𝒮 : ConvergentCover.{u})
    (L : Set.range (convergentCoverLowerSetFrameNucleus 𝒮)) :
    convergentCoverLowerSetNucleusRangeOrderIso 𝒮 L =
      CoverQuotient.mk (CoverSite.toObs '' (L.1 : Set (CoverSite 𝒮.toBasicCover))) := by rfl

@[simp]
theorem convergentCoverLowerSetNucleusRangeOrderIso_symm_apply_mk (𝒮 : ConvergentCover.{u})
    (U : Set 𝒮) :
    ((convergentCoverLowerSetNucleusRangeOrderIso 𝒮).symm (CoverQuotient.mk U) :
      LowerSet (CoverSite 𝒮.toBasicCover)) =
      CoverSite.saturatedLowerOfSet 𝒮.toBasicCover U := by rfl

/-- On the discrete convergent cover `ConvergentCover.discrete S`, the lower-set frame nucleus
collapses to `⊥`. -/
theorem convergentCoverLowerSetFrameNucleus_discrete_eq_bot (S : Type u) :
    convergentCoverLowerSetFrameNucleus (ConvergentCover.discrete S) = ⊥ := by
  ext L a
  change a.toObs ∈ CoverSite.toObs ''
      (L : Set (CoverSite (ConvergentCover.discrete S).toBasicCover)) ↔
    a ∈ L
  exact ⟨fun ⟨b, hb, heq⟩ ↦ by cases a; cases b; cases heq; exact hb,
    fun ha ↦ ⟨a, ha, rfl⟩⟩

end LowerSetSiteNucleus

/-! ### Part 3: Universal minimality of `IndCov` and discrete collapse -/

section InductiveMinimality

/-- A cover relation `cov` satisfies an axiom set `A` if every basic axiom `A.C a j` covers `a`.
-/
def SatisfiesAxiomSet {S : Type u} (A : AxiomSet.{u} S) (cov : S → Set S → Prop) : Prop :=
  ∀ (a : S) (j : A.Ix a), cov a (A.C a j)

/-- Definitional unfolding of `SatisfiesAxiomSet`. -/
theorem satisfiesAxiomSet_def {S : Type u} (A : AxiomSet.{u} S) (cov : S → Set S → Prop) :
    SatisfiesAxiomSet A cov ↔ ∀ (a : S) (j : A.Ix a), cov a (A.C a j) := by rfl

/-- Characterization of `SatisfiesAxiomSet`. -/
theorem satisfiesAxiomSet_iff {S : Type u} {A : AxiomSet.{u} S} {cov : S → Set S → Prop} :
    SatisfiesAxiomSet A cov ↔ ∀ (a : S) (j : A.Ix a), cov a (A.C a j) := by rfl

/-- The inductively generated cover `IndCov A` satisfies every axiom of `A`. -/
theorem indCov_satisfiesAxiomSet {S : Type u} (A : AxiomSet.{u} S) :
    SatisfiesAxiomSet A (IndCov A) :=
  fun _ j ↦ IndCov.tr j fun _ hy ↦ IndCov.rf hy

/-- `IndCov A` is contained in every basic cover satisfying `A`. -/
theorem indCov_le_of_satisfiesAxiomSet {S : Type u} (A : AxiomSet.{u} S)
    {cov : S → Set S → Prop} (hcov : IsBasicCover cov) (hA : SatisfiesAxiomSet A cov)
    {a : S} {U : Set S} (h : IndCov A a U) : cov a U := by
  induction h with
  | rf ha => exact hcov.mem ha
  | tr j _ ih => exact hcov.trans (hA _ j) ih

/-- Universal minimality: for any basic cover `cov`, `IndCov A` refines `cov` iff `cov` satisfies
every axiom of `A`. -/
theorem indCov_leastBasicCover_iff {S : Type u} (A : AxiomSet.{u} S)
    {cov : S → Set S → Prop} (hcov : IsBasicCover cov) :
    (∀ (a : S) (U : Set S), IndCov A a U → cov a U) ↔ SatisfiesAxiomSet A cov :=
  ⟨fun h a j ↦ h a (A.C a j) (indCov_satisfiesAxiomSet A a j),
   fun hA _ _ h ↦ indCov_le_of_satisfiesAxiomSet A hcov hA h⟩

/-- Fixed-point characterization of universal minimality: for any basic cover `cov`, every
`cov`-saturated subset is `indCovOp A`-closed iff `IndCov A` is contained in `cov`. -/
theorem indCov_fixedPoint_leastBasicCover_iff {S : Type u} (A : AxiomSet.{u} S)
    {cov : S → Set S → Prop} (hcov : IsBasicCover cov) :
    (∀ U : Set S, {a | cov a U} = U → indCovOp A U = U) ↔
      (∀ (a : S) (U : Set S), IndCov A a U → cov a U) := by
  constructor
  · intro hfp a U haU
    let V : Set S := {x | cov x U}
    have hV : {x | cov x V} = V :=
      Set.Subset.antisymm (fun _ hx ↦ hcov.trans hx fun _ hy ↦ hy) (fun _ hx ↦ hcov.mem hx)
    have hfixV : indCovOp A V = V := hfp V hV
    have hUV : U ⊆ V := fun _ hu ↦ hcov.mem hu
    have haV : a ∈ indCovOp A V := monotone_indCovOp A hUV haU
    rwa [hfixV] at haV
  · intro hle U hU
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (subset_indCovOp A U)
    have hacov : cov a U := hle a U ha
    rw [← hU]
    exact hacov

/-- Four equivalent formulations of `IndCov A` being below a basic cover `cov`. -/
theorem indCov_tfae {S : Type u} (A : AxiomSet.{u} S) {cov : S → Set S → Prop}
    (hcov : IsBasicCover cov) :
    List.TFAE
      [ SatisfiesAxiomSet A cov,
        ∀ (a : S) (U : Set S), IndCov A a U → cov a U,
        ∀ U : Set S, indCovOp A U ⊆ {a | cov a U},
        ∀ U : Set S, {a | cov a U} = U → indCovOp A U = U ] := by
  tfae_have 1 ↔ 2 := (indCov_leastBasicCover_iff A hcov).symm
  tfae_have 2 ↔ 3 := ⟨fun h U _ ha ↦ h _ U ha, fun h _ U ha ↦ h U ha⟩
  tfae_have 4 ↔ 2 := indCov_fixedPoint_leastBasicCover_iff A hcov
  tfae_finish

/-- Impredicative characterization of `IndCov A` as the intersection of all basic covers
satisfying `A`. -/
theorem indCov_iff_forall_basicCover {S : Type u} (A : AxiomSet.{u} S) (a : S) (U : Set S) :
    IndCov A a U ↔
      ∀ cov : S → Set S → Prop, IsBasicCover cov → SatisfiesAxiomSet A cov → cov a U :=
  ⟨fun h _ hcov hA ↦ indCov_le_of_satisfiesAxiomSet A hcov hA h,
   fun h ↦ h (IndCov A) (isBasicCover_indCov A) (indCov_satisfiesAxiomSet A)⟩

/-- Cover saturation of `A.toBasicCover` coincides definitionally with `indCovOp A`. -/
theorem coverSaturation_axiomSet_toBasicCover_eq {S : Type u} (A : AxiomSet.{u} S) (U : Set S) :
    coverSaturation A.toBasicCover U = indCovOp A U := by rfl

/-- Order isomorphism `IndOpen A ≃o CoverQuotient A.toBasicCover` identifying formal opens of an
axiom set with the cover quotient of its generated basic cover. -/
def indOpenOrderIsoCoverQuotient {S : Type u} (A : AxiomSet.{u} S) :
    IndOpen A ≃o CoverQuotient A.toBasicCover :=
  saturatedSetOrderIsoCoverQuotient A.toBasicCover

@[simp]
theorem indOpenOrderIsoCoverQuotient_apply {S : Type u} (A : AxiomSet.{u} S) (U : IndOpen A) :
    indOpenOrderIsoCoverQuotient A U = CoverQuotient.mk U.1 := by rfl

@[simp]
theorem indOpenOrderIsoCoverQuotient_symm_apply_mk {S : Type u} (A : AxiomSet.{u} S) (U : Set S) :
    ((indOpenOrderIsoCoverQuotient A).symm (CoverQuotient.mk U) : Set S) = indCovOp A U := by rfl

/-- Membership characterization for the discrete axiom set `AxiomSet.discrete S`.
Not tagged `@[simp]` because `FormalTopology.indCov_discrete_iff` already registers `@[simp]` on
the identical LHS `IndCov (AxiomSet.discrete S) a U`, avoiding a `simpNF` duplicate rule. -/
theorem discreteAxiomSet_indCov_memIff_simp {S : Type u} (a : S) (U : Set S) :
    IndCov (AxiomSet.discrete S) a U ↔ a ∈ U :=
  indCov_discrete_iff a U

/-- For the discrete axiom set, `indCovOp` collapses to the identity map on `Set S`. -/
@[simp]
theorem discreteAxiomSet_indCovOp_eq {S : Type u} (U : Set S) :
    indCovOp (AxiomSet.discrete S) U = U := by
  ext a
  exact indCov_discrete_iff a U

/-- For the discrete axiom set, `coverDown` collapses to set intersection `∩`. -/
@[simp]
theorem discreteAxiomSet_coverDown_eq {S : Type u} (U V : Set S) :
    coverDown (AxiomSet.discrete S).toBasicCover.cov U V = U ∩ V := by
  ext b
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hbu, hbv⟩
    have hbu' : (b : S) = u :=
      (indCov_discrete_iff (S := S) b {u}).mp
        ((AxiomSet.cov_toBasicCover (AxiomSet.discrete S) b {u}).mp hbu)
    have hbv' : (b : S) = v :=
      (indCov_discrete_iff (S := S) b {v}).mp
        ((AxiomSet.cov_toBasicCover (AxiomSet.discrete S) b {v}).mp hbv)
    exact ⟨hbu' ▸ hu, hbv' ▸ hv⟩
  · rintro ⟨hbU, hbV⟩
    exact ⟨b, hbU, b, hbV,
      (AxiomSet.cov_toBasicCover (AxiomSet.discrete S) b {b}).mpr
        ((indCov_discrete_iff (S := S) b {b}).mpr rfl),
      (AxiomSet.cov_toBasicCover (AxiomSet.discrete S) b {b}).mpr
        ((indCov_discrete_iff (S := S) b {b}).mpr rfl)⟩

/-- For the discrete axiom set, cover saturation on `(AxiomSet.discrete S).toBasicCover` collapses
to the identity map on `Set S`. -/
@[simp]
theorem discreteAxiomSet_coverSaturation_eq {S : Type u} (U : Set S) :
    coverSaturation (AxiomSet.discrete S).toBasicCover U = U := by
  ext a
  exact indCov_discrete_iff a U

/-- The basic cover generated by `AxiomSet.discrete S` equals `BasicCover.discrete S`. -/
theorem discreteAxiomSet_toBasicCover_eq (S : Type u) :
    (AxiomSet.discrete S).toBasicCover = BasicCover.discrete S := by
  have hcov : IndCov (AxiomSet.discrete S) = memCover := by
    funext a U
    exact propext (indCov_discrete_iff a U)
  have hmk : ∀ (r : S → Set S → Prop) (hr : IsBasicCover r), r = memCover →
      BasicCover.of r hr = BasicCover.discrete S := by
    rintro r hr rfl
    rfl
  exact hmk (IndCov (AxiomSet.discrete S)) (isBasicCover_indCov (AxiomSet.discrete S)) hcov

/-- For the discrete axiom set, `IndOpen (AxiomSet.discrete S)` is order-isomorphic to `Set S`. -/
def discreteAxiomSetIndOpenOrderIsoSet (S : Type u) :
    IndOpen (AxiomSet.discrete S) ≃o Set S where
  toFun U := U.1
  invFun U := ⟨U, discreteAxiomSet_indCovOp_eq U⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem discreteAxiomSetIndOpenOrderIsoSet_apply {S : Type u}
    (U : IndOpen (AxiomSet.discrete S)) :
    discreteAxiomSetIndOpenOrderIsoSet S U = U.1 := by rfl

@[simp]
theorem discreteAxiomSetIndOpenOrderIsoSet_symm_apply {S : Type u} (U : Set S) :
    ((discreteAxiomSetIndOpenOrderIsoSet S).symm U : Set S) = U := by rfl

end InductiveMinimality

/-! ### Part 4: `coverDown` distributive-localization stability and witnesses -/

section CoverDownStability

/-- Meet stability of `coverDown` under cover saturation in any convergent cover `𝒮`:
`sat(U ↓ V) = sat(U) ∩ sat(V)`. -/
@[simp]
theorem convergentCover_coverDown_meetStability_simp (𝒮 : ConvergentCover.{u}) (U V : Set 𝒮) :
    coverSaturation 𝒮.toBasicCover (coverDown 𝒮.cov U V) =
      coverSaturation 𝒮.toBasicCover U ∩ coverSaturation 𝒮.toBasicCover V := by
  ext a
  simp only [mem_coverSaturation_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨𝒮.trans h (coverDown_subset_of_basic 𝒮.isBasicCover U V),
      𝒮.trans h (coverDown_subset_of_basic_right 𝒮.isBasicCover U V)⟩,
    fun ⟨hU, hV⟩ ↦ 𝒮.convergent a U V hU hV⟩

/-- Elementwise meet-stability characterization of `coverDown` in a convergent cover. -/
theorem convergentCover_cov_coverDown_iff (𝒮 : ConvergentCover.{u}) (a : 𝒮) (U V : Set 𝒮) :
    𝒮.cov a (coverDown 𝒮.cov U V) ↔ 𝒮.cov a U ∧ 𝒮.cov a V := by
  simpa only [mem_coverSaturation_iff, Set.mem_inter_iff] using
    Set.ext_iff.mp (convergentCover_coverDown_meetStability_simp 𝒮 U V) a

/-- Left saturation absorption for `coverDown` in a convergent cover. -/
theorem convergentCover_coverDown_saturation_left (𝒮 : ConvergentCover.{u}) (U V : Set 𝒮) :
    coverSaturation 𝒮.toBasicCover (coverDown 𝒮.cov (coverSaturation 𝒮.toBasicCover U) V) =
      coverSaturation 𝒮.toBasicCover (coverDown 𝒮.cov U V) := by
  simp

/-- Right saturation absorption for `coverDown` in a convergent cover. -/
theorem convergentCover_coverDown_saturation_right (𝒮 : ConvergentCover.{u}) (U V : Set 𝒮) :
    coverSaturation 𝒮.toBasicCover (coverDown 𝒮.cov U (coverSaturation 𝒮.toBasicCover V)) =
      coverSaturation 𝒮.toBasicCover (coverDown 𝒮.cov U V) := by
  simp

/-- Associativity of `coverDown` up to mutual covering equivalence in any convergent cover. -/
theorem convergentCover_coverDown_assoc_subsetEquiv (𝒮 : ConvergentCover.{u})
    (U V W : Set 𝒮) :
    SubsetEquiv 𝒮.cov (coverDown 𝒮.cov (coverDown 𝒮.cov U V) W)
      (coverDown 𝒮.cov U (coverDown 𝒮.cov V W)) := by
  rw [subsetEquiv_iff_coverSaturation_eq]
  simp [Set.inter_assoc]

/-- Idempotence of `coverDown` up to mutual covering equivalence in any convergent cover. -/
theorem convergentCover_coverDown_idem_subsetEquiv (𝒮 : ConvergentCover.{u}) (U : Set 𝒮) :
    SubsetEquiv 𝒮.cov (coverDown 𝒮.cov U U) U := by
  rw [subsetEquiv_iff_coverSaturation_eq]
  simp

/-- Right unit law `U ↓ univ =◁ U` for `coverDown` in any convergent cover. -/
theorem convergentCover_coverDown_univ_right_subsetEquiv (𝒮 : ConvergentCover.{u}) (U : Set 𝒮) :
    SubsetEquiv 𝒮.cov (coverDown 𝒮.cov U Set.univ) U := by
  rw [subsetEquiv_iff_coverSaturation_eq]
  simp

/-- Left unit law `univ ↓ U =◁ U` for `coverDown` in any convergent cover. -/
theorem convergentCover_coverDown_univ_left_subsetEquiv (𝒮 : ConvergentCover.{u}) (U : Set 𝒮) :
    SubsetEquiv 𝒮.cov (coverDown 𝒮.cov Set.univ U) U := by
  rw [subsetEquiv_iff_coverSaturation_eq]
  simp

/-- Right distributivity of `coverDown` over arbitrary `sUnion` in `CoverQuotient`. -/
theorem convergentCover_coverDown_sUnion_right_mk (𝒮 : ConvergentCover.{u}) (U : Set 𝒮)
    (ℱ : Set (Set 𝒮)) :
    CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov U (⋃₀ ℱ)) =
      ⨆ V ∈ ℱ, CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov U V) := by
  rw [coverDown_sUnion_right, ← CoverQuotient.iSup_mk]
  congr 1
  funext V
  rw [← CoverQuotient.iSup_mk]

/-- Left distributivity of `coverDown` over arbitrary `sUnion` in `CoverQuotient`. -/
theorem convergentCover_coverDown_sUnion_left_mk (𝒮 : ConvergentCover.{u}) (ℱ : Set (Set 𝒮))
    (V : Set 𝒮) :
    CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov (⋃₀ ℱ) V) =
      ⨆ U ∈ ℱ, CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov U V) := by
  rw [coverDown_sUnion_left, ← CoverQuotient.iSup_mk]
  congr 1
  funext U
  rw [← CoverQuotient.iSup_mk]

/-- A basic cover `𝒮` is convergent iff `coverSaturation 𝒮 (coverDown 𝒮.cov U V)` equals
`coverSaturation 𝒮 U ∩ coverSaturation 𝒮 V` for all subsets `U, V`. -/
theorem isConvergentCover_iff_coverDown_meetStability (𝒮 : BasicCover.{u}) :
    IsConvergentCover 𝒮.cov ↔
      ∀ U V : Set 𝒮,
        coverSaturation 𝒮 (coverDown 𝒮.cov U V) =
          coverSaturation 𝒮 U ∩ coverSaturation 𝒮 V := by
  refine ⟨fun h U V ↦ convergentCover_coverDown_meetStability_simp ⟨𝒮, h.2⟩ U V,
    fun hstab ↦ ⟨𝒮.isBasicCover, fun a U V hU hV ↦ ?_⟩⟩
  have ha : a ∈ coverSaturation 𝒮 U ∩ coverSaturation 𝒮 V := ⟨hU, hV⟩
  rw [← hstab U V] at ha
  exact ha

end CoverDownStability

section Witnesses

/-- Positive discrete witness on `Fin 2`: `BasicCover.discrete (Fin 2)` is meet-localized, its
powerset nucleus is `⊥`, and its cover saturation distinguishes `{0}` from `{1}`. -/
theorem finTwo_discrete_frameNucleus_witness :
    IsMeetLocalizedCover (BasicCover.discrete (Fin 2)).cov ∧
      (∀ hloc, basicCoverSaturatedSetsFrameNucleus (BasicCover.discrete (Fin 2)) hloc = ⊥) ∧
      coverSaturation (BasicCover.discrete (Fin 2)) {(0 : Fin 2)} = {(0 : Fin 2)} ∧
      coverSaturation (BasicCover.discrete (Fin 2)) {(0 : Fin 2)} ≠
        coverSaturation (BasicCover.discrete (Fin 2)) {(1 : Fin 2)} := by
  refine ⟨isMeetLocalizedCover_memCover (Fin 2),
    fun hloc ↦ basicCoverSaturatedSetsFrameNucleus_discrete_eq_bot (Fin 2) hloc, ?_, ?_⟩
  · ext a
    change a ∈ ({(0 : Fin 2)} : Set (Fin 2)) ↔ a ∈ ({(0 : Fin 2)} : Set (Fin 2))
    rfl
  · intro heq
    have h0 : (0 : Fin 2) ∈ coverSaturation (BasicCover.discrete (Fin 2)) {(0 : Fin 2)} :=
      (BasicCover.discrete (Fin 2)).mem rfl
    rw [heq] at h0
    change (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) at h0
    exact absurd h0 (by decide)

/-- Separation witness on `iciIntCCov` (`ℤ`): the convergent cover `iciIntCCov` is not
meet-localized on raw subsets of `ℤ` (so `basicCoverSaturatedSetsFrameNucleus` does not apply),
yet its `LowerSet` frame nucleus `convergentCoverLowerSetFrameNucleus iciIntCCov` exists
unconditionally, satisfies `coverDown` meet stability, and distinguishes `0` from `1`. -/
theorem iciInt_lowerSetNucleus_not_setNucleus_witness :
    ¬ IsMeetLocalizedCover iciIntCCov.cov ∧
      coverSaturation iciIntCCov.toBasicCover
          (coverDown iciIntCCov.cov {(0 : ℤ)} {(1 : ℤ)}) = Set.Ici (1 : ℤ) ∧
      CoverSite.mk (1 : ℤ) ∈
        convergentCoverLowerSetFrameNucleus iciIntCCov
          (CoverSite.lowerOfSet iciIntCCov.toBasicCover {(1 : ℤ)}) ∧
      CoverSite.mk (0 : ℤ) ∉
        convergentCoverLowerSetFrameNucleus iciIntCCov
          (CoverSite.lowerOfSet iciIntCCov.toBasicCover {(1 : ℤ)}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hloc
    have h0 : iciIntCCov.cov (1 : ℤ) {(0 : ℤ)} :=
      (iciIntCCov_cov_iff 1 {0}).mpr ⟨0, rfl, by decide⟩
    have h1 : iciIntCCov.cov (1 : ℤ) {(1 : ℤ)} :=
      (iciIntCCov_cov_iff 1 {1}).mpr ⟨1, rfl, le_rfl⟩
    have hcov : iciIntCCov.cov (1 : ℤ) (({(0 : ℤ)} : Set ℤ) ∩ {(1 : ℤ)}) :=
      hloc (1 : ℤ) {(0 : ℤ)} {(1 : ℤ)} h0 h1
    rcases (iciIntCCov_cov_iff 1 ({0} ∩ {1})).mp hcov with ⟨u, ⟨hu0, hu1⟩, _⟩
    rw [Set.mem_singleton_iff] at hu0 hu1
    exact absurd (hu0.symm.trans hu1) (by decide)
  · rw [convergentCover_coverDown_meetStability_simp]
    let S0 : Set ℤ := {(0 : ℤ)}
    let S1 : Set ℤ := {(1 : ℤ)}
    have hsub : ∀ x : ℤ, (iciIntCCov.cov x S0 ∧ iciIntCCov.cov x S1) ↔ (1 : ℤ) ≤ x := by
      intro x
      rw [iciIntCCov_cov_iff, iciIntCCov_cov_iff]
      simp only [S0, S1, Set.mem_singleton_iff, exists_eq_left]
      exact ⟨fun ⟨_, h1⟩ ↦ h1, fun h1 ↦ ⟨le_trans (by decide : (0 : ℤ) ≤ 1) h1, h1⟩⟩
    exact Set.ext fun x ↦ hsub x
  · let S1 : Set ℤ := {(1 : ℤ)}
    let L1 : LowerSet (CoverSite iciIntCCov.toBasicCover) :=
      CoverSite.lowerOfSet iciIntCCov.toBasicCover S1
    let U1 : Set ℤ := CoverSite.toObs '' (L1 : Set (CoverSite iciIntCCov.toBasicCover))
    have h1 : iciIntCCov.cov (1 : ℤ) S1 :=
      (iciIntCCov_cov_iff 1 S1).mpr ⟨1, rfl, le_rfl⟩
    have hcov : iciIntCCov.cov (1 : ℤ) U1 :=
      (iciIntCCov_cov_iff 1 U1).mpr
        ⟨1, ⟨⟨(1 : ℤ)⟩, ⟨(1 : ℤ), rfl, h1⟩, rfl⟩, le_rfl⟩
    exact hcov
  · let S1 : Set ℤ := {(1 : ℤ)}
    let L1 : LowerSet (CoverSite iciIntCCov.toBasicCover) :=
      CoverSite.lowerOfSet iciIntCCov.toBasicCover S1
    let U1 : Set ℤ := CoverSite.toObs '' (L1 : Set (CoverSite iciIntCCov.toBasicCover))
    have hncov : ¬ iciIntCCov.cov (0 : ℤ) U1 := by
      rw [iciIntCCov_cov_iff]
      rintro ⟨u, ⟨b, ⟨v, hv, hbv⟩, rfl⟩, hu0⟩
      let vZ : ℤ := v
      let bZ : ℤ := b.toObs
      have hv1 : vZ = (1 : ℤ) := Set.mem_singleton_iff.mp (show vZ ∈ S1 from hv)
      have hbv' : iciIntCCov.cov bZ {vZ} := hbv
      rcases (iciIntCCov_cov_iff bZ {vZ}).mp hbv' with ⟨w, hw, hwb⟩
      have hwv : w = vZ := Set.mem_singleton_iff.mp hw
      rw [hwv, hv1] at hwb
      exact absurd (le_trans hwb hu0) (by decide)
    exact hncov

/-- Private non-convergent basic cover relation on `Fin 3` used for sharpness witnesses:
`0` is additionally covered by `{1, 2}`, while all other coverings are pure membership. -/
private def finThreeNonConvRel (a : Fin 3) (U : Set (Fin 3)) : Prop :=
  a ∈ U ∨ (a = 0 ∧ (1 : Fin 3) ∈ U ∧ (2 : Fin 3) ∈ U)

private theorem isBasicCover_finThreeNonConvRel : IsBasicCover finThreeNonConvRel := by
  refine ⟨fun _ _ ha ↦ Or.inl ha, fun a U V hU hUV ↦ ?_⟩
  rcases hU with haU | ⟨rfl, h1U, h2U⟩
  · exact hUV a haU
  · rcases hUV 1 h1U with h1 | ⟨h10, _⟩
    · rcases hUV 2 h2U with h2 | ⟨h20, _⟩
      · exact Or.inr ⟨rfl, h1, h2⟩
      · exact absurd h20 (by decide)
    · exact absurd h10 (by decide)

private theorem not_isConvergentCover_finThreeNonConvRel :
    ¬ IsConvergentCover finThreeNonConvRel := by
  intro hconv
  have h0U : finThreeNonConvRel 0 ({(0 : Fin 3)} : Set (Fin 3)) := Or.inl rfl
  have h0V : finThreeNonConvRel 0 ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) :=
    Or.inr ⟨rfl, Or.inl rfl, Or.inr rfl⟩
  have hdown := hconv.convergent h0U h0V
  have hempty : coverDown finThreeNonConvRel {(0 : Fin 3)} {(1 : Fin 3), (2 : Fin 3)} = ∅ := by
    ext b
    simp only [mem_coverDown_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, v, hv, hbu, hbv⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    fin_cases b
    · rcases hv with rfl | rfl
      · rcases hbv with h01 | ⟨_, _, h21⟩
        · exact absurd h01 (by decide)
        · exact absurd h21 (by decide)
      · rcases hbv with h02 | ⟨_, h12, _⟩
        · exact absurd h02 (by decide)
        · exact absurd h12 (by decide)
    · rcases hbu with h10 | ⟨h10, _⟩ <;> exact absurd h10 (by decide)
    · rcases hbu with h20 | ⟨h20, _⟩ <;> exact absurd h20 (by decide)
  rw [hempty] at hdown
  rcases hdown with h0 | ⟨_, h1, _⟩
  · exact h0
  · exact h1

/-- Negative sharpness witness on `Fin 3`: there exists a basic cover on `Fin 3` that fails
convergence, fails `coverDown` meet stability under `coverSaturation`, and fails binary-meet
preservation for `coverSiteSaturation` on `LowerSet (CoverSite 𝒮)`. -/
theorem finThree_nonConvergent_not_meetStability_witness :
    ∃ (cov : Fin 3 → Set (Fin 3) → Prop) (hcov : IsBasicCover cov),
      ¬ IsConvergentCover cov ∧
      (∃ U V : Set (Fin 3),
        coverSaturation (BasicCover.of cov hcov) (coverDown cov U V) ≠
          coverSaturation (BasicCover.of cov hcov) U ∩
            coverSaturation (BasicCover.of cov hcov) V) ∧
      (∃ L₁ L₂ : LowerSet (CoverSite (BasicCover.of cov hcov)),
        coverSiteSaturation (BasicCover.of cov hcov) (L₁ ⊓ L₂) ≠
          coverSiteSaturation (BasicCover.of cov hcov) L₁ ⊓
            coverSiteSaturation (BasicCover.of cov hcov) L₂) := by
  refine ⟨finThreeNonConvRel, isBasicCover_finThreeNonConvRel,
    not_isConvergentCover_finThreeNonConvRel, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    exact not_isConvergentCover_finThreeNonConvRel
      ((isConvergentCover_iff_coverDown_meetStability
        (BasicCover.of finThreeNonConvRel isBasicCover_finThreeNonConvRel)).mpr hno)
  · by_contra hno
    push Not at hno
    exact not_isConvergentCover_finThreeNonConvRel
      ((isConvergentCover_iff_lowerSet_inf
        (BasicCover.of finThreeNonConvRel isBasicCover_finThreeNonConvRel)).mpr hno)

end Witnesses

end Order.FormalCoverContactInterop

end
