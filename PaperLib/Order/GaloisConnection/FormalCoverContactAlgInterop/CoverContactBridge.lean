module

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra.Basic
public import PaperLib.Order.BooleanAlgebra.DeVriesAlgebra.Basic
public import PaperLib.Order.FormalTopology.InductiveCover
public import PaperLib.Order.Frame.Regular
public import Mathlib.Topology.Sets.Closeds

import PaperLib.Order.FormalTopology.BasicCover
import PaperLib.Order.FormalTopology.ConvergentCover
import PaperLib.Order.FormalTopology.Neighborhood
import PaperLib.Order.FormalTopology.PositiveTopology
import PaperLib.Order.Frame.Nucleus
import PaperLib.Topology.Baire.RegularOpen
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Closure
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Nucleus
import Mathlib.Order.Sublocale
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens

/-!
# Formal Cover, Nucleus, and Boolean Contact Galois Bridge

This module constructs an interoperable bridge across formal topology (`BasicCover`,
`ConvergentCover`, `BasicTopology`, `AxiomSet`, `IndCov`, `CoverQuotient`), frame nuclei and
Booleanization sublocales (`Nucleus`, `Sublocale.booleanization`, `Heyting.Regular`), De Vries
well-inside structures (`Order.RatherBelow`, `PaperLib.Order.DeVries`), and Boolean contact algebras
(`PaperLib.BooleanContactAlgebra.IsContactRelation`, `overlapContact`, `wellInsideOfContact`,
`ContactIso`), all verified under standard Lean axioms.

## Main declarations

1. **Galois connections induced by `BasicCover` saturation and positivity**:
   - `Order.FormalCoverContactInterop.downCover`, `interiorCover`, and
     `basicCover_interiorCover_galoisConnection` (`downCover 𝒮 ⊣ interiorCover 𝒮`), together
     with the closure operator `downCoverClosureOperator` and fixpoint identities.
   - `Order.FormalCoverContactInterop.coverQuotientRep` and
     `basicCoverQuotientGaloisInsertion` (`CoverQuotient.mk ⊣ coverQuotientRep 𝒮`).
   - `Order.FormalCoverContactInterop.toPosRestFix`,
     `basicTopologyPosRestGaloisCoinsertion` (coinsertion between positivity fixpoints and
     `Set 𝒯`), and `posRest_upper_of_compatible`.

2. **Regular-open Boolean algebras of convergent covers and frame-closure contact**:
   - `Order.FormalCoverContactInterop.frameClosureContact` on `Heyting.Regular L`, proved to be
     a Boolean contact relation via `(DV1)`–`(DV5)` on `Order.RatherBelow`
     (`isContactRelation_frameClosureContact`, `wellInsideOfContact_frameClosureContact_iff`,
     `overlapContact_le_frameClosureContact`).
   - `Order.FormalCoverContactInterop.coverRegularContact` on convergent covers,
     `coverRegularOverlap_iff_quotientPosPred`, contact isomorphism along
     `Sublocale.booleanizationOrderIsoRegular` (`booleanizationContactIsoRegular`), and the
     topological characterization `frameClosureContact_opens_iff` together with
     `regularOpenOrderIsoHeytingRegularOpens`.

3. **Nontangential well-inside laws and discrete overlap contact**:
   - Complete Boolean contact calculus for `PaperLib.BooleanContactAlgebra.wellInsideOfContact`
     (`booleanContact_nontangentialPart_trans` and companion lattice/complement laws).
   - `booleanAlgebra_overlapContact_iff_meetNeBot`,
     `booleanAlgebra_overlapContact_iff_wellInside_le`, `booleanAlgebra_overlapContact_tfae`, and
     overlap collapse for complete Boolean algebras and discrete covers
     (`booleanFrame_frameClosureContact_isOverlapContact`,
     `discreteAxiomSet_frameClosureContact_isOverlapContact`).

4. **Cantor clopen contact + `IndCov` witness and topological separation witness**:
   - `cantorCylinderSet`, `cantorCylinder`, `cantorAxiomSet`, `indCov_cantorAxiomSet_cylinders`,
     and `cantorClopenContact_indCov_witness`.
   - `regularOpensIoo` and `realRegularOpen_overlap_lt_frameClosure_witness` separating
     `overlapContact < frameClosureContact` on `Heyting.Regular (TopologicalSpace.Opens ℝ)`.
-/

public section

universe u v

open FormalTopology
open PaperLib.BooleanContactAlgebra

namespace Order.FormalCoverContactInterop

private lemma orderIso_map_compl {α β : Type*} [HeytingAlgebra α] [HeytingAlgebra β]
    (e : α ≃o β) (x : α) : e xᶜ = (e x)ᶜ := by
  refine le_antisymm ?_ ?_
  · rw [le_compl_iff_disjoint_left, disjoint_iff, ← e.symm.injective.eq_iff]
    simp only [map_inf, e.symm_apply_apply, map_bot]
    exact inf_compl_eq_bot
  · refine e.symm_apply_le.mp (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr ?_))
    have h := congrArg e.symm (inf_compl_eq_bot (a := e x))
    rwa [map_inf, e.symm_apply_apply, map_bot] at h

/-! ### Part 1: Galois connections induced by `BasicCover` saturation & positivity -/

section BasicCoverGalois

/-- The downward singleton-cover saturation `downCover 𝒮 U = {b | ∃ u ∈ U, 𝒮.cov b {u}}`. -/
@[expose] def downCover (𝒮 : BasicCover.{u}) (U : Set 𝒮) : Set 𝒮 :=
  {b | ∃ u ∈ U, 𝒮.cov b {u}}

/-- Definitional unfolding of `downCover`. -/
theorem downCover_def (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    downCover 𝒮 U = {b | ∃ u ∈ U, 𝒮.cov b {u}} := rfl

/-- Membership characterization for `downCover`. -/
@[simp, grind =]
theorem mem_downCover_iff {𝒮 : BasicCover.{u}} {U : Set 𝒮} {b : 𝒮} :
    b ∈ downCover 𝒮 U ↔ ∃ u ∈ U, 𝒮.cov b {u} := Iff.rfl

/-- `downCover 𝒮` agrees with `FormalTopology.relImage` of the converse singleton cover. -/
theorem downCover_eq_relImage (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    downCover 𝒮 U = FormalTopology.relImage (fun u b ↦ 𝒮.cov b {u}) U := rfl

/-- Extensivity: `U ⊆ downCover 𝒮 U`. -/
theorem subset_downCover (𝒮 : BasicCover.{u}) (U : Set 𝒮) : U ⊆ downCover 𝒮 U :=
  fun b hb ↦ ⟨b, hb, 𝒮.refl b⟩

/-- Monotonicity of `downCover 𝒮`. -/
theorem downCover_mono {𝒮 : BasicCover.{u}} {U V : Set 𝒮} (hUV : U ⊆ V) :
    downCover 𝒮 U ⊆ downCover 𝒮 V :=
  FormalTopology.relImage_mono (fun u b ↦ 𝒮.cov b {u}) hUV

/-- `downCover 𝒮` sends `∅` to `∅`. -/
@[simp]
theorem downCover_empty (𝒮 : BasicCover.{u}) : downCover 𝒮 ∅ = ∅ :=
  FormalTopology.relImage_empty (fun u b ↦ 𝒮.cov b {u})

/-- `downCover 𝒮` on a singleton `{a}` is `{b | 𝒮.cov b {a}}`. -/
@[simp]
theorem downCover_singleton (𝒮 : BasicCover.{u}) (a : 𝒮) :
    downCover 𝒮 {a} = {b | 𝒮.cov b {a}} :=
  FormalTopology.relImage_singleton (fun u b ↦ 𝒮.cov b {u}) a

/-- `downCover 𝒮` distributes over binary unions. -/
@[simp]
theorem downCover_union (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    downCover 𝒮 (U ∪ V) = downCover 𝒮 U ∪ downCover 𝒮 V :=
  FormalTopology.relImage_union (fun u b ↦ 𝒮.cov b {u}) U V

/-- `downCover 𝒮` distributes over arbitrary set unions. -/
theorem downCover_sUnion (𝒮 : BasicCover.{u}) (ℱ : Set (Set 𝒮)) :
    downCover 𝒮 (⋃₀ ℱ) = ⋃₀ (downCover 𝒮 '' ℱ) :=
  FormalTopology.relImage_sUnion (fun u b ↦ 𝒮.cov b {u}) ℱ

/-- `downCover 𝒮` distributes over arbitrary indexed unions. -/
theorem downCover_iUnion {ι : Sort*} (𝒮 : BasicCover.{u}) (f : ι → Set 𝒮) :
    downCover 𝒮 (⋃ i, f i) = ⋃ i, downCover 𝒮 (f i) :=
  FormalTopology.relImage_iUnion (fun u b ↦ 𝒮.cov b {u}) f

/-- Idempotence of `downCover 𝒮`. -/
@[simp]
theorem downCover_idem (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    downCover 𝒮 (downCover 𝒮 U) = downCover 𝒮 U := by
  refine Set.Subset.antisymm (fun c ⟨b, ⟨u, huU, hbu⟩, hcb⟩ ↦ ?_) (subset_downCover 𝒮 _)
  refine ⟨u, huU, 𝒮.trans hcb fun x hx ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact hbu

/-- The universal singleton-cover interior `interiorCover 𝒮 V = {a | ∀ b, 𝒮.cov b {a} → b ∈ V}`. -/
@[expose] def interiorCover (𝒮 : BasicCover.{u}) (V : Set 𝒮) : Set 𝒮 :=
  {a | ∀ b, 𝒮.cov b {a} → b ∈ V}

/-- Definitional unfolding of `interiorCover`. -/
theorem interiorCover_def (𝒮 : BasicCover.{u}) (V : Set 𝒮) :
    interiorCover 𝒮 V = {a | ∀ b, 𝒮.cov b {a} → b ∈ V} := rfl

/-- Membership characterization for `interiorCover`. -/
@[simp, grind =]
theorem mem_interiorCover_iff {𝒮 : BasicCover.{u}} {V : Set 𝒮} {a : 𝒮} :
    a ∈ interiorCover 𝒮 V ↔ ∀ b, 𝒮.cov b {a} → b ∈ V := Iff.rfl

/-- `interiorCover 𝒮` agrees with `FormalTopology.relUniversalPreimage` of the converse
singleton cover. -/
theorem interiorCover_eq_relUniversalPreimage (𝒮 : BasicCover.{u}) (V : Set 𝒮) :
    interiorCover 𝒮 V = FormalTopology.relUniversalPreimage (fun u b ↦ 𝒮.cov b {u}) V := rfl

/-- Coreflexivity: `interiorCover 𝒮 V ⊆ V`. -/
theorem interiorCover_subset (𝒮 : BasicCover.{u}) (V : Set 𝒮) :
    interiorCover 𝒮 V ⊆ V :=
  fun a ha ↦ ha a (𝒮.refl a)

/-- Monotonicity of `interiorCover 𝒮`. -/
theorem interiorCover_mono {𝒮 : BasicCover.{u}} {U V : Set 𝒮} (hUV : U ⊆ V) :
    interiorCover 𝒮 U ⊆ interiorCover 𝒮 V :=
  FormalTopology.relUniversalPreimage_mono (fun u b ↦ 𝒮.cov b {u}) hUV

/-- Idempotence of `interiorCover 𝒮`. -/
@[simp]
theorem interiorCover_idem (𝒮 : BasicCover.{u}) (V : Set 𝒮) :
    interiorCover 𝒮 (interiorCover 𝒮 V) = interiorCover 𝒮 V := by
  refine Set.Subset.antisymm (interiorCover_subset 𝒮 _) fun a ha b hba c hcb ↦ ha c ?_
  exact 𝒮.trans hcb fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ hba

/-- `interiorCover 𝒮` distributes over binary intersections. -/
@[simp]
theorem interiorCover_inter (𝒮 : BasicCover.{u}) (U V : Set 𝒮) :
    interiorCover 𝒮 (U ∩ V) = interiorCover 𝒮 U ∩ interiorCover 𝒮 V :=
  FormalTopology.relUniversalPreimage_inter (fun u b ↦ 𝒮.cov b {u}) U V

/-- `interiorCover 𝒮` distributes over arbitrary set intersections. -/
theorem interiorCover_sInter (𝒮 : BasicCover.{u}) (ℱ : Set (Set 𝒮)) :
    interiorCover 𝒮 (⋂₀ ℱ) = ⋂₀ (interiorCover 𝒮 '' ℱ) :=
  FormalTopology.relUniversalPreimage_sInter (fun u b ↦ 𝒮.cov b {u}) ℱ

/-- `interiorCover 𝒮` distributes over arbitrary indexed intersections. -/
theorem interiorCover_iInter {ι : Sort*} (𝒮 : BasicCover.{u}) (f : ι → Set 𝒮) :
    interiorCover 𝒮 (⋂ i, f i) = ⋂ i, interiorCover 𝒮 (f i) :=
  FormalTopology.relUniversalPreimage_iInter (fun u b ↦ 𝒮.cov b {u}) f

/-- `interiorCover 𝒮` preserves `Set.univ`. -/
@[simp]
theorem interiorCover_univ (𝒮 : BasicCover.{u}) :
    interiorCover 𝒮 Set.univ = Set.univ :=
  FormalTopology.relUniversalPreimage_univ (fun u b ↦ 𝒮.cov b {u})

/-- Fundamental Galois connection between downward singleton saturation and universal interior:
`downCover 𝒮 ⊣ interiorCover 𝒮`. -/
theorem basicCover_interiorCover_galoisConnection (𝒮 : BasicCover.{u}) :
    GaloisConnection (downCover 𝒮) (interiorCover 𝒮) :=
  FormalTopology.galoisConnection_relImage_relUniversalPreimage (fun u b ↦ 𝒮.cov b {u})

/-- Every downward saturation `downCover 𝒮 U` is already a fixpoint of `interiorCover 𝒮`. -/
@[simp]
theorem interiorCover_downCover (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    interiorCover 𝒮 (downCover 𝒮 U) = downCover 𝒮 U := by
  refine Set.Subset.antisymm (interiorCover_subset 𝒮 _) ?_
  exact (basicCover_interiorCover_galoisConnection 𝒮 _ _).mp (downCover_idem 𝒮 U).le

/-- Every interior `interiorCover 𝒮 V` is already saturated under `downCover 𝒮`. -/
@[simp]
theorem downCover_interiorCover (𝒮 : BasicCover.{u}) (V : Set 𝒮) :
    downCover 𝒮 (interiorCover 𝒮 V) = interiorCover 𝒮 V := by
  refine Set.Subset.antisymm ?_ (subset_downCover 𝒮 _)
  exact (basicCover_interiorCover_galoisConnection 𝒮 _ _).mpr (interiorCover_idem 𝒮 V).ge

/-- `downCover 𝒮` bundled as a `ClosureOperator` on `Set 𝒮`. -/
@[expose] def downCoverClosureOperator (𝒮 : BasicCover.{u}) : ClosureOperator (Set 𝒮) :=
  ClosureOperator.mk' (downCover 𝒮) (fun _ _ h ↦ downCover_mono h) (subset_downCover 𝒮)
    fun U ↦ (downCover_idem 𝒮 U).le

/-- Applying `downCoverClosureOperator 𝒮` agrees with `downCover 𝒮`. -/
@[simp, grind =]
theorem downCoverClosureOperator_apply (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    downCoverClosureOperator 𝒮 U = downCover 𝒮 U := rfl

/-- On `Set 𝒮`, the closure operator induced by `basicCover_interiorCover_galoisConnection 𝒮`
agrees pointwise with `downCover 𝒮`. -/
theorem galoisConnection_closureOperator_apply (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    (basicCover_interiorCover_galoisConnection 𝒮).closureOperator U = downCover 𝒮 U := by
  change interiorCover 𝒮 (downCover 𝒮 U) = downCover 𝒮 U
  exact interiorCover_downCover 𝒮 U

/-- Canonical representative map `CoverQuotient 𝒮 → Set 𝒮`, sending `[U]` to `{a | 𝒮.cov a U}`. -/
@[expose] def coverQuotientRep (𝒮 : BasicCover.{u}) : CoverQuotient 𝒮 → Set 𝒮 :=
  Quotient.lift (fun U : Set 𝒮 ↦ {a : 𝒮 | 𝒮.cov a U})
    (fun _ _ (hUV : SubsetEquiv 𝒮.cov _ _) ↦ Set.ext fun _ ↦
      ⟨fun h ↦ 𝒮.trans h fun _ hu ↦ hUV.1 _ hu, fun h ↦ 𝒮.trans h fun _ hv ↦ hUV.2 _ hv⟩)

/-- Definitional unfolding of `coverQuotientRep`. -/
theorem coverQuotientRep_def (𝒮 : BasicCover.{u}) :
    coverQuotientRep 𝒮 = Quotient.lift (fun U : Set 𝒮 ↦ {a : 𝒮 | 𝒮.cov a U})
      (fun _ _ (hUV : SubsetEquiv 𝒮.cov _ _) ↦ Set.ext fun _ ↦
        ⟨fun h ↦ 𝒮.trans h fun _ hu ↦ hUV.1 _ hu,
          fun h ↦ 𝒮.trans h fun _ hv ↦ hUV.2 _ hv⟩) := rfl

/-- Evaluation of `coverQuotientRep` on a quotient class `CoverQuotient.mk U`. -/
@[simp, grind =]
theorem coverQuotientRep_mk (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    coverQuotientRep 𝒮 (CoverQuotient.mk U) = {a : 𝒮 | 𝒮.cov a U} := rfl

/-- Membership characterization for `coverQuotientRep 𝒮 (CoverQuotient.mk U)`. -/
@[simp, grind =]
theorem mem_coverQuotientRep_mk_iff {𝒮 : BasicCover.{u}} {U : Set 𝒮} {a : 𝒮} :
    a ∈ coverQuotientRep 𝒮 (CoverQuotient.mk U) ↔ 𝒮.cov a U := Iff.rfl

/-- Every subset `U` is contained in `coverQuotientRep 𝒮 (CoverQuotient.mk U)`. -/
theorem subset_coverQuotientRep_mk (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    U ⊆ coverQuotientRep 𝒮 (CoverQuotient.mk U) :=
  fun _ ha ↦ 𝒮.mem ha

/-- Downward singleton saturation is contained in the cover saturation `coverQuotientRep 𝒮 [U]`. -/
theorem downCover_subset_coverQuotientRep_mk (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    downCover 𝒮 U ⊆ coverQuotientRep 𝒮 (CoverQuotient.mk U) :=
  fun _ ⟨_, huU, hbu⟩ ↦ 𝒮.mono (Set.singleton_subset_iff.mpr huU) hbu

/-- Projecting `coverQuotientRep 𝒮 x` back to `CoverQuotient 𝒮` recovers `x`. -/
@[simp]
theorem mk_coverQuotientRep (𝒮 : BasicCover.{u}) (x : CoverQuotient 𝒮) :
    CoverQuotient.mk (coverQuotientRep 𝒮 x) = x := by
  obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
  exact CoverQuotient.mk_eq_mk_iff.mpr
    ⟨fun a ha ↦ ha, fun u hu ↦ 𝒮.mem (𝒮.mem hu)⟩

/-- Galois connection between `CoverQuotient.mk` and `coverQuotientRep 𝒮`. -/
theorem basicCover_quotient_galoisConnection (𝒮 : BasicCover.{u}) :
    GaloisConnection (CoverQuotient.mk : Set 𝒮 → CoverQuotient 𝒮) (coverQuotientRep 𝒮) := by
  intro U x
  obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep x
  rfl

/-- Galois insertion between `CoverQuotient.mk : Set 𝒮 → CoverQuotient 𝒮` and
`coverQuotientRep 𝒮`. -/
def basicCoverQuotientGaloisInsertion (𝒮 : BasicCover.{u}) :
    GaloisInsertion (CoverQuotient.mk : Set 𝒮 → CoverQuotient 𝒮) (coverQuotientRep 𝒮) :=
  (basicCover_quotient_galoisConnection 𝒮).toGaloisInsertion fun x ↦
    (mk_coverQuotientRep 𝒮 x).ge

/-- `posRest 𝒯.pos V` is contained in `V` for any `BasicTopology 𝒯`. -/
theorem posRest_subset_of_basicTopology (𝒯 : BasicTopology.{u}) (V : Set 𝒯) :
    posRest 𝒯.pos V ⊆ V :=
  ((isPositivityRel_iff_interior_op 𝒯.pos).mp 𝒯.isPositivity).1 V

/-- `posRest 𝒯.pos` is monotone for any `BasicTopology 𝒯`. -/
theorem posRest_mono_of_basicTopology (𝒯 : BasicTopology.{u}) :
    Monotone (posRest 𝒯.pos) :=
  ((isPositivityRel_iff_interior_op 𝒯.pos).mp 𝒯.isPositivity).2.1

/-- `posRest 𝒯.pos` is idempotent for any `BasicTopology 𝒯`. -/
@[simp]
theorem posRest_idem_of_basicTopology (𝒯 : BasicTopology.{u}) (V : Set 𝒯) :
    posRest 𝒯.pos (posRest 𝒯.pos V) = posRest 𝒯.pos V :=
  ((isPositivityRel_iff_interior_op 𝒯.pos).mp 𝒯.isPositivity).2.2 V

/-- Map any subset `V : Set 𝒯` to the positivity fixpoint `posRest 𝒯.pos V`. -/
@[expose] def toPosRestFix (𝒯 : BasicTopology.{u}) (V : Set 𝒯) :
    {W : Set 𝒯 // posRest 𝒯.pos W = W} :=
  ⟨posRest 𝒯.pos V, posRest_idem_of_basicTopology 𝒯 V⟩

/-- Definitional unfolding of `toPosRestFix`. -/
theorem toPosRestFix_def (𝒯 : BasicTopology.{u}) (V : Set 𝒯) :
    toPosRestFix 𝒯 V = ⟨posRest 𝒯.pos V, posRest_idem_of_basicTopology 𝒯 V⟩ := rfl

/-- Underlying subset of `toPosRestFix 𝒯 V`. -/
@[simp, grind =]
theorem coe_toPosRestFix (𝒯 : BasicTopology.{u}) (V : Set 𝒯) :
    ((toPosRestFix 𝒯 V : {W : Set 𝒯 // posRest 𝒯.pos W = W}) : Set 𝒯) = posRest 𝒯.pos V := rfl

/-- Galois connection between positivity fixpoints `{W : Set 𝒯 // posRest 𝒯.pos W = W}` and
`Set 𝒯` via `toPosRestFix 𝒯`. -/
theorem basicTopology_posRest_galoisConnection (𝒯 : BasicTopology.{u}) :
    GaloisConnection (Subtype.val : {W : Set 𝒯 // posRest 𝒯.pos W = W} → Set 𝒯)
      (toPosRestFix 𝒯) := by
  intro ⟨W, hW⟩ V
  change W ⊆ V ↔ W ⊆ posRest 𝒯.pos V
  refine ⟨fun hWV ↦ ?_, fun hWpos ↦ hWpos.trans (posRest_subset_of_basicTopology 𝒯 V)⟩
  rw [← hW]
  exact posRest_mono_of_basicTopology 𝒯 hWV

/-- Galois coinsertion between positivity fixpoints `{W : Set 𝒯 // posRest 𝒯.pos W = W}` and
`Set 𝒯` via `posRest 𝒯.pos`. -/
def basicTopologyPosRestGaloisCoinsertion (𝒯 : BasicTopology.{u}) :
    GaloisCoinsertion (Subtype.val : {W : Set 𝒯 // posRest 𝒯.pos W = W} → Set 𝒯)
      (toPosRestFix 𝒯) where
  choice V _ := ⟨posRest 𝒯.pos V, posRest_idem_of_basicTopology 𝒯 V⟩
  gc := basicTopology_posRest_galoisConnection 𝒯
  u_l_le W := by
    change posRest 𝒯.pos W.1 ⊆ W.1
    exact posRest_subset_of_basicTopology 𝒯 W.1
  choice_eq _ _ := rfl

/-- Compatibility of positivity with singleton covers: if `𝒯.cov a {b}` and `𝒯.pos a V`, then
`𝒯.pos b V`. -/
theorem posRest_upper_of_compatible (𝒯 : BasicTopology.{u}) {a b : 𝒯} {V : Set 𝒯}
    (hcov : 𝒯.cov a {b}) (hpos : 𝒯.pos a V) : 𝒯.pos b V := by
  obtain ⟨u, hu, hupos⟩ := 𝒯.compatible a {b} V hpos hcov
  rwa [Set.mem_singleton_iff.mp hu] at hupos

/-- Positivity fixpoints absorb elements from `downCover`: if `x ∈ downCover 𝒯.toBasicCover {b}`
and `x ∈ posRest 𝒯.pos V`, then `b ∈ posRest 𝒯.pos V`. -/
theorem mem_posRest_of_mem_downCover_singleton (𝒯 : BasicTopology.{u}) {a b : 𝒯} {V : Set 𝒯}
    (hdown : a ∈ downCover 𝒯.toBasicCover {b}) (hpos : a ∈ posRest 𝒯.pos V) :
    b ∈ posRest 𝒯.pos V := by
  rw [downCover_singleton] at hdown
  exact posRest_upper_of_compatible 𝒯 hdown hpos

end BasicCoverGalois

/-! ### Part 2: Regular-open Boolean algebras of convergent covers & frame-closure contact -/

section FrameClosureContact

/-- The frame-closure contact relation on the Boolean algebra `Heyting.Regular L` of regular
elements of a frame `L`: `a` and `b` are in contact if `aᶜ ⊔ bᶜ ≠ ⊤` in `L`. -/
@[expose] def frameClosureContact (L : Type*) [Order.Frame L] (a b : Heyting.Regular L) : Prop :=
  (a : L)ᶜ ⊔ (b : L)ᶜ ≠ ⊤

/-- Definitional unfolding of `frameClosureContact`. -/
theorem frameClosureContact_def (L : Type*) [Order.Frame L] (a b : Heyting.Regular L) :
    frameClosureContact L a b = ((a : L)ᶜ ⊔ (b : L)ᶜ ≠ ⊤) := rfl

/-- Characterization of `frameClosureContact L a b` as `(a : L)ᶜ ⊔ (b : L)ᶜ ≠ ⊤`. -/
@[simp, grind =]
theorem frameClosureContact_iff (L : Type*) [Order.Frame L] {a b : Heyting.Regular L} :
    frameClosureContact L a b ↔ (a : L)ᶜ ⊔ (b : L)ᶜ ≠ ⊤ := Iff.rfl

/-- Characterization of `frameClosureContact` via the negation of `Order.RatherBelow` against
the pseudocomplement. -/
theorem frameClosureContact_iff_not_ratherBelow (L : Type*) [Order.Frame L]
    {a b : Heyting.Regular L} :
    frameClosureContact L a b ↔ ¬ Order.RatherBelow (a : L) (b : L)ᶜ := by
  rw [frameClosureContact_iff, Order.ratherBelow_iff]

/-- `frameClosureContact L` coincides with `PaperLib.Order.DeVries.contactOfWellInside` applied to
`Order.RatherBelow` on `Heyting.Regular L`. -/
theorem contactOfWellInside_ratherBelow_eq (L : Type*) [Order.Frame L] :
    PaperLib.Order.DeVries.contactOfWellInside
        (fun a b : Heyting.Regular L ↦ Order.RatherBelow (a : L) (b : L)) =
      frameClosureContact L := by
  ext a b
  rw [PaperLib.Order.DeVries.contactOfWellInside_iff, frameClosureContact_iff_not_ratherBelow,
    Heyting.Regular.coe_compl]

/-- For every frame `L`, `frameClosureContact L` is a Boolean contact relation on
`Heyting.Regular L`, obtained from `(DV1)`–`(DV5)` for `Order.RatherBelow`. -/
theorem isContactRelation_frameClosureContact (L : Type*) [Order.Frame L] :
    PaperLib.BooleanContactAlgebra.IsContactRelation (frameClosureContact L) := by
  have hc :
      PaperLib.BooleanContactAlgebra.IsContactRelation
        (PaperLib.Order.DeVries.contactOfWellInside
          (fun a b : Heyting.Regular L ↦ Order.RatherBelow (a : L) (b : L))) := by
    refine PaperLib.Order.DeVries.isContactRelation_contactOfWellInside_of_axioms
      (wellInside := fun a b : Heyting.Regular L ↦ Order.RatherBelow (a : L) (b : L))
      (Order.ratherBelow_top _)
      (fun a b h ↦ Heyting.Regular.coe_le_coe.mp h.le)
      (fun a b c d hab hbc hcd ↦
        hbc.mono (Heyting.Regular.coe_le_coe.mpr hab) (Heyting.Regular.coe_le_coe.mpr hcd))
      (fun a b c hab hac ↦ by
        rw [Heyting.Regular.coe_inf]
        exact hab.inf_right hac)
      (fun a b hab ↦ by
        change Order.RatherBelow (b : L)ᶜ (a : L)ᶜ
        rw [Order.ratherBelow_iff, b.prop.eq, sup_comm]
        exact hab)
  rwa [contactOfWellInside_ratherBelow_eq] at hc

/-- Scoped contact-relation instance for `frameClosureContact L`. -/
scoped instance instIsContactRelationFrameClosureContact (L : Type*) [Order.Frame L] :
    PaperLib.BooleanContactAlgebra.IsContactRelation (frameClosureContact L) :=
  isContactRelation_frameClosureContact L

/-- Under `frameClosureContact L`, the induced well-inside relation `wellInsideOfContact` coincides
with `Order.RatherBelow` in `L`. -/
theorem wellInsideOfContact_frameClosureContact_iff (L : Type*) [Order.Frame L]
    (a b : Heyting.Regular L) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact (frameClosureContact L) a b ↔
      Order.RatherBelow (a : L) (b : L) := by
  rw [← contactOfWellInside_ratherBelow_eq L,
    PaperLib.Order.DeVries.wellInsideOfContact_contactOfWellInside]

/-- Lower extremal bound: `overlapContact (Heyting.Regular L) ≤ frameClosureContact L`. -/
theorem overlapContact_le_frameClosureContact (L : Type*) [Order.Frame L] :
    PaperLib.BooleanContactAlgebra.overlapContact (Heyting.Regular L) ≤ frameClosureContact L := by
  let _ := isContactRelation_frameClosureContact L
  exact PaperLib.BooleanContactAlgebra.overlapContact_le

/-- Upper extremal bound: `frameClosureContact L ≤ maxContact (Heyting.Regular L)`. -/
theorem frameClosureContact_le_maxContact (L : Type*) [Order.Frame L] :
    frameClosureContact L ≤ PaperLib.BooleanContactAlgebra.maxContact (Heyting.Regular L) := by
  let _ := isContactRelation_frameClosureContact L
  exact PaperLib.BooleanContactAlgebra.le_maxContact

/-- The frame-closure contact relation on the Booleanization `Heyting.Regular (CoverQuotient ...)`
of a convergent cover `𝒮`. -/
@[expose] def coverRegularContact (𝒮 : ConvergentCover.{u})
    (a b : Heyting.Regular (CoverQuotient 𝒮.toBasicCover)) : Prop :=
  frameClosureContact (CoverQuotient 𝒮.toBasicCover) a b

/-- Definitional unfolding of `coverRegularContact`. -/
theorem coverRegularContact_def (𝒮 : ConvergentCover.{u})
    (a b : Heyting.Regular (CoverQuotient 𝒮.toBasicCover)) :
    coverRegularContact 𝒮 a b = frameClosureContact (CoverQuotient 𝒮.toBasicCover) a b := rfl

/-- Characterization of `coverRegularContact 𝒮`. -/
@[simp, grind =]
theorem coverRegularContact_iff (𝒮 : ConvergentCover.{u})
    {a b : Heyting.Regular (CoverQuotient 𝒮.toBasicCover)} :
    coverRegularContact 𝒮 a b ↔
      (a : CoverQuotient 𝒮.toBasicCover)ᶜ ⊔ (b : CoverQuotient 𝒮.toBasicCover)ᶜ ≠ ⊤ :=
  Iff.rfl

/-- `coverRegularContact 𝒮` is a Boolean contact relation on
`Heyting.Regular (CoverQuotient 𝒮.toBasicCover)`. -/
theorem isContactRelation_coverRegularContact (𝒮 : ConvergentCover.{u}) :
    PaperLib.BooleanContactAlgebra.IsContactRelation (coverRegularContact 𝒮) :=
  isContactRelation_frameClosureContact (CoverQuotient 𝒮.toBasicCover)

/-- Scoped contact-relation instance for `coverRegularContact 𝒮`. -/
scoped instance instIsContactRelationCoverRegularContact (𝒮 : ConvergentCover.{u}) :
    PaperLib.BooleanContactAlgebra.IsContactRelation (coverRegularContact 𝒮) :=
  isContactRelation_coverRegularContact 𝒮

/-- Overlap contact on `Heyting.Regular (CoverQuotient 𝒮.toBasicCover)` coincides with the
cover-quotient positivity predicate `CoverQuotient.quotientPosPred` on the frame meet. -/
theorem coverRegularOverlap_iff_quotientPosPred (𝒮 : ConvergentCover.{u})
    (a b : Heyting.Regular (CoverQuotient 𝒮.toBasicCover)) :
    PaperLib.BooleanContactAlgebra.overlapContact
        (Heyting.Regular (CoverQuotient 𝒮.toBasicCover)) a b ↔
      CoverQuotient.quotientPosPred 𝒮.toBasicCover
        ((a : CoverQuotient 𝒮.toBasicCover) ⊓ b) := by
  rw [PaperLib.BooleanContactAlgebra.overlapContact_iff,
    CoverQuotient.quotientPosPred_iff_ne_bot,
    ne_eq, ne_eq, ← Heyting.Regular.coe_inj, Heyting.Regular.coe_inf, Heyting.Regular.coe_bot]

/-- Positive meet in `CoverQuotient 𝒮.toBasicCover` implies `coverRegularContact 𝒮`. -/
theorem coverRegularContact_of_quotientPosPred (𝒮 : ConvergentCover.{u})
    {a b : Heyting.Regular (CoverQuotient 𝒮.toBasicCover)}
    (hpos : CoverQuotient.quotientPosPred 𝒮.toBasicCover
      ((a : CoverQuotient 𝒮.toBasicCover) ⊓ b)) :
    coverRegularContact 𝒮 a b :=
  overlapContact_le_frameClosureContact (CoverQuotient 𝒮.toBasicCover) a b
    ((coverRegularOverlap_iff_quotientPosPred 𝒮 a b).mpr hpos)

/-- Transported frame-closure contact relation on the Booleanization sublocale
`Sublocale.booleanization` of a frame `L`. -/
@[expose] def booleanizationClosureContact (L : Type*) [Order.Frame L]
    (x y : (Sublocale.booleanization : Sublocale L)) : Prop :=
  frameClosureContact L (Sublocale.booleanizationOrderIsoRegular x)
    (Sublocale.booleanizationOrderIsoRegular y)

/-- Definitional unfolding of `booleanizationClosureContact`. -/
theorem booleanizationClosureContact_def (L : Type*) [Order.Frame L]
    (x y : (Sublocale.booleanization : Sublocale L)) :
    booleanizationClosureContact L x y =
      frameClosureContact L (Sublocale.booleanizationOrderIsoRegular x)
        (Sublocale.booleanizationOrderIsoRegular y) := rfl

/-- Characterization of `booleanizationClosureContact` in terms of pseudocomplements in `L`. -/
@[simp, grind =]
theorem booleanizationClosureContact_iff (L : Type*) [Order.Frame L]
    {x y : (Sublocale.booleanization : Sublocale L)} :
    booleanizationClosureContact L x y ↔ (x : L)ᶜ ⊔ (y : L)ᶜ ≠ ⊤ := by
  rw [booleanizationClosureContact_def, frameClosureContact_iff,
    Sublocale.booleanizationOrderIsoRegular_apply, Sublocale.booleanizationOrderIsoRegular_apply]

/-- Canonical contact isomorphism between
`(Sublocale.booleanization, booleanizationClosureContact L)` and
`(Heyting.Regular L, frameClosureContact L)` induced by
`Sublocale.booleanizationOrderIsoRegular`. -/
@[expose] def booleanizationContactIsoRegular (L : Type*) [Order.Frame L] :
    PaperLib.BooleanContactAlgebra.ContactIso
      (booleanizationClosureContact L) (frameClosureContact L) where
  toRelIso := Sublocale.booleanizationOrderIsoRegular
  map_contact_iff' := Iff.rfl

/-- Evaluation of `booleanizationContactIsoRegular L`. -/
@[simp, grind =]
theorem booleanizationContactIsoRegular_apply (L : Type*) [Order.Frame L]
    (x : (Sublocale.booleanization : Sublocale L)) :
    booleanizationContactIsoRegular L x = Sublocale.booleanizationOrderIsoRegular x := rfl

/-- `booleanizationClosureContact L` is a Boolean contact relation on `Sublocale.booleanization`. -/
theorem isContactRelation_booleanizationClosureContact (L : Type*) [Order.Frame L] :
    PaperLib.BooleanContactAlgebra.IsContactRelation (booleanizationClosureContact L) :=
  (booleanizationContactIsoRegular L).isContactRelation_iff.mp
    (isContactRelation_frameClosureContact L)

/-- Canonical contact isomorphism on the Booleanization of a convergent cover `𝒮`. -/
@[expose] def coverBooleanizationContactIsoRegular (𝒮 : ConvergentCover.{u}) :
    PaperLib.BooleanContactAlgebra.ContactIso
      (booleanizationClosureContact (CoverQuotient 𝒮.toBasicCover)) (coverRegularContact 𝒮) :=
  booleanizationContactIsoRegular (CoverQuotient 𝒮.toBasicCover)

/-- For any topological space `X`, `frameClosureContact (TopologicalSpace.Opens X)` holds on
regular opens `a, b` iff their closures have nonempty intersection. -/
theorem frameClosureContact_opens_iff {X : Type*} [TopologicalSpace X]
    (a b : Heyting.Regular (TopologicalSpace.Opens X)) :
    frameClosureContact (TopologicalSpace.Opens X) a b ↔
      (closure ((a : TopologicalSpace.Opens X) : Set X) ∩
        closure ((b : TopologicalSpace.Opens X) : Set X)).Nonempty := by
  rw [frameClosureContact_iff_not_ratherBelow, TopologicalSpace.Opens.ratherBelow_iff,
    TopologicalSpace.Opens.coe_compl_eq_interior_compl, _root_.interior_compl,
    Set.subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- Order isomorphism between `TopologicalSpace.RegularOpen X` and
`Heyting.Regular (TopologicalSpace.Opens X)`. -/
@[expose] def regularOpenOrderIsoHeytingRegularOpens (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.RegularOpen X ≃o Heyting.Regular (TopologicalSpace.Opens X) where
  toFun U := ⟨⟨(U : Set X), U.isOpen⟩, by
    refine TopologicalSpace.Opens.ext ?_
    have h1 : (((⟨(U : Set X), U.isOpen⟩ : TopologicalSpace.Opens X)ᶜ :
        TopologicalSpace.Opens X) : Set X) = (closure (U : Set X))ᶜ := by
      rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, _root_.interior_compl]
      rfl
    rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, h1, compl_compl]
    exact U.interior_closure_coe⟩
  invFun a := ⟨((a : TopologicalSpace.Opens X) : Set X), by
    rw [TopologicalSpace.isRegularOpen_iff]
    have ha : (((a : TopologicalSpace.Opens X)ᶜᶜ : TopologicalSpace.Opens X) : Set X) =
        ((a : TopologicalSpace.Opens X) : Set X) := congrArg SetLike.coe a.prop
    have h1 : (((a : TopologicalSpace.Opens X)ᶜ :
        TopologicalSpace.Opens X) : Set X) =
        (closure ((a : TopologicalSpace.Opens X) : Set X))ᶜ := by
      rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, _root_.interior_compl]
    rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, h1, compl_compl] at ha
    exact ha⟩
  left_inv _ := TopologicalSpace.RegularOpen.ext rfl
  right_inv _ := Heyting.Regular.coe_injective (TopologicalSpace.Opens.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Evaluation of `regularOpenOrderIsoHeytingRegularOpens X`. -/
@[simp, grind =]
theorem regularOpenOrderIsoHeytingRegularOpens_apply {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) :
    ((regularOpenOrderIsoHeytingRegularOpens X U : TopologicalSpace.Opens X) : Set X) =
      (U : Set X) := rfl

@[simp, grind =]
theorem regularOpenOrderIsoHeytingRegularOpens_symm_apply {X : Type*} [TopologicalSpace X]
    (a : Heyting.Regular (TopologicalSpace.Opens X)) :
    ((regularOpenOrderIsoHeytingRegularOpens X).symm a : Set X) =
      ((a : TopologicalSpace.Opens X) : Set X) := rfl

/-- Contact isomorphism identifying
`PaperLib.Order.DeVries.contactOfWellInside PaperLib.TopologicalSpace.RegularOpen.wellInside`
with `frameClosureContact (TopologicalSpace.Opens X)`. -/
def regularOpenContactIsoOpens (X : Type*) [TopologicalSpace X] :
    PaperLib.BooleanContactAlgebra.ContactIso
      (PaperLib.Order.DeVries.contactOfWellInside
        (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)))
      (frameClosureContact (TopologicalSpace.Opens X)) where
  toRelIso := regularOpenOrderIsoHeytingRegularOpens X
  map_contact_iff' {U V} := by
    rw [frameClosureContact_opens_iff,
      PaperLib.TopologicalSpace.RegularOpen.contactOfWellInside_wellInside_iff]
    rfl

@[simp, grind =]
theorem regularOpenContactIsoOpens_apply {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) :
    regularOpenContactIsoOpens X U = regularOpenOrderIsoHeytingRegularOpens X U := by rfl

/-- For any neighborhood presentation `hN` of `(X, S, N)`, `coverRegularContact` transports to
`frameClosureContact` on the open-set frame of `neighborhoodTopology N`. -/
def neighborhoodCoverContactIsoOpens {S : Type u} {X : Type*} (N : S → Set X)
    (hN : FormalTopology.IsNeighborhoodPresentation N) :
    PaperLib.BooleanContactAlgebra.ContactIso
      (coverRegularContact (FormalTopology.IsNeighborhoodPresentation.toConvergentCover hN))
      (frameClosureContact (@TopologicalSpace.Opens X (FormalTopology.neighborhoodTopology N))) :=
  let _ : TopologicalSpace X := FormalTopology.neighborhoodTopology N
  let 𝒮 := FormalTopology.IsNeighborhoodPresentation.toConvergentCover hN
  let e : CoverQuotient 𝒮.toBasicCover ≃o TopologicalSpace.Opens X :=
    FormalTopology.IsNeighborhoodPresentation.coverQuotientOrderIsoOpens hN
  let er : Heyting.Regular (CoverQuotient 𝒮.toBasicCover) ≃o
      Heyting.Regular (TopologicalSpace.Opens X) :=
    { toFun := fun a ↦ ⟨e (a : CoverQuotient 𝒮.toBasicCover), by
        rw [Heyting.IsRegular, ← orderIso_map_compl e, ← orderIso_map_compl e, a.prop.eq]⟩
      invFun := fun b ↦ ⟨e.symm (b : TopologicalSpace.Opens X), by
        rw [Heyting.IsRegular, ← orderIso_map_compl e.symm, ← orderIso_map_compl e.symm,
          b.prop.eq]⟩
      left_inv := fun _ ↦ Heyting.Regular.coe_injective (e.symm_apply_apply _)
      right_inv := fun _ ↦ Heyting.Regular.coe_injective (e.apply_symm_apply _)
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  { toRelIso := er
    map_contact_iff' := fun {a b} ↦ by
      change frameClosureContact (TopologicalSpace.Opens X) (er a) (er b) ↔
        frameClosureContact (CoverQuotient 𝒮.toBasicCover) a b
      rw [frameClosureContact_iff, frameClosureContact_iff]
      change (e (a : CoverQuotient 𝒮.toBasicCover))ᶜ ⊔
          (e (b : CoverQuotient 𝒮.toBasicCover))ᶜ ≠ ⊤ ↔ _
      rw [← orderIso_map_compl e, ← orderIso_map_compl e, ← map_sup e]
      exact not_congr ⟨fun h ↦ e.injective (h.trans (map_top e).symm),
        fun h ↦ h ▸ map_top e⟩ }

@[simp, grind =]
theorem neighborhoodCoverContactIsoOpens_apply_coe {S : Type u} {X : Type*} (N : S → Set X)
    (hN : FormalTopology.IsNeighborhoodPresentation N)
    (a : Heyting.Regular
      (CoverQuotient
        (FormalTopology.IsNeighborhoodPresentation.toConvergentCover hN).toBasicCover)) :
    (neighborhoodCoverContactIsoOpens N hN a :
      @TopologicalSpace.Opens X (FormalTopology.neighborhoodTopology N)) =
      FormalTopology.IsNeighborhoodPresentation.coverQuotientOrderIsoOpens hN
        (a : CoverQuotient
          (FormalTopology.IsNeighborhoodPresentation.toConvergentCover hN).toBasicCover) := by rfl

end FrameClosureContact

/-! ### Part 3: Nontangential well-inside laws & discrete overlap contact -/

section NontangentialAndOverlap

/-- Equivalence `wellInsideOfContact C a b ↔ ¬ C a bᶜ`. -/
theorem booleanContact_wellInside_iff_not_contact_compl {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (a b : B) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b ↔ ¬ C a bᶜ := Iff.rfl

/-- Contrapositive characterization of contact via `wellInsideOfContact`: `C a b ↔ ¬ (a ≪ bᶜ)`. -/
theorem contact_iff_not_wellInside_compl {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (a b : B) :
    C a b ↔ ¬ PaperLib.BooleanContactAlgebra.wellInsideOfContact C a bᶜ := by
  rw [booleanContact_wellInside_iff_not_contact_compl, compl_compl, not_not]

section Calculus

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
  [PaperLib.BooleanContactAlgebra.IsContactRelation C]

/-- `a ≪ b` implies `a ≤ b`. -/
theorem booleanContact_nontangentialPart_le {a b : B}
    (hab : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b) : a ≤ b :=
  PaperLib.BooleanContactAlgebra.le_of_wellInsideOfContact hab

/-- Left antitonicity of `wellInsideOfContact C`: `a' ≤ a → a ≪ b → a' ≪ b`. -/
theorem booleanContact_nontangentialPart_mono_left {a' a b : B} (ha : a' ≤ a)
    (hab : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a' b :=
  PaperLib.BooleanContactAlgebra.wellInsideOfContact_mono ha hab le_rfl

/-- Right monotonicity of `wellInsideOfContact C`: `a ≪ b → b ≤ b' → a ≪ b'`. -/
theorem booleanContact_nontangentialPart_mono_right {a b b' : B}
    (hab : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b) (hb : b ≤ b') :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b' :=
  PaperLib.BooleanContactAlgebra.wellInsideOfContact_mono le_rfl hab hb

/-- Transitivity of `wellInsideOfContact C` for every Boolean contact relation (without requiring
interpolation `(DV6)`). -/
theorem booleanContact_nontangentialPart_trans {a b c : B}
    (hab : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b)
    (hbc : PaperLib.BooleanContactAlgebra.wellInsideOfContact C b c) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a c :=
  booleanContact_nontangentialPart_mono_left (booleanContact_nontangentialPart_le hab) hbc

/-- Join distributivity on the left for `wellInsideOfContact C`. -/
theorem booleanContact_nontangentialPart_sup_left {a b c : B}
    (hac : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a c)
    (hbc : PaperLib.BooleanContactAlgebra.wellInsideOfContact C b c) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C (a ⊔ b) c := by
  rw [booleanContact_wellInside_iff_not_contact_compl] at hac hbc ⊢
  rw [PaperLib.BooleanContactAlgebra.contact_sup_left_iff (C := C)]
  exact not_or.mpr ⟨hac, hbc⟩

/-- Meet distributivity on the right for `wellInsideOfContact C`. -/
theorem booleanContact_nontangentialPart_inf_right {a b c : B}
    (hab : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b)
    (hac : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a c) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a (b ⊓ c) :=
  PaperLib.BooleanContactAlgebra.wellInsideOfContact_inf hab hac

/-- Simultaneous meet compatibility for `wellInsideOfContact C`. -/
theorem booleanContact_nontangentialPart_inf_left_right {a b u v : B}
    (hau : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a u)
    (hbv : PaperLib.BooleanContactAlgebra.wellInsideOfContact C b v) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C (a ⊓ b) (u ⊓ v) :=
  booleanContact_nontangentialPart_inf_right
    (booleanContact_nontangentialPart_mono_left inf_le_left hau)
    (booleanContact_nontangentialPart_mono_left inf_le_right hbv)

/-- Complement contraposition equivalence for `wellInsideOfContact C`. -/
theorem booleanContact_nontangentialPart_compl_iff {a b : B} :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a b ↔
      PaperLib.BooleanContactAlgebra.wellInsideOfContact C bᶜ aᶜ :=
  ⟨fun h ↦ PaperLib.BooleanContactAlgebra.wellInsideOfContact_compl h, fun h ↦ by
    simpa only [compl_compl] using PaperLib.BooleanContactAlgebra.wellInsideOfContact_compl h⟩

/-- Relative difference compatibility for `wellInsideOfContact C`. -/
theorem booleanContact_nontangentialPart_sdiff {a b u v : B}
    (hau : PaperLib.BooleanContactAlgebra.wellInsideOfContact C a u)
    (hvb : PaperLib.BooleanContactAlgebra.wellInsideOfContact C v b) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C (a \ b) (u \ v) := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq]
  exact booleanContact_nontangentialPart_inf_left_right hau
    (booleanContact_nontangentialPart_compl_iff.mp hvb)

/-- `⊥` is well-inside every element. -/
theorem booleanContact_nontangentialPart_bot (a : B) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C ⊥ a := by
  rw [booleanContact_wellInside_iff_not_contact_compl]
  exact PaperLib.BooleanContactAlgebra.not_contact_bot_left aᶜ

/-- Every element is well-inside `⊤`. -/
theorem booleanContact_nontangentialPart_top (a : B) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact C a ⊤ :=
  PaperLib.BooleanContactAlgebra.top_wellInsideOfContact_top |>
    fun h ↦ booleanContact_nontangentialPart_mono_left le_top h

end Calculus

section OverlapCharacterization

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}

/-- `C` is the overlap contact relation iff `wellInsideOfContact C x y ↔ x ≤ y` for all `x, y`. -/
theorem booleanAlgebra_overlapContact_iff_wellInside_le :
    PaperLib.BooleanContactAlgebra.IsOverlapContact C ↔
      (∀ x y : B, PaperLib.BooleanContactAlgebra.wellInsideOfContact C x y ↔ x ≤ y) := by
  rw [PaperLib.BooleanContactAlgebra.isOverlapContact_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [booleanContact_wellInside_iff_not_contact_compl, h x yᶜ, not_not,
      ← disjoint_iff, (Heyting.isRegular_of_boolean y).disjoint_compl_right_iff]
  · have h' := not_congr (h x yᶜ)
    rw [booleanContact_wellInside_iff_not_contact_compl, not_not,
      ← (Heyting.isRegular_of_boolean yᶜ).disjoint_compl_right_iff, disjoint_iff] at h'
    simpa only [compl_compl] using h'

variable [PaperLib.BooleanContactAlgebra.IsContactRelation C]

/-- A contact relation `C` satisfies `∀ x, ¬ C x xᶜ` iff `C` coincides with overlap contact
`x ⊓ y ≠ ⊥`. -/
theorem booleanAlgebra_overlapContact_iff_meetNeBot :
    (∀ x : B, ¬ C x xᶜ) ↔ (∀ x y : B, C x y ↔ x ⊓ y ≠ ⊥) := by
  refine ⟨fun hnc x y ↦ ⟨fun hxy hbot ↦ ?_, PaperLib.BooleanContactAlgebra.contact_of_inf_ne_bot⟩,
    fun hover x hx ↦ ?_⟩
  · have hyx : y ≤ xᶜ := (disjoint_iff.mpr (inf_comm y x ▸ hbot)).le_compl_left
    exact hnc x (PaperLib.BooleanContactAlgebra.contact_mono_right hxy hyx)
  · have hbot := (hover x xᶜ).mp hx
    simp at hbot

/-- Five-way `TFAE` characterization of the minimal (overlap) contact relation on a Boolean
algebra. -/
theorem booleanAlgebra_overlapContact_tfae :
    List.TFAE
      [PaperLib.BooleanContactAlgebra.IsOverlapContact C,
       ∀ x y : B, C x y ↔ x ⊓ y ≠ ⊥,
       ∀ x y : B, PaperLib.BooleanContactAlgebra.wellInsideOfContact C x y ↔ x ≤ y,
       ∀ x : B, PaperLib.BooleanContactAlgebra.wellInsideOfContact C x x,
       ∀ x : B, ¬ C x xᶜ] := by
  tfae_have 1 ↔ 2 := PaperLib.BooleanContactAlgebra.isOverlapContact_iff
  tfae_have 1 ↔ 3 := booleanAlgebra_overlapContact_iff_wellInside_le
  tfae_have 2 ↔ 5 := booleanAlgebra_overlapContact_iff_meetNeBot.symm
  tfae_have 4 ↔ 5 := by
    simp only [booleanContact_wellInside_iff_not_contact_compl]
  tfae_finish

end OverlapCharacterization

/-- On any `CompleteBooleanAlgebra B`, `frameClosureContact B` collapses to `overlapContact`. -/
theorem booleanFrame_frameClosureContact_isOverlapContact (B : Type*)
    [CompleteBooleanAlgebra B] :
    PaperLib.BooleanContactAlgebra.IsOverlapContact (frameClosureContact B) := by
  let _ := isContactRelation_frameClosureContact B
  refine ((booleanAlgebra_overlapContact_tfae (B := Heyting.Regular B)
    (C := frameClosureContact B)).out 5 1).mp fun x hx ↦ ?_
  apply hx
  rw [Heyting.Regular.coe_compl, compl_compl, compl_sup_eq_top]

/-- Pointwise equality `frameClosureContact B = overlapContact (Heyting.Regular B)` for any
complete Boolean algebra `B`. -/
theorem frameClosureContact_eq_overlapContact_of_completeBooleanAlgebra (B : Type*)
    [CompleteBooleanAlgebra B] :
    frameClosureContact B = PaperLib.BooleanContactAlgebra.overlapContact (Heyting.Regular B) :=
  PaperLib.BooleanContactAlgebra.isOverlapContact_iff_eq.mp
    (booleanFrame_frameClosureContact_isOverlapContact B)

/-- Bundle `(AxiomSet.discrete S).toBasicCover` as a `ConvergentCover`. -/
@[expose] def discreteAxiomSetConvergentCover (S : Type u) : ConvergentCover.{u} where
  toBasicCover := (FormalTopology.AxiomSet.discrete S).toBasicCover
  convergent a U V haU haV := by
    have haU' : (a : S) ∈ U := (FormalTopology.indCov_discrete_iff (S := S) a U).mp haU
    have haV' : (a : S) ∈ V := (FormalTopology.indCov_discrete_iff (S := S) a V).mp haV
    refine (FormalTopology.indCov_discrete_iff (S := S) a _).mpr ?_
    exact ⟨a, haU', a, haV', (FormalTopology.indCov_discrete_iff (S := S) a {a}).mpr rfl,
      (FormalTopology.indCov_discrete_iff (S := S) a {a}).mpr rfl⟩

/-- Order isomorphism `CoverQuotient (AxiomSet.discrete S).toBasicCover ≃o Set S`. -/
def discreteAxiomSetCoverQuotientOrderIsoSet (S : Type u) :
    CoverQuotient (FormalTopology.AxiomSet.discrete S).toBasicCover ≃o Set S where
  toFun := Quotient.lift (fun U : Set S ↦ U) fun U V hUV ↦ by
    refine Set.Subset.antisymm (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · exact (FormalTopology.indCov_discrete_iff u V).mp (hUV.1 u hu)
    · exact (FormalTopology.indCov_discrete_iff v U).mp (hUV.2 v hv)
  invFun U := CoverQuotient.mk U
  left_inv q := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q
    rfl
  right_inv _ := rfl
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q₁
    obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep q₂
    change U ⊆ V ↔ SubsetCovers (IndCov (AxiomSet.discrete S)) U V
    refine ⟨fun h u hu ↦ (indCov_discrete_iff u V).mpr (h hu), fun h u hu ↦ ?_⟩
    exact (indCov_discrete_iff u V).mp (h u hu)

@[simp]
theorem discreteAxiomSetCoverQuotientOrderIsoSet_apply_mk (S : Type u) (U : Set S) :
    discreteAxiomSetCoverQuotientOrderIsoSet S
      (CoverQuotient.mk (𝒮 := (FormalTopology.AxiomSet.discrete S).toBasicCover) U) = U := by rfl

@[simp]
theorem discreteAxiomSetCoverQuotientOrderIsoSet_symm_apply (S : Type u) (U : Set S) :
    (discreteAxiomSetCoverQuotientOrderIsoSet S).symm U =
      CoverQuotient.mk (𝒮 := (FormalTopology.AxiomSet.discrete S).toBasicCover) U := by rfl

/-- For the discrete axiom-set `AxiomSet.discrete S`, `coverRegularContact` collapses to
`overlapContact`. -/
theorem discreteAxiomSet_frameClosureContact_isOverlapContact (S : Type u) :
    PaperLib.BooleanContactAlgebra.IsOverlapContact
      (coverRegularContact (discreteAxiomSetConvergentCover S)) := by
  let _ := isContactRelation_coverRegularContact (discreteAxiomSetConvergentCover S)
  let e : CoverQuotient (discreteAxiomSetConvergentCover S).toBasicCover ≃o Set S :=
    discreteAxiomSetCoverQuotientOrderIsoSet S
  refine ((booleanAlgebra_overlapContact_tfae
    (B := Heyting.Regular (CoverQuotient (discreteAxiomSetConvergentCover S).toBasicCover))
    (C := coverRegularContact (discreteAxiomSetConvergentCover S))).out 5 1).mp fun x hx ↦ ?_
  apply hx
  change (x : CoverQuotient (discreteAxiomSetConvergentCover S).toBasicCover)ᶜ ⊔
    ((xᶜ : Heyting.Regular _) : CoverQuotient _)ᶜ = ⊤
  rw [Heyting.Regular.coe_compl, x.prop.eq]
  apply e.injective
  rw [map_sup, orderIso_map_compl e, map_top, compl_sup_eq_top]

/-- For the discrete convergent cover `ConvergentCover.discrete S`, `coverRegularContact` collapses
to `overlapContact`. -/
theorem discreteConvergentCover_frameClosureContact_isOverlapContact (S : Type u) :
    PaperLib.BooleanContactAlgebra.IsOverlapContact
      (coverRegularContact (ConvergentCover.discrete S)) := by
  let _ := isContactRelation_coverRegularContact (ConvergentCover.discrete S)
  let e : CoverQuotient (ConvergentCover.discrete S).toBasicCover ≃o Set S :=
    { toFun := Quotient.lift (fun U : Set S ↦ U) fun _ _ hUV ↦
        Set.Subset.antisymm (fun u hu ↦ hUV.1 u hu) (fun v hv ↦ hUV.2 v hv)
      invFun := fun U ↦ CoverQuotient.mk U
      left_inv := fun q ↦ by obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {q₁ q₂} ↦ by
        obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q₁
        obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep q₂
        rfl }
  refine ((booleanAlgebra_overlapContact_tfae
    (B := Heyting.Regular (CoverQuotient (ConvergentCover.discrete S).toBasicCover))
    (C := coverRegularContact (ConvergentCover.discrete S))).out 5 1).mp fun x hx ↦ ?_
  apply hx
  change (x : CoverQuotient (ConvergentCover.discrete S).toBasicCover)ᶜ ⊔
    ((xᶜ : Heyting.Regular _) : CoverQuotient _)ᶜ = ⊤
  rw [Heyting.Regular.coe_compl, x.prop.eq]
  apply e.injective
  rw [map_sup, orderIso_map_compl e, map_top, compl_sup_eq_top]

end NontangentialAndOverlap

/-! ### Part 4: Cantor clopen contact + `IndCov` witness & topological separation witness -/

section CantorAndSeparationWitnesses

/-- The cylinder subset `[w]` of Cantor space `ℕ → Bool` determined by a finite binary prefix
`w : List Bool`. -/
@[expose] def cantorCylinderSet (w : List Bool) : Set (ℕ → Bool) :=
  {f | ∀ i : Fin w.length, f i = w[i]}

/-- Definitional unfolding of `cantorCylinderSet`. -/
theorem cantorCylinderSet_def (w : List Bool) :
    cantorCylinderSet w = {f | ∀ i : Fin w.length, f i = w[i]} := rfl

/-- Membership characterization for `cantorCylinderSet`. -/
@[simp, grind =]
theorem mem_cantorCylinderSet_iff {w : List Bool} {f : ℕ → Bool} :
    f ∈ cantorCylinderSet w ↔ ∀ i : Fin w.length, f i = w[i] := Iff.rfl

/-- Every cylinder set `cantorCylinderSet w` is clopen in Cantor space `ℕ → Bool`. -/
theorem isClopen_cantorCylinderSet (w : List Bool) :
    IsClopen (cantorCylinderSet w) := by
  have heq : cantorCylinderSet w =
      ⋂ i : Fin w.length, (fun f : ℕ → Bool ↦ f i) ⁻¹' {w[i]} := by
    ext f
    simp [mem_cantorCylinderSet_iff]
  rw [heq]
  exact ⟨isClosed_iInter fun i ↦ (isClosed_discrete _).preimage (continuous_apply (i : ℕ)),
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply (i : ℕ))⟩

/-- The bundled clopen cylinder `cantorCylinder w : TopologicalSpace.Clopens (ℕ → Bool)`. -/
@[expose] def cantorCylinder (w : List Bool) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨cantorCylinderSet w, isClopen_cantorCylinderSet w⟩

/-- Definitional unfolding of `cantorCylinder`. -/
theorem cantorCylinder_def (w : List Bool) :
    cantorCylinder w = ⟨cantorCylinderSet w, isClopen_cantorCylinderSet w⟩ := rfl

/-- Underlying subset of `cantorCylinder w`. -/
@[simp, norm_cast, grind =]
theorem coe_cantorCylinder (w : List Bool) :
    (cantorCylinder w : Set (ℕ → Bool)) = cantorCylinderSet w := rfl

/-- Membership characterization for `cantorCylinder w`. -/
@[simp, grind =]
theorem mem_cantorCylinder_iff {w : List Bool} {f : ℕ → Bool} :
    f ∈ cantorCylinder w ↔ ∀ i : Fin w.length, f i = w[i] := Iff.rfl

/-- The empty-prefix cylinder `cantorCylinder []` is `⊤` in `Clopens (ℕ → Bool)`. -/
@[simp]
theorem cantorCylinder_nil : cantorCylinder [] = ⊤ := by
  ext f
  simp

/-- Appending a bit `b` shrinks the cylinder: `cantorCylinder (w ++ [b]) ≤ cantorCylinder w`. -/
theorem cantorCylinder_append_le (w : List Bool) (b : Bool) :
    cantorCylinder (w ++ [b]) ≤ cantorCylinder w := by
  intro f hf i
  have hi : i.1 < (w ++ [b]).length := by
    rw [List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_lt i.isLt
  have hfi := hf ⟨i.1, hi⟩
  simpa [List.getElem_append_left i.isLt] using hfi

/-- Splitting law in `Clopens (ℕ → Bool)`: `cantorCylinder w` is the join of its two extensions
`cantorCylinder (w ++ [false])` and `cantorCylinder (w ++ [true])`. -/
theorem cantorCylinder_split (w : List Bool) :
    cantorCylinder w = cantorCylinder (w ++ [false]) ⊔ cantorCylinder (w ++ [true]) := by
  refine le_antisymm ?_ (sup_le (cantorCylinder_append_le w false)
    (cantorCylinder_append_le w true))
  intro f hf
  change f ∈ ((cantorCylinder (w ++ [false]) ⊔ cantorCylinder (w ++ [true]) :
    TopologicalSpace.Clopens (ℕ → Bool)) : Set (ℕ → Bool))
  rw [TopologicalSpace.Clopens.coe_sup, Set.mem_union]
  cases hval : f w.length
  · left
    intro i
    have hi : i.1 < w.length + 1 := by simpa [List.length_append] using i.isLt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hfi := hf ⟨i.1, hlt⟩
      simpa [List.getElem_append_left hlt] using hfi
    · have hlen : i.1 = w.length := heq
      simp [hlen, hval]
  · right
    intro i
    have hi : i.1 < w.length + 1 := by simpa [List.length_append] using i.isLt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hfi := hf ⟨i.1, hlt⟩
      simpa [List.getElem_append_left hlt] using hfi
    · have hlen : i.1 = w.length := heq
      simp [hlen, hval]

/-- The two immediate extensions `cantorCylinder (w ++ [false])` and
`cantorCylinder (w ++ [true])` are disjoint in `Clopens (ℕ → Bool)`. -/
theorem cantorCylinder_disjoint_append (w : List Bool) :
    Disjoint (cantorCylinder (w ++ [false])) (cantorCylinder (w ++ [true])) := by
  rw [← TopologicalSpace.Clopens.coe_disjoint, Set.disjoint_left]
  intro f hfFalse hfTrue
  have hlen : w.length < (w ++ [false]).length := by simp
  have hlen' : w.length < (w ++ [true]).length := by simp
  have h1 : f w.length = false := by
    have := hfFalse ⟨w.length, hlen⟩
    simpa using this
  have h2 : f w.length = true := by
    have := hfTrue ⟨w.length, hlen'⟩
    simpa using this
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Every finite-prefix cylinder in Cantor space is nonempty (`≠ ⊥`). -/
theorem cantorCylinder_ne_bot (w : List Bool) : cantorCylinder w ≠ ⊥ := by
  intro hbot
  let f : ℕ → Bool := fun n ↦ if h : n < w.length then w[n] else false
  have hf : f ∈ cantorCylinder w := fun i ↦ by simp [f, i.isLt]
  have hfbot : f ∈ (⊥ : TopologicalSpace.Clopens (ℕ → Bool)) := hbot ▸ hf
  exact hfbot

/-- The binary-splitting axiom-set on finite prefixes `List Bool`, declaring a single covering axiom
`{w ++ [false], w ++ [true]}` at each `w : List Bool`. -/
@[expose] def cantorAxiomSet : FormalTopology.AxiomSet.{0} (List Bool) where
  Ix _ := PUnit
  C w _ := {w ++ [false], w ++ [true]}

/-- Index-type characterization of `cantorAxiomSet`. -/
@[simp, grind =]
theorem cantorAxiomSet_ix (w : List Bool) : cantorAxiomSet.Ix w = PUnit := rfl

/-- Covering-family characterization of `cantorAxiomSet`. -/
@[simp, grind =]
theorem cantorAxiomSet_c (w : List Bool) (j : PUnit) :
    cantorAxiomSet.C w j = {w ++ [false], w ++ [true]} := rfl

/-- Topological soundness of `IndCov cantorAxiomSet`: any inductive covering `w ◁ U` entails
that `cantorCylinder w` is covered by the union of cylinders `cantorCylinder u` for `u ∈ U`. -/
theorem indCov_cantorAxiomSet_cylinders {w : List Bool} {U : Set (List Bool)}
    (h : FormalTopology.IndCov cantorAxiomSet w U) :
    (cantorCylinder w : Set (ℕ → Bool)) ⊆ ⋃ u ∈ U, (cantorCylinder u : Set (ℕ → Bool)) := by
  induction h with
  | rf hw => exact fun _ hf ↦ Set.mem_biUnion hw hf
  | @tr a _ _ _ ih =>
    have hsplit : (cantorCylinder a : Set (ℕ → Bool)) =
        (cantorCylinder (a ++ [false]) : Set (ℕ → Bool)) ∪
          (cantorCylinder (a ++ [true]) : Set (ℕ → Bool)) := by
      rw [← TopologicalSpace.Clopens.coe_sup, ← cantorCylinder_split a]
    rw [hsplit]
    exact Set.union_subset (ih (a ++ [false]) (Set.mem_insert _ _))
      (ih (a ++ [true]) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Finite-join soundness of `IndCov cantorAxiomSet` in `TopologicalSpace.Clopens (ℕ → Bool)`. -/
theorem indCov_cantorAxiomSet_finset_le {w : List Bool} {U : Finset (List Bool)}
    (h : FormalTopology.IndCov cantorAxiomSet w (U : Set (List Bool))) :
    cantorCylinder w ≤ U.sup cantorCylinder := by
  intro f hf
  change f ∈ ((U.sup cantorCylinder : TopologicalSpace.Clopens (ℕ → Bool)) : Set (ℕ → Bool))
  rw [TopologicalSpace.Clopens.coe_finset_sup]
  exact indCov_cantorAxiomSet_cylinders h hf

/-- Concrete witness combining Cantor clopen contact algebra `(Clopens (ℕ → Bool), overlapContact)`
with the inductively generated binary-splitting cover `cantorAxiomSet`. -/
theorem cantorClopenContact_indCov_witness :
    PaperLib.BooleanContactAlgebra.IsContactRelation
        (PaperLib.BooleanContactAlgebra.overlapContact (TopologicalSpace.Clopens (ℕ → Bool))) ∧
      cantorCylinder [] = cantorCylinder [false] ⊔ cantorCylinder [true] ∧
      PaperLib.BooleanContactAlgebra.wellInsideOfContact
        (PaperLib.BooleanContactAlgebra.overlapContact (TopologicalSpace.Clopens (ℕ → Bool)))
        (cantorCylinder [false, true]) (cantorCylinder [false]) ∧
      ¬ PaperLib.BooleanContactAlgebra.overlapContact (TopologicalSpace.Clopens (ℕ → Bool))
        (cantorCylinder [false]) (cantorCylinder [true]) ∧
      PaperLib.BooleanContactAlgebra.overlapContact (TopologicalSpace.Clopens (ℕ → Bool))
        (cantorCylinder [false, true]) (cantorCylinder [false]) ∧
      FormalTopology.IndCov cantorAxiomSet [] {[false, false], [false, true], [true]} ∧
      ¬ FormalTopology.IndCov cantorAxiomSet [] {[false]} := by
  refine ⟨inferInstance, cantorCylinder_split [], ?_, ?_, ?_, ?_, ?_⟩
  · rw [(booleanAlgebra_overlapContact_iff_wellInside_le
      (C := PaperLib.BooleanContactAlgebra.overlapContact
        (TopologicalSpace.Clopens (ℕ → Bool)))).mp inferInstance]
    exact cantorCylinder_append_le [false] true
  · rw [PaperLib.BooleanContactAlgebra.overlapContact_iff_not_disjoint, not_not]
    exact cantorCylinder_disjoint_append []
  · have hle : cantorCylinder [false, true] ≤ cantorCylinder [false] :=
      cantorCylinder_append_le [false] true
    rw [PaperLib.BooleanContactAlgebra.overlapContact_iff, inf_eq_left.mpr hle]
    exact cantorCylinder_ne_bot [false, true]
  · refine FormalTopology.IndCov.tr PUnit.unit fun y hy ↦ ?_
    rcases hy with rfl | hy
    · refine FormalTopology.IndCov.tr PUnit.unit fun z hz ↦ ?_
      rcases hz with rfl | hz
      · exact .rf (by simp)
      · rw [Set.mem_singleton_iff.mp hz]
        exact .rf (by simp)
    · rw [Set.mem_singleton_iff.mp hy]
      exact .rf (by simp)
  · intro hcov
    have hsub := indCov_cantorAxiomSet_cylinders hcov
    rw [Set.biUnion_singleton] at hsub
    have hmem : (fun _ : ℕ ↦ true) ∈ (cantorCylinder [] : Set (ℕ → Bool)) := by
      simp [cantorCylinder_nil]
    have hfalse : (fun _ : ℕ ↦ true) ∈ (cantorCylinder [false] : Set (ℕ → Bool)) := hsub hmem
    have h0 := hfalse ⟨0, by decide⟩
    simp at h0

/-- The open interval `(a, b) ⊆ ℝ` viewed as an element of `Heyting.Regular (Opens ℝ)`. -/
@[expose] def regularOpensIoo {a b : ℝ} (hab : a < b) :
    Heyting.Regular (TopologicalSpace.Opens ℝ) :=
  regularOpenOrderIsoHeytingRegularOpens ℝ (TopologicalSpace.RegularOpen.Ioo hab)

/-- Definitional unfolding of `regularOpensIoo`. -/
theorem regularOpensIoo_def {a b : ℝ} (hab : a < b) :
    regularOpensIoo hab =
      regularOpenOrderIsoHeytingRegularOpens ℝ (TopologicalSpace.RegularOpen.Ioo hab) := rfl

/-- Underlying subset of `regularOpensIoo hab` is `Set.Ioo a b`. -/
@[simp, norm_cast, grind =]
theorem coe_regularOpensIoo {a b : ℝ} (hab : a < b) :
    ((regularOpensIoo hab : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Ioo a b := rfl

/-- Separation witness on `Heyting.Regular (TopologicalSpace.Opens ℝ)`: `overlapContact` is
strictly finer than `frameClosureContact`, separated by `(0, 1)` and `(1, 2)`. -/
theorem realRegularOpen_overlap_lt_frameClosure_witness :
    PaperLib.BooleanContactAlgebra.overlapContact (Heyting.Regular (TopologicalSpace.Opens ℝ)) <
      frameClosureContact (TopologicalSpace.Opens ℝ) ∧
    frameClosureContact (TopologicalSpace.Opens ℝ)
      (regularOpensIoo (zero_lt_one : (0 : ℝ) < 1))
      (regularOpensIoo (one_lt_two : (1 : ℝ) < 2)) ∧
    ¬ PaperLib.BooleanContactAlgebra.overlapContact (Heyting.Regular (TopologicalSpace.Opens ℝ))
      (regularOpensIoo (zero_lt_one : (0 : ℝ) < 1))
      (regularOpensIoo (one_lt_two : (1 : ℝ) < 2)) := by
  let a := regularOpensIoo (zero_lt_one : (0 : ℝ) < 1)
  let b := regularOpensIoo (one_lt_two : (1 : ℝ) < 2)
  have hfc : frameClosureContact (TopologicalSpace.Opens ℝ) a b := by
    rw [frameClosureContact_opens_iff]
    refine ⟨1, ?_, ?_⟩
    · simp only [a, coe_regularOpensIoo, closure_Ioo zero_lt_one.ne]
      exact ⟨zero_le_one, le_rfl⟩
    · simp only [b, coe_regularOpensIoo, closure_Ioo one_lt_two.ne]
      exact ⟨le_rfl, one_le_two⟩
  have hnover : ¬ PaperLib.BooleanContactAlgebra.overlapContact
      (Heyting.Regular (TopologicalSpace.Opens ℝ)) a b := by
    rw [PaperLib.BooleanContactAlgebra.overlapContact_iff, not_not]
    apply Heyting.Regular.coe_injective
    apply TopologicalSpace.Opens.ext
    change ((a : TopologicalSpace.Opens ℝ) : Set ℝ) ∩
        ((b : TopologicalSpace.Opens ℝ) : Set ℝ) = ∅
    simp only [a, b, coe_regularOpensIoo]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hx1⟩, ⟨hx1', _⟩⟩
    exact lt_asymm hx1 hx1'
  refine ⟨lt_of_le_not_ge (overlapContact_le_frameClosureContact (TopologicalSpace.Opens ℝ))
    fun hle ↦ hnover (hle a b hfc), hfc, hnover⟩

end CantorAndSeparationWitnesses

end Order.FormalCoverContactInterop
