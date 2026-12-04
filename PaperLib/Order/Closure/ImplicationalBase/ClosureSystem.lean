module

public import PaperLib.Combinatorics.GraphConvexity.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Closure Systems, Extreme Points, Quasi-Closed Sets, and Saturation Operators

This module develops closure systems on `Set α`, their hull and extreme-point operators, finite
convex geometry characterizations, lower covers (predecessors) in the lattice of closed sets,
quasi-closed, pseudo-closed, and essential closed sets, and the saturation operator following
Edelman–Jamison (1985), Guigues–Duquenne (1986), Wild (1994), and Caspard–Monjardet (2003).

Building directly on `Set.convexityHull`, `Set.convexityExt`, `Set.IsConvexityFamily`, and
`Set.IsConvexGeometryFamily` from `PaperLib.Combinatorics.GraphConvexity.Basic` without wrapper
structures, a collection `C : Set (Set α)` is a *closure system*
(`PaperLib.Set.IsClosureSystem C`) if it contains `Set.univ` and is closed under arbitrary
intersections `⋂₀ D` (dropping the empty-set and chain-union axioms of abstract convexity spaces).
From `C` we define spanning sets (`PaperLib.Set.IsSpanningSet`), non-trivial generators
(`PaperLib.Set.IsGenerator`), closure extreme points (`PaperLib.Set.closureExt`), closed
predecessors (`PaperLib.Set.IsClosedPredecessor`), quasi-closed sets
(`PaperLib.Set.IsQuasiClosed`), pseudo-closed sets (`PaperLib.Set.IsPseudoClosed`), essential
closed sets (`PaperLib.Set.IsEssentialClosed`), and the single-step and iterated saturation
operators (`PaperLib.Set.saturationStep`, `PaperLib.Set.saturation`).

## Main declarations

- `PaperLib.Set.IsClosureSystem`, `PaperLib.Set.isClosureSystem_of_finite`,
  `PaperLib.Set.IsClosureSystem.closureOperator`,
  `PaperLib.Set.IsConvexityFamily.isClosureSystem`,
  `PaperLib.Set.isConvexityFamily_iff_isClosureSystem_and_empty_mem`: closure system axioms,
  finite binary intersection criterion, bundled `ClosureOperator (Set α)`, and abstract convexity
  comparison.
- `PaperLib.Set.IsSpanningSet`, `PaperLib.Set.IsGenerator`, `PaperLib.Set.closureExt`,
  `PaperLib.Set.closureExt_eq_convexityExt_of_mem`,
  `PaperLib.Set.closureExt_subset_of_isSpanningSet`: spanning sets, non-trivial generators, and
  extreme points of arbitrary and closed subsets.
- `PaperLib.Set.isConvexGeometryFamily_iff_shelling`,
  `PaperLib.Set.isConvexGeometryFamily_iff_unique_minimal_isSpanningSet`,
  `PaperLib.Set.IsClosedPredecessor`, `PaperLib.Set.isClosedPredecessor_iff_exists_closureExt`:
  characterizations of finite convex geometries via upward shelling and unique minimal spanning
  sets, together with closed predecessors.
- `PaperLib.Set.IsQuasiClosed`, `PaperLib.Set.IsPseudoClosed`, `PaperLib.Set.IsEssentialClosed`,
  `PaperLib.Set.IsQuasiClosed.inter_closed_mem`,
  `PaperLib.Set.IsClosureSystem.isQuasiClosed_sep_subset_iff`,
  `PaperLib.Set.IsClosureSystem.isPseudoClosed_sep_subset_iff`,
  `PaperLib.Set.exists_isPseudoClosed_subset_of_isQuasiClosed`,
  `PaperLib.Set.isEssentialClosed_iff_exists_isPseudoClosed`: quasi-closed, pseudo-closed, and
  essential closed sets, closed-trace stability, and closed-set restriction invariance.
- `PaperLib.Set.saturationStep`, `PaperLib.Set.saturation`,
  `PaperLib.Set.IsClosureSystem.saturationClosureOperator`,
  `PaperLib.Set.saturation_eq_self_iff`, `PaperLib.Set.isQuasiClosed_iff_saturation`,
  `PaperLib.Set.saturation_inter_eq_self`,
  `PaperLib.Set.IsPseudoClosed.saturation_eq_of_subset_of_convexityHull_eq`,
  `PaperLib.Set.IsPseudoClosed.eq_of_exists_spanning_subset`,
  `PaperLib.Set.IsConvexGeometryFamily.existsUnique_isPseudoClosed_of_isEssentialClosed`:
  saturation closure operator, fixed-point characterization, Duquenne–Guigues identity, and
  uniqueness of the pseudo-closed set `saturation C (closureExt C K)` for each essential set `K`
  of a convex geometry.
- `PaperLib.Set.nonEmptyClosureFin3`, `PaperLib.Set.isClosureSystem_nonEmptyClosureFin3`,
  `PaperLib.Set.not_isConvexityFamily_nonEmptyClosureFin3`,
  `PaperLib.Set.isPseudoClosed_chainConvexityFin3_two`,
  `PaperLib.Set.isQuasiClosed_chainConvexityFin3_zero_two`,
  `PaperLib.Set.not_isPseudoClosed_chainConvexityFin3_zero_two`,
  `PaperLib.Set.isPseudoClosed_nonAntiExchangeConvexityFin3_zero_two`,
  `PaperLib.Set.isPseudoClosed_nonAntiExchangeConvexityFin3_one_two`: concrete `Fin 3` benchmark
  witnesses.
-/

public section

open Set

namespace PaperLib.Set

/-! ### Closure Systems and Associated Hull Closure Operators -/

section ClosureSystem

variable {α : Type*} {C : Set (Set α)}

/-- A collection `C : Set (Set α)` of subsets of `α` is a *closure system* if `Set.univ ∈ C` and
`C` is closed under arbitrary intersections `⋂₀ D` for `D ⊆ C`. -/
@[expose]
def IsClosureSystem (C : Set (Set α)) : Prop :=
  Set.univ ∈ C ∧ ∀ ⦃D : Set (Set α)⦄, D ⊆ C → ⋂₀ D ∈ C

/-- Definitional equality for `PaperLib.Set.IsClosureSystem`. -/
theorem isClosureSystem_def (C : Set (Set α)) :
    IsClosureSystem C = (Set.univ ∈ C ∧ ∀ ⦃D : Set (Set α)⦄, D ⊆ C → ⋂₀ D ∈ C) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsClosureSystem`. -/
@[grind =]
theorem isClosureSystem_iff :
    IsClosureSystem C ↔ Set.univ ∈ C ∧ ∀ ⦃D : Set (Set α)⦄, D ⊆ C → ⋂₀ D ∈ C :=
  Iff.rfl

/-- The full ground set `Set.univ` belongs to every closure system. -/
theorem IsClosureSystem.univ_mem (hC : IsClosureSystem C) : Set.univ ∈ C :=
  hC.1

/-- A closure system is closed under arbitrary set intersections `⋂₀ D`. -/
theorem IsClosureSystem.sInter_mem (hC : IsClosureSystem C) ⦃D : Set (Set α)⦄ (hDC : D ⊆ C) :
    ⋂₀ D ∈ C :=
  hC.2 hDC

/-- A closure system is closed under binary intersections. -/
theorem IsClosureSystem.inter_mem (hC : IsClosureSystem C) {S T : Set α} (hS : S ∈ C)
    (hT : T ∈ C) : S ∩ T ∈ C := by
  rw [← sInter_pair]
  exact hC.sInter_mem (pair_subset hS hT)

/-- A closure system is closed under arbitrary indexed intersections `⋂ i, f i`. -/
theorem IsClosureSystem.iInter_mem {ι : Sort*} (hC : IsClosureSystem C) {f : ι → Set α}
    (hf : ∀ i, f i ∈ C) : (⋂ i, f i) ∈ C := by
  rw [← sInter_range]
  exact hC.sInter_mem (range_subset_iff.mpr hf)

/-- On a finite ground type `α`, any family `C : Set (Set α)` containing `Set.univ` and closed
under binary intersections is a closure system. -/
theorem isClosureSystem_of_finite [Finite α] (huniv : Set.univ ∈ C)
    (hinter : ∀ ⦃S T : Set α⦄, S ∈ C → T ∈ C → S ∩ T ∈ C) :
    IsClosureSystem C := by
  refine ⟨huniv, fun D hDC ↦ ?_⟩
  exact Set.Finite.induction_on_subset (motive := fun E _ ↦ ⋂₀ E ∈ C) D D.toFinite
    (by simpa using huniv) fun haD _ _ ih ↦ by
      rw [sInter_insert]
      exact hinter (hDC haD) ih

/-- In a closure system `C`, `convexityHull C S` belongs to `C` for every `S : Set α`. -/
theorem IsClosureSystem.convexityHull_mem (hC : IsClosureSystem C) (S : Set α) :
    convexityHull C S ∈ C :=
  convexityHull_mem_of_sInter hC.sInter_mem S

/-- Idempotence of `Set.convexityHull` in a closure system. -/
theorem IsClosureSystem.convexityHull_idem (hC : IsClosureSystem C) (S : Set α) :
    convexityHull C (convexityHull C S) = convexityHull C S :=
  convexityHull_eq_self (hC.convexityHull_mem S)

/-- In a closure system `C`, `convexityHull C S = S` if and only if `S ∈ C`. -/
theorem IsClosureSystem.convexityHull_eq_self_iff (hC : IsClosureSystem C) {S : Set α} :
    convexityHull C S = S ↔ S ∈ C :=
  ⟨fun h ↦ h ▸ hC.convexityHull_mem S, convexityHull_eq_self⟩

/-- The `ClosureOperator (Set α)` bundled from a closure system `C` via `ClosureOperator.ofPred`,
whose underlying map is `convexityHull C` and whose closed sets are precisely the members of
`C`. -/
@[expose]
def IsClosureSystem.closureOperator (hC : IsClosureSystem C) : ClosureOperator (Set α) :=
  ClosureOperator.ofPred (convexityHull C) (· ∈ C) (subset_convexityHull C) hC.convexityHull_mem
    fun _ _ ↦ convexityHull_min

@[simp]
theorem IsClosureSystem.coe_closureOperator (hC : IsClosureSystem C) :
    ⇑hC.closureOperator = convexityHull C :=
  rfl

@[simp]
theorem IsClosureSystem.isClosed_closureOperator_iff (hC : IsClosureSystem C) {S : Set α} :
    hC.closureOperator.IsClosed S ↔ S ∈ C :=
  Iff.rfl

/-- Every abstract convexity family is a closure system. -/
theorem IsConvexityFamily.isClosureSystem (hC : IsConvexityFamily C) : IsClosureSystem C :=
  ⟨hC.univ_mem, hC.sInter_mem⟩

/-- Every convex geometry is a closure system. -/
theorem IsConvexGeometryFamily.isClosureSystem (hCG : IsConvexGeometryFamily C) :
    IsClosureSystem C :=
  IsConvexityFamily.isClosureSystem hCG.isConvexityFamily

/-- On a finite ground type `α`, a family `C : Set (Set α)` is an abstract convexity family if and
only if `C` is a closure system containing `∅`. -/
theorem isConvexityFamily_iff_isClosureSystem_and_empty_mem [Finite α] :
    IsConvexityFamily C ↔ IsClosureSystem C ∧ ∅ ∈ C :=
  ⟨fun hC ↦ ⟨IsConvexityFamily.isClosureSystem hC, hC.empty_mem⟩,
    fun ⟨hC, hempty⟩ ↦ isConvexityFamily_of_finite hempty hC.univ_mem
      fun _ _ hS hT ↦ hC.inter_mem hS hT⟩

end ClosureSystem

/-! ### Spanning Sets, Non-Trivial Generators, and Closure Extreme Points -/

section SpanningAndExtreme

variable {α : Type*} {C : Set (Set α)}

/-- `A : Set α` is a *spanning set* of `K : Set α` with respect to `C` if `convexityHull C A = K`.
-/
@[expose]
def IsSpanningSet (C : Set (Set α)) (K A : Set α) : Prop :=
  convexityHull C A = K

/-- Definitional equality for `PaperLib.Set.IsSpanningSet`. -/
theorem isSpanningSet_def (C : Set (Set α)) (K A : Set α) :
    IsSpanningSet C K A = (convexityHull C A = K) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsSpanningSet`. -/
@[simp, grind =]
theorem isSpanningSet_iff {K A : Set α} :
    IsSpanningSet C K A ↔ convexityHull C A = K :=
  Iff.rfl

/-- `A : Set α` is a *(non-trivial) generator* of `x : α` with respect to `C` if `x ∉ A` and
`x ∈ convexityHull C A`. -/
@[expose]
def IsGenerator (C : Set (Set α)) (x : α) (A : Set α) : Prop :=
  x ∉ A ∧ x ∈ convexityHull C A

/-- Definitional equality for `PaperLib.Set.IsGenerator`. -/
theorem isGenerator_def (C : Set (Set α)) (x : α) (A : Set α) :
    IsGenerator C x A = (x ∉ A ∧ x ∈ convexityHull C A) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsGenerator`. -/
@[simp, grind =]
theorem isGenerator_iff {x : α} {A : Set α} :
    IsGenerator C x A ↔ x ∉ A ∧ x ∈ convexityHull C A :=
  Iff.rfl

/-- The set of *extreme points* of an arbitrary subset `A : Set α` with respect to `C`, consisting
of those `x ∈ A` that do not belong to `convexityHull C (A \ {x})`. -/
@[expose]
def closureExt (C : Set (Set α)) (A : Set α) : Set α :=
  {x ∈ A | x ∉ convexityHull C (A \ {x})}

/-- Definitional equality for `PaperLib.Set.closureExt`. -/
theorem closureExt_def (C : Set (Set α)) (A : Set α) :
    closureExt C A = {x ∈ A | x ∉ convexityHull C (A \ {x})} :=
  rfl

/-- Membership characterization for `PaperLib.Set.closureExt`. -/
@[simp, grind =]
theorem mem_closureExt_iff {x : α} {A : Set α} :
    x ∈ closureExt C A ↔ x ∈ A ∧ x ∉ convexityHull C (A \ {x}) :=
  Iff.rfl

/-- Every extreme point of `A` belongs to `A`. -/
theorem closureExt_subset (C : Set (Set α)) (A : Set α) : closureExt C A ⊆ A :=
  fun _ hx ↦ hx.1

@[simp]
theorem closureExt_empty (C : Set (Set α)) : closureExt C ∅ = ∅ := by
  ext x
  simp

/-- In a closure system `C`, `closureExt C K` coincides with `convexityExt C K` on every closed set
`K ∈ C`. -/
theorem closureExt_eq_convexityExt_of_mem (hC : IsClosureSystem C) {K : Set α} (hK : K ∈ C) :
    closureExt C K = convexityExt C K := by
  ext x
  simp only [mem_closureExt_iff, mem_convexityExt_iff]
  refine ⟨fun ⟨hxK, hxHull⟩ ↦ ⟨hxK, ?_⟩, fun ⟨hxK, hdiffC⟩ ↦ ⟨hxK, ?_⟩⟩
  · rw [← hC.convexityHull_eq_self_iff]
    refine subset_antisymm ?_ (subset_convexityHull C (K \ {x}))
    intro y hy
    exact ⟨convexityHull_min sdiff_subset hK hy, fun hyx ↦ hxHull (hyx ▸ hy)⟩
  · rw [convexityHull_eq_self hdiffC]
    simp

/-- In a closure system `C`, every spanning set `A` of a closed set `K ∈ C` contains
`closureExt C K`. -/
theorem closureExt_subset_of_isSpanningSet (hC : IsClosureSystem C) {K A : Set α} (hK : K ∈ C)
    (hA : IsSpanningSet C K A) : closureExt C K ⊆ A := by
  rw [closureExt_eq_convexityExt_of_mem hC hK, ← hA]
  exact convexityExt_convexityHull_subset C A

end SpanningAndExtreme

/-! ### Finite Convex Geometry Characterizations and Closed Predecessors -/

section ConvexGeometryCharacterizations

variable {α : Type*} {C : Set (Set α)}

/-- **Shelling characterization of finite convex geometries** (Edelman–Jamison, 1985): on a finite
type `α`, `C` is a convex geometry if and only if `C` is a closure system containing `∅` and every
proper closed set `K ∈ C` (`K ⊂ Set.univ`) admits single-element upward extension `insert x K ∈ C`
for some `x ∉ K`. -/
theorem isConvexGeometryFamily_iff_shelling [Finite α] :
    IsConvexGeometryFamily C ↔
      IsClosureSystem C ∧ ∅ ∈ C ∧
        ∀ ⦃K : Set α⦄, K ∈ C → K ⊂ Set.univ → ∃ x ∉ K, insert x K ∈ C := by
  refine ⟨fun hCG ↦ ⟨IsConvexGeometryFamily.isClosureSystem hCG,
      hCG.isConvexityFamily.empty_mem, fun K hK hKss ↦ ?_⟩,
    fun ⟨hC, hempty, hshell⟩ ↦ ?_⟩
  · let F : Set (Set α) := {L ∈ C | K ⊂ L}
    have hFne : F.Nonempty := ⟨Set.univ, hCG.isConvexityFamily.univ_mem, hKss⟩
    obtain ⟨L, ⟨hLC, hKL⟩, hLmin⟩ := F.toFinite.exists_minimal hFne
    have hNotSub : ¬ convexityExt C L ⊆ K := fun hsub ↦ hKL.not_subset <| by
      calc
        L = convexityHull C (convexityExt C L) := (hCG.convexityHull_convexityExt hLC).symm
        _ ⊆ convexityHull C K := convexityHull_mono hsub
        _ = K := convexityHull_eq_self hK
    obtain ⟨x, hxExt, hxK⟩ := not_subset.mp hNotSub
    rw [mem_convexityExt_iff] at hxExt
    have hKsub : K ⊆ L \ {x} := subset_sdiff_singleton hKL.subset hxK
    have hEq : K = L \ {x} := by
      apply eq_of_subset_of_not_ssubset hKsub
      intro hss
      exact (hLmin ⟨hxExt.2, hss⟩ sdiff_subset hxExt.1).2 rfl
    refine ⟨x, hxK, ?_⟩
    rwa [hEq, insert_sdiff_singleton, insert_eq_of_mem hxExt.1]
  · have hCF : IsConvexityFamily C :=
      isConvexityFamily_iff_isClosureSystem_and_empty_mem.mpr ⟨hC, hempty⟩
    rw [isConvexGeometryFamily_iff_hasAntiExchange hCF]
    intro S hS x y hxS hyS hxy hxIn hyIn
    let G : Set (Set α) := {M ∈ C | S ⊆ M ∧ x ∉ M ∧ y ∉ M}
    have hGne : G.Nonempty := ⟨S, hS, Subset.rfl, hxS, hyS⟩
    obtain ⟨M, ⟨hMC, hSM, hxM, hyM⟩, hMmax⟩ := G.toFinite.exists_maximal hGne
    have hMss : M ⊂ Set.univ := ssubset_univ_iff.mpr fun hMu ↦ hxM (hMu ▸ mem_univ x)
    obtain ⟨z, hzM, hinsC⟩ := hshell hMC hMss
    have hinsNotG : insert z M ∉ G := fun hinsG ↦
      hzM (hMmax hinsG (subset_insert z M) (mem_insert z M))
    have hxyIns : x ∈ insert z M ∨ y ∈ insert z M := by
      by_contra! hnot
      exact hinsNotG ⟨hinsC, hSM.trans (subset_insert z M), hnot.1, hnot.2⟩
    rcases hxyIns with hxIns | hyIns
    · rcases mem_insert_iff.mp hxIns with hxz | hxM'
      · subst hxz
        have hyMem : y ∈ insert x M :=
          convexityHull_min (insert_subset_insert hSM) hinsC hyIn
        exact (mem_insert_iff.mp hyMem).elim (fun hyx ↦ hxy hyx.symm) hyM
      · exact hxM hxM'
    · rcases mem_insert_iff.mp hyIns with hyz | hyM'
      · subst hyz
        have hxMem : x ∈ insert y M :=
          convexityHull_min (insert_subset_insert hSM) hinsC hxIn
        exact (mem_insert_iff.mp hxMem).elim hxy hxM
      · exact hyM hyM'

/-- **Unique minimal spanning set characterization of finite convex geometries**: on a finite type
`α`, `C` is a convex geometry if and only if `C` is a closure system containing `∅` and for every
closed set `K ∈ C`, `closureExt C K` spans `K` and is the unique inclusion-minimal spanning set of
`K`. -/
theorem isConvexGeometryFamily_iff_unique_minimal_isSpanningSet [Finite α] :
    IsConvexGeometryFamily C ↔
      IsClosureSystem C ∧ ∅ ∈ C ∧
        ∀ ⦃K : Set α⦄, K ∈ C →
          IsSpanningSet C K (closureExt C K) ∧
            ∀ ⦃A : Set α⦄, Minimal (IsSpanningSet C K) A ↔ A = closureExt C K := by
  refine ⟨fun hCG ↦ ⟨IsConvexGeometryFamily.isClosureSystem hCG,
      hCG.isConvexityFamily.empty_mem, fun K hK ↦ ?_⟩,
    fun ⟨hC, hempty, huniq⟩ ↦ ?_⟩
  · have hsp : IsSpanningSet C K (closureExt C K) := by
      rw [isSpanningSet_iff, closureExt_eq_convexityExt_of_mem
        (IsConvexGeometryFamily.isClosureSystem hCG) hK]
      exact hCG.convexityHull_convexityExt hK
    refine ⟨hsp, fun A ↦ ⟨fun hAmin ↦ subset_antisymm ?_ ?_, fun hEq ↦ ?_⟩⟩
    · exact hAmin.2 hsp (closureExt_subset_of_isSpanningSet
        (IsConvexGeometryFamily.isClosureSystem hCG) hK hAmin.1)
    · exact closureExt_subset_of_isSpanningSet
        (IsConvexGeometryFamily.isClosureSystem hCG) hK hAmin.1
    · rw [hEq]
      exact ⟨hsp, fun B hB _ ↦ closureExt_subset_of_isSpanningSet
        (IsConvexGeometryFamily.isClosureSystem hCG) hK hB⟩
  · refine ⟨isConvexityFamily_iff_isClosureSystem_and_empty_mem.mpr ⟨hC, hempty⟩, fun K hK ↦ ?_⟩
    rw [← closureExt_eq_convexityExt_of_mem hC hK]
    exact (huniq hK).1

/-- `K₁` is a *predecessor* (lower cover) of `K₂` in the closure poset `(C, ⊆)` if `K₁ ∈ C`,
`K₂ ∈ C`, `K₁ ⊂ K₂`, and there exists no `K₃ ∈ C` satisfying `K₁ ⊂ K₃ ⊂ K₂`. -/
@[expose]
def IsClosedPredecessor (C : Set (Set α)) (K₁ K₂ : Set α) : Prop :=
  K₁ ∈ C ∧ K₂ ∈ C ∧ K₁ ⊂ K₂ ∧ ∀ ⦃K₃ : Set α⦄, K₃ ∈ C → K₁ ⊂ K₃ → ¬ K₃ ⊂ K₂

/-- Definitional equality for `PaperLib.Set.IsClosedPredecessor`. -/
theorem isClosedPredecessor_def (C : Set (Set α)) (K₁ K₂ : Set α) :
    IsClosedPredecessor C K₁ K₂ =
      (K₁ ∈ C ∧ K₂ ∈ C ∧ K₁ ⊂ K₂ ∧ ∀ ⦃K₃ : Set α⦄, K₃ ∈ C → K₁ ⊂ K₃ → ¬ K₃ ⊂ K₂) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsClosedPredecessor`. -/
@[grind =]
theorem isClosedPredecessor_iff {K₁ K₂ : Set α} :
    IsClosedPredecessor C K₁ K₂ ↔
      K₁ ∈ C ∧ K₂ ∈ C ∧ K₁ ⊂ K₂ ∧ ∀ ⦃K₃ : Set α⦄, K₃ ∈ C → K₁ ⊂ K₃ → ¬ K₃ ⊂ K₂ :=
  Iff.rfl

/-- In a convex geometry `C`, the predecessors of any closed set `K₂ ∈ C` in `(C, ⊆)` are
precisely the sets `K₂ \ {x}` for extreme points `x ∈ closureExt C K₂`. -/
theorem isClosedPredecessor_iff_exists_closureExt (hCG : IsConvexGeometryFamily C)
    {K₁ K₂ : Set α} (hK₂ : K₂ ∈ C) :
    IsClosedPredecessor C K₁ K₂ ↔ ∃ x ∈ closureExt C K₂, K₁ = K₂ \ {x} := by
  have hC : IsClosureSystem C := IsConvexGeometryFamily.isClosureSystem hCG
  refine ⟨fun ⟨hK₁, _, hss, hcov⟩ ↦ ?_, fun ⟨x, hxExt, hEq⟩ ↦ ?_⟩
  · have hNotSub : ¬ convexityExt C K₂ ⊆ K₁ := fun hsub ↦ hss.not_subset <| by
      calc
        K₂ = convexityHull C (convexityExt C K₂) := (hCG.convexityHull_convexityExt hK₂).symm
        _ ⊆ convexityHull C K₁ := convexityHull_mono hsub
        _ = K₁ := convexityHull_eq_self hK₁
    obtain ⟨x, hx, hxK₁⟩ := not_subset.mp hNotSub
    have hxCl : x ∈ closureExt C K₂ := by
      rwa [closureExt_eq_convexityExt_of_mem hC hK₂]
    rw [mem_convexityExt_iff] at hx
    have hsub : K₁ ⊆ K₂ \ {x} := subset_sdiff_singleton hss.subset hxK₁
    have hdiffss : K₂ \ {x} ⊂ K₂ := sdiff_singleton_ssubset.mpr hx.1
    refine ⟨x, hxCl, eq_of_subset_of_not_ssubset hsub fun hss' ↦ hcov hx.2 hss' hdiffss⟩
  · rw [closureExt_eq_convexityExt_of_mem hC hK₂, mem_convexityExt_iff] at hxExt
    subst hEq
    refine ⟨hxExt.2, hK₂, sdiff_singleton_ssubset.mpr hxExt.1, fun K₃ _ hss₁ hss₂ ↦ ?_⟩
    obtain ⟨y, hyK₃, hyDiff⟩ := exists_of_ssubset hss₁
    have hyx : y = x := by
      by_contra hne
      exact hyDiff ⟨hss₂.subset hyK₃, hne⟩
    have hK₂sub : K₂ ⊆ K₃ := fun z hz ↦ by
      by_cases hzx : z = x
      · exact hzx ▸ hyx ▸ hyK₃
      · exact hss₁.subset ⟨hz, hzx⟩
    exact hss₂.not_subset hK₂sub

end ConvexGeometryCharacterizations

/-! ### Quasi-Closed, Pseudo-Closed, and Essential Closed Sets -/

section QuasiAndPseudoClosed

variable {α : Type*} {C : Set (Set α)}

/-- A subset `Q : Set α` is *quasi-closed* in `C` if `Q ∉ C` and for every `A ⊆ Q`,
`convexityHull C A ⊂ convexityHull C Q` implies `convexityHull C A ⊆ Q`. -/
@[expose]
def IsQuasiClosed (C : Set (Set α)) (Q : Set α) : Prop :=
  Q ∉ C ∧ ∀ ⦃A : Set α⦄, A ⊆ Q → convexityHull C A ⊂ convexityHull C Q → convexityHull C A ⊆ Q

/-- Definitional equality for `PaperLib.Set.IsQuasiClosed`. -/
theorem isQuasiClosed_def (C : Set (Set α)) (Q : Set α) :
    IsQuasiClosed C Q =
      (Q ∉ C ∧ ∀ ⦃A : Set α⦄, A ⊆ Q →
        convexityHull C A ⊂ convexityHull C Q → convexityHull C A ⊆ Q) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsQuasiClosed`. -/
@[grind =]
theorem isQuasiClosed_iff {Q : Set α} :
    IsQuasiClosed C Q ↔
      Q ∉ C ∧ ∀ ⦃A : Set α⦄, A ⊆ Q →
        convexityHull C A ⊂ convexityHull C Q → convexityHull C A ⊆ Q :=
  Iff.rfl

/-- Every quasi-closed set does not belong to `C`. -/
theorem IsQuasiClosed.notMem {Q : Set α} (hQ : IsQuasiClosed C Q) : Q ∉ C :=
  hQ.1

/-- Closed-trace property of quasi-closed sets: if `Q` is quasi-closed in a closure system `C` and
`K' ∈ C` satisfies `K' ⊂ convexityHull C Q`, then `K' ∩ Q ∈ C`. -/
theorem IsQuasiClosed.inter_closed_mem (hC : IsClosureSystem C) {Q K' : Set α}
    (hQ : IsQuasiClosed C Q) (hK' : K' ∈ C) (hK'ss : K' ⊂ convexityHull C Q) :
    K' ∩ Q ∈ C := by
  rw [← hC.convexityHull_eq_self_iff]
  refine subset_antisymm ?_ (subset_convexityHull C (K' ∩ Q))
  have hsubK' : convexityHull C (K' ∩ Q) ⊆ K' := convexityHull_min inter_subset_left hK'
  have hsubQ : convexityHull C (K' ∩ Q) ⊆ Q :=
    hQ.2 inter_subset_right (hsubK'.trans_ssubset hK'ss)
  exact subset_inter hsubK' hsubQ

/-- A subset `P : Set α` is *pseudo-closed* in `C` if `P` is quasi-closed and inclusion-minimal
among quasi-closed sets sharing the closure `convexityHull C P`. -/
@[expose]
def IsPseudoClosed (C : Set (Set α)) (P : Set α) : Prop :=
  IsQuasiClosed C P ∧
    ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q → convexityHull C Q = convexityHull C P → Q ⊆ P → P ⊆ Q

/-- Definitional equality for `PaperLib.Set.IsPseudoClosed`. -/
theorem isPseudoClosed_def (C : Set (Set α)) (P : Set α) :
    IsPseudoClosed C P =
      (IsQuasiClosed C P ∧
        ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q →
          convexityHull C Q = convexityHull C P → Q ⊆ P → P ⊆ Q) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsPseudoClosed`. -/
@[grind =]
theorem isPseudoClosed_iff {P : Set α} :
    IsPseudoClosed C P ↔
      IsQuasiClosed C P ∧
        ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q →
          convexityHull C Q = convexityHull C P → Q ⊆ P → P ⊆ Q :=
  Iff.rfl

/-- Characterization of `PaperLib.Set.IsPseudoClosed` via `Minimal` among quasi-closed sets
sharing the same closure. -/
@[grind =]
theorem isPseudoClosed_iff_minimal {P : Set α} :
    IsPseudoClosed C P ↔
      Minimal (fun Q ↦ IsQuasiClosed C Q ∧ convexityHull C Q = convexityHull C P) P := by
  simp [IsPseudoClosed, Minimal]

/-- Every pseudo-closed set is quasi-closed. -/
theorem IsPseudoClosed.isQuasiClosed {P : Set α} (hP : IsPseudoClosed C P) : IsQuasiClosed C P :=
  hP.1

/-- A closed set `K ∈ C` is *essential* if `K = convexityHull C Q` for some quasi-closed set `Q`.
-/
@[expose]
def IsEssentialClosed (C : Set (Set α)) (K : Set α) : Prop :=
  K ∈ C ∧ ∃ Q, IsQuasiClosed C Q ∧ convexityHull C Q = K

/-- Definitional equality for `PaperLib.Set.IsEssentialClosed`. -/
theorem isEssentialClosed_def (C : Set (Set α)) (K : Set α) :
    IsEssentialClosed C K = (K ∈ C ∧ ∃ Q, IsQuasiClosed C Q ∧ convexityHull C Q = K) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsEssentialClosed`. -/
@[grind =]
theorem isEssentialClosed_iff {K : Set α} :
    IsEssentialClosed C K ↔ K ∈ C ∧ ∃ Q, IsQuasiClosed C Q ∧ convexityHull C Q = K :=
  Iff.rfl

/-- Every essential closed set belongs to `C`. -/
theorem IsEssentialClosed.mem {K : Set α} (hK : IsEssentialClosed C K) : K ∈ C :=
  hK.1

/-- Restriction of `convexityHull` to `{T ∈ C | T ⊆ K}` agrees with `convexityHull C` on all
subsets `A ⊆ K` when `C` is a closure system and `K ∈ C`. -/
theorem IsClosureSystem.convexityHull_sep_subset_eq (hC : IsClosureSystem C) {K A : Set α}
    (hK : K ∈ C) (hAK : A ⊆ K) :
    convexityHull {T ∈ C | T ⊆ K} A = convexityHull C A := by
  apply subset_antisymm
  · exact sInter_subset_of_mem ⟨⟨hC.convexityHull_mem A, convexityHull_min hAK hK⟩,
      subset_convexityHull C A⟩
  · exact sInter_subset_sInter fun T hT ↦ ⟨hT.1.1, hT.2⟩

/-- Restricting a closure system `C` to `{T ∈ C | T ⊆ K}` for `K ∈ C` preserves and reflects
quasi-closed subsets `Q ⊆ K`. -/
theorem IsClosureSystem.isQuasiClosed_sep_subset_iff (hC : IsClosureSystem C) {K Q : Set α}
    (hK : K ∈ C) (hQK : Q ⊆ K) :
    IsQuasiClosed {T ∈ C | T ⊆ K} Q ↔ IsQuasiClosed C Q := by
  have hMem : Q ∈ {T ∈ C | T ⊆ K} ↔ Q ∈ C := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQK⟩⟩
  refine ⟨fun ⟨hnot, hcl⟩ ↦ ⟨fun hQC ↦ hnot (hMem.mpr hQC), fun A hAQ hss ↦ ?_⟩,
    fun ⟨hnot, hcl⟩ ↦ ⟨fun hQC ↦ hnot (hMem.mp hQC), fun A hAQ hss ↦ ?_⟩⟩
  · rw [← hC.convexityHull_sep_subset_eq hK (hAQ.trans hQK)]
    apply hcl hAQ
    rwa [hC.convexityHull_sep_subset_eq hK (hAQ.trans hQK), hC.convexityHull_sep_subset_eq hK hQK]
  · rw [hC.convexityHull_sep_subset_eq hK (hAQ.trans hQK)]
    rw [hC.convexityHull_sep_subset_eq hK (hAQ.trans hQK),
      hC.convexityHull_sep_subset_eq hK hQK] at hss
    exact hcl hAQ hss

/-- Restricting a closure system `C` to `{T ∈ C | T ⊆ K}` for `K ∈ C` preserves and reflects
pseudo-closed subsets `P ⊆ K`. -/
theorem IsClosureSystem.isPseudoClosed_sep_subset_iff (hC : IsClosureSystem C) {K P : Set α}
    (hK : K ∈ C) (hPK : P ⊆ K) :
    IsPseudoClosed {T ∈ C | T ⊆ K} P ↔ IsPseudoClosed C P := by
  refine ⟨fun ⟨hQ, hmin⟩ ↦ ⟨(hC.isQuasiClosed_sep_subset_iff hK hPK).mp hQ,
      fun Q hQC hHull hQP ↦ hmin ((hC.isQuasiClosed_sep_subset_iff hK (hQP.trans hPK)).mpr hQC) ?_
        hQP⟩,
    fun ⟨hQ, hmin⟩ ↦ ⟨(hC.isQuasiClosed_sep_subset_iff hK hPK).mpr hQ,
      fun Q hQC hHull hQP ↦ hmin ((hC.isQuasiClosed_sep_subset_iff hK (hQP.trans hPK)).mp hQC) ?_
        hQP⟩⟩
  · rwa [hC.convexityHull_sep_subset_eq hK (hQP.trans hPK), hC.convexityHull_sep_subset_eq hK hPK]
  · rwa [hC.convexityHull_sep_subset_eq hK (hQP.trans hPK),
      hC.convexityHull_sep_subset_eq hK hPK] at hHull

/-- On a finite ground type `α`, every quasi-closed set `Q` contains a pseudo-closed subset `P ⊆ Q`
sharing the same closure `convexityHull C P = convexityHull C Q`. -/
theorem exists_isPseudoClosed_subset_of_isQuasiClosed [Finite α] {Q : Set α}
    (hQ : IsQuasiClosed C Q) :
    ∃ P, IsPseudoClosed C P ∧ P ⊆ Q ∧ convexityHull C P = convexityHull C Q := by
  let F : Set (Set α) := {R : Set α | IsQuasiClosed C R ∧ convexityHull C R = convexityHull C Q ∧
    R ⊆ Q}
  have hFne : F.Nonempty := ⟨Q, hQ, rfl, Subset.rfl⟩
  obtain ⟨P, ⟨hPQ, hHull, hPQsub⟩, hPmin⟩ := F.toFinite.exists_minimal hFne
  refine ⟨P, ⟨hPQ, fun R hRQ hRHull hRP ↦ ?_⟩, hPQsub, hHull⟩
  exact hPmin ⟨hRQ, hRHull.trans hHull, hRP.trans hPQsub⟩ hRP

/-- On a finite ground type `α`, a set `K` is an essential closed set of `C` if and only if `K ∈ C`
and `K = convexityHull C P` for some pseudo-closed set `P`. -/
theorem isEssentialClosed_iff_exists_isPseudoClosed [Finite α] {K : Set α} :
    IsEssentialClosed C K ↔ K ∈ C ∧ ∃ P, IsPseudoClosed C P ∧ convexityHull C P = K := by
  refine ⟨fun ⟨hKC, Q, hQ, hHull⟩ ↦ ⟨hKC, ?_⟩,
    fun ⟨hKC, P, hP, hHull⟩ ↦ ⟨hKC, P, hP.isQuasiClosed, hHull⟩⟩
  obtain ⟨P, hP, _, hPHull⟩ := exists_isPseudoClosed_subset_of_isQuasiClosed hQ
  exact ⟨P, hP, hPHull.trans hHull⟩

end QuasiAndPseudoClosed

/-! ### Saturation Operator and the Duquenne–Guigues Identity -/

section Saturation

variable {α : Type*} {C : Set (Set α)}

/-- One-step saturation operator `ψ_C(Y)`, adjoining to `Y` all closures `convexityHull C Z` of
subsets `Z ⊆ Y` whose closure is strictly contained in `convexityHull C Y`. -/
@[expose]
def saturationStep (C : Set (Set α)) (Y : Set α) : Set α :=
  Y ∪ ⋃₀ {T : Set α | ∃ Z ⊆ Y, convexityHull C Z ⊂ convexityHull C Y ∧ T = convexityHull C Z}

/-- Definitional equality for `PaperLib.Set.saturationStep`. -/
theorem saturationStep_def (C : Set (Set α)) (Y : Set α) :
    saturationStep C Y =
      Y ∪ ⋃₀ {T : Set α | ∃ Z ⊆ Y, convexityHull C Z ⊂ convexityHull C Y ∧
        T = convexityHull C Z} :=
  rfl

/-- Membership characterization for `PaperLib.Set.saturationStep`. -/
@[grind =]
theorem mem_saturationStep_iff {Y : Set α} {x : α} :
    x ∈ saturationStep C Y ↔
      x ∈ Y ∨ ∃ Z ⊆ Y, convexityHull C Z ⊂ convexityHull C Y ∧ x ∈ convexityHull C Z := by
  simp only [saturationStep, mem_union, mem_sUnion, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (hxY | ⟨T, ⟨Z, hZY, hss, rfl⟩, hxT⟩)
    · exact Or.inl hxY
    · exact Or.inr ⟨Z, hZY, hss, hxT⟩
  · rintro (hxY | ⟨Z, hZY, hss, hxZ⟩)
    · exact Or.inl hxY
    · exact Or.inr ⟨convexityHull C Z, ⟨Z, hZY, hss, rfl⟩, hxZ⟩

/-- Extensivity of `PaperLib.Set.saturationStep`: `Y ⊆ saturationStep C Y`. -/
theorem subset_saturationStep (C : Set (Set α)) (Y : Set α) : Y ⊆ saturationStep C Y :=
  subset_union_left

/-- Every single-step saturation `saturationStep C Y` is contained in `convexityHull C Y`. -/
theorem saturationStep_subset_convexityHull (C : Set (Set α)) (Y : Set α) :
    saturationStep C Y ⊆ convexityHull C Y := by
  refine union_subset (subset_convexityHull C Y) (sUnion_subset ?_)
  rintro T ⟨Z, _, hss, rfl⟩
  exact hss.subset

/-- Monotonicity of `PaperLib.Set.saturationStep` with respect to set inclusion. -/
@[gcongr]
theorem saturationStep_mono {Y₁ Y₂ : Set α} (hY : Y₁ ⊆ Y₂) :
    saturationStep C Y₁ ⊆ saturationStep C Y₂ := by
  intro x hx
  rw [mem_saturationStep_iff] at hx ⊢
  rcases hx with hxY₁ | ⟨Z, hZY₁, hss, hxZ⟩
  · exact Or.inl (hY hxY₁)
  · exact Or.inr ⟨Z, hZY₁.trans hY, hss.trans_subset (convexityHull_mono hY), hxZ⟩

/-- For any family `C : Set (Set α)`, `saturationStep C Y = Y` if and only if `Y ∈ C` or `Y` is
quasi-closed. -/
theorem saturationStep_eq_self_iff {Y : Set α} :
    saturationStep C Y = Y ↔ Y ∈ C ∨ IsQuasiClosed C Y := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ subset_antisymm ?_ (subset_saturationStep C Y)⟩
  · by_cases hYC : Y ∈ C
    · exact Or.inl hYC
    · refine Or.inr ⟨hYC, fun Z hZY hss x hxZ ↦ ?_⟩
      rw [← hEq, mem_saturationStep_iff]
      exact Or.inr ⟨Z, hZY, hss, hxZ⟩
  · intro x hx
    rw [mem_saturationStep_iff] at hx
    rcases hx with hxY | ⟨Z, hZY, hss, hxZ⟩
    · exact hxY
    · rcases h with hYC | hYQ
      · rw [← convexityHull_eq_self hYC]
        exact hss.subset hxZ
      · exact hYQ.2 hZY hss hxZ

/-- The *saturation* `σ_C(Y)` of `Y : Set α` with respect to `C`, defined as the union of all
positive iterates `(saturationStep C)^[k + 1] Y` for `k : ℕ`. -/
@[expose]
def saturation (C : Set (Set α)) (Y : Set α) : Set α :=
  ⋃ k : ℕ, (saturationStep C)^[k + 1] Y

/-- Definitional equality for `PaperLib.Set.saturation`. -/
theorem saturation_def (C : Set (Set α)) (Y : Set α) :
    saturation C Y = ⋃ k : ℕ, (saturationStep C)^[k + 1] Y :=
  rfl

/-- Membership characterization for `PaperLib.Set.saturation`. -/
@[grind =]
theorem mem_saturation_iff {Y : Set α} {x : α} :
    x ∈ saturation C Y ↔ ∃ k : ℕ, x ∈ (saturationStep C)^[k + 1] Y :=
  mem_iUnion

private lemma saturationStep_iterate_mono_nat (C : Set (Set α)) (Y : Set α) :
    Monotone fun k : ℕ ↦ (saturationStep C)^[k] Y :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact subset_saturationStep C ((saturationStep C)^[k] Y)

private lemma saturationStep_iterate_mono {k : ℕ} {Y₁ Y₂ : Set α} (hY : Y₁ ⊆ Y₂) :
    (saturationStep C)^[k] Y₁ ⊆ (saturationStep C)^[k] Y₂ := by
  induction k with
  | zero => exact hY
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact saturationStep_mono ih

/-- Extensivity of `PaperLib.Set.saturation`: `Y ⊆ saturation C Y`. -/
theorem subset_saturation (C : Set (Set α)) (Y : Set α) : Y ⊆ saturation C Y :=
  (subset_saturationStep C Y).trans (subset_iUnion (fun k : ℕ ↦ (saturationStep C)^[k + 1] Y) 0)

/-- In a closure system `C`, `saturation C Y ⊆ convexityHull C Y` for every `Y : Set α`. -/
theorem saturation_subset_convexityHull (hC : IsClosureSystem C) (Y : Set α) :
    saturation C Y ⊆ convexityHull C Y := by
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => exact saturationStep_subset_convexityHull C Y
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      saturationStep C ((saturationStep C)^[k + 1] Y)
        ⊆ convexityHull C ((saturationStep C)^[k + 1] Y) :=
          saturationStep_subset_convexityHull C _
      _ ⊆ convexityHull C (convexityHull C Y) := convexityHull_mono ih
      _ = convexityHull C Y := hC.convexityHull_idem Y

/-- In a closure system `C`, `saturation C Y` has the same closure as `Y`:
`convexityHull C (saturation C Y) = convexityHull C Y`. -/
theorem convexityHull_saturation (hC : IsClosureSystem C) (Y : Set α) :
    convexityHull C (saturation C Y) = convexityHull C Y := by
  apply subset_antisymm
  · calc
      convexityHull C (saturation C Y)
        ⊆ convexityHull C (convexityHull C Y) :=
          convexityHull_mono (saturation_subset_convexityHull hC Y)
      _ = convexityHull C Y := hC.convexityHull_idem Y
  · exact convexityHull_mono (subset_saturation C Y)

/-- Monotonicity of `PaperLib.Set.saturation` with respect to set inclusion. -/
@[gcongr]
theorem saturation_mono {Y₁ Y₂ : Set α} (hY : Y₁ ⊆ Y₂) :
    saturation C Y₁ ⊆ saturation C Y₂ :=
  iUnion_mono fun _ ↦ saturationStep_iterate_mono hY

/-- For any family `C : Set (Set α)`, `saturation C Y = Y` if and only if `Y ∈ C` or `Y` is
quasi-closed. -/
theorem saturation_eq_self_iff {Y : Set α} :
    saturation C Y = Y ↔ Y ∈ C ∨ IsQuasiClosed C Y := by
  rw [← saturationStep_eq_self_iff]
  refine ⟨fun hEq ↦ subset_antisymm ?_ (subset_saturationStep C Y), fun hStep ↦ ?_⟩
  · calc
      saturationStep C Y = (saturationStep C)^[0 + 1] Y := rfl
      _ ⊆ saturation C Y := subset_iUnion (fun k : ℕ ↦ (saturationStep C)^[k + 1] Y) 0
      _ = Y := hEq
  · have hIter : ∀ k : ℕ, (saturationStep C)^[k + 1] Y = Y := by
      intro k
      induction k with
      | zero => exact hStep
      | succ k ih => rw [Function.iterate_succ_apply', ih, hStep]
    rw [saturation_def]
    simp_rw [hIter]
    exact iUnion_const Y

/-- A subset `Q` is quasi-closed in `C` if and only if `Q ∉ C` and `saturation C Q = Q`. -/
theorem isQuasiClosed_iff_saturation {Q : Set α} :
    IsQuasiClosed C Q ↔ Q ∉ C ∧ saturation C Q = Q := by
  rw [saturation_eq_self_iff]
  exact ⟨fun hQ ↦ ⟨hQ.notMem, Or.inr hQ⟩,
    fun ⟨hnot, h⟩ ↦ h.resolve_left hnot⟩

/-- Fixed points of `PaperLib.Set.saturation` are closed under binary intersections. -/
theorem saturation_inter_eq_self {Y₁ Y₂ : Set α} (h₁ : saturation C Y₁ = Y₁)
    (h₂ : saturation C Y₂ = Y₂) :
    saturation C (Y₁ ∩ Y₂) = Y₁ ∩ Y₂ :=
  subset_antisymm
    (subset_inter ((saturation_mono inter_subset_left).trans h₁.subset)
      ((saturation_mono inter_subset_right).trans h₂.subset))
    (subset_saturation C (Y₁ ∩ Y₂))

/-- On a finite ground type `α`, `saturationStep C` fixes `saturation C Y`. -/
private lemma saturationStep_saturation_eq_self [Finite α] (C : Set (Set α)) (Y : Set α) :
    saturationStep C (saturation C Y) = saturation C Y := by
  let R : Set (Set α) := range fun k : ℕ ↦ (saturationStep C)^[k + 1] Y
  have hRne : R.Nonempty := ⟨(saturationStep C)^[1] Y, 0, rfl⟩
  obtain ⟨M, ⟨N, rfl⟩, hMmax⟩ := R.toFinite.exists_maximal hRne
  have hSatEq : saturation C Y = (saturationStep C)^[N + 1] Y := by
    refine subset_antisymm (iUnion_subset fun k ↦ ?_)
      (subset_iUnion (fun k : ℕ ↦ (saturationStep C)^[k + 1] Y) N)
    have hle1 : (saturationStep C)^[k + 1] Y ⊆ (saturationStep C)^[max k N + 1] Y :=
      saturationStep_iterate_mono_nat C Y (Nat.succ_le_succ (le_max_left k N))
    have hle2 : (saturationStep C)^[N + 1] Y ⊆ (saturationStep C)^[max k N + 1] Y :=
      saturationStep_iterate_mono_nat C Y (Nat.succ_le_succ (le_max_right k N))
    exact hle1.trans (hMmax ⟨max k N, rfl⟩ hle2)
  rw [hSatEq]
  apply subset_antisymm ?_ (subset_saturationStep C _)
  rw [← Function.iterate_succ_apply' (saturationStep C) (N + 1) Y]
  exact hMmax ⟨N + 1, rfl⟩
    (saturationStep_iterate_mono_nat C Y (Nat.le_succ (N + 1)))

/-- Idempotence of `PaperLib.Set.saturation` on a finite ground type `α`. -/
theorem saturation_idem [Finite α] (C : Set (Set α)) (Y : Set α) :
    saturation C (saturation C Y) = saturation C Y := by
  rw [saturation_eq_self_iff, ← saturationStep_eq_self_iff]
  exact saturationStep_saturation_eq_self C Y

/-- In a closure system `C`, the family `{Y | Y ∈ C ∨ IsQuasiClosed C Y}` of closed and
quasi-closed sets is itself a closure system. -/
theorem IsClosureSystem.isClosureSystem_closeds_saturation (hC : IsClosureSystem C) :
    IsClosureSystem {Y : Set α | Y ∈ C ∨ IsQuasiClosed C Y} := by
  refine ⟨Or.inl hC.univ_mem, fun D hDC ↦ ?_⟩
  rw [mem_ofPred_eq, ← saturation_eq_self_iff]
  refine subset_antisymm (fun x hx Y hYD ↦ ?_) (subset_saturation C (⋂₀ D))
  have hYsat : saturation C Y = Y := saturation_eq_self_iff.mpr (hDC hYD)
  exact hYsat ▸ saturation_mono (sInter_subset_of_mem hYD) hx

/-- On a finite ground type `α`, the hull operator of `{Z | Z ∈ C ∨ IsQuasiClosed C Z}` coincides
with `PaperLib.Set.saturation C`. -/
theorem convexityHull_closeds_saturation_eq [Finite α] (C : Set (Set α)) (Y : Set α) :
    convexityHull {Z : Set α | Z ∈ C ∨ IsQuasiClosed C Z} Y = saturation C Y := by
  apply subset_antisymm
  · exact sInter_subset_of_mem
      ⟨saturation_eq_self_iff.mp (saturation_idem C Y), subset_saturation C Y⟩
  · intro x hx Z ⟨hZ, hYZ⟩
    have hZsat : saturation C Z = Z := saturation_eq_self_iff.mpr hZ
    exact hZsat ▸ saturation_mono hYZ hx

/-- On a finite ground type `α`, the saturation operator of a closure system `C` forms a bundled
`ClosureOperator (Set α)` whose closed sets are `C ∪ {Q | IsQuasiClosed C Q}`. -/
@[expose]
def IsClosureSystem.saturationClosureOperator [Finite α] (hC : IsClosureSystem C) :
    ClosureOperator (Set α) :=
  ClosureOperator.ofPred (saturation C) (fun Y ↦ Y ∈ C ∨ IsQuasiClosed C Y)
    (subset_saturation C)
    (fun Y ↦ saturation_eq_self_iff.mp (saturation_idem C Y))
    (fun X Y hXY hY ↦ by
      have hClosed :
          hC.isClosureSystem_closeds_saturation.closureOperator X ⊆ Y :=
        hC.isClosureSystem_closeds_saturation.closureOperator.closure_min hXY hY
      rwa [IsClosureSystem.coe_closureOperator, convexityHull_closeds_saturation_eq] at hClosed)

@[simp]
theorem IsClosureSystem.coe_saturationClosureOperator [Finite α] (hC : IsClosureSystem C) :
    ⇑hC.saturationClosureOperator = saturation C :=
  rfl

@[simp]
theorem IsClosureSystem.isClosed_saturationClosureOperator_iff [Finite α] (hC : IsClosureSystem C)
    {Y : Set α} :
    hC.saturationClosureOperator.IsClosed Y ↔ Y ∈ C ∨ IsQuasiClosed C Y :=
  Iff.rfl

/-- **Duquenne–Guigues saturation identity** (Guigues–Duquenne, 1986): on a finite ground type `α`,
if `P` is pseudo-closed in a closure system `C` and `A ⊆ P` has the same closure as `P`, then
`saturation C A = P`. -/
theorem IsPseudoClosed.saturation_eq_of_subset_of_convexityHull_eq [Finite α]
    {P A : Set α} (hP : IsPseudoClosed C P) (hC : IsClosureSystem C) (hAP : A ⊆ P)
    (hHull : convexityHull C A = convexityHull C P) :
    saturation C A = P := by
  have hPfix : saturation C P = P :=
    (isQuasiClosed_iff_saturation.mp hP.isQuasiClosed).2
  have hSub : saturation C A ⊆ P := (saturation_mono hAP).trans hPfix.subset
  have hSatHull : convexityHull C (saturation C A) = convexityHull C P :=
    (convexityHull_saturation hC A).trans hHull
  have hSatNotMem : saturation C A ∉ C := by
    intro hMem
    have hEqHull : saturation C A = convexityHull C P := by
      rw [← hSatHull, convexityHull_eq_self hMem]
    have hPeq : convexityHull C P = P :=
      subset_antisymm (hEqHull ▸ hSub) (subset_convexityHull C P)
    exact hP.isQuasiClosed.notMem ((hC.convexityHull_eq_self_iff).mp hPeq)
  have hSatQC : IsQuasiClosed C (saturation C A) :=
    isQuasiClosed_iff_saturation.mpr ⟨hSatNotMem, saturation_idem C A⟩
  exact subset_antisymm hSub (hP.2 hSatQC hSatHull hSub)

/-- Two pseudo-closed sets in a finite closure system sharing the same closure and a common
spanning subset are equal. -/
theorem IsPseudoClosed.eq_of_exists_spanning_subset [Finite α] {P₁ P₂ : Set α}
    (hP₁ : IsPseudoClosed C P₁) (hC : IsClosureSystem C) (hP₂ : IsPseudoClosed C P₂)
    (hHull : convexityHull C P₁ = convexityHull C P₂)
    (hA : ∃ A, A ⊆ P₁ ∧ A ⊆ P₂ ∧ IsSpanningSet C (convexityHull C P₁) A) :
    P₁ = P₂ := by
  obtain ⟨A, hA₁, hA₂, hsp⟩ := hA
  rw [isSpanningSet_iff] at hsp
  have hsat₁ : saturation C A = P₁ :=
    hP₁.saturation_eq_of_subset_of_convexityHull_eq hC hA₁ hsp
  have hsat₂ : saturation C A = P₂ :=
    hP₂.saturation_eq_of_subset_of_convexityHull_eq hC hA₂ (hsp.trans hHull)
  exact hsat₁.symm.trans hsat₂

/-- In a finite convex geometry `C`, for every essential closed set `K`, the set
`saturation C (closureExt C K)` is pseudo-closed with closure `K`. -/
theorem IsConvexGeometryFamily.isPseudoClosed_saturation_closureExt [Finite α]
    (hCG : IsConvexGeometryFamily C) {K : Set α} (hK : IsEssentialClosed C K) :
    IsPseudoClosed C (saturation C (closureExt C K)) ∧
      convexityHull C (saturation C (closureExt C K)) = K := by
  obtain ⟨hKC, P, hP, hPHull⟩ := isEssentialClosed_iff_exists_isPseudoClosed.mp hK
  have hExtSub : closureExt C K ⊆ P :=
    closureExt_subset_of_isSpanningSet (IsConvexGeometryFamily.isClosureSystem hCG) hKC hPHull
  have hExtHull : convexityHull C (closureExt C K) = K := by
    rw [closureExt_eq_convexityExt_of_mem (IsConvexGeometryFamily.isClosureSystem hCG) hKC]
    exact hCG.convexityHull_convexityExt hKC
  have hSatEq : saturation C (closureExt C K) = P :=
    hP.saturation_eq_of_subset_of_convexityHull_eq
      (IsConvexGeometryFamily.isClosureSystem hCG) hExtSub (hExtHull.trans hPHull.symm)
  exact ⟨hSatEq ▸ hP, hSatEq.symm ▸ hPHull⟩

/-- In a finite convex geometry `C`, every pseudo-closed set `P` with closure `K ∈ C` equals
`saturation C (closureExt C K)`. -/
theorem IsConvexGeometryFamily.eq_saturation_closureExt_of_isPseudoClosed [Finite α]
    (hCG : IsConvexGeometryFamily C) {K P : Set α} (hKC : K ∈ C) (hP : IsPseudoClosed C P)
    (hPHull : convexityHull C P = K) :
    P = saturation C (closureExt C K) := by
  have hExtSub : closureExt C K ⊆ P :=
    closureExt_subset_of_isSpanningSet (IsConvexGeometryFamily.isClosureSystem hCG) hKC hPHull
  have hExtHull : convexityHull C (closureExt C K) = K := by
    rw [closureExt_eq_convexityExt_of_mem (IsConvexGeometryFamily.isClosureSystem hCG) hKC]
    exact hCG.convexityHull_convexityExt hKC
  exact (hP.saturation_eq_of_subset_of_convexityHull_eq
    (IsConvexGeometryFamily.isClosureSystem hCG) hExtSub (hExtHull.trans hPHull.symm)).symm

/-- **Uniqueness of pseudo-closed sets in finite convex geometries**: for every essential closed
set `K` of a convex geometry `C` on a finite type `α`, there exists a unique pseudo-closed set `P`
with `convexityHull C P = K` (namely `saturation C (closureExt C K)`). -/
theorem IsConvexGeometryFamily.existsUnique_isPseudoClosed_of_isEssentialClosed [Finite α]
    (hCG : IsConvexGeometryFamily C) {K : Set α} (hK : IsEssentialClosed C K) :
    ∃! P, IsPseudoClosed C P ∧ convexityHull C P = K :=
  ⟨saturation C (closureExt C K),
    IsConvexGeometryFamily.isPseudoClosed_saturation_closureExt hCG hK,
    fun _ ⟨hP, hPHull⟩ ↦
      IsConvexGeometryFamily.eq_saturation_closureExt_of_isPseudoClosed hCG hK.mem hP hPHull⟩

end Saturation

/-! ### Concrete Benchmark Witnesses on `Fin 3` -/

section Witnesses

/-- The closure system `{{0}, {0, 1}, Set.univ}` on `Fin 3`, witnessing a closure system whose
empty set is not closed (`∅ ∉ nonEmptyClosureFin3`). -/
@[expose]
def nonEmptyClosureFin3 : Set (Set (Fin 3)) :=
  {{0}, {0, 1}, Set.univ}

/-- Definitional equality for `PaperLib.Set.nonEmptyClosureFin3`. -/
theorem nonEmptyClosureFin3_def :
    nonEmptyClosureFin3 = {{0}, {0, 1}, Set.univ} :=
  rfl

@[simp, grind =]
theorem mem_nonEmptyClosureFin3_iff {S : Set (Fin 3)} :
    S ∈ nonEmptyClosureFin3 ↔ S = {0} ∨ S = {0, 1} ∨ S = Set.univ :=
  Iff.rfl

/-- `nonEmptyClosureFin3` is a closure system on `Fin 3`. -/
theorem isClosureSystem_nonEmptyClosureFin3 : IsClosureSystem nonEmptyClosureFin3 := by
  refine isClosureSystem_of_finite (Or.inr (Or.inr rfl)) fun S T hS hT ↦ ?_
  have hsub : S ⊆ T ∨ T ⊆ S := by
    rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
    all_goals
      first
      | exact Or.inl (subset_univ _)
      | exact Or.inr (subset_univ _)
      | exact Or.inl Subset.rfl
      | solve | (left; intro x hx; fin_cases x <;> simp_all)
      | solve | (right; intro x hx; fin_cases x <;> simp_all)
  rcases hsub with h | h
  · rwa [inter_eq_self_of_subset_left h]
  · rwa [inter_eq_self_of_subset_right h]

/-- `nonEmptyClosureFin3` is not an abstract convexity family because `∅ ∉ nonEmptyClosureFin3`. -/
theorem not_isConvexityFamily_nonEmptyClosureFin3 : ¬ IsConvexityFamily nonEmptyClosureFin3 := by
  intro hCF
  have hemp := hCF.empty_mem
  rw [mem_nonEmptyClosureFin3_iff] at hemp
  rcases hemp with h | h | h <;> exact absurd (Set.ext_iff.mp h 0) (by simp)

/-- In `nonEmptyClosureFin3`, the empty set `∅` is pseudo-closed (with closure `{0}`). -/
theorem isPseudoClosed_nonEmptyClosureFin3_empty : IsPseudoClosed nonEmptyClosureFin3 ∅ := by
  refine ⟨⟨?_, fun A hA hss ↦ ?_⟩, fun Q _ _ _ ↦ empty_subset Q⟩
  · intro hemp
    rw [mem_nonEmptyClosureFin3_iff] at hemp
    rcases hemp with h | h | h <;> exact absurd (Set.ext_iff.mp h 0) (by simp)
  · rw [subset_empty_iff.mp hA] at hss
    exact (hss.ne rfl).elim

/-- In `chainConvexityFin3`, `∅` is closed but not essential. -/
theorem not_isEssentialClosed_chainConvexityFin3_empty :
    ¬ IsEssentialClosed chainConvexityFin3 ∅ := by
  rintro ⟨_, Q, hQ, hHull⟩
  have hQe : Q = ∅ := subset_empty_iff.mp (hHull ▸ subset_convexityHull chainConvexityFin3 Q)
  exact hQ.notMem (hQe ▸ Or.inl rfl)

/-- In `chainConvexityFin3`, `{0}` is closed but not essential. -/
theorem not_isEssentialClosed_chainConvexityFin3_zero :
    ¬ IsEssentialClosed chainConvexityFin3 {0} := by
  rintro ⟨_, Q, hQ, hHull⟩
  have hQsub : Q ⊆ {0} := hHull ▸ subset_convexityHull chainConvexityFin3 Q
  by_cases h0 : (0 : Fin 3) ∈ Q
  · exact hQ.notMem ((subset_antisymm hQsub (singleton_subset_iff.mpr h0)) ▸ Or.inr (Or.inl rfl))
  · have hEq : Q = ∅ := subset_empty_iff.mp fun x hx ↦ h0 ((mem_singleton_iff.mp (hQsub hx)) ▸ hx)
    exact hQ.notMem (hEq ▸ Or.inl rfl)

private lemma notMem_chainConvexityFin3_of_mem_two {S : Set (Fin 3)} (h2 : (2 : Fin 3) ∈ S)
    (hne : S ≠ Set.univ) : S ∉ chainConvexityFin3 := by
  rw [mem_chainConvexityFin3_iff]
  rintro (rfl | rfl | rfl | rfl)
  · simp at h2
  · simp at h2
  · simp at h2
  · exact hne rfl

private lemma convexityHull_chainConvexityFin3_eq_univ_of_mem_two (S : Set (Fin 3))
    (h2 : (2 : Fin 3) ∈ S) : convexityHull chainConvexityFin3 S = Set.univ :=
  eq_univ_of_subset (convexityHull_mono (singleton_subset_iff.mpr h2))
    convexityHull_chainConvexityFin3_two

private lemma subset_singleton_eq_or_empty {x : Fin 3} {A : Set (Fin 3)} (hA : A ⊆ {x}) :
    A = {x} ∨ A = ∅ := by
  by_cases hx : x ∈ A
  · exact Or.inl (subset_antisymm hA (singleton_subset_iff.mpr hx))
  · exact Or.inr (subset_empty_iff.mp fun y hy ↦ hx ((mem_singleton_iff.mp (hA hy)) ▸ hy))

/-- `{1}` is quasi-closed in `chainConvexityFin3`. -/
theorem isQuasiClosed_chainConvexityFin3_one : IsQuasiClosed chainConvexityFin3 {1} := by
  refine ⟨?_, fun A hA hss ↦ ?_⟩
  · rw [mem_chainConvexityFin3_iff]
    rintro (h | h | h | h)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
  · rcases subset_singleton_eq_or_empty hA with rfl | rfl
    · exact (hss.ne rfl).elim
    · rw [convexityHull_empty isConvexityFamily_chainConvexityFin3.empty_mem]
      exact empty_subset {1}

/-- `{0, 1}` is an essential closed set of `chainConvexityFin3`. -/
theorem isEssentialClosed_chainConvexityFin3_zero_one :
    IsEssentialClosed chainConvexityFin3 {0, 1} :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), {1}, isQuasiClosed_chainConvexityFin3_one,
    convexityHull_chainConvexityFin3_one⟩

/-- `{2}` is the unique pseudo-closed set of `chainConvexityFin3` with closure `Set.univ`. -/
theorem isPseudoClosed_chainConvexityFin3_two : IsPseudoClosed chainConvexityFin3 {2} := by
  refine ⟨⟨notMem_chainConvexityFin3_of_mem_two (mem_singleton 2)
    (fun h ↦ absurd (Set.ext_iff.mp h 0) (by simp)), fun A hA hss ↦ ?_⟩, fun Q _ hHull _ ↦ ?_⟩
  · rcases subset_singleton_eq_or_empty hA with rfl | rfl
    · exact (hss.ne rfl).elim
    · rw [convexityHull_empty isConvexityFamily_chainConvexityFin3.empty_mem]
      exact empty_subset {2}
  · rw [convexityHull_chainConvexityFin3_two] at hHull
    have hsub := closureExt_subset_of_isSpanningSet
      (IsConvexGeometryFamily.isClosureSystem isConvexGeometryFamily_chainConvexityFin3)
      isConvexityFamily_chainConvexityFin3.univ_mem hHull
    rwa [closureExt_eq_convexityExt_of_mem
        (IsConvexGeometryFamily.isClosureSystem isConvexGeometryFamily_chainConvexityFin3)
        isConvexityFamily_chainConvexityFin3.univ_mem,
      convexityExt_chainConvexityFin3_univ] at hsub

/-- `Set.univ` is an essential closed set of `chainConvexityFin3`. -/
theorem isEssentialClosed_chainConvexityFin3_univ :
    IsEssentialClosed chainConvexityFin3 Set.univ :=
  ⟨isConvexityFamily_chainConvexityFin3.univ_mem, {2},
    isPseudoClosed_chainConvexityFin3_two.isQuasiClosed, convexityHull_chainConvexityFin3_two⟩

/-- `{0, 2}` is quasi-closed in `chainConvexityFin3` (with closure `Set.univ`). -/
theorem isQuasiClosed_chainConvexityFin3_zero_two : IsQuasiClosed chainConvexityFin3 {0, 2} := by
  have h2mem : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := Or.inr (mem_singleton 2)
  refine ⟨notMem_chainConvexityFin3_of_mem_two h2mem
    (fun h ↦ absurd (Set.ext_iff.mp h 1) (by simp)), fun A hA hss ↦ ?_⟩
  rw [convexityHull_chainConvexityFin3_eq_univ_of_mem_two {0, 2} h2mem] at hss
  by_cases h2 : (2 : Fin 3) ∈ A
  · rw [convexityHull_chainConvexityFin3_eq_univ_of_mem_two A h2] at hss
    exact (hss.ne rfl).elim
  · have hA0 : A ⊆ {0} := fun x hx ↦ (hA hx).elim mem_singleton_iff.mpr
      fun hx2 ↦ (h2 (mem_singleton_iff.mp hx2 ▸ hx)).elim
    exact (convexityHull_mono hA0).trans <| by
      rw [convexityHull_chainConvexityFin3_zero]
      exact singleton_subset_iff.mpr (Or.inl rfl)

/-- `{0, 2}` is quasi-closed in `chainConvexityFin3` yet *not* pseudo-closed, strictly separating
`IsQuasiClosed` from `IsPseudoClosed`. -/
theorem not_isPseudoClosed_chainConvexityFin3_zero_two :
    ¬ IsPseudoClosed chainConvexityFin3 {0, 2} := by
  intro hP
  have hHull : convexityHull chainConvexityFin3 {2} = convexityHull chainConvexityFin3 {0, 2} :=
    convexityHull_chainConvexityFin3_two.trans
      (convexityHull_chainConvexityFin3_eq_univ_of_mem_two {0, 2} (Or.inr (mem_singleton 2))).symm
  have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) :=
    hP.2 isPseudoClosed_chainConvexityFin3_two.isQuasiClosed hHull
      (singleton_subset_iff.mpr (Or.inr (mem_singleton 2))) (Or.inl rfl)
  simp at h0

/-- `{1, 2}` spans `Set.univ` in `chainConvexityFin3` but is not quasi-closed. -/
theorem not_isQuasiClosed_chainConvexityFin3_one_two :
    ¬ IsQuasiClosed chainConvexityFin3 {1, 2} := by
  intro hQ
  have hss : convexityHull chainConvexityFin3 {1} ⊂ convexityHull chainConvexityFin3 {1, 2} := by
    rw [convexityHull_chainConvexityFin3_one,
      convexityHull_chainConvexityFin3_eq_univ_of_mem_two {1, 2} (Or.inr (mem_singleton 2))]
    exact ssubset_univ_iff.mpr fun h ↦ absurd (Set.ext_iff.mp h 2) (by simp)
  have hsub := hQ.2 (singleton_subset_iff.mpr (Or.inl rfl)) hss
  rw [convexityHull_chainConvexityFin3_one] at hsub
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub (Or.inl rfl)
  simp at h0

/-- The saturation of `{1, 2}` in `chainConvexityFin3` is `Set.univ`. -/
theorem saturation_chainConvexityFin3_one_two :
    saturation chainConvexityFin3 {1, 2} = Set.univ := by
  apply subset_antisymm (subset_univ _)
  have hStep : saturationStep chainConvexityFin3 {1, 2} = Set.univ := by
    ext x
    simp only [mem_univ, iff_true, mem_saturationStep_iff]
    fin_cases x
    · refine Or.inr ⟨{1}, singleton_subset_iff.mpr (Or.inl rfl), ?_,
        convexityHull_chainConvexityFin3_one ▸ Or.inl rfl⟩
      rw [convexityHull_chainConvexityFin3_one,
        convexityHull_chainConvexityFin3_eq_univ_of_mem_two {1, 2} (Or.inr (mem_singleton 2))]
      exact ssubset_univ_iff.mpr fun h ↦ absurd (Set.ext_iff.mp h 2) (by simp)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (mem_singleton 2))
  exact hStep ▸ subset_iUnion (fun k : ℕ ↦ (saturationStep chainConvexityFin3)^[k + 1] {1, 2}) 0

private lemma isPseudoClosed_pair_two_nonAntiExchange {a : Fin 3} (ha2 : a ≠ 2) :
    IsPseudoClosed nonAntiExchangeConvexityFin3 {a, 2} := by
  have hNotMem : ({a, 2} : Set (Fin 3)) ∉ nonAntiExchangeConvexityFin3 := by
    rw [mem_nonAntiExchangeConvexityFin3_iff]
    fin_cases a
    · dsimp
      rintro (h | h | h | h | h | h)
      · exact absurd (Set.ext_iff.mp h 0) (by simp)
      · exact absurd (Set.ext_iff.mp h 2) (by simp)
      · exact absurd (Set.ext_iff.mp h 0) (by simp)
      · exact absurd (Set.ext_iff.mp h 0) (by simp)
      · exact absurd (Set.ext_iff.mp h 2) (by simp)
      · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · dsimp
      rintro (h | h | h | h | h | h)
      · exact absurd (Set.ext_iff.mp h 1) (by simp)
      · exact absurd (Set.ext_iff.mp h 1) (by simp)
      · exact absurd (Set.ext_iff.mp h 2) (by simp)
      · exact absurd (Set.ext_iff.mp h 1) (by simp)
      · exact absurd (Set.ext_iff.mp h 2) (by simp)
      · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact (ha2 rfl).elim
  have hHullUniv : convexityHull nonAntiExchangeConvexityFin3 {a, 2} = Set.univ := by
    refine subset_antisymm (subset_univ _) fun x _ ↦ mem_convexityHull_iff.mpr fun T hT hsub ↦ ?_
    have haT : a ∈ T := hsub (Or.inl rfl)
    have h2T : (2 : Fin 3) ∈ T := hsub (Or.inr (mem_singleton 2))
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at h2T
    · simp at h2T
    · simp at h2T
    · simp [ha2] at haT
    · simp at h2T
    · exact mem_univ x
  have hProperClosed : ∀ ⦃B : Set (Fin 3)⦄, B ⊆ {a, 2} → B ≠ {a, 2} →
      B ∈ nonAntiExchangeConvexityFin3 := by
    intro B hB hne
    by_cases haB : a ∈ B
    · by_cases h2B : (2 : Fin 3) ∈ B
      · exact (hne (subset_antisymm hB fun x hx ↦
          hx.elim (fun hxa ↦ hxa ▸ haB) (fun hx2 ↦ (mem_singleton_iff.mp hx2) ▸ h2B))).elim
      · have hEq : B = {a} := subset_antisymm
          (fun x hx ↦ (hB hx).elim mem_singleton_iff.mpr
            fun hx2 ↦ (h2B ((mem_singleton_iff.mp hx2) ▸ hx)).elim)
          (singleton_subset_iff.mpr haB)
        rw [hEq]; fin_cases a <;> simp at ha2 ⊢
    · by_cases h2B : (2 : Fin 3) ∈ B
      · have hEq : B = {2} := subset_antisymm
          (fun x hx ↦ (hB hx).elim (fun hxa ↦ (haB (hxa ▸ hx)).elim) id)
          (singleton_subset_iff.mpr h2B)
        rw [hEq]; simp
      · have hEq : B = ∅ := subset_empty_iff.mp fun x hx ↦
          (hB hx).elim (fun hxa ↦ haB (hxa ▸ hx)) (fun hx2 ↦ h2B ((mem_singleton_iff.mp hx2) ▸ hx))
        rw [hEq]; simp
  refine ⟨⟨hNotMem, fun A hA hss ↦ ?_⟩, fun Q _ hQHull hQA ↦ ?_⟩
  · by_cases hEq : A = {a, 2}
    · exact (hss.ne (congrArg _ hEq)).elim
    · rw [convexityHull_eq_self (hProperClosed hA hEq)]
      exact hA
  · by_contra hNotSub
    have hQC : Q ∈ nonAntiExchangeConvexityFin3 :=
      hProperClosed hQA (fun hEq ↦ hNotSub (hEq ▸ Subset.rfl))
    rw [convexityHull_eq_self hQC, hHullUniv] at hQHull
    have hsubU : (Set.univ : Set (Fin 3)) ⊆ {a, 2} := hQHull ▸ hQA
    fin_cases a
    · exact absurd (hsubU (mem_univ 1)) (by simp)
    · exact absurd (hsubU (mem_univ 0)) (by simp)
    · exact ha2 rfl

/-- In `nonAntiExchangeConvexityFin3` (a closure system on `Fin 3` that is not a convex geometry),
`{0, 2}` is pseudo-closed with closure `Set.univ`. -/
theorem isPseudoClosed_nonAntiExchangeConvexityFin3_zero_two :
    IsPseudoClosed nonAntiExchangeConvexityFin3 {0, 2} :=
  isPseudoClosed_pair_two_nonAntiExchange (by decide)

/-- In `nonAntiExchangeConvexityFin3`, `{1, 2}` is a second, distinct pseudo-closed set with
closure `Set.univ`, showing that uniqueness of pseudo-closed sets per essential closed set fails
without the convex-geometry hypothesis. -/
theorem isPseudoClosed_nonAntiExchangeConvexityFin3_one_two :
    IsPseudoClosed nonAntiExchangeConvexityFin3 {1, 2} :=
  isPseudoClosed_pair_two_nonAntiExchange (by decide)

end Witnesses

end PaperLib.Set
