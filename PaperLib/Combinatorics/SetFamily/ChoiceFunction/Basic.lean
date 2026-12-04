module

public import PaperLib.Combinatorics.SetFamily.ViolatorSpace.Basic
public import PaperLib.Order.Extension.PreferenceContour

import Mathlib.Data.Finset.Max
import Mathlib.Order.Extension.Linear

/-!
# Plott Choice Functions, Co-Violators, and Revealed Preference

This module develops finite Plott path-independent choice functions (Plott, 1973), hereditary
choice operators, the null choice kernel, union and pullback combinators, maximal-element and
top-$k$ choice functions, weak-order and linear-order rationality, and Blair's revealed preference
relation directly on canonical `Finset α` carriers, reusing `PaperLib.Finset.IsContractingOp`,
`PaperLib.Finset.HasOutcast`, `PaperLib.Finset.IsCoViolatorOp`, `Order.IsPreferenceRel`, and
`Order.StrictPart`.

Given a ground set `E : Finset α` and an operator `f : Finset α → Finset α`:
- `PaperLib.Finset.IsPlottChoice E f` models a Plott choice function satisfying contracting
  containment `f X ⊆ X` for `X ⊆ E` and path independence `f (A ∪ B) = f (f A ∪ B)` for
  `A, B ⊆ E`.
- `PaperLib.Finset.IsHereditaryOp E f` models the hereditary (Chernoff / Sen `α`) property
  `f B ∩ A ⊆ f A` whenever `A ⊆ B ⊆ E`, establishing the exact equivalence
  `IsPlottChoice E f ↔ IsCoViolatorOp E f ∧ IsHereditaryOp E f`.
- `PaperLib.Finset.IsNonemptyChoiceOp E f`, `PaperLib.Finset.IsNullChoiceSet E f N`, and
  `PaperLib.Finset.nullChoiceKernel E f` characterize the largest null choice subset of `E` and show
  that restricting a Plott choice function to `E \ nullChoiceKernel E f` restores nonemptiness on
  all nonempty menus.
- `PaperLib.Finset.unionChoice`, `PaperLib.Finset.biUnionChoice`, and
  `PaperLib.Finset.pullbackChoice` construct Plott choice functions from unions and preimages.
- `PaperLib.Finset.maximalChoice r`, `PaperLib.Finset.topKChoice b`,
  `PaperLib.Finset.IsWeakOrderChoice`, and `PaperLib.Finset.IsLinearChoice` instantiate canonical
  choice rules from preorders, linear orders, and weak orders, and `PaperLib.Finset.blairLe`
  establishes Blair's transitive comparison relation
  `f (A ∪ B) ⊆ B` with explicit separation witnesses on `Fin 3`.

## Main definitions

- `PaperLib.Finset.IsPlottChoice`, `PaperLib.Finset.IsHereditaryOp`: Plott path-independent choice
  functions and hereditary (Chernoff / Sen `α`) operators.
- `PaperLib.Finset.IsNonemptyChoiceOp`, `PaperLib.Finset.IsNullChoiceSet`,
  `PaperLib.Finset.nullChoiceKernel`: nonemptiness on nonempty menus, null choice sets, and the
  null choice kernel.
- `PaperLib.Finset.unionChoice`, `PaperLib.Finset.biUnionChoice`, `PaperLib.Finset.pullbackChoice`:
  finite union and pullback choice combinators.
- `PaperLib.Finset.maximalChoice`, `PaperLib.Finset.topKChoice`,
  `PaperLib.Finset.IsWeakOrderChoice`, `PaperLib.Finset.IsLinearChoice`, `PaperLib.Finset.blairLe`:
  maximal-element and top-$k$ choice operators, order rationalizability, and Blair's revealed
  preference relation.

## Main results

- `PaperLib.Finset.isPlottChoice_iff_isCoViolatorOp_and_isHereditaryOp`: equivalence between Plott
  choice functions and hereditary co-violator operators.
- `PaperLib.Finset.IsPlottChoice.isNonemptyChoiceOp_sdiff_nullChoiceKernel`: nonemptiness after
  removing the null choice kernel.
- `PaperLib.Finset.IsPlottChoice.union`, `PaperLib.Finset.IsPlottChoice.biUnion`,
  `PaperLib.Finset.IsPlottChoice.pullback`: closure of Plott choice functions under unions and
  pullbacks.
- `PaperLib.Finset.isPlottChoice_maximalChoice_of_isPreorder`,
  `PaperLib.Finset.isPlottChoice_topKChoice`: Plott property for preorder maximal-element and
  top-$k$ choice operators.
- `PaperLib.Finset.IsPlottChoice.blairLe_trans`,
  `PaperLib.Finset.blairLe_maximalChoice_of_isPreferenceRel`: transitivity and preference
  compatibility of Blair's revealed preference relation.

## References

- C. R. Plott, *Path independence, rationality, and social choice*, Econometrica **41** (1973),
  1075–1091, `doi:10.2307/1914037`.
- D. H. Blair, *Path-independent social choice functions: A further result*, Econometrica **43**
  (1975), 173–174, `doi:10.2307/1913423`.
- G. A. Koshevoy, *Choice functions and abstract convex geometries*, Math. Soc. Sci. **38** (1999),
  35–44, `doi:10.1016/s0165-4896(98)00044-4`.
- V. I. Danilov and G. A. Koshevoy, *Mathematics of Plott choice functions*, Math. Soc. Sci. **49**
  (2005), 245–272, `doi:10.1016/j.mathsocsci.2004.09.001`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

variable {α β ι : Type*}

/-! ### Plott Choice Functions and Hereditary Operators -/

section PlottAndHereditary

variable [DecidableEq α]

/-- An operator `f : Finset α → Finset α` is a *Plott choice function* on `E : Finset α`
(Plott, 1973) if it is contracting on `E` (`f X ⊆ X` for `X ⊆ E`) and satisfies path
independence `f (A ∪ B) = f (f A ∪ B)` for all `A, B ⊆ E`. -/
def IsPlottChoice (E : Finset α) (f : Finset α → Finset α) : Prop :=
  IsContractingOp E f ∧ ∀ ⦃A B : Finset α⦄, A ⊆ E → B ⊆ E → f (A ∪ B) = f (f A ∪ B)

/-- Definitional equality for `PaperLib.Finset.IsPlottChoice`. -/
theorem isPlottChoice_def (E : Finset α) (f : Finset α → Finset α) :
    IsPlottChoice E f =
      (IsContractingOp E f ∧ ∀ ⦃A B : Finset α⦄, A ⊆ E → B ⊆ E → f (A ∪ B) = f (f A ∪ B)) := by
  rfl

/-- Characterization of `PaperLib.Finset.IsPlottChoice` via contracting containment and path
independence. -/
@[grind =]
theorem isPlottChoice_iff {E : Finset α} {f : Finset α → Finset α} :
    IsPlottChoice E f ↔
      (∀ ⦃X : Finset α⦄, X ⊆ E → f X ⊆ X) ∧
        ∀ ⦃A B : Finset α⦄, A ⊆ E → B ⊆ E → f (A ∪ B) = f (f A ∪ B) := by
  rfl

/-- An operator `f : Finset α → Finset α` is *hereditary* on `E : Finset α` (Sen's property `α` /
Chernoff condition) if `f B ∩ A ⊆ f A` whenever `A ⊆ B ⊆ E`. -/
def IsHereditaryOp (E : Finset α) (f : Finset α → Finset α) : Prop :=
  ∀ ⦃A B : Finset α⦄, B ⊆ E → A ⊆ B → f B ∩ A ⊆ f A

/-- Definitional equality for `PaperLib.Finset.IsHereditaryOp`. -/
theorem isHereditaryOp_def (E : Finset α) (f : Finset α → Finset α) :
    IsHereditaryOp E f = ∀ ⦃A B : Finset α⦄, B ⊆ E → A ⊆ B → f B ∩ A ⊆ f A := by
  rfl

/-- Characterization of `PaperLib.Finset.IsHereditaryOp`. -/
@[grind =]
theorem isHereditaryOp_iff {E : Finset α} {f : Finset α → Finset α} :
    IsHereditaryOp E f ↔ ∀ ⦃A B : Finset α⦄, B ⊆ E → A ⊆ B → f B ∩ A ⊆ f A := by
  rfl

/-- Elementwise hereditary inclusion: if `A ⊆ B ⊆ E`, `x ∈ f B`, and `x ∈ A`, then `x ∈ f A`. -/
theorem IsHereditaryOp.mem_of_subset {E : Finset α} {f : Finset α → Finset α}
    (hf : IsHereditaryOp E f) {A B : Finset α} (hBE : B ⊆ E) (hAB : A ⊆ B)
    {x : α} (hxB : x ∈ f B) (hxA : x ∈ A) : x ∈ f A :=
  hf hBE hAB (mem_inter.mpr ⟨hxB, hxA⟩)

/-- Monotonicity of `PaperLib.Finset.IsHereditaryOp` under shrinking the ground set. -/
theorem IsHereditaryOp.mono {E E' : Finset α} {f : Finset α → Finset α}
    (hf : IsHereditaryOp E f) (hE : E' ⊆ E) : IsHereditaryOp E' f :=
  fun _ _ hBE hAB ↦ hf (hBE.trans hE) hAB

/-- Contracting property `IsContractingOp E f` of a Plott choice function. -/
theorem IsPlottChoice.isContractingOp {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) : IsContractingOp E f :=
  hf.1

/-- Contracting inclusion `f X ⊆ X` for a Plott choice function on `X ⊆ E`. -/
theorem IsPlottChoice.apply_subset {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {X : Finset α} (hXE : X ⊆ E) : f X ⊆ X :=
  hf.1 hXE

/-- Ground containment `f X ⊆ E` for a Plott choice function on `X ⊆ E`. -/
theorem IsPlottChoice.subset_ground {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {X : Finset α} (hXE : X ⊆ E) : f X ⊆ E :=
  hf.1.subset_ground hXE

/-- On the empty set, any Plott choice function satisfies `f ∅ = ∅`. -/
theorem IsPlottChoice.apply_empty {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) : f ∅ = ∅ :=
  hf.1.apply_empty

/-- Left path independence `f (A ∪ B) = f (f A ∪ B)` for `A, B ⊆ E`. -/
theorem IsPlottChoice.union_apply_left {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {A B : Finset α} (hAE : A ⊆ E) (hBE : B ⊆ E) :
    f (A ∪ B) = f (f A ∪ B) :=
  hf.2 hAE hBE

/-- Right path independence `f (A ∪ B) = f (A ∪ f B)` for `A, B ⊆ E`. -/
theorem IsPlottChoice.union_apply_right {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {A B : Finset α} (hAE : A ⊆ E) (hBE : B ⊆ E) :
    f (A ∪ B) = f (A ∪ f B) := by
  rw [union_comm A B, union_comm A (f B)]
  exact hf.2 hBE hAE

/-- Two-sided path independence `f (A ∪ B) = f (f A ∪ f B)` for `A, B ⊆ E`. -/
theorem IsPlottChoice.union_both {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {A B : Finset α} (hAE : A ⊆ E) (hBE : B ⊆ E) :
    f (A ∪ B) = f (f A ∪ f B) := by
  rw [hf.2 hAE hBE, hf.union_apply_right (hf.subset_ground hAE) hBE]

/-- Outcast property (`f X ⊆ Y ⊆ X ⊆ E → f X = f Y`) of a Plott choice function. -/
theorem IsPlottChoice.outcast {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {X Y : Finset α} (hXE : X ⊆ E) (hfY : f X ⊆ Y) (hYX : Y ⊆ X) :
    f X = f Y := by
  calc
    f X = f (X ∪ Y) := by rw [union_eq_left.mpr hYX]
    _ = f (f X ∪ Y) := hf.2 hXE (hYX.trans hXE)
    _ = f Y := by rw [union_eq_right.mpr hfY]

/-- Every Plott choice function satisfies `HasOutcast E f`. -/
theorem IsPlottChoice.hasOutcast {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) : HasOutcast E f :=
  fun _ _ hXE hfY hYX ↦ hf.outcast hXE hfY hYX

/-- Every Plott choice function is a co-violator operator on `E`. -/
theorem IsPlottChoice.isCoViolatorOp {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) : IsCoViolatorOp E f :=
  ⟨hf.isContractingOp, hf.hasOutcast⟩

/-- Every Plott choice function is hereditary on `E`. -/
theorem IsPlottChoice.isHereditaryOp {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) : IsHereditaryOp E f := by
  intro A B hBE hAB x hx
  have hAE : A ⊆ E := hAB.trans hBE
  have hsdiffE : B \ A ⊆ E := sdiff_subset.trans hBE
  have hB_eq : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
  have hsub : f (f A ∪ (B \ A)) ⊆ f A ∪ (B \ A) :=
    hf.apply_subset (union_subset (hf.subset_ground hAE) hsdiffE)
  have hfB_sub : f B ⊆ f A ∪ (B \ A) := by
    calc
      f B = f (A ∪ (B \ A)) := by rw [← hB_eq]
      _ = f (f A ∪ (B \ A)) := hf.2 hAE hsdiffE
      _ ⊆ f A ∪ (B \ A) := hsub
  rcases mem_inter.mp hx with ⟨hxB, hxA⟩
  rcases mem_union.mp (hfB_sub hxB) with hxfA | hxsdiff
  · exact hxfA
  · exact False.elim ((mem_sdiff.mp hxsdiff).2 hxA)

/-- Fundamental characterization of Plott choice functions: an operator `f` is a Plott choice
function on `E` if and only if it is both a co-violator operator (`IsCoViolatorOp E f`) and
hereditary (`IsHereditaryOp E f`). -/
theorem isPlottChoice_iff_isCoViolatorOp_and_isHereditaryOp {E : Finset α}
    {f : Finset α → Finset α} :
    IsPlottChoice E f ↔ IsCoViolatorOp E f ∧ IsHereditaryOp E f := by
  refine ⟨fun hf ↦ ⟨hf.isCoViolatorOp, hf.isHereditaryOp⟩, fun ⟨hc, hh⟩ ↦ ?_⟩
  refine ⟨hc.isContractingOp, fun A B hAE hBE ↦ ?_⟩
  have hfAB_sub : f (A ∪ B) ⊆ f A ∪ B := by
    intro x hx
    rcases mem_union.mp (hc.apply_subset (union_subset hAE hBE) hx) with hxA | hxB
    · exact mem_union_left B (hh.mem_of_subset (union_subset hAE hBE) subset_union_left hx hxA)
    · exact mem_union_right (f A) hxB
  have hfAB_union : f A ∪ B ⊆ A ∪ B :=
    union_subset_union_left (hc.apply_subset hAE)
  exact hc.outcast (union_subset hAE hBE) hfAB_sub hfAB_union

/-- Every Plott choice function is idempotent on subsets of `E`: `f (f X) = f X`. -/
theorem IsPlottChoice.idempotent {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {X : Finset α} (hXE : X ⊆ E) : f (f X) = f X :=
  hf.isCoViolatorOp.idempotent hXE

/-- Hereditary stability on subsets of chosen sets: if `A ⊆ f B` and `B ⊆ E`, then `f A = A`. -/
theorem IsPlottChoice.eq_self_of_subset {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {A B : Finset α} (hAB : A ⊆ f B) (hBE : B ⊆ E) : f A = A := by
  have hAB_sub : A ⊆ B := hAB.trans (hf.apply_subset hBE)
  refine Subset.antisymm (hf.apply_subset (hAB_sub.trans hBE)) fun x hxA ↦ ?_
  exact hf.isHereditaryOp.mem_of_subset hBE hAB_sub (hAB hxA) hxA

/-- Monotonicity of `PaperLib.Finset.IsPlottChoice` under shrinking the ground set. -/
theorem IsPlottChoice.mono {E E' : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) (hE : E' ⊆ E) : IsPlottChoice E' f :=
  ⟨fun _ hX ↦ hf.apply_subset (hX.trans hE), fun _ _ hA hB ↦ hf.2 (hA.trans hE) (hB.trans hE)⟩

end PlottAndHereditary

/-! ### Nonemptiness and the Null Choice Kernel -/

section NonemptyAndNullKernel

/-- An operator `f : Finset α → Finset α` satisfies *nonemptiness* on `E : Finset α` if
`f A` is nonempty for every nonempty subset `A ⊆ E`. -/
def IsNonemptyChoiceOp (E : Finset α) (f : Finset α → Finset α) : Prop :=
  ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → (f A).Nonempty

/-- Definitional equality for `PaperLib.Finset.IsNonemptyChoiceOp`. -/
theorem isNonemptyChoiceOp_def (E : Finset α) (f : Finset α → Finset α) :
    IsNonemptyChoiceOp E f = ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → (f A).Nonempty := by
  rfl

/-- Characterization of `PaperLib.Finset.IsNonemptyChoiceOp`. -/
@[grind =]
theorem isNonemptyChoiceOp_iff {E : Finset α} {f : Finset α → Finset α} :
    IsNonemptyChoiceOp E f ↔ ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → (f A).Nonempty := by
  rfl

/-- Nonemptiness of `f A` for nonempty `A ⊆ E` under `PaperLib.Finset.IsNonemptyChoiceOp`. -/
theorem IsNonemptyChoiceOp.apply_nonempty {E : Finset α} {f : Finset α → Finset α}
    (hf : IsNonemptyChoiceOp E f) {A : Finset α} (hAE : A ⊆ E) (hA : A.Nonempty) :
    (f A).Nonempty :=
  hf hAE hA

/-- Monotonicity of `PaperLib.Finset.IsNonemptyChoiceOp` under shrinking the ground set. -/
theorem IsNonemptyChoiceOp.mono {E E' : Finset α} {f : Finset α → Finset α}
    (hf : IsNonemptyChoiceOp E f) (hE : E' ⊆ E) : IsNonemptyChoiceOp E' f :=
  fun _ hAE hA ↦ hf (hAE.trans hE) hA

/-- A subset `N : Finset α` is a *null choice set* for `f` on `E` if `N ⊆ E` and `f N = ∅`. -/
def IsNullChoiceSet (E : Finset α) (f : Finset α → Finset α) (N : Finset α) : Prop :=
  N ⊆ E ∧ f N = ∅

/-- Definitional equality for `PaperLib.Finset.IsNullChoiceSet`. -/
theorem isNullChoiceSet_def (E : Finset α) (f : Finset α → Finset α) (N : Finset α) :
    IsNullChoiceSet E f N = (N ⊆ E ∧ f N = ∅) := by
  rfl

/-- Characterization of `PaperLib.Finset.IsNullChoiceSet`. -/
@[simp, grind =]
theorem isNullChoiceSet_iff {E : Finset α} {f : Finset α → Finset α} {N : Finset α} :
    IsNullChoiceSet E f N ↔ N ⊆ E ∧ f N = ∅ := by
  rfl

/-- The *null choice kernel* of `f` on `E`: the set of elements `x ∈ E` whose singleton has empty
choice `f {x} = ∅`. -/
noncomputable def nullChoiceKernel (E : Finset α) (f : Finset α → Finset α) : Finset α :=
  @_root_.Finset.filter α (fun x ↦ f {x} = ∅) (Classical.decPred _) E

/-- Definitional equality for `PaperLib.Finset.nullChoiceKernel`. -/
theorem nullChoiceKernel_def (E : Finset α) (f : Finset α → Finset α) :
    nullChoiceKernel E f = @_root_.Finset.filter α (fun x ↦ f {x} = ∅) (Classical.decPred _) E := by
  rfl

/-- Membership characterization for `PaperLib.Finset.nullChoiceKernel`. -/
@[simp, grind =]
theorem mem_nullChoiceKernel_iff {E : Finset α} {f : Finset α → Finset α} {x : α} :
    x ∈ nullChoiceKernel E f ↔ x ∈ E ∧ f {x} = ∅ := by
  simp [nullChoiceKernel]

/-- The null choice kernel is contained in the ground set `E`. -/
theorem nullChoiceKernel_subset (E : Finset α) (f : Finset α → Finset α) :
    nullChoiceKernel E f ⊆ E :=
  @filter_subset _ _ (Classical.decPred _) E

/-- Every subset `N` of `nullChoiceKernel E f` satisfies `f N = ∅` when `f` is a Plott choice
function on `E`. -/
theorem IsPlottChoice.apply_eq_empty_of_subset_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) {N : Finset α}
    (hN : N ⊆ nullChoiceKernel E f) : f N = ∅ := by
  have hNE : N ⊆ E := hN.trans (nullChoiceKernel_subset E f)
  refine eq_empty_iff_forall_notMem.mpr fun x hxN ↦ ?_
  have hx_mem : x ∈ N := hf.apply_subset hNE hxN
  have hfx_empty : f {x} = ∅ := (mem_nullChoiceKernel_iff.mp (hN hx_mem)).2
  have hmem : x ∈ f {x} :=
    hf.isHereditaryOp.mem_of_subset hNE (singleton_subset_iff.mpr hx_mem) hxN
      (mem_singleton_self x)
  rw [hfx_empty] at hmem
  exact notMem_empty x hmem

/-- For any Plott choice function `f` on `E`, `nullChoiceKernel E f` is a null choice set. -/
theorem IsPlottChoice.isNullChoiceSet_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) :
    IsNullChoiceSet E f (nullChoiceKernel E f) :=
  ⟨nullChoiceKernel_subset E f, hf.apply_eq_empty_of_subset_nullChoiceKernel Subset.rfl⟩

/-- `nullChoiceKernel E f` is the largest null choice set of a Plott choice function `f` on `E`. -/
theorem IsPlottChoice.subset_nullChoiceKernel_of_isNullChoiceSet [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) {N : Finset α}
    (hN : IsNullChoiceSet E f N) :
    N ⊆ nullChoiceKernel E f := by
  intro x hxN
  refine mem_nullChoiceKernel_iff.mpr ⟨hN.1 hxN, ?_⟩
  have hfx_sub : f N ⊆ {x} := by rw [hN.2]; exact empty_subset _
  have heq : f N = f {x} := hf.outcast hN.1 hfx_sub (singleton_subset_iff.mpr hxN)
  rw [← heq, hN.2]

/-- Null elements in `N ⊆ nullChoiceKernel E f` can be added to any menu `A ⊆ E` without
changing the chosen set: `f (A ∪ N) = f A`. -/
theorem IsPlottChoice.apply_union_of_subset_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) {A N : Finset α} (hAE : A ⊆ E)
    (hN : N ⊆ nullChoiceKernel E f) :
    f (A ∪ N) = f A := by
  have hNE : N ⊆ E := hN.trans (nullChoiceKernel_subset E f)
  rw [hf.union_apply_right hAE hNE, hf.apply_eq_empty_of_subset_nullChoiceKernel hN, union_empty]

/-- Inserting an element of `nullChoiceKernel E f` into `A ⊆ E` leaves `f A` unchanged. -/
theorem IsPlottChoice.apply_insert_of_mem_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) {x : α}
    (hx : x ∈ nullChoiceKernel E f) {A : Finset α} (hAE : A ⊆ E) :
    f (insert x A) = f A := by
  rw [insert_eq, hf.2 (singleton_subset_iff.mpr (nullChoiceKernel_subset E f hx)) hAE,
    (mem_nullChoiceKernel_iff.mp hx).2, empty_union]

/-- No element of `nullChoiceKernel E f` is ever chosen from any subset `A ⊆ E`. -/
theorem IsPlottChoice.notMem_of_mem_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) {x : α}
    (hx : x ∈ nullChoiceKernel E f) {A : Finset α} (hAE : A ⊆ E) :
    x ∉ f A := by
  intro hxfA
  have hxA : x ∈ A := hf.apply_subset hAE hxfA
  have hmem : x ∈ f {x} :=
    hf.isHereditaryOp.mem_of_subset hAE (singleton_subset_iff.mpr hxA) hxfA
      (mem_singleton_self x)
  rw [(mem_nullChoiceKernel_iff.mp hx).2] at hmem
  exact notMem_empty x hmem

/-- Restricting a Plott choice function to `E \ nullChoiceKernel E f` yields a nonempty choice
operator on all nonempty menus. -/
theorem IsPlottChoice.isNonemptyChoiceOp_sdiff_nullChoiceKernel [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) :
    IsNonemptyChoiceOp (E \ nullChoiceKernel E f) f := by
  intro A hAsdiff ⟨x, hxA⟩
  refine nonempty_iff_ne_empty.mpr fun hfA ↦ ?_
  have hAE : A ⊆ E := hAsdiff.trans sdiff_subset
  have hA_sub : A ⊆ nullChoiceKernel E f :=
    hf.subset_nullChoiceKernel_of_isNullChoiceSet ⟨hAE, hfA⟩
  exact (mem_sdiff.mp (hAsdiff hxA)).2 (hA_sub hxA)

end NonemptyAndNullKernel

/-! ### Union and Pullback Combinators -/

section Combinators

/-- Binary union choice operator `(f ∪ g)(A) := f(A) ∪ g(A)`. -/
def unionChoice [DecidableEq α] (f g : Finset α → Finset α) (A : Finset α) : Finset α :=
  f A ∪ g A

/-- Definitional equality for `PaperLib.Finset.unionChoice`. -/
theorem unionChoice_def [DecidableEq α] (f g : Finset α → Finset α) :
    unionChoice f g = fun A ↦ f A ∪ g A := by
  rfl

/-- Pointwise evaluation of `PaperLib.Finset.unionChoice`. -/
@[simp, grind =]
theorem unionChoice_apply [DecidableEq α] (f g : Finset α → Finset α) (A : Finset α) :
    unionChoice f g A = f A ∪ g A := by
  rfl

/-- Finite indexed union choice operator `A ↦ ⋃_{k ∈ s} F k A`. -/
def biUnionChoice [DecidableEq α] (s : Finset ι) (F : ι → Finset α → Finset α)
    (A : Finset α) : Finset α :=
  s.biUnion (fun k ↦ F k A)

/-- Definitional equality for `PaperLib.Finset.biUnionChoice`. -/
theorem biUnionChoice_def [DecidableEq α] (s : Finset ι) (F : ι → Finset α → Finset α) :
    biUnionChoice s F = fun A ↦ s.biUnion (fun k ↦ F k A) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Finset.biUnionChoice`. -/
@[simp, grind =]
theorem biUnionChoice_apply [DecidableEq α] (s : Finset ι) (F : ι → Finset α → Finset α)
    (A : Finset α) :
    biUnionChoice s F A = s.biUnion (fun k ↦ F k A) := by
  rfl

/-- Plott choice functions on `E` are closed under binary pointwise union. -/
theorem IsPlottChoice.union [DecidableEq α] {E : Finset α} {f g : Finset α → Finset α}
    (hf : IsPlottChoice E f) (hg : IsPlottChoice E g) :
    IsPlottChoice E (unionChoice f g) := by
  refine ⟨fun X hXE ↦ union_subset (hf.apply_subset hXE) (hg.apply_subset hXE),
    fun A B hAE hBE ↦ ?_⟩
  have hgAE : g A ⊆ E := hg.subset_ground hAE
  have hfAE : f A ⊆ E := hf.subset_ground hAE
  have h1 : f (f A ∪ g A ∪ B) = f (A ∪ B) := by
    rw [union_assoc, ← hf.2 hAE (union_subset hgAE hBE), ← union_assoc,
      union_eq_left.mpr (hg.apply_subset hAE)]
  have h2 : g (f A ∪ g A ∪ B) = g (A ∪ B) := by
    rw [union_comm (f A) (g A), union_assoc, ← hg.2 hAE (union_subset hfAE hBE), ← union_assoc,
      union_eq_left.mpr (hf.apply_subset hAE)]
  simp only [unionChoice_apply, h1, h2]

/-- Plott choice functions on `E` are closed under arbitrary finite indexed unions. -/
theorem IsPlottChoice.biUnion [DecidableEq α] {E : Finset α} {s : Finset ι}
    {F : ι → Finset α → Finset α} (hF : ∀ k ∈ s, IsPlottChoice E (F k)) :
    IsPlottChoice E (biUnionChoice s F) := by
  refine ⟨fun X hXE ↦ biUnion_subset.mpr fun k hk ↦ (hF k hk).apply_subset hXE,
    fun A B hAE hBE ↦ ?_⟩
  let U : Finset α := s.biUnion (fun j ↦ F j A)
  have hU_A : U ⊆ A := biUnion_subset.mpr fun j hj ↦ (hF j hj).apply_subset hAE
  have hU_E : U ⊆ E := hU_A.trans hAE
  simp only [biUnionChoice_apply]
  refine biUnion_congr rfl fun k hk ↦ ?_
  have hFk_U : F k A ⊆ U := subset_biUnion_of_mem (fun j ↦ F j A) hk
  calc
    F k (A ∪ B) = F k (A ∪ (U ∪ B)) := by rw [← union_assoc, union_eq_left.mpr hU_A]
    _ = F k (F k A ∪ (U ∪ B)) := (hF k hk).2 hAE (union_subset hU_E hBE)
    _ = F k (U ∪ B) := by rw [union_eq_right.mpr (hFk_U.trans subset_union_left)]

/-- If `f` is nonempty on nonempty menus of `E`, then so is `unionChoice f g`. -/
theorem IsNonemptyChoiceOp.union_left [DecidableEq α] {E : Finset α} {f : Finset α → Finset α}
    (hf : IsNonemptyChoiceOp E f) (g : Finset α → Finset α) :
    IsNonemptyChoiceOp E (unionChoice f g) :=
  fun _ hAE hA ↦ (hf hAE hA).mono subset_union_left

/-- If `g` is nonempty on nonempty menus of `E`, then so is `unionChoice f g`. -/
theorem IsNonemptyChoiceOp.union_right [DecidableEq α] {E : Finset α} {g : Finset α → Finset α}
    (hg : IsNonemptyChoiceOp E g) (f : Finset α → Finset α) :
    IsNonemptyChoiceOp E (unionChoice f g) :=
  fun _ hAE hA ↦ (hg hAE hA).mono subset_union_right

/-- If `k ∈ s` and `F k` is nonempty on nonempty menus of `E`, then so is `biUnionChoice s F`. -/
theorem IsNonemptyChoiceOp.biUnion_of_mem [DecidableEq α] {E : Finset α} {s : Finset ι}
    {F : ι → Finset α → Finset α} {k : ι} (hk : k ∈ s) (hFk : IsNonemptyChoiceOp E (F k)) :
    IsNonemptyChoiceOp E (biUnionChoice s F) :=
  fun _ hAE hA ↦ (hFk hAE hA).mono (subset_biUnion_of_mem (fun j ↦ F j _) hk)

/-- A nonempty finite union of nonempty choice operators on `E` is a nonempty choice operator
on `E`. -/
theorem IsNonemptyChoiceOp.biUnion [DecidableEq α] {E : Finset α} {s : Finset ι}
    {F : ι → Finset α → Finset α} (hs : s.Nonempty)
    (hF : ∀ k ∈ s, IsNonemptyChoiceOp E (F k)) :
    IsNonemptyChoiceOp E (biUnionChoice s F) :=
  let ⟨_, hk⟩ := hs
  (hF _ hk).biUnion_of_mem hk

/-- Pullback of a choice operator `g : Finset β → Finset β` along a map `π : α → β`:
`pullbackChoice π g A = {a ∈ A | π a ∈ g (A.image π)}`. -/
noncomputable def pullbackChoice [DecidableEq β] (π : α → β) (g : Finset β → Finset β)
    (A : Finset α) : Finset α :=
  @_root_.Finset.filter α (fun a ↦ π a ∈ g (A.image π)) (Classical.decPred _) A

/-- Definitional equality for `PaperLib.Finset.pullbackChoice`. -/
theorem pullbackChoice_def [DecidableEq β] (π : α → β) (g : Finset β → Finset β) :
    pullbackChoice π g =
      fun A ↦ @_root_.Finset.filter α (fun a ↦ π a ∈ g (A.image π)) (Classical.decPred _) A := by
  rfl

/-- Evaluation of `PaperLib.Finset.pullbackChoice` on `A`. -/
theorem pullbackChoice_apply [DecidableEq β] (π : α → β) (g : Finset β → Finset β)
    (A : Finset α) :
    pullbackChoice π g A =
      @_root_.Finset.filter α (fun a ↦ π a ∈ g (A.image π)) (Classical.decPred _) A := by
  rfl

/-- Membership characterization for `PaperLib.Finset.pullbackChoice`. -/
@[simp, grind =]
theorem mem_pullbackChoice_iff [DecidableEq β] {π : α → β} {g : Finset β → Finset β}
    {A : Finset α} {a : α} :
    a ∈ pullbackChoice π g A ↔ a ∈ A ∧ π a ∈ g (A.image π) := by
  simp [pullbackChoice]

/-- Every pullback choice operator selects a subset of the menu `A`. -/
theorem pullbackChoice_subset [DecidableEq β] (π : α → β) (g : Finset β → Finset β)
    (A : Finset α) :
    pullbackChoice π g A ⊆ A :=
  @filter_subset _ _ (Classical.decPred _) A

/-- Every pullback choice operator is contracting on any ground set `E`. -/
theorem isContractingOp_pullbackChoice [DecidableEq β] (E : Finset α) (π : α → β)
    (g : Finset β → Finset β) :
    IsContractingOp E (pullbackChoice π g) :=
  fun X _ ↦ pullbackChoice_subset π g X

/-- Image identity for pullback choice: if `g` is contracting on `E.image π` and `A ⊆ E`, then
`(pullbackChoice π g A).image π = g (A.image π)`. -/
theorem IsContractingOp.image_pullbackChoice [DecidableEq β] {E : Finset α} {π : α → β}
    {g : Finset β → Finset β} (hg : IsContractingOp (E.image π) g) {A : Finset α}
    (hAE : A ⊆ E) :
    (pullbackChoice π g A).image π = g (A.image π) := by
  have hg_sub : g (A.image π) ⊆ A.image π := hg (image_subset_image hAE)
  ext b
  simp only [mem_image, mem_pullbackChoice_iff]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨a, ⟨_, hpa⟩, rfl⟩
    exact hpa
  · rcases mem_image.mp (hg_sub hb) with ⟨a, haA, rfl⟩
    exact ⟨a, ⟨haA, hb⟩, rfl⟩

/-- Pullback of a Plott choice function on `E.image π` is a Plott choice function on `E`. -/
theorem IsPlottChoice.pullback [DecidableEq α] [DecidableEq β] {E : Finset α} {π : α → β}
    {g : Finset β → Finset β} (hg : IsPlottChoice (E.image π) g) :
    IsPlottChoice E (pullbackChoice π g) := by
  refine ⟨isContractingOp_pullbackChoice E π g, fun A B hAE hBE ↦ ?_⟩
  have hP_sub : pullbackChoice π g A ⊆ A := pullbackChoice_subset π g A
  have hP_img : (pullbackChoice π g A).image π = g (A.image π) :=
    IsContractingOp.image_pullbackChoice hg.isContractingOp hAE
  have hAB_img : (pullbackChoice π g A ∪ B).image π = g (A.image π) ∪ B.image π := by
    rw [image_union, hP_img]
  have hg_eq : g ((pullbackChoice π g A ∪ B).image π) = g ((A ∪ B).image π) := by
    rw [hAB_img, image_union]
    exact (hg.2 (image_subset_image hAE) (image_subset_image hBE)).symm
  ext x
  rw [mem_pullbackChoice_iff, mem_pullbackChoice_iff, mem_union, mem_union, hg_eq]
  refine ⟨fun ⟨hxAB, hx_img⟩ ↦ ⟨?_, hx_img⟩, fun ⟨hxPB, hx_img⟩ ↦ ⟨?_, hx_img⟩⟩
  · rcases hxAB with hxA | hxB
    · refine Or.inl (mem_pullbackChoice_iff.mpr ⟨hxA, ?_⟩)
      exact hg.isHereditaryOp.mem_of_subset
        (image_subset_image (union_subset hAE hBE))
        (image_subset_image subset_union_left)
        hx_img (mem_image_of_mem π hxA)
    · exact Or.inr hxB
  · exact hxPB.imp (fun hxP ↦ hP_sub hxP) id

/-- Pullback of a contracting, nonempty choice operator on `E.image π` is nonempty on `E`. -/
theorem IsNonemptyChoiceOp.pullback [DecidableEq β] {E : Finset α} {π : α → β}
    {g : Finset β → Finset β} (hg_ne : IsNonemptyChoiceOp (E.image π) g)
    (hg_c : IsContractingOp (E.image π) g) :
    IsNonemptyChoiceOp E (pullbackChoice π g) := by
  intro A hAE hA
  have hg_img : (g (A.image π)).Nonempty :=
    hg_ne (image_subset_image hAE) (hA.image π)
  rw [← IsContractingOp.image_pullbackChoice hg_c hAE] at hg_img
  rcases hg_img with ⟨b, hb⟩
  rcases mem_image.mp hb with ⟨a, ha, _⟩
  exact ⟨a, ha⟩

end Combinators

/-! ### Maximal-Element, Top-k, and Order-Rationalizable Choice Functions -/

section MaximalAndTopK

/-- The maximal-element choice operator with respect to a binary relation `r : α → α → Prop`:
`maximalChoice r A = {a ∈ A | ∀ b ∈ A, r a b → r b a}`. -/
noncomputable def maximalChoice (r : α → α → Prop) (A : Finset α) : Finset α :=
  @_root_.Finset.filter α (fun a ↦ ∀ b ∈ A, r a b → r b a) (Classical.decPred _) A

/-- Definitional equality for `PaperLib.Finset.maximalChoice`. -/
theorem maximalChoice_def (r : α → α → Prop) :
    maximalChoice r =
      fun A ↦ @_root_.Finset.filter α (fun a ↦ ∀ b ∈ A, r a b → r b a) (Classical.decPred _) A := by
  rfl

/-- Evaluation of `PaperLib.Finset.maximalChoice` on `A`. -/
theorem maximalChoice_apply (r : α → α → Prop) (A : Finset α) :
    maximalChoice r A =
      @_root_.Finset.filter α (fun a ↦ ∀ b ∈ A, r a b → r b a) (Classical.decPred _) A := by
  rfl

/-- Membership characterization for `PaperLib.Finset.maximalChoice`. -/
@[grind =]
theorem mem_maximalChoice_iff {r : α → α → Prop} {A : Finset α} {a : α} :
    a ∈ maximalChoice r A ↔ a ∈ A ∧ ∀ b ∈ A, r a b → r b a := by
  simp [maximalChoice]

/-- Every maximal-element choice operator selects a subset of `A`. -/
theorem maximalChoice_subset (r : α → α → Prop) (A : Finset α) :
    maximalChoice r A ⊆ A :=
  @filter_subset _ _ (Classical.decPred _) A

/-- On the empty menu, `maximalChoice r ∅ = ∅`. -/
@[simp]
theorem maximalChoice_empty (r : α → α → Prop) : maximalChoice r ∅ = ∅ := by
  ext a
  simp [mem_maximalChoice_iff]

/-- `maximalChoice r` is contracting on any ground set `E`. -/
theorem isContractingOp_maximalChoice (E : Finset α) (r : α → α → Prop) :
    IsContractingOp E (maximalChoice r) :=
  fun A _ ↦ maximalChoice_subset r A

/-- Every nonempty finite set admits a maximal element under any preorder `r`, proved via
well-foundedness of `Order.StrictPart (flip r)` on the subtype `A`. -/
theorem isNonemptyChoiceOp_maximalChoice_of_isPreorder (E : Finset α) (r : α → α → Prop)
    [IsPreorder α r] :
    IsNonemptyChoiceOp E (maximalChoice r) := by
  intro A _ hA
  let rel : A → A → Prop := fun x y ↦ Order.StrictPart (flip r) x.1 y.1
  have hflip_trans : IsTrans α (flip r) :=
    ⟨fun _ _ _ h₁ h₂ ↦ IsTrans.trans (r := r) _ _ _ h₂ h₁⟩
  have htrans : IsTrans A rel :=
    ⟨fun _ _ _ hxy hyz ↦ Order.StrictPart.trans (r := flip r) hxy hyz⟩
  have hirrefl : Std.Irrefl rel :=
    ⟨fun x hx ↦ Order.strictPart_irrefl (flip r) x.1 hx⟩
  have hwf : WellFounded rel := Finite.wellFounded_of_trans_of_irrefl rel
  have huniv : (Set.univ : Set A).Nonempty := by
    rcases hA with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩, trivial⟩
  let m : A := hwf.min Set.univ huniv
  refine ⟨m.1, mem_maximalChoice_iff.mpr ⟨m.2, fun b hb hmb ↦ ?_⟩⟩
  by_contra hbm
  exact hwf.not_lt_min Set.univ (x := ⟨b, hb⟩) trivial ⟨hmb, hbm⟩

/-- For any preorder `r`, `maximalChoice r` is a Plott choice function on any ground set `E`. -/
theorem isPlottChoice_maximalChoice_of_isPreorder [DecidableEq α] (E : Finset α)
    (r : α → α → Prop) [IsPreorder α r] :
    IsPlottChoice E (maximalChoice r) := by
  classical
  refine isPlottChoice_iff_isCoViolatorOp_and_isHereditaryOp.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · exact isContractingOp_maximalChoice E r
  · intro X Y _ hmaxY hYX
    refine Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · rcases mem_maximalChoice_iff.mp hx with ⟨_, hx_max⟩
      exact mem_maximalChoice_iff.mpr ⟨hmaxY hx, fun b hb ↦ hx_max b (hYX hb)⟩
    · rcases mem_maximalChoice_iff.mp hy with ⟨hyY, hy_max⟩
      refine mem_maximalChoice_iff.mpr ⟨hYX hyY, fun b hbX hyb ↦ ?_⟩
      let S : Finset α := X.filter (fun z ↦ r b z)
      have hbS : b ∈ S := mem_filter.mpr ⟨hbX, Std.Refl.refl b⟩
      rcases isNonemptyChoiceOp_maximalChoice_of_isPreorder X r (filter_subset _ X) ⟨b, hbS⟩ with
        ⟨m, hmS⟩
      rcases mem_maximalChoice_iff.mp hmS with ⟨hm_mem, hm_max⟩
      rcases mem_filter.mp hm_mem with ⟨hmX, hbm⟩
      have hmX_max : m ∈ maximalChoice r X := by
        refine mem_maximalChoice_iff.mpr ⟨hmX, fun c hcX hmc ↦ ?_⟩
        have hcS : c ∈ S := mem_filter.mpr ⟨hcX, _root_.trans hbm hmc⟩
        exact hm_max c hcS hmc
      have hmY : m ∈ Y := hmaxY hmX_max
      have hmy : r m y := hy_max m hmY (_root_.trans hyb hbm)
      exact _root_.trans hbm hmy
  · intro A B _ hAB x hx
    rcases mem_inter.mp hx with ⟨hxB, hxA⟩
    exact mem_maximalChoice_iff.mpr ⟨hxA, fun b hb ↦ (mem_maximalChoice_iff.mp hxB).2 b (hAB hb)⟩

/-- When `r` is a complete and transitive preference relation, `a ∈ maximalChoice r A` if and
only if `a ∈ A` and `r b a` for all `b ∈ A`. -/
theorem mem_maximalChoice_iff_of_isPreferenceRel {r : α → α → Prop}
    (hr : Order.IsPreferenceRel r) {A : Finset α} {a : α} :
    a ∈ maximalChoice r A ↔ a ∈ A ∧ ∀ b ∈ A, r b a := by
  simp only [mem_maximalChoice_iff, and_congr_right_iff]
  refine fun _ ↦ ⟨fun h b hb ↦ ?_, fun h b hb _ ↦ h b hb⟩
  rcases hr.complete a b with hab | hba
  · exact h b hb hab
  · exact hba

/-- Pullback commutes with maximal-element choice via `InvImage`:
`pullbackChoice π (maximalChoice r) A = maximalChoice (InvImage r π) A`. -/
theorem maximalChoice_invImage_eq_pullbackChoice [DecidableEq β] (π : α → β)
    (r : β → β → Prop) (A : Finset α) :
    pullbackChoice π (maximalChoice r) A = maximalChoice (InvImage r π) A := by
  ext a
  simp only [mem_pullbackChoice_iff, mem_maximalChoice_iff, InvImage, forall_mem_image]
  exact ⟨fun ⟨haA, _, h⟩ ↦ ⟨haA, h⟩, fun ⟨haA, h⟩ ↦ ⟨haA, mem_image_of_mem π haA, h⟩⟩

/-- For a linear order `r`, every nonempty finite set `A` has a unique maximal element `m`, which
moreover dominates every element of `A`. -/
theorem existsUnique_mem_maximalChoice_of_isLinearOrder (r : α → α → Prop) [IsLinearOrder α r]
    {A : Finset α} (hA : A.Nonempty) :
    ∃! m, m ∈ maximalChoice r A ∧ ∀ b ∈ A, r b m := by
  have hr : Order.IsPreferenceRel r := Order.IsPreferenceRel.of_stdTotal_of_isTrans r
  rcases isNonemptyChoiceOp_maximalChoice_of_isPreorder A r Subset.rfl hA with ⟨m, hm⟩
  have hm_prop := (mem_maximalChoice_iff_of_isPreferenceRel hr).mp hm
  refine ⟨m, ⟨hm, hm_prop.2⟩, fun y ⟨hy, hy_dom⟩ ↦ ?_⟩
  exact Std.Antisymm.antisymm y m (hm_prop.2 y (maximalChoice_subset r A hy)) (hy_dom m hm_prop.1)

/-- The top-`b` choice operator on a linear order: selects elements of `A` strictly dominated by
fewer than `b` elements of `A`. -/
def topKChoice [LinearOrder α] (b : ℕ) (A : Finset α) : Finset α :=
  A.filter (fun a ↦ (A.filter (fun x ↦ a < x)).card < b)

/-- Definitional equality for `PaperLib.Finset.topKChoice`. -/
theorem topKChoice_def [LinearOrder α] (b : ℕ) :
    topKChoice (α := α) b = fun A ↦ A.filter (fun a ↦ (A.filter (fun x ↦ a < x)).card < b) := by
  rfl

/-- Evaluation of `PaperLib.Finset.topKChoice` on `A`. -/
theorem topKChoice_apply [LinearOrder α] (b : ℕ) (A : Finset α) :
    topKChoice b A = A.filter (fun a ↦ (A.filter (fun x ↦ a < x)).card < b) := by
  rfl

/-- Membership characterization for `PaperLib.Finset.topKChoice`. -/
@[simp, grind =]
theorem mem_topKChoice_iff [LinearOrder α] {b : ℕ} {A : Finset α} {a : α} :
    a ∈ topKChoice b A ↔ a ∈ A ∧ (A.filter (fun x ↦ a < x)).card < b := by
  simp [topKChoice]

/-- Every top-`b` choice operator selects a subset of `A`. -/
theorem topKChoice_subset [LinearOrder α] (b : ℕ) (A : Finset α) :
    topKChoice b A ⊆ A :=
  filter_subset _ A

/-- On the empty menu, `topKChoice b ∅ = ∅`. -/
@[simp]
theorem topKChoice_empty [LinearOrder α] (b : ℕ) : topKChoice (α := α) b ∅ = ∅ := by
  ext a
  simp

/-- For every `b : ℕ`, `topKChoice b` is a Plott choice function on any ground set `E`. -/
theorem isPlottChoice_topKChoice [LinearOrder α] (E : Finset α) (b : ℕ) :
    IsPlottChoice E (topKChoice b) := by
  refine isPlottChoice_iff_isCoViolatorOp_and_isHereditaryOp.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun A _ ↦ topKChoice_subset b A
  · intro X Y _ htopY hYX
    refine Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · rcases mem_topKChoice_iff.mp hx with ⟨_, hx_card⟩
      refine mem_topKChoice_iff.mpr ⟨htopY hx, ?_⟩
      exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ hYX)) hx_card
    · rcases mem_topKChoice_iff.mp hy with ⟨hyY, hy_card⟩
      refine mem_topKChoice_iff.mpr ⟨hYX hyY, ?_⟩
      let S : Finset α := X.filter (fun z ↦ y < z ∧ z ∉ Y)
      have hS_empty : S = ∅ := by
        by_contra hSne
        have hS : S.Nonempty := nonempty_iff_ne_empty.mpr hSne
        let m : α := S.max' hS
        have hmS : m ∈ S := max'_mem S hS
        rcases mem_filter.mp hmS with ⟨hmX, hym, hmY⟩
        have hm_not : m ∉ topKChoice b X := fun hm_top ↦ hmY (htopY hm_top)
        have hbm_le : b ≤ (X.filter (fun x ↦ m < x)).card := by
          rw [mem_topKChoice_iff] at hm_not
          push Not at hm_not
          exact hm_not hmX
        have hsub : X.filter (fun x ↦ m < x) ⊆ Y.filter (fun x ↦ y < x) := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxX, hmx⟩
          refine mem_filter.mpr ⟨?_, hym.trans hmx⟩
          by_contra hxY
          have hxS : x ∈ S := mem_filter.mpr ⟨hxX, hym.trans hmx, hxY⟩
          exact not_le_of_gt hmx (le_max' S x hxS)
        exact not_lt_of_ge (hbm_le.trans (card_le_card hsub)) hy_card
      have hsub_upper : X.filter (fun z ↦ y < z) ⊆ Y.filter (fun z ↦ y < z) := by
        intro z hz
        rcases mem_filter.mp hz with ⟨hzX, hyz⟩
        refine mem_filter.mpr ⟨?_, hyz⟩
        by_contra hzY
        have hzS : z ∈ S := mem_filter.mpr ⟨hzX, hyz, hzY⟩
        rw [hS_empty] at hzS
        exact notMem_empty z hzS
      exact lt_of_le_of_lt (card_le_card hsub_upper) hy_card
  · intro A B _ hAB x hx
    rcases mem_inter.mp hx with ⟨hxB, hxA⟩
    rcases mem_topKChoice_iff.mp hxB with ⟨_, hx_card⟩
    refine mem_topKChoice_iff.mpr ⟨hxA, ?_⟩
    exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ hAB)) hx_card

/-- When `0 < b`, `topKChoice b` is nonempty on every nonempty menu. -/
theorem isNonemptyChoiceOp_topKChoice [LinearOrder α] (E : Finset α) {b : ℕ} (hb : 0 < b) :
    IsNonemptyChoiceOp E (topKChoice b) := by
  intro A _ hA
  let m : α := A.max' hA
  refine ⟨m, mem_topKChoice_iff.mpr ⟨max'_mem A hA, ?_⟩⟩
  have hempty : A.filter (fun x ↦ m < x) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_le_of_gt (mem_filter.mp hx).2 (le_max' A x (mem_filter.mp hx).1)
  rw [hempty, card_empty]
  exact hb

/-- An operator `f : Finset α → Finset α` is *weak-order rationalizable* on `E : Finset α` if
there is a complete and transitive preference relation `r` such that `f A = maximalChoice r A`
for all `A ⊆ E`. -/
def IsWeakOrderChoice (E : Finset α) (f : Finset α → Finset α) : Prop :=
  ∃ r : α → α → Prop, Order.IsPreferenceRel r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A

/-- Definitional equality for `PaperLib.Finset.IsWeakOrderChoice`. -/
theorem isWeakOrderChoice_def (E : Finset α) (f : Finset α → Finset α) :
    IsWeakOrderChoice E f =
      ∃ r : α → α → Prop,
        Order.IsPreferenceRel r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A := by
  rfl

/-- Characterization of `PaperLib.Finset.IsWeakOrderChoice`. -/
@[grind =]
theorem isWeakOrderChoice_iff {E : Finset α} {f : Finset α → Finset α} :
    IsWeakOrderChoice E f ↔
      ∃ r : α → α → Prop,
        Order.IsPreferenceRel r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A := by
  rfl

/-- An operator `f : Finset α → Finset α` is *linear-order rationalizable* on `E : Finset α` if
there is a linear order `r` such that `f A = maximalChoice r A` for all `A ⊆ E`. -/
def IsLinearChoice (E : Finset α) (f : Finset α → Finset α) : Prop :=
  ∃ r : α → α → Prop, IsLinearOrder α r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A

/-- Definitional equality for `PaperLib.Finset.IsLinearChoice`. -/
theorem isLinearChoice_def (E : Finset α) (f : Finset α → Finset α) :
    IsLinearChoice E f =
      ∃ r : α → α → Prop,
        IsLinearOrder α r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A := by
  rfl

/-- Characterization of `PaperLib.Finset.IsLinearChoice`. -/
@[grind =]
theorem isLinearChoice_iff {E : Finset α} {f : Finset α → Finset α} :
    IsLinearChoice E f ↔
      ∃ r : α → α → Prop,
        IsLinearOrder α r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → f A = maximalChoice r A := by
  rfl

/-- Every linear-order rationalizable choice function is weak-order rationalizable. -/
theorem IsLinearChoice.isWeakOrderChoice {E : Finset α} {f : Finset α → Finset α}
    (hf : IsLinearChoice E f) : IsWeakOrderChoice E f := by
  rcases hf with ⟨r, hr, hfeq⟩
  exact ⟨r, Order.IsPreferenceRel.of_stdTotal_of_isTrans r, hfeq⟩

/-- Every weak-order rationalizable choice function on `E` is a Plott choice function on `E`. -/
theorem IsWeakOrderChoice.isPlottChoice [DecidableEq α] {E : Finset α} {f : Finset α → Finset α}
    (hf : IsWeakOrderChoice E f) : IsPlottChoice E f := by
  rcases hf with ⟨r, hr, hfeq⟩
  have hpre : IsPreorder α r := hr.isPreorder
  have hmax : IsPlottChoice E (maximalChoice r) := isPlottChoice_maximalChoice_of_isPreorder E r
  refine ⟨fun X hXE ↦ ?_, fun A B hAE hBE ↦ ?_⟩
  · rw [hfeq hXE]
    exact maximalChoice_subset r X
  · have hfAE : f A ⊆ E := by
      rw [hfeq hAE]
      exact (maximalChoice_subset r A).trans hAE
    rw [hfeq (union_subset hAE hBE), hfeq (union_subset hfAE hBE), hfeq hAE]
    exact hmax.2 hAE hBE

/-- Every linear-order rationalizable choice function on `E` is a Plott choice function on `E`. -/
theorem IsLinearChoice.isPlottChoice [DecidableEq α] {E : Finset α} {f : Finset α → Finset α}
    (hf : IsLinearChoice E f) : IsPlottChoice E f :=
  hf.isWeakOrderChoice.isPlottChoice

/-- Every weak-order rationalizable choice function on `E` is nonempty on nonempty menus. -/
theorem IsWeakOrderChoice.isNonemptyChoiceOp {E : Finset α} {f : Finset α → Finset α}
    (hf : IsWeakOrderChoice E f) : IsNonemptyChoiceOp E f := by
  rcases hf with ⟨r, hr, hfeq⟩
  have hpre : IsPreorder α r := hr.isPreorder
  intro A hAE hA
  rw [hfeq hAE]
  exact isNonemptyChoiceOp_maximalChoice_of_isPreorder E r hAE hA

/-- Every linear-order rationalizable choice function on `E` is nonempty on nonempty menus. -/
theorem IsLinearChoice.isNonemptyChoiceOp {E : Finset α} {f : Finset α → Finset α}
    (hf : IsLinearChoice E f) : IsNonemptyChoiceOp E f :=
  hf.isWeakOrderChoice.isNonemptyChoiceOp

/-- Pullback preserves weak-order rationalizability without requiring injectivity of `π`. -/
theorem IsWeakOrderChoice.pullback [DecidableEq β] {E : Finset α} {π : α → β}
    {g : Finset β → Finset β} (hg : IsWeakOrderChoice (E.image π) g) :
    IsWeakOrderChoice E (pullbackChoice π g) := by
  rcases hg with ⟨r, hr, hgeq⟩
  refine ⟨InvImage r π, ⟨fun x y ↦ hr.complete (π x) (π y), fun x y z ↦ hr.trans⟩,
    fun A hAE ↦ ?_⟩
  have hgA : g (A.image π) = maximalChoice r (A.image π) := hgeq (image_subset_image hAE)
  have hpull : pullbackChoice π g A = pullbackChoice π (maximalChoice r) A := by
    ext a
    simp only [mem_pullbackChoice_iff, hgA]
  rw [hpull, maximalChoice_invImage_eq_pullbackChoice]

/-- Monotonicity of `PaperLib.Finset.IsWeakOrderChoice` under shrinking the ground set. -/
theorem IsWeakOrderChoice.mono {E E' : Finset α} {f : Finset α → Finset α}
    (hf : IsWeakOrderChoice E f) (hE : E' ⊆ E) : IsWeakOrderChoice E' f :=
  let ⟨r, hr, hfeq⟩ := hf
  ⟨r, hr, fun _ hA ↦ hfeq (hA.trans hE)⟩

/-- Monotonicity of `PaperLib.Finset.IsLinearChoice` under shrinking the ground set. -/
theorem IsLinearChoice.mono {E E' : Finset α} {f : Finset α → Finset α}
    (hf : IsLinearChoice E f) (hE : E' ⊆ E) : IsLinearChoice E' f :=
  let ⟨r, hr, hfeq⟩ := hf
  ⟨r, hr, fun _ hA ↦ hfeq (hA.trans hE)⟩

/-- On the empty ground set, every operator `f` with `f ∅ = ∅` is weak-order rationalizable. -/
theorem isWeakOrderChoice_empty {f : Finset α → Finset α} (hf : f ∅ = ∅) :
    IsWeakOrderChoice ∅ f := by
  refine ⟨fun _ _ ↦ True, ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩, fun A hA ↦ ?_⟩
  rw [subset_empty.mp hA, hf, maximalChoice_empty]

/-- On the empty ground set, every operator `f` with `f ∅ = ∅` is linear-order rationalizable
over any type `α`, via Szpilrajn extension of equality. -/
theorem isLinearChoice_empty {f : Finset α → Finset α} (hf : f ∅ = ∅) :
    IsLinearChoice ∅ f := by
  have hpo : IsPartialOrder α (· = ·) :=
    { refl := Eq.refl
      trans := fun _ _ _ ↦ Eq.trans
      antisymm := fun _ _ h _ ↦ h }
  obtain ⟨r, hr, _⟩ := extend_partialOrder (· = · : α → α → Prop)
  refine ⟨r, hr, fun A hA ↦ ?_⟩
  rw [subset_empty.mp hA, hf, maximalChoice_empty]

end MaximalAndTopK

/-! ### Blair's Revealed Preference Relation -/

section BlairRelation

variable [DecidableEq α]

/-- Blair's set-comparison relation induced by a choice operator `f`: `blairLe f A B` holds when
`f (A ∪ B) ⊆ B`. -/
def blairLe (f : Finset α → Finset α) (A B : Finset α) : Prop :=
  f (A ∪ B) ⊆ B

/-- Definitional equality for `PaperLib.Finset.blairLe`. -/
theorem blairLe_def (f : Finset α → Finset α) (A B : Finset α) :
    blairLe f A B = (f (A ∪ B) ⊆ B) := by
  rfl

/-- Characterization of `PaperLib.Finset.blairLe`. -/
@[simp, grind =]
theorem blairLe_iff {f : Finset α → Finset α} {A B : Finset α} :
    blairLe f A B ↔ f (A ∪ B) ⊆ B := by
  rfl

/-- Reflexivity of `PaperLib.Finset.blairLe` on subsets of `E` for any contracting operator. -/
theorem IsContractingOp.blairLe_refl {E : Finset α} {f : Finset α → Finset α}
    (hc : IsContractingOp E f) {A : Finset α} (hAE : A ⊆ E) :
    blairLe f A A := by
  rw [blairLe_iff, union_self]
  exact hc hAE

/-- Transitivity of `PaperLib.Finset.blairLe` on subsets of `E` for any Plott choice function. -/
theorem IsPlottChoice.blairLe_trans {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) {A B C : Finset α} (hAE : A ⊆ E) (hBE : B ⊆ E) (hCE : C ⊆ E)
    (hAB : blairLe f A B) (hBC : blairLe f B C) :
    blairLe f A C := by
  rw [blairLe_iff] at hAB hBC ⊢
  have hABC : A ∪ B ∪ C ⊆ E := union_subset (union_subset hAE hBE) hCE
  have hfAB_E : f (A ∪ B) ∪ C ⊆ E := union_subset (hf.subset_ground (union_subset hAE hBE)) hCE
  have h1 : f (A ∪ B ∪ C) ⊆ B ∪ C := by
    calc
      f (A ∪ B ∪ C) = f (f (A ∪ B) ∪ C) := hf.2 (union_subset hAE hBE) hCE
      _ ⊆ f (A ∪ B) ∪ C := hf.apply_subset hfAB_E
      _ ⊆ B ∪ C := union_subset_union_left hAB
  have heq_BC : f (A ∪ B ∪ C) = f (B ∪ C) :=
    hf.outcast hABC h1 (union_subset_union_left subset_union_right)
  have h2 : f (A ∪ B ∪ C) ⊆ A ∪ C := by
    rw [heq_BC]
    exact hBC.trans subset_union_right
  have heq_AC : f (A ∪ B ∪ C) = f (A ∪ C) :=
    hf.outcast hABC h2 (union_subset_union_left subset_union_left)
  rw [← heq_AC, heq_BC]
  exact hBC

/-- For a preference relation `r`, if `A, B` are nonempty and `blairLe (maximalChoice r) A B`
holds, then every `r`-maximal element of `A` is `r`-dominated by every `r`-maximal element of
`B`. -/
theorem blairLe_maximalChoice_of_isPreferenceRel {r : α → α → Prop}
    (hr : Order.IsPreferenceRel r) {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hblair : blairLe (maximalChoice r) A B) :
    ∀ a ∈ maximalChoice r A, ∀ b ∈ maximalChoice r B, r a b := by
  have hpre : IsPreorder α r := hr.isPreorder
  rcases isNonemptyChoiceOp_maximalChoice_of_isPreorder A r Subset.rfl hA with ⟨a₀, ha₀⟩
  rcases isNonemptyChoiceOp_maximalChoice_of_isPreorder B r Subset.rfl hB with ⟨b₀, hb₀⟩
  have hAB : (A ∪ B).Nonempty := hA.mono subset_union_left
  rcases isNonemptyChoiceOp_maximalChoice_of_isPreorder (A ∪ B) r Subset.rfl hAB with ⟨m, hm⟩
  have hmB : m ∈ B := hblair hm
  have ha₀A : a₀ ∈ A := maximalChoice_subset r A ha₀
  have hm_dom : ∀ x ∈ A ∪ B, r x m := ((mem_maximalChoice_iff_of_isPreferenceRel hr).mp hm).2
  have hb₀_dom : ∀ x ∈ B, r x b₀ := ((mem_maximalChoice_iff_of_isPreferenceRel hr).mp hb₀).2
  have ha₀m : r a₀ m := hm_dom a₀ (mem_union_left B ha₀A)
  have hmb₀ : r m b₀ := hb₀_dom m hmB
  intro a ha b hb
  have ha_dom : ∀ x ∈ A, r x a₀ := ((mem_maximalChoice_iff_of_isPreferenceRel hr).mp ha₀).2
  have hb_dom : ∀ x ∈ B, r x b := ((mem_maximalChoice_iff_of_isPreferenceRel hr).mp hb).2
  have haa₀ : r a a₀ := ha_dom a (maximalChoice_subset r A ha)
  have hb₀b : r b₀ b := hb_dom b₀ (maximalChoice_subset r B hb₀)
  exact hr.trans (hr.trans haa₀ ha₀m) (hr.trans hmb₀ hb₀b)

end BlairRelation

/-! ### Concrete Separation Witnesses on `Fin 3` -/

section ConcreteWitnesses

/-- A non-total preorder on `Fin 3` whose `maximalChoice` operator is a nonempty Plott choice
function yet is not weak-order rationalizable (because indifference fails transitivity:
`0 ~ 2` and `2 ~ 1`, while `0 < 1`). -/
theorem exists_isPreorder_maximalChoice_not_isWeakOrderChoice :
    ∃ r : Fin 3 → Fin 3 → Prop,
      IsPreorder (Fin 3) r ∧ ¬ Std.Total r ∧
      IsPlottChoice (Finset.univ : Finset (Fin 3)) (maximalChoice r) ∧
      IsNonemptyChoiceOp (Finset.univ : Finset (Fin 3)) (maximalChoice r) ∧
      ¬ IsWeakOrderChoice (Finset.univ : Finset (Fin 3)) (maximalChoice r) := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1)
  have hpre : IsPreorder (Fin 3) r :=
    { refl := fun x ↦ Or.inl rfl
      trans := by
        rintro x y z (rfl | ⟨rfl, rfl⟩) (rfl | ⟨h0, h1⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h0, h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (by cases h0) }
  refine ⟨r, hpre, fun htot ↦ ?_,
    isPlottChoice_maximalChoice_of_isPreorder Finset.univ r,
    isNonemptyChoiceOp_maximalChoice_of_isPreorder Finset.univ r, fun hw ↦ ?_⟩
  · rcases htot.total 0 2 with h02 | h20
    · rcases h02 with h | ⟨_, h⟩ <;> cases h
    · rcases h20 with h | ⟨h, _⟩ <;> cases h
  · rcases hw with ⟨R, hR, hfeq⟩
    have h02 : (0 : Fin 3) ∈ maximalChoice r {0, 2} :=
      mem_maximalChoice_iff.mpr ⟨by simp, fun b hb hrb ↦ by
        rcases hrb with rfl | ⟨_, rfl⟩
        · exact Or.inl rfl
        · simp at hb⟩
    have h20 : (2 : Fin 3) ∈ maximalChoice r {0, 2} :=
      mem_maximalChoice_iff.mpr ⟨by simp, fun b hb hrb ↦ by
        rcases hrb with rfl | ⟨h, _⟩
        · exact Or.inl rfl
        · cases h⟩
    have h12 : (1 : Fin 3) ∈ maximalChoice r {1, 2} :=
      mem_maximalChoice_iff.mpr ⟨by simp, fun b hb hrb ↦ by
        rcases hrb with rfl | ⟨h, _⟩
        · exact Or.inl rfl
        · cases h⟩
    have h21 : (2 : Fin 3) ∈ maximalChoice r {1, 2} :=
      mem_maximalChoice_iff.mpr ⟨by simp, fun b hb hrb ↦ by
        rcases hrb with rfl | ⟨h, _⟩
        · exact Or.inl rfl
        · cases h⟩
    rw [hfeq (subset_univ _)] at h02 h20 h12 h21
    have hR20 : R 2 0 := ((mem_maximalChoice_iff_of_isPreferenceRel hR).mp h02).2 2 (by simp)
    have hR12 : R 1 2 := ((mem_maximalChoice_iff_of_isPreferenceRel hR).mp h21).2 1 (by simp)
    have hR10 : R 1 0 := hR.trans hR12 hR20
    have h0_mem : (0 : Fin 3) ∈ maximalChoice R {0, 1} := by
      refine (mem_maximalChoice_iff_of_isPreferenceRel hR).mpr ⟨by simp, fun b hb ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hR.refl 0
      · exact hR10
    rw [← hfeq (subset_univ _)] at h0_mem
    have hr10 : r 1 0 := (mem_maximalChoice_iff.mp h0_mem).2 1 (by simp) (Or.inr ⟨rfl, rfl⟩)
    rcases hr10 with h | ⟨h, _⟩ <;> cases h

/-- On `Fin 3`, `topKChoice 2` is a nonempty Plott choice function that is neither weak-order
rationalizable nor even representable as `maximalChoice r` for any binary relation `r`. -/
theorem exists_topKChoice_two_not_isWeakOrderChoice :
    IsPlottChoice (Finset.univ : Finset (Fin 3)) (topKChoice 2) ∧
      IsNonemptyChoiceOp (Finset.univ : Finset (Fin 3)) (topKChoice 2) ∧
      ¬ IsWeakOrderChoice (Finset.univ : Finset (Fin 3)) (topKChoice 2) ∧
      ¬ ∃ r : Fin 3 → Fin 3 → Prop,
        ∀ ⦃A : Finset (Fin 3)⦄, topKChoice 2 A = maximalChoice r A := by
  refine ⟨isPlottChoice_topKChoice Finset.univ 2,
    isNonemptyChoiceOp_topKChoice Finset.univ (by decide), fun hw ↦ ?_, fun ⟨r, hfeq⟩ ↦ ?_⟩
  · rcases hw with ⟨R, hR, hfeq⟩
    have h01 : (0 : Fin 3) ∈ topKChoice 2 ({0, 1} : Finset (Fin 3)) := by decide
    have h02 : (0 : Fin 3) ∈ topKChoice 2 ({0, 2} : Finset (Fin 3)) := by decide
    rw [hfeq (subset_univ _)] at h01 h02
    have hR10 : R 1 0 := ((mem_maximalChoice_iff_of_isPreferenceRel hR).mp h01).2 1 (by simp)
    have hR20 : R 2 0 := ((mem_maximalChoice_iff_of_isPreferenceRel hR).mp h02).2 2 (by simp)
    have h012 : (0 : Fin 3) ∈ maximalChoice R ({0, 1, 2} : Finset (Fin 3)) := by
      refine (mem_maximalChoice_iff_of_isPreferenceRel hR).mpr ⟨by simp, fun b hb ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact hR.refl 0
      · exact hR10
      · exact hR20
    rw [← hfeq (subset_univ _)] at h012
    have hnot : (0 : Fin 3) ∉ topKChoice 2 ({0, 1, 2} : Finset (Fin 3)) := by decide
    exact hnot h012
  · have h01 : (0 : Fin 3) ∈ maximalChoice r ({0, 1} : Finset (Fin 3)) := by
      rw [← hfeq]
      decide
    have h02 : (0 : Fin 3) ∈ maximalChoice r ({0, 2} : Finset (Fin 3)) := by
      rw [← hfeq]
      decide
    have h012_not : (0 : Fin 3) ∉ maximalChoice r ({0, 1, 2} : Finset (Fin 3)) := by
      rw [← hfeq]
      decide
    apply h012_not
    refine mem_maximalChoice_iff.mpr ⟨by simp, fun b hb h0b ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact h0b
    · exact (mem_maximalChoice_iff.mp h01).2 1 (by simp) h0b
    · exact (mem_maximalChoice_iff.mp h02).2 2 (by simp) h0b

/-- On `Fin 3`, the trivial preference relation `fun _ _ ↦ True` gives a weak-order rationalizable
(and hence nonempty Plott) choice function that is not linear-order rationalizable. -/
theorem exists_isWeakOrderChoice_not_isLinearChoice :
    ∃ f : Finset (Fin 3) → Finset (Fin 3),
      IsWeakOrderChoice (Finset.univ : Finset (Fin 3)) f ∧
      IsPlottChoice (Finset.univ : Finset (Fin 3)) f ∧
      IsNonemptyChoiceOp (Finset.univ : Finset (Fin 3)) f ∧
      ¬ IsLinearChoice (Finset.univ : Finset (Fin 3)) f := by
  let r : Fin 3 → Fin 3 → Prop := fun _ _ ↦ True
  let f : Finset (Fin 3) → Finset (Fin 3) := maximalChoice r
  have hw : IsWeakOrderChoice (Finset.univ : Finset (Fin 3)) f :=
    ⟨r, ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩, fun _ _ ↦ rfl⟩
  refine ⟨f, hw, hw.isPlottChoice, hw.isNonemptyChoiceOp, fun ⟨s, hs, hfeq⟩ ↦ ?_⟩
  have h01_ne : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
  obtain ⟨m, _, hm_uniq⟩ := existsUnique_mem_maximalChoice_of_isLinearOrder s h01_ne
  have hm0 : (0 : Fin 3) ∈ maximalChoice s {0, 1} := by
    rw [← hfeq (subset_univ _)]
    exact mem_maximalChoice_iff.mpr ⟨by simp, fun _ _ _ ↦ trivial⟩
  have hm1 : (1 : Fin 3) ∈ maximalChoice s {0, 1} := by
    rw [← hfeq (subset_univ _)]
    exact mem_maximalChoice_iff.mpr ⟨by simp, fun _ _ _ ↦ trivial⟩
  have h01_eq : (0 : Fin 3) = 1 :=
    (hm_uniq 0 ⟨hm0, fun b hb ↦
      ((mem_maximalChoice_iff_of_isPreferenceRel
        (Order.IsPreferenceRel.of_stdTotal_of_isTrans s)).mp hm0).2 b hb⟩).trans
      (hm_uniq 1 ⟨hm1, fun b hb ↦
        ((mem_maximalChoice_iff_of_isPreferenceRel
          (Order.IsPreferenceRel.of_stdTotal_of_isTrans s)).mp hm1).2 b hb⟩).symm
  cases h01_eq

end ConcreteWitnesses

end PaperLib.Finset
