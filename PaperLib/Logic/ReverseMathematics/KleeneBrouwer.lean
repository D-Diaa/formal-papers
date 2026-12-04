module

public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.WellFounded
public import TauCeti.SetTheory.Descriptive.Tree

/-!
# Descriptive-Tree Bridges for Sequence Trees and the Kleene–Brouwer Order

This module bridges the universe-polymorphic sequence-tree and Kleene–Brouwer infrastructure from
`PaperLib.SetTheory.Ordinal.KleeneBrouwer` (`List.IsSeqTree`, `List.HasInfiniteBranch`,
`List.kleeneBrouwerLT`, `List.kleeneBrouwerLE`, `List.KleeneBrouwer`, `List.kleeneBrouwerRelAt`,
and the Kleene–Brouwer Well-Foundedness Theorem) with Layer 2 descriptive trees
`Descriptive.tree α` and `Descriptive.Tree.IsWellFounded` (`TauCeti.SetTheory.Descriptive.Tree`).

## Main declarations

* `List.IsSeqTree.toDescriptiveTree`, `List.IsSeqTree.val_toDescriptiveTree`,
  `List.IsSeqTree.coe_toDescriptiveTree`, `List.IsSeqTree.mem_toDescriptiveTree_iff`,
  `List.IsSeqTree.nil_mem_toDescriptiveTree`, `List.IsSeqTree.toDescriptiveTree_ne_bot`,
  `List.isSeqTree_val_descriptiveTree_iff`: canonical packaging of prefix-closed sequence trees as
  `Descriptive.tree α` and membership characterization of `List.IsSeqTree D.1`.
* `List.hasInfiniteBranch_coe_iff_not_isWellFounded`,
  `List.IsSeqTree.isWellFounded_toDescriptiveTree_iff`,
  `List.IsSeqTree.hasInfiniteBranch_iff_not_isWellFounded_toDescriptiveTree`,
  `Descriptive.Tree.isWellFounded_iff_not_hasInfiniteBranch`: equivalence between absence of
  infinite branches (`List.HasInfiniteBranch`) and `Descriptive.Tree.IsWellFounded`.
* `List.IsSeqTree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded_toDescriptiveTree`,
  `Descriptive.Tree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded`,
  `Descriptive.Tree.kleeneBrouwer_wellFoundedOn_iff_isWellFounded`: descriptive-tree
  Kleene–Brouwer well-foundedness bridges over any well-ordered alphabet `α`.
-/

@[expose] public section

universe u

namespace List

section DescriptiveTreeBridge

namespace IsSeqTree

variable {α : Type u}

/-- Packages a sequence tree $T \subseteq \mathrm{List}\;\alpha$ as `Descriptive.tree α`. -/
def toDescriptiveTree {T : Set (List α)} (hT : IsSeqTree T) : Descriptive.tree α :=
  ⟨T, fun _ _ h ↦ hT.mem_of_append_singleton h⟩

/-- Definitional unfolding of `List.IsSeqTree.toDescriptiveTree`. -/
theorem toDescriptiveTree_def {T : Set (List α)} (hT : IsSeqTree T) :
    hT.toDescriptiveTree = ⟨T, fun _ _ h ↦ hT.mem_of_append_singleton h⟩ :=
  rfl

/-- Underlying set field of `hT.toDescriptiveTree`. -/
@[simp, grind =]
theorem val_toDescriptiveTree {T : Set (List α)} (hT : IsSeqTree T) :
    hT.toDescriptiveTree.1 = T :=
  Eq.refl hT.toDescriptiveTree.1

/-- Coercing `hT.toDescriptiveTree` back to `Set (List α)` recovers $T$. -/
@[grind =]
theorem coe_toDescriptiveTree {T : Set (List α)} (hT : IsSeqTree T) :
    (hT.toDescriptiveTree : Set (List α)) = T :=
  Eq.refl (hT.toDescriptiveTree : Set (List α))

/-- Membership in `hT.toDescriptiveTree` agrees with membership in $T$. -/
@[simp, grind =]
theorem mem_toDescriptiveTree_iff {T : Set (List α)} (hT : IsSeqTree T) {σ : List α} :
    σ ∈ hT.toDescriptiveTree ↔ σ ∈ T :=
  Iff.refl (σ ∈ hT.toDescriptiveTree)

/-- The descriptive tree associated to a sequence tree contains the root $[]$. -/
theorem nil_mem_toDescriptiveTree {T : Set (List α)} (hT : IsSeqTree T) :
    ([] : List α) ∈ hT.toDescriptiveTree :=
  hT.nil_mem

/-- The descriptive tree associated to any sequence tree is non-bottom. -/
theorem toDescriptiveTree_ne_bot {T : Set (List α)} (hT : IsSeqTree T) :
    hT.toDescriptiveTree ≠ ⊥ :=
  Descriptive.Tree.tree_eq_bot.not.mpr (not_not.mpr hT.nil_mem_toDescriptiveTree)

end IsSeqTree

/-- Characterization: `List.IsSeqTree D.1` holds for $D : \mathrm{Descriptive.tree}\;\alpha$
iff $[] \in D$. -/
@[grind =]
theorem isSeqTree_val_descriptiveTree_iff {α : Type u} (D : Descriptive.tree α) :
    IsSeqTree D.1 ↔ ([] : List α) ∈ D :=
  ⟨fun h ↦ h.nil_mem, fun hnil ↦ isSeqTree_iff.mpr
    ⟨hnil, fun _ _ h ↦ Descriptive.Tree.mem_of_append h⟩⟩

/-- `(D : Set (List α))` has an infinite branch iff `Descriptive.Tree.IsWellFounded D` fails. -/
theorem hasInfiniteBranch_coe_iff_not_isWellFounded {α : Type u} (D : Descriptive.tree α) :
    HasInfiniteBranch (D : Set (List α)) ↔ ¬ Descriptive.Tree.IsWellFounded D := by
  rw [hasInfiniteBranch_iff, Descriptive.Tree.not_isWellFounded_iff]
  rfl

/-- For a sequence tree $T$, `hT.toDescriptiveTree` is well-founded iff $T$ has no infinite
branch. -/
theorem IsSeqTree.isWellFounded_toDescriptiveTree_iff {α : Type u} {T : Set (List α)}
    (hT : IsSeqTree T) :
    Descriptive.Tree.IsWellFounded hT.toDescriptiveTree ↔ ¬ HasInfiniteBranch T := by
  rw [← not_iff_not, Classical.not_not, ← hasInfiniteBranch_coe_iff_not_isWellFounded,
    hT.coe_toDescriptiveTree]

/-- For a sequence tree $T$, $T$ has an infinite branch iff `hT.toDescriptiveTree` is not
well-founded. -/
theorem IsSeqTree.hasInfiniteBranch_iff_not_isWellFounded_toDescriptiveTree {α : Type u}
    {T : Set (List α)} (hT : IsSeqTree T) :
    HasInfiniteBranch T ↔ ¬ Descriptive.Tree.IsWellFounded hT.toDescriptiveTree := by
  simpa only [hT.coe_toDescriptiveTree] using
    hasInfiniteBranch_coe_iff_not_isWellFounded hT.toDescriptiveTree

/-- For any sequence tree $T$ over a well-ordered alphabet `α`, `List.kleeneBrouwerLT` is
well-founded on $T$ iff `hT.toDescriptiveTree` is well-founded. -/
theorem IsSeqTree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded_toDescriptiveTree {α : Type u}
    [LinearOrder α] [WellFoundedLT α] {T : Set (List α)} (hT : IsSeqTree T) :
    T.WellFoundedOn kleeneBrouwerLT ↔ Descriptive.Tree.IsWellFounded hT.toDescriptiveTree := by
  rw [wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch hT,
    hT.isWellFounded_toDescriptiveTree_iff]

end DescriptiveTreeBridge

end List

namespace Descriptive.Tree

/-- `Descriptive.Tree.IsWellFounded D` holds iff `(D : Set (List α))` has no infinite branch. -/
theorem isWellFounded_iff_not_hasInfiniteBranch {α : Type u} (D : Descriptive.tree α) :
    Descriptive.Tree.IsWellFounded D ↔ ¬ List.HasInfiniteBranch (D : Set (List α)) := by
  rw [List.hasInfiniteBranch_coe_iff_not_isWellFounded, Classical.not_not]

/-- **Descriptive-tree Kleene–Brouwer bridge**: for any $D : \mathrm{Descriptive.tree}\;\alpha$
over a well-ordered alphabet `α` (empty or nonempty), `List.kleeneBrouwerLT` is well-founded on
`(D : Set (List α))` iff `Descriptive.Tree.IsWellFounded D` holds. -/
theorem wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded {α : Type u}
    [LinearOrder α] [WellFoundedLT α] (D : Descriptive.tree α) :
    (D : Set (List α)).WellFoundedOn List.kleeneBrouwerLT ↔ Descriptive.Tree.IsWellFounded D := by
  by_cases hnil : ([] : List α) ∈ D
  · have hT : List.IsSeqTree (D : Set (List α)) :=
      (List.isSeqTree_val_descriptiveTree_iff D).mpr hnil
    rw [List.wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch hT,
      Descriptive.Tree.isWellFounded_iff_not_hasInfiniteBranch]
  · rw [Descriptive.Tree.tree_eq_bot.mpr hnil]
    have hcoe : ((⊥ : Descriptive.tree α) : Set (List α)) = ∅ := rfl
    rw [hcoe]
    exact ⟨fun _ ↦ Descriptive.Tree.isWellFounded_bot,
      fun _ ↦ Set.wellFoundedOn_empty List.kleeneBrouwerLT⟩

/-- Bundled `List.KleeneBrouwer` descriptive-tree bridge: for any
$D : \mathrm{Descriptive.tree}\;\alpha$ over a well-ordered alphabet `α`,
`List.KleeneBrouwer.toList ⁻¹' (D : Set (List α))` is well-founded under `<` iff
`Descriptive.Tree.IsWellFounded D` holds. -/
theorem kleeneBrouwer_wellFoundedOn_iff_isWellFounded {α : Type u}
    [LinearOrder α] [WellFoundedLT α] (D : Descriptive.tree α) :
    (List.KleeneBrouwer.toList ⁻¹' (D : Set (List α))).WellFoundedOn (· < ·) ↔
      Descriptive.Tree.IsWellFounded D := by
  rw [List.KleeneBrouwer.wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT,
    Descriptive.Tree.wellFoundedOn_kleeneBrouwerLT_iff_isWellFounded]

end Descriptive.Tree
