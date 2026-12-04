module

public import PaperLib.SetTheory.Descriptive.PrunedTreeDeterminacy
public import PaperLib.SetTheory.Determinacy.WadgeLipschitzHierarchy.WadgeHierarchy

import PaperLib.SetTheory.Descriptive.PrunedTree
import PaperLib.SetTheory.FineStructureDeterminacy.BanachMazur
import PaperLib.SetTheory.FineStructureDeterminacy.BorelCovering
import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff
import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import TauCeti.SetTheory.Descriptive.Tree
import TauCeti.Topology.Instances.CantorSpace

/-!
# Wadge–Lipschitz Games, Self-Dual Clopen Partitions, and Martin Borel Unfolding

This module develops the structural theory of Wadge–Lipschitz games, self-dual Borel degrees via
Steel–Van Wesep diagonalization, and Martin's closed/open/Borel unfolding determinacy on pruned
trees, proved entirely under standard Lean axioms.

## Main declarations

- `SetTheory.HyperfiniteWadgeLusin.selfDualPrefixTree`,
  `SetTheory.HyperfiniteWadgeLusin.selfDualDescriptiveTree`,
  `SetTheory.HyperfiniteWadgeLusin.selfDualMinimalExit`:
  the prefix-closed tree of words `w` such that `A ≤_W (prependWord w ⁻¹' A)` and its minimal
  nonempty exit-prefix antichain.
- `SetTheory.HyperfiniteWadgeLusin.wadgeLemma_determinedDiff_semiLinearOrdering`:
  unified semi-linear ordering and Martin–Monk well-foundedness for determined symmetric-difference
  Lipschitz games, Wadge games with passing, Borel sets over countable discrete alphabets, Hausdorff
  differences `hausdorffDiff`, and the open Boolean algebra `IsOpenBooleanComb`.
- `SetTheory.HyperfiniteWadgeLusin.wellFounded_selfDualPrefixTree_of_isWadgeSelfDual`,
  `SetTheory.HyperfiniteWadgeLusin.selfDualWadge_clopenPartition_lipschitzSplit`,
  `SetTheory.HyperfiniteWadgeLusin.selfDualWadge_cantor_wadgeJoin_split`:
  well-foundedness of `selfDualPrefixTree A` for Borel Wadge self-dual sets `A` (via continuous
  Baire-obstruction diagonalization), the induced pairwise-disjoint clopen minimal-exit partition
  with strict Lipschitz/Wadge drop and `≤_L Aᶜ`, existence of a maximal node splitting into
  strictly simpler branches, and the Cantor-space `wadgeJoin` decomposition into complementary
  non-self-dual Borel sets.
- `SetTheory.HyperfiniteWadgeLusin.exists_openUnraveling`,
  `SetTheory.HyperfiniteWadgeLusin.closedOpenUnfolding_martinStep_determinacy`,
  `SetTheory.HyperfiniteWadgeLusin.isDeterminedIn_continuous_preimage_borel`:
  Martin's closed and open unraveling determinacy on arbitrary pruned trees and determinacy of
  continuous Borel pullbacks on pruned-tree bodies.
- Non-vacuity and sharpness witnesses on Cantor space `ℕ → Bool` and `Descriptive.baireTree`.
-/

public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace SetTheory.HyperfiniteWadgeLusin

/-! ### Private auxiliary lemmas -/

private lemma apply_eq_of_seqPrefix_eq {α : Type*} {x y : ℕ → α} {n i : ℕ} (hi : i < n)
    (h : Descriptive.seqPrefix x n = Descriptive.seqPrefix y n) : x i = y i := by
  have hi₁ : i < (Descriptive.seqPrefix x n).length := by
    rw [Descriptive.length_seqPrefix]; exact hi
  have hi₂ : i < (Descriptive.seqPrefix y n).length := by
    rw [Descriptive.length_seqPrefix]; exact hi
  have hget : (Descriptive.seqPrefix x n)[i]'hi₁ = (Descriptive.seqPrefix y n)[i]'hi₂ := by
    simp [h]
  rwa [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix] at hget

private lemma mem_wordCylinder_seqPrefix_of_lt {α : Type*} {x y : ℕ → α} {N : ℕ}
    (h : ∀ i < N, y i = x i) : y ∈ wordCylinder (Descriptive.seqPrefix x N) := by
  rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix]
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
  exact h i (by simpa using hi₁)

private lemma isContractiveMap_prependWord_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) :
    Descriptive.IsContractiveMap (prependWord w) := by
  rw [Descriptive.isContractiveMap_iff_forall_apply_congr]
  intro x y n hxy
  rcases lt_or_ge n w.length with hlt | hge
  · rw [prependWord_apply_of_lt hlt, prependWord_apply_of_lt hlt]
  · have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    rw [prependWord_apply_of_le hge, prependWord_apply_of_le hge]
    exact apply_eq_of_seqPrefix_eq (by omega) hxy

private lemma isCausalMap_prependWord {α : Type*} (w : List α) :
    Descriptive.IsCausalMap (prependWord w) := by
  by_cases hw : w = []
  · subst hw
    have hid : prependWord ([] : List α) = id := funext prependWord_nil
    rw [hid]
    exact Descriptive.isCausalMap_id
  · exact (isContractiveMap_prependWord_of_ne_nil hw).isCausalMap

private lemma lipschitzReducible_prependWord {α : Type*} (w : List α) (A : Set (ℕ → α)) :
    Descriptive.LipschitzReducible (prependWord w ⁻¹' A) A :=
  ⟨prependWord w, isCausalMap_prependWord w, rfl⟩

private lemma wadgeReducible_prependWord {α : Type*} [TopologicalSpace α]
    (w : List α) (A : Set (ℕ → α)) :
    Descriptive.WadgeReducible (prependWord w ⁻¹' A) A :=
  ⟨prependWord w, continuous_prependWord w, rfl⟩

private lemma prependWord_head_tail {α : Type*} (x : ℕ → α) :
    prependWord [x 0] (fun n ↦ x (n + 1)) = x := by
  ext n
  cases n with
  | zero => exact prependWord_apply_of_lt (by simp)
  | succ k => simpa [Nat.add_comm] using prependWord_apply_length_add [x 0] (fun m ↦ x (m + 1)) k

private lemma prefix_dropLast_of_prefix_ne {α : Type*} {u w : List α}
    (huw : u <+: w) (hne : u ≠ w) : u <+: w.dropLast := by
  rcases huw with ⟨t, rfl⟩
  have ht : t ≠ [] := by
    intro hnil
    apply hne
    simp [hnil]
  rw [List.dropLast_append_of_ne_nil ht]
  exact List.prefix_append u t.dropLast

private lemma isOpen_eval_pred {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (m : ℕ) (p : α → Prop) : IsOpen {x : ℕ → α | p (x m)} :=
  (isOpen_discrete {a : α | p a}).preimage (continuous_apply m)

private lemma isClosed_eval_pred {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (m : ℕ) (p : α → Prop) : IsClosed {x : ℕ → α | p (x m)} :=
  (isClosed_discrete {a : α | p a}).preimage (continuous_apply m)

/-! ### Section 1: Self-Dual Prefix Tree and Minimal Exit Antichain -/

section SelfDualPrefixTree

variable {α : Type*} [TopologicalSpace α]

/-- The **self-dual prefix tree** of `A ⊆ (ℕ → α)`: the set of all finite words `w : List α`
such that `A` Wadge-reduces to the shifted pullback `prependWord w ⁻¹' A`. -/
def selfDualPrefixTree (A : Set (ℕ → α)) : Set (List α) :=
  {w : List α | Descriptive.WadgeReducible A (prependWord w ⁻¹' A)}

/-- Definitional unfolding of `selfDualPrefixTree`. -/
theorem selfDualPrefixTree_def (A : Set (ℕ → α)) :
    selfDualPrefixTree A =
      {w : List α | Descriptive.WadgeReducible A (prependWord w ⁻¹' A)} := by rfl

/-- Membership characterization for `selfDualPrefixTree`. -/
@[simp, grind =]
theorem mem_selfDualPrefixTree_iff {A : Set (ℕ → α)} {w : List α} :
    w ∈ selfDualPrefixTree A ↔ Descriptive.WadgeReducible A (prependWord w ⁻¹' A) := by
  rfl

/-- Equivalent membership characterization in set-comprehension form. -/
theorem mem_selfDualPrefixTree_iff_mem {A : Set (ℕ → α)} {w : List α} :
    w ∈ selfDualPrefixTree A ↔
      Descriptive.WadgeReducible A {x : ℕ → α | prependWord w x ∈ A} := by
  rfl

/-- The empty prefix always belongs to `selfDualPrefixTree A`. -/
theorem nil_mem_selfDualPrefixTree (A : Set (ℕ → α)) :
    [] ∈ selfDualPrefixTree A := by
  rw [mem_selfDualPrefixTree_iff, show prependWord ([] : List α) ⁻¹' A = A by
    ext x; simp [prependWord_nil]]

/-- Prefix-closedness by concatenation: if `u ++ v ∈ selfDualPrefixTree A`, then
`u ∈ selfDualPrefixTree A`. -/
theorem prefix_mem_selfDualPrefixTree {A : Set (ℕ → α)} {u v : List α}
    (h : u ++ v ∈ selfDualPrefixTree A) : u ∈ selfDualPrefixTree A := by
  rw [mem_selfDualPrefixTree_iff] at h ⊢
  have hcomp : prependWord (u ++ v) ⁻¹' A = prependWord v ⁻¹' (prependWord u ⁻¹' A) := by
    ext x; simp [prependWord_append]
  rw [hcomp] at h
  exact h.trans (wadgeReducible_prependWord v (prependWord u ⁻¹' A))

/-- Prefix-closedness along `List.IsPrefix`. -/
theorem mem_selfDualPrefixTree_of_prefix {A : Set (ℕ → α)} {u v : List α}
    (h : u <+: v) (hv : v ∈ selfDualPrefixTree A) : u ∈ selfDualPrefixTree A := by
  rcases h with ⟨t, rfl⟩
  exact prefix_mem_selfDualPrefixTree hv

/-- Taking any prefix length preserves membership in `selfDualPrefixTree A`. -/
theorem take_mem_selfDualPrefixTree {A : Set (ℕ → α)} {w : List α}
    (hw : w ∈ selfDualPrefixTree A) (n : ℕ) : w.take n ∈ selfDualPrefixTree A :=
  mem_selfDualPrefixTree_of_prefix (List.take_prefix n w) hw

/-- Dropping the last element preserves membership in `selfDualPrefixTree A`. -/
theorem dropLast_mem_selfDualPrefixTree {A : Set (ℕ → α)} {w : List α}
    (hw : w ∈ selfDualPrefixTree A) : w.dropLast ∈ selfDualPrefixTree A :=
  mem_selfDualPrefixTree_of_prefix (List.dropLast_prefix w) hw

/-- Complement invariance of `selfDualPrefixTree`. -/
@[simp, grind =]
theorem selfDualPrefixTree_compl (A : Set (ℕ → α)) :
    selfDualPrefixTree Aᶜ = selfDualPrefixTree A := by
  ext w
  simp only [mem_selfDualPrefixTree_iff, preimage_compl, Descriptive.wadgeReducible_compl_iff]

/-- The `Descriptive.tree α` wrapper around `selfDualPrefixTree A`. -/
def selfDualDescriptiveTree (A : Set (ℕ → α)) : Descriptive.tree α :=
  ⟨selfDualPrefixTree A, fun _ _ h ↦ prefix_mem_selfDualPrefixTree h⟩

/-- Definitional coercion of `selfDualDescriptiveTree A` to `Set (List α)`. -/
theorem coe_selfDualDescriptiveTree (A : Set (ℕ → α)) :
    (selfDualDescriptiveTree A : Set (List α)) = selfDualPrefixTree A := by rfl

/-- Membership characterization for `selfDualDescriptiveTree`. -/
@[simp, grind =]
theorem mem_selfDualDescriptiveTree_iff {A : Set (ℕ → α)} {w : List α} :
    w ∈ selfDualDescriptiveTree A ↔ w ∈ selfDualPrefixTree A := by
  rfl

/-- The **minimal-exit prefix antichain** of `A`: nonempty words `w ∉ selfDualPrefixTree A` whose
immediate prefix `w.dropLast` belongs to `selfDualPrefixTree A`. -/
def selfDualMinimalExit (A : Set (ℕ → α)) : Set (List α) :=
  {w : List α | w ≠ [] ∧ w ∉ selfDualPrefixTree A ∧ w.dropLast ∈ selfDualPrefixTree A}

/-- Definitional unfolding of `selfDualMinimalExit`. -/
theorem selfDualMinimalExit_def (A : Set (ℕ → α)) :
    selfDualMinimalExit A =
      {w : List α | w ≠ [] ∧ w ∉ selfDualPrefixTree A ∧ w.dropLast ∈ selfDualPrefixTree A} := by
  rfl

/-- Membership characterization for `selfDualMinimalExit`. -/
@[simp, grind =]
theorem mem_selfDualMinimalExit_iff {A : Set (ℕ → α)} {w : List α} :
    w ∈ selfDualMinimalExit A ↔
      w ≠ [] ∧ w ∉ selfDualPrefixTree A ∧ w.dropLast ∈ selfDualPrefixTree A := by
  rfl

/-- Distinct elements of `selfDualMinimalExit A` determine pairwise-disjoint cylinders. -/
theorem pairwiseDisjoint_wordCylinder_selfDualMinimalExit (A : Set (ℕ → α)) :
    (selfDualMinimalExit A).PairwiseDisjoint wordCylinder := by
  intro v hv w hw hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro y ⟨hyv, hyw⟩
  rcases prefix_or_prefix_of_mem_wordCylinder hyv hyw with hvw | hwv
  · exact hv.2.1 (mem_selfDualPrefixTree_of_prefix (prefix_dropLast_of_prefix_ne hvw hne) hw.2.2)
  · exact hw.2.1
      (mem_selfDualPrefixTree_of_prefix (prefix_dropLast_of_prefix_ne hwv hne.symm) hv.2.2)

end SelfDualPrefixTree

/-! ### Section 2: Determined Difference Games, Hausdorff Algebra, and Semi-Linear Ordering -/

section WadgeSemiLinearOrdering

/-- **Wadge's Lemma for determined symmetric-difference Lipschitz games**: determinacy of
`symmDiff (evenSubseq ⁻¹' X) (oddSubseq ⁻¹' Y)` implies both Lipschitz semi-linearity
`X ≤_L Y ∨ Y ≤_L Xᶜ` and Wadge semi-linearity `X ≤_W Y ∨ Y ≤_W Xᶜ`. -/
theorem wadgeLemma_of_determined_symmDiff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X Y : Set (ℕ → α)}
    (h : Descriptive.IsDetermined
      (symmDiff (Descriptive.evenSubseq ⁻¹' X) (Descriptive.oddSubseq ⁻¹' Y))) :
    (Descriptive.LipschitzReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ) ∧
      (Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ) := by
  rw [← Descriptive.lipschitzPayoff_eq_symmDiff] at h
  have hL := Descriptive.IsDetermined.lipschitzReducible_or_compl h
  exact ⟨hL, hL.imp Descriptive.LipschitzReducible.wadgeReducible
    Descriptive.LipschitzReducible.wadgeReducible⟩

/-- **Hausdorff Difference Determinacy and Semi-Linearity**: alternating differences
`hausdorffDiff Us` of descending open chains over any discrete alphabet `α` are determined and
satisfy both Lipschitz and Wadge semi-linear ordering. -/
theorem hausdorffDiff_determined_semiLinearOrder {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {Us Vs : List (Set (ℕ → α))}
    (hUs : List.IsChain (· ⊇ ·) Us) (hUs_open : ∀ U ∈ Us, IsOpen U)
    (hVs : List.IsChain (· ⊇ ·) Vs) (hVs_open : ∀ V ∈ Vs, IsOpen V) :
    Descriptive.IsDetermined (Descriptive.hausdorffDiff Us) ∧
      Descriptive.IsDetermined (Descriptive.hausdorffDiff Vs) ∧
      (Descriptive.LipschitzReducible (Descriptive.hausdorffDiff Us)
          (Descriptive.hausdorffDiff Vs) ∨
        Descriptive.LipschitzReducible (Descriptive.hausdorffDiff Vs)
          (Descriptive.hausdorffDiff Us)ᶜ) ∧
      (Descriptive.WadgeReducible (Descriptive.hausdorffDiff Us)
          (Descriptive.hausdorffDiff Vs) ∨
        Descriptive.WadgeReducible (Descriptive.hausdorffDiff Vs)
          (Descriptive.hausdorffDiff Us)ᶜ) := by
  have hU_obc : Descriptive.IsOpenBooleanComb (Descriptive.hausdorffDiff Us) :=
    Descriptive.isOpenBooleanComb_hausdorffDiff hUs_open
  have hV_obc : Descriptive.IsOpenBooleanComb (Descriptive.hausdorffDiff Vs) :=
    Descriptive.isOpenBooleanComb_hausdorffDiff hVs_open
  have hL :
      Descriptive.LipschitzReducible (Descriptive.hausdorffDiff Us)
          (Descriptive.hausdorffDiff Vs) ∨
        Descriptive.LipschitzReducible (Descriptive.hausdorffDiff Vs)
          (Descriptive.hausdorffDiff Us)ᶜ :=
    hU_obc.lipschitzReducible_or_compl hV_obc
  exact ⟨Descriptive.isDetermined_hausdorffDiff hUs hUs_open,
    Descriptive.isDetermined_hausdorffDiff hVs hVs_open, hL,
    hL.imp Descriptive.LipschitzReducible.wadgeReducible
      Descriptive.LipschitzReducible.wadgeReducible⟩

/-- **Open Boolean Algebra Determinacy, Semi-Linearity, and Martin–Monk Well-Foundedness**:
over any discrete alphabet `α`, both `<_L` and `<_W` are well-founded on `IsOpenBooleanComb`. -/
theorem openBooleanComb_determined_semiLinearOrder {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] :
    (∀ X Y : Set (ℕ → α), Descriptive.IsOpenBooleanComb X → Descriptive.IsOpenBooleanComb Y →
        Descriptive.IsDetermined
          (symmDiff (Descriptive.evenSubseq ⁻¹' X) (Descriptive.oddSubseq ⁻¹' Y)) ∧
          (Descriptive.LipschitzReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ) ∧
          (Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ)) ∧
      {U : Set (ℕ → α) | Descriptive.IsOpenBooleanComb U}.WellFoundedOn
        Descriptive.LipschitzStrictLT ∧
      {U : Set (ℕ → α) | Descriptive.IsOpenBooleanComb U}.WellFoundedOn
        Descriptive.WadgeStrictLT := by
  refine ⟨fun X Y hX hY ↦ ?_,
    Descriptive.wellFoundedOn_lipschitzStrictLT_isOpenBooleanComb, ?_⟩
  · have hdet : Descriptive.IsDetermined
        (symmDiff (Descriptive.evenSubseq ⁻¹' X) (Descriptive.oddSubseq ⁻¹' Y)) := by
      rw [← Descriptive.lipschitzPayoff_eq_symmDiff]
      exact hX.isDetermined_lipschitzPayoff hY
    exact ⟨hdet, wadgeLemma_of_determined_symmDiff hdet⟩
  · refine SetTheory.WadgeMeasurablePcfGen.martinMonk_wellFoundedOn_wadgeStrictLT
      (fun _ hU _ hV ↦ ?_)
      (fun _ hU _ hΦ ↦ (hU.preimage hΦ).measurableSet.baireMeasurableSet)
    rw [SetTheory.WadgeMeasurablePcfGen.lipschitzGame_def,
      SetTheory.WadgeMeasurablePcfGen.lipschitzGame_def]
    exact ⟨hU.isDetermined_lipschitzPayoff hV, hU.compl.isDetermined_lipschitzPayoff hV⟩

/-- **Unified Wadge Semi-Linear Ordering and Martin–Monk Theorem**: combines (a) determined
symmetric-difference Lipschitz games and Wadge games with passing, (b) Borel semi-linear
ordering and Martin–Monk well-foundedness of `<_W` over countable discrete alphabets, and
(c) Hausdorff-difference determinacy and open-Boolean-algebra semi-linear ordering and
well-foundedness of `<_L`. -/
theorem wadgeLemma_determinedDiff_semiLinearOrdering
    {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Countable α] [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)] :
    (∀ X Y : Set (ℕ → α),
        (Descriptive.IsDetermined
            (symmDiff (Descriptive.evenSubseq ⁻¹' X) (Descriptive.oddSubseq ⁻¹' Y)) ∨
          Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.wadgeGame X Y)) →
        (Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ) ∧
          (Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ)) ∧
      ((∀ X Y : Set (ℕ → α), MeasurableSet X → MeasurableSet Y →
          (Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ) ∧
            (Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ)) ∧
        {U : Set (ℕ → α) | MeasurableSet U}.WellFoundedOn Descriptive.WadgeStrictLT) ∧
      ((∀ Us : List (Set (ℕ → α)), List.IsChain (· ⊇ ·) Us → (∀ U ∈ Us, IsOpen U) →
          Descriptive.IsDetermined (Descriptive.hausdorffDiff Us)) ∧
        (∀ X Y : Set (ℕ → α),
          Descriptive.IsOpenBooleanComb X → Descriptive.IsOpenBooleanComb Y →
          Descriptive.LipschitzReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ) ∧
        {U : Set (ℕ → α) | Descriptive.IsOpenBooleanComb U}.WellFoundedOn
          Descriptive.LipschitzStrictLT) := by
  refine ⟨fun X Y h ↦ ?_, ⟨fun X Y hX hY ↦ ?_, ?_⟩, ?_⟩
  · have h' : Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.lipschitzGame X Y) ∨
        Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.wadgeGame X Y) := by
      rw [SetTheory.WadgeMeasurablePcfGen.lipschitzGame_eq_symmDiff]
      exact h
    exact ⟨SetTheory.WadgeMeasurablePcfGen.wadgeLemma_determined_semiLinearOrder h',
      SetTheory.WadgeMeasurablePcfGen.wadgeSemiLinear_of_determined h'⟩
  · have hsemi := SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder hX hY
    exact ⟨hsemi, hsemi.imp id Descriptive.LipschitzReducible.wadgeReducible⟩
  · exact SetTheory.WadgeMeasurablePcfGen.wellFoundedOn_wadgeStrictLT_borel
  · exact ⟨fun _ hc ho ↦ Descriptive.isDetermined_hausdorffDiff hc ho,
      fun _ _ hX hY ↦ hX.lipschitzReducible_or_compl hY,
      Descriptive.wellFoundedOn_lipschitzStrictLT_isOpenBooleanComb⟩

end WadgeSemiLinearOrdering

/-! ### Section 3: Self-Dual Well-Foundedness, Clopen Partition, and Lipschitz Splitting -/

section SelfDualPartitionAndSplit

private def compStep {α : Type*} (F : ℕ → Bool → (ℕ → α) → (ℕ → α))
    (u : ℕ → Bool) : ℕ → ℕ → (ℕ → α) → (ℕ → α)
  | _, 0, z => z
  | s, d + 1, z => F s (u s) (compStep F u (s + 1) d z)

private lemma continuous_compStep {α : Type*} [TopologicalSpace α]
    {F : ℕ → Bool → (ℕ → α) → (ℕ → α)} (hF : ∀ r b, Continuous (F r b))
    (u : ℕ → Bool) (s d : ℕ) : Continuous (compStep F u s d) := by
  induction d generalizing s with
  | zero => exact continuous_id
  | succ d ih => exact (hF s (u s)).comp (ih (s + 1))

private lemma compStep_congr_F {α : Type*}
    {F₁ F₂ : ℕ → Bool → (ℕ → α) → (ℕ → α)} (u : ℕ → Bool) (s d : ℕ)
    (hF : ∀ r, s ≤ r → r < s + d → ∀ b, F₁ r b = F₂ r b) (z : ℕ → α) :
    compStep F₁ u s d z = compStep F₂ u s d z := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    have hcur := hF s le_rfl (by omega) (u s)
    have htail := ih (s + 1) (fun r hr₁ hr₂ b ↦ hF r (by omega) (by omega) b)
    simp only [compStep, hcur, htail]

private lemma compStep_congr_u {α : Type*}
    (F : ℕ → Bool → (ℕ → α) → (ℕ → α)) {u₁ u₂ : ℕ → Bool} (s d : ℕ)
    (hu : ∀ r, s ≤ r → r < s + d → u₁ r = u₂ r) (z : ℕ → α) :
    compStep F u₁ s d z = compStep F u₂ s d z := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    have hcur := hu s le_rfl (by omega)
    have htail := ih (s + 1) (fun r hr₁ hr₂ ↦ hu r (by omega) (by omega))
    simp only [compStep, hcur, htail]

private lemma compStep_split_aux {α : Type*}
    (F : ℕ → Bool → (ℕ → α) → (ℕ → α)) (u : ℕ → Bool) (s d M' : ℕ) (z : ℕ → α) :
    compStep F u s (d + (M' - (s + d))) z =
      compStep F u s d (compStep F u (s + d) (M' - (s + d)) z) := by
  induction d generalizing s with
  | zero => simp [compStep]
  | succ d ih =>
    have hstep : s + (d + 1) = (s + 1) + d := by omega
    rw [Nat.add_right_comm, hstep]
    exact congrArg (F s (u s)) (ih (s + 1))

private lemma compStep_split {α : Type*}
    (F : ℕ → Bool → (ℕ → α) → (ℕ → α)) (u : ℕ → Bool)
    {s M M' : ℕ} (hsM : s ≤ M) (_hMM' : M ≤ M') (z : ℕ → α) :
    compStep F u s (M' - s) z = compStep F u s (M - s) (compStep F u M (M' - M) z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsM
  have h1 : s + d - s = d := by omega
  have h2 : M' - s = d + (M' - (s + d)) := by omega
  rw [h1, h2]
  exact compStep_split_aux F u s d M' z

private noncomputable def finPrefixMap {α : Type*}
    (h g : ℕ → (ℕ → α) → (ℕ → α)) (M : ℕ) (prev : Fin M → ℕ) :
    ℕ → Bool → (ℕ → α) → (ℕ → α) :=
  fun r b ↦
    if hr : r < M then (if b then g (prev ⟨r, hr⟩) else h (prev ⟨r, hr⟩)) else id

private lemma continuous_finPrefixMap {α : Type*} [TopologicalSpace α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (M : ℕ) (prev : Fin M → ℕ) (r : ℕ) (b : Bool) :
    Continuous (finPrefixMap h g M prev r b) := by
  dsimp only [finPrefixMap]
  split_ifs
  · exact hg _
  · exact hh _
  · exact continuous_id

private def extendFinBool (M : ℕ) (u : Fin M → Bool) (r : ℕ) : Bool :=
  if hr : r < M then u ⟨r, hr⟩ else false

private lemma chooseNext_spec {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) (M : ℕ) (prev : Fin M → ℕ) :
    ∃ k : ℕ, M ≤ k ∧
      ∀ (s : Fin M) (u : Fin M → Bool),
        ∀ z ∈ wordCylinder (Descriptive.seqPrefix y k), ∀ j < M,
          compStep (finPrefixMap h g M prev) (extendFinBool M u) s.1 (M - s.1) z j =
            compStep (finPrefixMap h g M prev) (extendFinBool M u) s.1 (M - s.1) y j := by
  classical
  let P := Fin M × (Fin M → Bool)
  have hK : ∀ p : P, ∃ k : ℕ,
      wordCylinder (Descriptive.seqPrefix y k) ⊆
        (compStep (finPrefixMap h g M prev) (extendFinBool M p.2) p.1.1 (M - p.1.1)) ⁻¹'
          wordCylinder (Descriptive.seqPrefix
            (compStep (finPrefixMap h g M prev) (extendFinBool M p.2) p.1.1 (M - p.1.1) y) M) := by
    intro p
    let C := compStep (finPrefixMap h g M prev) (extendFinBool M p.2) p.1.1 (M - p.1.1)
    have hC : Continuous C :=
      continuous_compStep (continuous_finPrefixMap hh hg M prev) (extendFinBool M p.2) _ _
    have hopen : IsOpen (C ⁻¹' wordCylinder (Descriptive.seqPrefix (C y) M)) :=
      (isOpen_wordCylinder _).preimage hC
    exact Descriptive.exists_wordCylinder_seqPrefix_subset hopen
      (Descriptive.self_mem_wordCylinder_seqPrefix (C y) M)
  choose K hK_spec using hK
  refine ⟨max M (Finset.sup Finset.univ K), le_max_left _ _, fun s u z hz j hjM ↦ ?_⟩
  have hle : K (s, u) ≤ max M (Finset.sup Finset.univ K) :=
    le_max_of_le_right (Finset.le_sup (Finset.mem_univ (s, u)))
  have hzK : z ∈ wordCylinder (Descriptive.seqPrefix y (K (s, u))) :=
    (Descriptive.seqPrefix_prefix_of_le y hle).wordCylinder_subset hz
  have hCz := hK_spec (s, u) hzK
  rw [mem_preimage, Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix]
    at hCz
  exact apply_eq_of_seqPrefix_eq hjM hCz

private noncomputable def chooseNext {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) (M : ℕ) (prev : Fin M → ℕ) : ℕ :=
  (chooseNext_spec hh hg y M prev).choose

private lemma chooseNext_prop {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) (M : ℕ) (prev : Fin M → ℕ) :
    M ≤ chooseNext hh hg y M prev ∧
      ∀ (s : Fin M) (u : Fin M → Bool),
        ∀ z ∈ wordCylinder (Descriptive.seqPrefix y (chooseNext hh hg y M prev)), ∀ j < M,
          compStep (finPrefixMap h g M prev) (extendFinBool M u) s.1 (M - s.1) z j =
            compStep (finPrefixMap h g M prev) (extendFinBool M u) s.1 (M - s.1) y j :=
  (chooseNext_spec hh hg y M prev).choose_spec

private noncomputable def buildSeq {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) : (M : ℕ) → Fin M → ℕ
  | 0 => Fin.elim0
  | M + 1 => Fin.snoc (buildSeq hh hg y M) (chooseNext hh hg y M (buildSeq hh hg y M))

private lemma buildSeq_succ_castSucc {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) {M : ℕ} (k : Fin M) :
    buildSeq hh hg y (M + 1) k.castSucc = buildSeq hh hg y M k := by
  rw [buildSeq]
  exact Fin.snoc_castSucc (α := fun _ ↦ ℕ)
    (chooseNext hh hg y M (buildSeq hh hg y M)) (buildSeq hh hg y M) k

private lemma buildSeq_eq {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) (i d : ℕ) :
    buildSeq hh hg y (i + 1 + d) ⟨i, by omega⟩ =
      buildSeq hh hg y (i + 1) ⟨i, Nat.lt_succ_self i⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep :
        buildSeq hh hg y (i + 1 + (d + 1)) ⟨i, by omega⟩ =
          buildSeq hh hg y (i + 1 + d + 1) (⟨i, by omega⟩ : Fin (i + 1 + d)).castSucc := rfl
    rw [hstep, buildSeq_succ_castSucc]
    exact ih

private lemma buildSeq_eq_of_lt {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) {i M : ℕ} (hiM : i < M) :
    buildSeq hh hg y M ⟨i, hiM⟩ = buildSeq hh hg y (i + 1) ⟨i, Nat.lt_succ_self i⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiM
  simpa [Nat.add_assoc] using buildSeq_eq hh hg y i d

private lemma buildSeq_last {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {h g : ℕ → (ℕ → α) → (ℕ → α)}
    (hh : ∀ m, Continuous (h m)) (hg : ∀ m, Continuous (g m))
    (y : ℕ → α) (M : ℕ) :
    buildSeq hh hg y (M + 1) ⟨M, Nat.lt_succ_self M⟩ =
      chooseNext hh hg y M (buildSeq hh hg y M) := by
  rw [buildSeq]
  exact Fin.snoc_last _ _

/-- **Steel–Van Wesep Well-Foundedness of the Self-Dual Prefix Tree**: if `A ⊆ (ℕ → α)` is
Borel measurable and Wadge self-dual, then `selfDualPrefixTree A` has no infinite branch. -/
theorem wellFounded_selfDualPrefixTree_of_isWadgeSelfDual {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    ¬ ∃ y : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ y i) ∈ selfDualPrefixTree A := by
  classical
  rintro ⟨y, hy⟩
  rcases hA_sd with ⟨f, hf_cont, hf_pre⟩
  have hk_ex : ∀ m : ℕ, ∃ k : (ℕ → α) → (ℕ → α),
      Continuous k ∧ k ⁻¹' (prependWord (Descriptive.seqPrefix y m) ⁻¹' A) = A := fun m ↦
    hy m
  choose k hk_cont hk_pre using hk_ex
  let h : ℕ → (ℕ → α) → (ℕ → α) := fun m x ↦ prependWord (Descriptive.seqPrefix y m) (k m x)
  let g : ℕ → (ℕ → α) → (ℕ → α) := fun m x ↦ h m (f x)
  have hh_cont (m : ℕ) : Continuous (h m) := (continuous_prependWord _).comp (hk_cont m)
  have hg_cont (m : ℕ) : Continuous (g m) := (hh_cont m).comp hf_cont
  have hh_mem (m : ℕ) (x : ℕ → α) : h m x ∈ A ↔ x ∈ A := by
    have hx := Set.ext_iff.mp (hk_pre m) x
    simpa [h, mem_preimage] using hx
  have hg_mem (m : ℕ) (x : ℕ → α) : g m x ∈ A ↔ x ∉ A := by
    have h1 := hh_mem m (f x)
    have h2 := Set.ext_iff.mp hf_pre x
    simp only [mem_preimage, mem_compl_iff] at h2
    change h m (f x) ∈ A ↔ x ∉ A
    rw [h1]
    tauto
  have hh_cyl (m : ℕ) (x : ℕ → α) : h m x ∈ wordCylinder (Descriptive.seqPrefix y m) :=
    prependWord_mem_wordCylinder _ _
  have hg_cyl (m : ℕ) (x : ℕ → α) : g m x ∈ wordCylinder (Descriptive.seqPrefix y m) :=
    prependWord_mem_wordCylinder _ _
  let mSeq : ℕ → ℕ := fun n ↦ buildSeq hh_cont hg_cont y (n + 1) ⟨n, Nat.lt_succ_self n⟩
  let F : ℕ → Bool → (ℕ → α) → (ℕ → α) := fun r b ↦ if b then g (mSeq r) else h (mSeq r)
  have hF_cont (r : ℕ) (b : Bool) : Continuous (F r b) := by
    cases b <;> [exact hh_cont _; exact hg_cont _]
  have hm_ge (M : ℕ) : M ≤ mSeq M := by
    dsimp only [mSeq]; rw [buildSeq_last]; exact (chooseNext_prop hh_cont hg_cont y M _).1
  have hm_stab (M : ℕ) {s : ℕ} (hsM : s < M) (u : ℕ → Bool) (z : ℕ → α)
      (hz : z ∈ wordCylinder (Descriptive.seqPrefix y (mSeq M))) {j : ℕ} (hjM : j < M) :
      compStep F u s (M - s) z j = compStep F u s (M - s) y j := by
    have hprop := (chooseNext_prop hh_cont hg_cont y M (buildSeq hh_cont hg_cont y M)).2
    have hz' : z ∈ wordCylinder
        (Descriptive.seqPrefix y (chooseNext hh_cont hg_cont y M (buildSeq hh_cont hg_cont y M)))
          := by
      simpa [mSeq, buildSeq_last] using hz
    let u' : Fin M → Bool := fun i ↦ u i.1
    have hF_eq : ∀ r, s ≤ r → r < s + (M - s) → ∀ b,
        F r b = finPrefixMap h g M (buildSeq hh_cont hg_cont y M) r b := by
      intro r _ hrM b
      have hr : r < M := by omega
      simp only [F, finPrefixMap, hr, ↓reduceDIte, mSeq, buildSeq_eq_of_lt hh_cont hg_cont y hr]
    have hu_eq : ∀ r, s ≤ r → r < s + (M - s) → u r = extendFinBool M u' r := by
      intro r _ hrM
      have hr : r < M := by omega
      simp [extendFinBool, hr, u']
    have h1 : compStep F u s (M - s) z =
        compStep (finPrefixMap h g M (buildSeq hh_cont hg_cont y M))
          (extendFinBool M u') s (M - s) z :=
      (compStep_congr_F u s (M - s) hF_eq z).trans
        (compStep_congr_u _ s (M - s) hu_eq z)
    have h2 : compStep F u s (M - s) y =
        compStep (finPrefixMap h g M (buildSeq hh_cont hg_cont y M))
          (extendFinBool M u') s (M - s) y :=
      (compStep_congr_F u s (M - s) hF_eq y).trans
        (compStep_congr_u _ s (M - s) hu_eq y)
    rw [h1, h2]
    exact hprop ⟨s, hsM⟩ u' z hz' j hjM
  have htail_cyl (M M' : ℕ) (hMM' : M ≤ M') (u : ℕ → Bool) :
      compStep F u M (M' - M) y ∈ wordCylinder (Descriptive.seqPrefix y (mSeq M)) := by
    rcases eq_or_lt_of_le hMM' with rfl | hlt
    · simp only [Nat.sub_self, compStep]
      exact Descriptive.self_mem_wordCylinder_seqPrefix y (mSeq M)
    · have hsub : M' - M = (M' - M - 1) + 1 := by omega
      rw [hsub, compStep]
      cases hbit : u M
      · exact hh_cyl (mSeq M) _
      · exact hg_cyl (mSeq M) _
  have hcomp_stable : ∀ (s j M M' : ℕ) (u : ℕ → Bool),
      s ≤ M → j < M → M ≤ M' →
        compStep F u s (M' - s) y j = compStep F u s (M - s) y j := by
    intro s j M M' u hsM hjM hMM'
    rw [compStep_split F u hsM hMM' y]
    rcases lt_or_eq_of_le hsM with hlt | rfl
    · exact hm_stab M hlt u _ (htail_cyl M M' hMM' u) hjM
    · simp only [Nat.sub_self, compStep]
      have hcyl := htail_cyl s M' hMM' u
      rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix] at hcyl
      exact apply_eq_of_seqPrefix_eq (lt_of_lt_of_le hjM (hm_ge s)) hcyl
  have hcomp_const : ∀ (s j M₁ M₂ : ℕ) (u : ℕ → Bool),
      max s (j + 1) ≤ M₁ → max s (j + 1) ≤ M₂ →
        compStep F u s (M₁ - s) y j = compStep F u s (M₂ - s) y j := by
    intro s j M₁ M₂ u h1 h2
    have h01 := hcomp_stable s j (max s (j + 1)) M₁ u (le_max_left _ _)
      (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)) h1
    have h02 := hcomp_stable s j (max s (j + 1)) M₂ u (le_max_left _ _)
      (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)) h2
    exact h01.trans h02.symm
  let Φ : ℕ → (ℕ → Bool) → (ℕ → α) :=
    fun s x j ↦ compStep F x s (max s (j + 1) - s) y j
  have hΦ_cont : Continuous (Φ 0) := by
    refine continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hnhds : wordCylinder (Descriptive.seqPrefix x (j + 1)) ∈ 𝓝 x :=
      (isOpen_wordCylinder _).mem_nhds (Descriptive.self_mem_wordCylinder_seqPrefix x (j + 1))
    have heq : ∀ᶠ x' : ℕ → Bool in 𝓝 x, Φ 0 x' j = Φ 0 x j := by
      filter_upwards [hnhds] with x' hx'
      have hpref := Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hx'
      rw [Descriptive.length_seqPrefix] at hpref
      have hcongr := compStep_congr_u F 0 (j + 1)
        (fun r _ hr ↦ apply_eq_of_seqPrefix_eq (n := j + 1) (i := r)
          (Nat.lt_of_lt_of_eq hr (Nat.zero_add _)) hpref) y
      simpa [Φ, Nat.zero_max, Nat.sub_zero] using congrFun hcongr j
    exact tendsto_const_nhds.congr' (heq.mono fun _ hx ↦ hx.symm)
  have hΦ_fixed (s : ℕ) (x : ℕ → Bool) : Φ s x = F s (x s) (Φ (s + 1) x) := by
    ext j
    have hopen : IsOpen
        ((F s (x s)) ⁻¹' {z : ℕ → α | z j = F s (x s) (Φ (s + 1) x) j}) :=
      (isOpen_eval_pred j (· = F s (x s) (Φ (s + 1) x) j)).preimage (hF_cont s (x s))
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hopen rfl
    let M' := max (max s (j + 1)) (max (s + 1) N)
    have hM'1 : max s (j + 1) ≤ M' := le_max_left _ _
    have hM'2 : s + 1 ≤ M' := le_trans (le_max_left _ _) (le_max_right _ _)
    let w := compStep F x (s + 1) (M' - (s + 1)) y
    have hw_cyl : w ∈ wordCylinder (Descriptive.seqPrefix (Φ (s + 1) x) N) := by
      refine mem_wordCylinder_seqPrefix_of_lt fun i hiN ↦ ?_
      have hiM' : max (s + 1) (i + 1) ≤ M' := by omega
      exact hcomp_const (s + 1) i M' (max (s + 1) (i + 1)) x hiM' le_rfl
    have hsub : M' - s = (M' - (s + 1)) + 1 := by omega
    have hstep : compStep F x s (M' - s) y j = F s (x s) w j := by
      rw [hsub, compStep]
    calc
      Φ s x j = compStep F x s (M' - s) y j :=
        hcomp_const s j (max s (j + 1)) M' x le_rfl hM'1
      _ = F s (x s) w j := hstep
      _ = F s (x s) (Φ (s + 1) x) j := hN hw_cyl
  have hflip (m : ℕ) (x : ℕ → Bool) : Φ 0 (flipAt m x) ∈ A ↔ Φ 0 x ∉ A := by
    have htail : Φ (m + 1) (flipAt m x) = Φ (m + 1) x := by
      ext j
      refine congrFun (compStep_congr_u F (m + 1) _ (fun r hr _ ↦ ?_) y) j
      exact flipAt_apply_of_ne (by omega) x
    have hprop : ∀ r ≤ m, Φ (m - r) (flipAt m x) ∈ A ↔ Φ (m - r) x ∉ A := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.sub_zero]
        rw [hΦ_fixed m (flipAt m x), hΦ_fixed m x, htail, flipAt_apply_self]
        cases hxm : x m
        · simp only [F, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          rw [hg_mem, hh_mem]
        · simp only [F, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hh_mem, hg_mem, not_not]
      | succ r ih =>
        have hr_lt : r < m := Nat.lt_of_succ_le hr
        have hprev := ih hr_lt.le
        let q := m - (r + 1)
        have hqm : q < m := by omega
        have hq1 : q + 1 = m - r := by omega
        change Φ q (flipAt m x) ∈ A ↔ Φ q x ∉ A
        rw [hΦ_fixed q (flipAt m x), hΦ_fixed q x, flipAt_apply_of_ne hqm.ne, hq1]
        cases hxq : x q
        · simp only [F, Bool.false_eq_true, ↓reduceIte, hh_mem]
          exact hprev
        · simp only [F, ↓reduceIte, hg_mem]
          exact not_congr hprev
    simpa using hprop m le_rfl
  exact Descriptive.not_baireMeasurableSet_of_forall_mem_flipAt_iff_not hflip
    (hA_meas.preimage hΦ_cont.measurable).baireMeasurableSet

/-- `selfDualDescriptiveTree A` is well-founded in the sense of `Descriptive.Tree.IsWellFounded`
for every Borel Wadge self-dual set `A`. -/
theorem isWellFounded_selfDualDescriptiveTree_of_isWadgeSelfDual {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    Descriptive.Tree.IsWellFounded (selfDualDescriptiveTree A) := by
  rw [Descriptive.Tree.isWellFounded_iff_forall_exists_notMem]
  intro y
  by_contra hnot
  push Not at hnot
  exact wellFounded_selfDualPrefixTree_of_isWadgeSelfDual hA_meas hA_sd ⟨y, hnot⟩

/-- Sequence-prefix variant of `wellFounded_selfDualPrefixTree_of_isWadgeSelfDual`. -/
theorem not_exists_seqPrefix_mem_selfDualPrefixTree {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    ¬ ∃ y : ℕ → α, ∀ n : ℕ, Descriptive.seqPrefix y n ∈ selfDualPrefixTree A :=
  wellFounded_selfDualPrefixTree_of_isWadgeSelfDual hA_meas hA_sd

private lemma strict_drop_of_notMem_selfDualPrefixTree {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [Countable α]
    [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A)
    {w : List α} (hw : w ∉ selfDualPrefixTree A) :
    Descriptive.WadgeStrictLT (prependWord w ⁻¹' A) A ∧
      Descriptive.LipschitzStrictLT (prependWord w ⁻¹' A) A ∧
      Descriptive.LipschitzReducible (prependWord w ⁻¹' A) Aᶜ := by
  have hnotW : ¬ Descriptive.WadgeReducible A (prependWord w ⁻¹' A) := by
    simpa [mem_selfDualPrefixTree_iff] using hw
  have hnotL : ¬ Descriptive.LipschitzReducible A (prependWord w ⁻¹' A) := fun h ↦
    hnotW h.wadgeReducible
  have hL : Descriptive.LipschitzReducible (prependWord w ⁻¹' A) A :=
    lipschitzReducible_prependWord w A
  have hW : Descriptive.WadgeReducible (prependWord w ⁻¹' A) A := hL.wadgeReducible
  have hw_meas : MeasurableSet (prependWord w ⁻¹' A) :=
    hA_meas.preimage (continuous_prependWord w).measurable
  have hsemi := SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder hA_meas hw_meas
  exact ⟨⟨hW, hnotW⟩, ⟨hL, hnotL⟩, hsemi.resolve_left hnotW⟩

/-- **Minimal-Exit Clopen Partition for Borel Self-Dual Sets**: for every Borel Wadge self-dual
`A ⊆ (ℕ → α)`, the clopen cylinders `wordCylinder w` (`w ∈ selfDualMinimalExit A`) are pairwise
disjoint, cover `Set.univ`, and each satisfies `prependWord w ⁻¹' A <_W A`,
`prependWord w ⁻¹' A <_L A`, and `prependWord w ⁻¹' A ≤_L Aᶜ`. -/
theorem selfDualWadge_minimalExit_clopenPartition {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [Countable α]
    [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    (selfDualMinimalExit A).PairwiseDisjoint wordCylinder ∧
      (⋃ w ∈ selfDualMinimalExit A, wordCylinder w) = Set.univ ∧
      ∀ w ∈ selfDualMinimalExit A,
        IsClopen (wordCylinder w) ∧
          Descriptive.WadgeStrictLT (prependWord w ⁻¹' A) A ∧
          Descriptive.LipschitzStrictLT (prependWord w ⁻¹' A) A ∧
          Descriptive.LipschitzReducible (prependWord w ⁻¹' A) Aᶜ := by
  classical
  refine ⟨pairwiseDisjoint_wordCylinder_selfDualMinimalExit A, ?_, fun w hw ↦ ?_⟩
  · ext y
    simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
    have hex : ∃ n : ℕ, Descriptive.seqPrefix y n ∉ selfDualPrefixTree A := by
      by_contra hall
      push Not at hall
      exact wellFounded_selfDualPrefixTree_of_isWadgeSelfDual hA_meas hA_sd ⟨y, hall⟩
    let n₀ := Nat.find hex
    have hn₀_not : Descriptive.seqPrefix y n₀ ∉ selfDualPrefixTree A := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra hzero
      have hz : n₀ = 0 := by omega
      rw [hz, Descriptive.seqPrefix_zero] at hn₀_not
      exact hn₀_not (nil_mem_selfDualPrefixTree A)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
    have hk_in : Descriptive.seqPrefix y k ∈ selfDualPrefixTree A := by
      by_contra hnot
      have hmin := Nat.find_min' hex hnot
      omega
    have hdrop : (Descriptive.seqPrefix y n₀).dropLast = Descriptive.seqPrefix y k := by
      rw [hk, Descriptive.seqPrefix_succ, List.dropLast_concat]
    refine ⟨Descriptive.seqPrefix y n₀, ⟨?_, hn₀_not, ?_⟩,
      Descriptive.self_mem_wordCylinder_seqPrefix y n₀⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      rw [Descriptive.length_seqPrefix, List.length_nil] at hlen
      omega
    · rwa [hdrop]
  · exact ⟨isClopen_wordCylinder w,
      strict_drop_of_notMem_selfDualPrefixTree hA_meas hw.2.1⟩

/-- **Maximal Self-Dual Prefix Node**: for every Borel Wadge self-dual `A ⊆ (ℕ → α)`, there
exists a node `u ∈ selfDualPrefixTree A` such that `A' := prependWord u ⁻¹' A` is Wadge-equivalent
to `A` (and hence Wadge self-dual), while for every `a : α`, `prependWord [a] ⁻¹' A'` lies
strictly below `A` and `A'` in both `<_L` and `<_W`, and `≤_L Aᶜ`. -/
theorem selfDualWadge_maximalNode_lipschitzSplit {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [Countable α]
    [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    ∃ u ∈ selfDualPrefixTree A,
      Descriptive.WadgeEquiv A (prependWord u ⁻¹' A) ∧
        Descriptive.IsWadgeSelfDual (prependWord u ⁻¹' A) ∧
        ∀ a : α,
          Descriptive.LipschitzStrictLT (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) A ∧
            Descriptive.WadgeStrictLT (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) A ∧
            Descriptive.WadgeStrictLT (prependWord [a] ⁻¹' (prependWord u ⁻¹' A))
              (prependWord u ⁻¹' A) ∧
            Descriptive.LipschitzReducible (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) Aᶜ := by
  have hex_max : ∃ u ∈ selfDualPrefixTree A, ∀ a : α, u ++ [a] ∉ selfDualPrefixTree A := by
    by_contra hnot
    push Not at hnot
    have hpruned : Descriptive.Tree.IsPruned (selfDualDescriptiveTree A) := fun u hu ↦ hnot u hu
    obtain ⟨y, hy⟩ := hpruned.nonempty_body (nil_mem_selfDualPrefixTree A)
    exact not_exists_seqPrefix_mem_selfDualPrefixTree hA_meas hA_sd ⟨y, hy⟩
  rcases hex_max with ⟨u, hu_in, hu_max⟩
  let A' := prependWord u ⁻¹' A
  have hA_le : Descriptive.WadgeReducible A A' :=
    (mem_selfDualPrefixTree_iff.mp hu_in)
  have hA'_le : Descriptive.WadgeReducible A' A := wadgeReducible_prependWord u A
  have hA_eq : Descriptive.WadgeEquiv A A' := ⟨hA_le, hA'_le⟩
  have hA'_sd : Descriptive.IsWadgeSelfDual A' := by
    rw [Descriptive.isWadgeSelfDual_iff]
    exact hA'_le.trans (hA_sd.trans (Descriptive.wadgeReducible_compl_iff.mpr hA_le))
  refine ⟨u, hu_in, hA_eq, hA'_sd, fun a ↦ ?_⟩
  have hcomp : prependWord [a] ⁻¹' A' = prependWord (u ++ [a]) ⁻¹' A := by
    ext x; simp [A', prependWord_append]
  have hdrop := strict_drop_of_notMem_selfDualPrefixTree hA_meas (hu_max a)
  rw [← hcomp] at hdrop
  refine ⟨hdrop.2.1, hdrop.1, ⟨(lipschitzReducible_prependWord [a] A').wadgeReducible, ?_⟩,
    hdrop.2.2⟩
  intro hrev
  exact hdrop.1.2 (hA_le.trans hrev)

/-- **Combined Self-Dual Clopen Partition and Maximal-Node Lipschitz Split** for arbitrary Borel
Wadge self-dual sets `A ⊆ (ℕ → α)`. -/
theorem selfDualWadge_clopenPartition_lipschitzSplit {α : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [Countable α]
    [MeasurableSpace (ℕ → α)] [BorelSpace (ℕ → α)]
    {A : Set (ℕ → α)} (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    ((selfDualMinimalExit A).PairwiseDisjoint wordCylinder ∧
        (⋃ w ∈ selfDualMinimalExit A, wordCylinder w) = Set.univ ∧
        ∀ w ∈ selfDualMinimalExit A,
          IsClopen (wordCylinder w) ∧
            Descriptive.WadgeStrictLT (prependWord w ⁻¹' A) A ∧
            Descriptive.LipschitzStrictLT (prependWord w ⁻¹' A) A ∧
            Descriptive.LipschitzReducible (prependWord w ⁻¹' A) Aᶜ) ∧
      (∃ u ∈ selfDualPrefixTree A,
        Descriptive.WadgeEquiv A (prependWord u ⁻¹' A) ∧
          ∀ a : α,
            Descriptive.LipschitzStrictLT (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) A ∧
              Descriptive.WadgeStrictLT (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) A ∧
              Descriptive.LipschitzReducible (prependWord [a] ⁻¹' (prependWord u ⁻¹' A)) Aᶜ) := by
  obtain ⟨u, hu_in, hA_eq, _, ha⟩ := selfDualWadge_maximalNode_lipschitzSplit hA_meas hA_sd
  exact ⟨selfDualWadge_minimalExit_clopenPartition hA_meas hA_sd,
    ⟨u, hu_in, hA_eq, fun a ↦ ⟨(ha a).1, (ha a).2.1, (ha a).2.2.2⟩⟩⟩

/-- **Cantor-Space Self-Dual Wadge-Join Decomposition** (Steel–Van Wesep / Louveau): every Borel
Wadge self-dual set `A ⊆ (ℕ → Bool)` shifts at a maximal node `u ∈ selfDualPrefixTree A` to
`A' = wadgeJoin (· = false) B₀ B₁` (`A ≡_W A'`), where `B₀` and `B₁` are Borel non-self-dual
sets strictly below `A` in `<_L` and `<_W`, satisfying `B₀ ≡_W B₁ᶜ`, `B₀ ≡_L B₁ᶜ`, and
`A ≡_W wadgeJoin (· = false) B₀ B₀ᶜ`. -/
theorem selfDualWadge_cantor_wadgeJoin_split {A : Set (ℕ → Bool)}
    (hA_meas : MeasurableSet A) (hA_sd : Descriptive.IsWadgeSelfDual A) :
    ∃ (u : List Bool) (B₀ B₁ : Set (ℕ → Bool)),
      u ∈ selfDualPrefixTree A ∧
        MeasurableSet B₀ ∧
        MeasurableSet B₁ ∧
        prependWord u ⁻¹' A =
          SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) B₀ B₁ ∧
        Descriptive.WadgeEquiv A (prependWord u ⁻¹' A) ∧
        Descriptive.LipschitzStrictLT B₀ A ∧
        Descriptive.LipschitzStrictLT B₁ A ∧
        Descriptive.WadgeStrictLT B₀ A ∧
        Descriptive.WadgeStrictLT B₁ A ∧
        Descriptive.WadgeEquiv B₀ B₁ᶜ ∧
        Descriptive.LipschitzEquiv B₀ B₁ᶜ ∧
        ¬ Descriptive.IsWadgeSelfDual B₀ ∧
        ¬ Descriptive.IsWadgeSelfDual B₁ ∧
        Descriptive.WadgeEquiv A
          (SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) B₀ B₀ᶜ) := by
  obtain ⟨u, hu_in, hA_eq, _, ha⟩ := selfDualWadge_maximalNode_lipschitzSplit hA_meas hA_sd
  let A' := prependWord u ⁻¹' A
  let B₀ := prependWord [false] ⁻¹' A'
  let B₁ := prependWord [true] ⁻¹' A'
  have hjoin : A' = SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) B₀ B₁ := by
    ext x
    rw [SetTheory.WadgeMeasurablePcfGen.mem_wadgeJoin_iff]
    cases hx0 : x 0
    · have hxt : prependWord [false] (fun n ↦ x (n + 1)) = x := by
        simpa [hx0] using prependWord_head_tail x
      simp [B₀, mem_preimage, hxt]
    · have hxt : prependWord [true] (fun n ↦ x (n + 1)) = x := by
        simpa [hx0] using prependWord_head_tail x
      simp [B₁, mem_preimage, hxt]
  have hB₀_lt : Descriptive.WadgeStrictLT B₀ A' := (ha false).2.2.1
  have hB₁_lt : Descriptive.WadgeStrictLT B₁ A' := (ha true).2.2.1
  have hnot_B₀_B₁ : ¬ Descriptive.WadgeReducible B₀ B₁ := by
    intro hle
    have hA'_le : Descriptive.WadgeReducible A' B₁ := by
      rw [hjoin, SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff
        (p := (· = false)) (a₀ := false) (a₁ := true) rfl (by decide)]
      exact ⟨hle, Descriptive.wadgeReducible_refl B₁⟩
    exact hB₁_lt.2 hA'_le
  have hnot_B₁_B₀ : ¬ Descriptive.WadgeReducible B₁ B₀ := by
    intro hle
    have hA'_le : Descriptive.WadgeReducible A' B₀ := by
      rw [hjoin, SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff
        (p := (· = false)) (a₀ := false) (a₁ := true) rfl (by decide)]
      exact ⟨Descriptive.wadgeReducible_refl B₀, hle⟩
    exact hB₀_lt.2 hA'_le
  have hA'_meas : MeasurableSet A' := hA_meas.preimage (continuous_prependWord u).measurable
  have hB₀_meas : MeasurableSet B₀ := hA'_meas.preimage (continuous_prependWord [false]).measurable
  have hB₁_meas : MeasurableSet B₁ := hA'_meas.preimage (continuous_prependWord [true]).measurable
  have hL_01c : Descriptive.LipschitzReducible B₀ B₁ᶜ :=
    (SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder_cantor hB₁_meas hB₀_meas)
      |>.resolve_left hnot_B₁_B₀
  have hL_10c : Descriptive.LipschitzReducible B₁ B₀ᶜ :=
    (SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder_cantor hB₀_meas hB₁_meas)
      |>.resolve_left hnot_B₀_B₁
  have hL_1c0 : Descriptive.LipschitzReducible B₁ᶜ B₀ := by
    rw [← Descriptive.lipschitzReducible_compl_iff, compl_compl]
    exact hL_10c
  have hL_0c1 : Descriptive.LipschitzReducible B₀ᶜ B₁ := by
    rw [← Descriptive.lipschitzReducible_compl_iff, compl_compl]
    exact hL_01c
  have hL_eq : Descriptive.LipschitzEquiv B₀ B₁ᶜ := ⟨hL_01c, hL_1c0⟩
  have hW_eq : Descriptive.WadgeEquiv B₀ B₁ᶜ :=
    ⟨hL_01c.wadgeReducible, hL_1c0.wadgeReducible⟩
  have hW_0c1 : Descriptive.WadgeEquiv B₀ᶜ B₁ :=
    ⟨hL_0c1.wadgeReducible, hL_10c.wadgeReducible⟩
  have hnot_sd0 : ¬ Descriptive.IsWadgeSelfDual B₀ := by
    intro hsd
    have h0c0 : Descriptive.WadgeReducible B₀ᶜ B₀ := by
      rwa [← Descriptive.wadgeReducible_compl_iff, compl_compl]
    exact hnot_B₁_B₀ (hW_0c1.2.trans h0c0)
  have hnot_sd1 : ¬ Descriptive.IsWadgeSelfDual B₁ := by
    intro hsd
    have h1c1 : Descriptive.WadgeReducible B₁ᶜ B₁ := by
      rwa [← Descriptive.wadgeReducible_compl_iff, compl_compl]
    exact hnot_B₀_B₁ (hW_eq.1.trans h1c1)
  have hjoin_alt_1 :
      Descriptive.WadgeReducible A'
        (SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) B₀ B₀ᶜ) := by
    rw [hjoin, SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff
      (p := (· = false)) (a₀ := false) (a₁ := true) rfl (by decide)]
    exact ⟨(SetTheory.WadgeMeasurablePcfGen.lipschitzReducible_left_wadgeJoin
        (p := (· = false)) (a₀ := false) rfl B₀ B₀ᶜ).wadgeReducible,
      hW_0c1.2.trans (SetTheory.WadgeMeasurablePcfGen.lipschitzReducible_right_wadgeJoin
        (p := (· = false)) (a₁ := true) (by decide) B₀ B₀ᶜ).wadgeReducible⟩
  have hjoin_alt_2 :
      Descriptive.WadgeReducible
        (SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) B₀ B₀ᶜ) A' := by
    rw [SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff
      (p := (· = false)) (a₀ := false) (a₁ := true) rfl (by decide), hjoin]
    exact ⟨(SetTheory.WadgeMeasurablePcfGen.lipschitzReducible_left_wadgeJoin
        (p := (· = false)) (a₀ := false) rfl B₀ B₁).wadgeReducible,
      hW_0c1.1.trans (SetTheory.WadgeMeasurablePcfGen.lipschitzReducible_right_wadgeJoin
        (p := (· = false)) (a₁ := true) (by decide) B₀ B₁).wadgeReducible⟩
  refine ⟨u, B₀, B₁, hu_in, hB₀_meas, hB₁_meas, hjoin, hA_eq, (ha false).1, (ha true).1,
    (ha false).2.1, (ha true).2.1, hW_eq, hL_eq, hnot_sd0, hnot_sd1,
    ⟨hA_eq.1.trans hjoin_alt_1, hjoin_alt_2.trans hA_eq.2⟩⟩

end SelfDualPartitionAndSplit

/-! ### Section 4: Martin's Closed, Open, and Borel Unfolding Determinacy -/

section MartinUnfoldingDeterminacy

/-- **Martin's Open Unraveling Lemma**: for every pruned tree `T`, every tree-open set `A` on `T`,
and every depth `k : ℕ`, there exists a `k`-covering `(T₁, c)` pulling `A` back to a clopen set on
`T₁`. -/
theorem exists_openUnraveling (T : Descriptive.PrunedTree) {A : Set (ℕ → T.Alpha)}
    (hA : Descriptive.IsOpenIn T A) (k : ℕ) :
    ∃ (T₁ : Descriptive.PrunedTree) (c : Descriptive.Covering T₁ T k),
      Descriptive.IsClopenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A) := by
  obtain ⟨T₁, c, hcl⟩ :=
    Descriptive.exists_closedUnraveling T (Descriptive.isClosedIn_compl_iff.mpr hA) k
  exact ⟨T₁, c, Descriptive.isClopenIn_compl_iff.mp hcl⟩

/-- Determinacy on any pruned tree `T` for closed or open payoffs via covering unraveling. -/
theorem isDeterminedIn_of_closed_or_open (T : Descriptive.PrunedTree)
    {A : Set (ℕ → T.Alpha)} (hA : Descriptive.IsClosedIn T A ∨ Descriptive.IsOpenIn T A) :
    Descriptive.IsDeterminedIn T A := by
  rcases hA with hcl | hop
  · obtain ⟨T₁, c, hc⟩ := Descriptive.exists_closedUnraveling T hcl 0
    exact c.determinacy (Descriptive.isDetermined_of_isOpenIn T₁ hc.1)
  · obtain ⟨T₁, c, hc⟩ := exists_openUnraveling T hop 0
    exact c.determinacy (Descriptive.isDetermined_of_isOpenIn T₁ hc.1)

/-- **Determinacy of Continuous Borel Pullbacks on Pruned-Tree Bodies**: for any pruned tree `T`
with a topological space structure on `T.Alpha`, any Borel `A ⊆ (ℕ → ℕ)`, and any continuous map
`f : Descriptive.Tree.body T.tree → (ℕ → ℕ)`, the game on `T` with pullback payoff `f ⁻¹' A` is
determined. -/
theorem isDeterminedIn_continuous_preimage_borel {A : Set (ℕ → ℕ)} (hA : MeasurableSet A)
    (T : Descriptive.PrunedTree) [TopologicalSpace T.Alpha]
    (f : Descriptive.Tree.body T.tree → (ℕ → ℕ)) (hf : Continuous f) :
    (∃ σ : Descriptive.StrategyOne T,
        ∀ x, ∀ hx : x ∈ Descriptive.Tree.body σ.tree,
          f ⟨x, Descriptive.Tree.body_mono σ.sub hx⟩ ∈ A) ∨
      (∃ τ : Descriptive.StrategyTwo T,
        ∀ x, ∀ hx : x ∈ Descriptive.Tree.body τ.tree,
          f ⟨x, Descriptive.Tree.body_mono τ.sub hx⟩ ∉ A) := by
  classical
  let fExt : (ℕ → T.Alpha) → (ℕ → ℕ) :=
    fun x ↦ if hx : x ∈ Descriptive.Tree.body T.tree then f ⟨x, hx⟩ else fun _ ↦ 0
  have hfExt : ∀ U, IsOpen U → Descriptive.IsOpenIn T (fExt ⁻¹' U) := by
    intro U hU x hxT hxU
    have hfExt_x : fExt x = f ⟨x, hxT⟩ := by dsimp only [fExt]; split_ifs; rfl
    have hfx : f ⟨x, hxT⟩ ∈ U := by rw [mem_preimage, hfExt_x] at hxU; exact hxU
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hU.preimage hf)
    have hxV : x ∈ V := by
      have : (⟨x, hxT⟩ : Descriptive.Tree.body T.tree) ∈ Subtype.val ⁻¹' V := by
        rw [hVeq]; exact hfx
      exact this
    obtain ⟨n, hn⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hV hxV
    refine ⟨n, fun y hyT hpref ↦ ?_⟩
    have hycyl : y ∈ wordCylinder (Descriptive.seqPrefix x n) := by
      rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix]
      exact hpref
    have hyV : (⟨y, hyT⟩ : Descriptive.Tree.body T.tree) ∈ Subtype.val ⁻¹' V := hn hycyl
    rw [hVeq] at hyV
    have hfExt_y : fExt y = f ⟨y, hyT⟩ := by dsimp only [fExt]; split_ifs; rfl
    rw [mem_preimage, hfExt_y]
    exact hyV
  obtain ⟨T₁, c, hcl⟩ := Descriptive.exists_borelUnraveling hA T fExt hfExt 0
  have hdet1 : (∃ σ : Descriptive.StrategyOne T₁,
        Descriptive.Tree.body σ.tree ⊆ (fun x ↦ c.proj ∘ x) ⁻¹' (fExt ⁻¹' A)) ∨
      (∃ τ : Descriptive.StrategyTwo T₁,
        Descriptive.Tree.body τ.tree ⊆ ((fun x ↦ c.proj ∘ x) ⁻¹' (fExt ⁻¹' A))ᶜ) :=
    Descriptive.isDetermined_of_isOpenIn T₁ hcl.1
  rcases c.determinacy hdet1 with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · refine Or.inl ⟨σ, fun x hx ↦ ?_⟩
    have hxT := Descriptive.Tree.body_mono σ.sub hx
    have hmem := hσ hx
    have hfExt_x : fExt x = f ⟨x, hxT⟩ := by dsimp only [fExt]; split_ifs; rfl
    rwa [mem_preimage, hfExt_x] at hmem
  · refine Or.inr ⟨τ, fun x hx ↦ ?_⟩
    have hxT := Descriptive.Tree.body_mono τ.sub hx
    have hmem := hτ hx
    have hfExt_x : fExt x = f ⟨x, hxT⟩ := by dsimp only [fExt]; split_ifs; rfl
    rwa [mem_compl_iff, mem_preimage, hfExt_x] at hmem

/-- **Martin's Closed/Open Unfolding and Borel Determinacy Theorem on Arbitrary Pruned Trees**:
for every pruned tree `T : Descriptive.PrunedTree`:
(a) every tree-closed and every tree-open payoff admits a `k`-covering clopen unraveling and is
determined on `T` via `isDetermined_of_isOpenIn` and `Covering.determinacy`;
(b) for every Borel `A ⊆ (ℕ → ℕ)` and tree-continuous `f : (ℕ → T.Alpha) → (ℕ → ℕ)`, `f ⁻¹' A`
admits a `k`-covering clopen unraveling and is determined on `T`. -/
theorem closedOpenUnfolding_martinStep_determinacy (T : Descriptive.PrunedTree) :
    ((∀ (A : Set (ℕ → T.Alpha)) (k : ℕ), Descriptive.IsClosedIn T A →
        (∃ (T₁ : Descriptive.PrunedTree) (c : Descriptive.Covering T₁ T k),
          Descriptive.IsClopenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A)) ∧
          Descriptive.IsDeterminedIn T A) ∧
      (∀ (A : Set (ℕ → T.Alpha)) (k : ℕ), Descriptive.IsOpenIn T A →
        (∃ (T₁ : Descriptive.PrunedTree) (c : Descriptive.Covering T₁ T k),
          Descriptive.IsClopenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A)) ∧
          Descriptive.IsDeterminedIn T A)) ∧
      (∀ (A : Set (ℕ → ℕ)) (f : (ℕ → T.Alpha) → (ℕ → ℕ)) (k : ℕ),
        MeasurableSet A →
        (∀ U, IsOpen U → Descriptive.IsOpenIn T (f ⁻¹' U)) →
        (∃ (T₁ : Descriptive.PrunedTree) (c : Descriptive.Covering T₁ T k),
          Descriptive.IsClopenIn T₁ ((fun x ↦ f (c.proj ∘ x)) ⁻¹' A)) ∧
          Descriptive.IsDeterminedIn T (f ⁻¹' A)) := by
  refine ⟨⟨fun A k hcl ↦ ⟨Descriptive.exists_closedUnraveling T hcl k,
      isDeterminedIn_of_closed_or_open T (Or.inl hcl)⟩,
    fun A k hop ↦ ⟨exists_openUnraveling T hop k,
      isDeterminedIn_of_closed_or_open T (Or.inr hop)⟩⟩,
    fun A f k hA hf ↦ ⟨Descriptive.exists_borelUnraveling hA T f hf k, ?_⟩⟩
  obtain ⟨T₁, c, hcl⟩ := Descriptive.exists_borelUnraveling hA T f hf 0
  exact c.determinacy (Descriptive.isDetermined_of_isOpenIn T₁ hcl.1)

end MartinUnfoldingDeterminacy

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on Cantor space: `{x : ℕ → Bool | x 0 = false}` is Borel
Wadge self-dual, with `selfDualPrefixTree A₀ = {[]}` and minimal-exit partition
`selfDualMinimalExit A₀ = {[false], [true]}`. -/
theorem cantor_clopenSelfDual_prefixTree_witness :
    let A₀ : Set (ℕ → Bool) := {x | x 0 = false}
    MeasurableSet A₀ ∧
      Descriptive.IsWadgeSelfDual A₀ ∧
      selfDualPrefixTree A₀ = {[]} ∧
      selfDualMinimalExit A₀ = {[false], [true]} := by
  intro A₀
  have hcl : IsClopen A₀ :=
    ⟨isClosed_eval_pred 0 (· = false), isOpen_eval_pred 0 (· = false)⟩
  have hsd : Descriptive.IsWadgeSelfDual A₀ := by
    refine ⟨flipAt 0, (flipAt 0).continuous, Set.ext fun x ↦ ?_⟩
    cases hx0 : x 0 <;> simp [A₀, hx0]
  have hnot_f : [false] ∉ selfDualPrefixTree A₀ := by
    rintro ⟨f, _, hpre⟩
    have hpre_univ : prependWord [false] ⁻¹' A₀ = Set.univ := by
      ext x; simp [A₀, prependWord_apply_of_lt]
    rw [hpre_univ, preimage_univ] at hpre
    have hbad : (fun _ : ℕ ↦ true) ∈ A₀ := by rw [← hpre]; trivial
    simp [A₀] at hbad
  have hnot_t : [true] ∉ selfDualPrefixTree A₀ := by
    rintro ⟨f, _, hpre⟩
    have hpre_empty : prependWord [true] ⁻¹' A₀ = ∅ := by
      ext x; simp [A₀, prependWord_apply_of_lt]
    rw [hpre_empty, preimage_empty] at hpre
    have hbad : (fun _ : ℕ ↦ false) ∈ (∅ : Set (ℕ → Bool)) := by rw [hpre]; simp [A₀]
    exact hbad
  have htree : selfDualPrefixTree A₀ = {[]} := by
    ext w
    simp only [mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ nil_mem_selfDualPrefixTree A₀⟩
    cases w with
    | nil => rfl
    | cons b t =>
      have hsing : [b] ∈ selfDualPrefixTree A₀ :=
        mem_selfDualPrefixTree_of_prefix (List.prefix_append [b] t) hw
      cases b <;> [exact absurd hsing hnot_f; exact absurd hsing hnot_t]
  have hexit : selfDualMinimalExit A₀ = {[false], [true]} := by
    ext w
    simp only [mem_selfDualMinimalExit_iff, htree, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨hne, _, hdrop⟩ ↦ ?_, fun h ↦ ?_⟩
    · cases w with
      | nil => exact absurd rfl hne
      | cons b t =>
        have hlen : t.length = 0 := by
          have := congrArg List.length hdrop
          simpa using this
        have ht : t = [] := List.length_eq_zero_iff.mp hlen
        subst ht
        cases b <;> simp
    · rcases h with rfl | rfl <;> simp
  exact ⟨hcl.isOpen.measurableSet, hsd, htree, hexit⟩

/-- Non-clopen Borel self-dual depth-1 witness on Cantor space `ℕ → Bool`: shifting
`wadgeJoin (· = false) U Uᶜ` (for `U = {x | ∃ n, x n = true}`) yields a Borel non-open
non-closed Wadge self-dual set with `[false], [true] ∈ selfDualPrefixTree A₂` and
`[false, false] ∉ selfDualPrefixTree A₂`. -/
theorem cantor_nonClopenSelfDual_depthOne_witness :
    let U : Set (ℕ → Bool) := {x | ∃ n, x n = true}
    let A₁ : Set (ℕ → Bool) := SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = false) U Uᶜ
    let A₂ : Set (ℕ → Bool) := {x | (fun n ↦ x (n + 1)) ∈ A₁}
    MeasurableSet A₂ ∧ ¬ IsOpen A₂ ∧ ¬ IsClosed A₂ ∧ Descriptive.IsWadgeSelfDual A₂ ∧
      [false] ∈ selfDualPrefixTree A₂ ∧ [true] ∈ selfDualPrefixTree A₂ ∧
      [false, false] ∉ selfDualPrefixTree A₂ := by
  intro U A₁ A₂
  obtain ⟨hU_open, hU_notclosed, hU_nsd⟩ :=
    SetTheory.WadgeMeasurablePcfGen.open_nonSelfDual_witness_bool
  have hshift_cont : Continuous (fun x : ℕ → Bool ↦ fun n ↦ x (n + 1)) :=
    continuous_pi fun n ↦ continuous_apply (n + 1)
  have hA₁_obc : Descriptive.IsOpenBooleanComb A₁ := by
    have h0 : IsOpen {x : ℕ → Bool | x 0 = false} := isOpen_eval_pred 0 (· = false)
    have h1 : IsOpen {x : ℕ → Bool | x 0 ≠ false} := isOpen_eval_pred 0 (· ≠ false)
    have heq : A₁ = ({x : ℕ → Bool | x 0 = false} ∩ (fun n ↦ · (n + 1)) ⁻¹' U) ∪
        ({x : ℕ → Bool | x 0 ≠ false} ∩ (fun n ↦ · (n + 1)) ⁻¹' Uᶜ) := by
      ext x; simp [A₁, SetTheory.WadgeMeasurablePcfGen.mem_wadgeJoin_iff]
    rw [heq]
    exact (h0.isOpenBooleanComb.inter (hU_open.preimage hshift_cont).isOpenBooleanComb).union
      (h1.isOpenBooleanComb.inter
        (hU_open.isClosed_compl.preimage hshift_cont).isOpenBooleanComb)
  have hA₂_meas : MeasurableSet A₂ := hA₁_obc.measurableSet.preimage hshift_cont.measurable
  have hpre_sing (b : Bool) : prependWord [b] ⁻¹' A₂ = A₁ := by
    ext x
    have htail : (fun n ↦ prependWord [b] x (n + 1)) = x := funext fun n ↦ by
      simpa [Nat.add_comm] using prependWord_apply_length_add [b] x n
    simp [A₂, htail]
  have hpre_pair (a b : Bool) :
      prependWord [a, b] ⁻¹' A₂ = prependWord [b] ⁻¹' A₁ := by
    have hcomp : prependWord [a, b] = prependWord [a] ∘ prependWord [b] := funext fun x ↦ by
      change prependWord ([a] ++ [b]) x = prependWord [a] (prependWord [b] x)
      exact prependWord_append [a] [b] x
    rw [hcomp, preimage_comp, hpre_sing a]
  have hpre_A₁_t : prependWord [true] ⁻¹' A₁ = Uᶜ := by
    ext x
    have h0 : prependWord [true] x 0 = true := prependWord_apply_of_lt (by simp)
    have htail : (fun n ↦ prependWord [true] x (n + 1)) = x := funext fun n ↦ by
      simpa [Nat.add_comm] using prependWord_apply_length_add [true] x n
    simp [A₁, SetTheory.WadgeMeasurablePcfGen.mem_wadgeJoin_iff, h0, htail]
  have hpre_A₁_f : prependWord [false] ⁻¹' A₁ = U := by
    ext x
    have h0 : prependWord [false] x 0 = false := prependWord_apply_of_lt (by simp)
    have htail : (fun n ↦ prependWord [false] x (n + 1)) = x := funext fun n ↦ by
      simpa [Nat.add_comm] using prependWord_apply_length_add [false] x n
    simp [A₁, SetTheory.WadgeMeasurablePcfGen.mem_wadgeJoin_iff, h0, htail]
  have hA₂_to_A₁ : Descriptive.WadgeReducible A₂ A₁ := ⟨fun x n ↦ x (n + 1), hshift_cont, rfl⟩
  have hA₁_to_A₂ : Descriptive.WadgeReducible A₁ A₂ :=
    ⟨prependWord [false], continuous_prependWord [false], hpre_sing false⟩
  have hA₁_sd : Descriptive.IsWadgeSelfDual A₁ :=
    SetTheory.WadgeMeasurablePcfGen.isWadgeSelfDual_wadgeJoin_self_compl
      (p := (· = false)) (a₀ := false) (a₁ := true) rfl (by decide) U
  have hA₂_sd : Descriptive.IsWadgeSelfDual A₂ :=
    hA₂_to_A₁.trans (hA₁_sd.trans (Descriptive.wadgeReducible_compl_iff.mpr hA₁_to_A₂))
  have hnot_open : ¬ IsOpen A₂ := by
    intro hop
    have hUc_open : IsOpen Uᶜ := by
      rw [← hpre_A₁_t, ← hpre_pair false true]
      exact hop.preimage (continuous_prependWord [false, true])
    exact hU_notclosed (isOpen_compl_iff.mp hUc_open)
  have hnot_closed : ¬ IsClosed A₂ := by
    intro hcl
    have hU_closed : IsClosed U := by
      rw [← hpre_A₁_f, ← hpre_pair false false]
      exact hcl.preimage (continuous_prependWord [false, false])
    exact hU_notclosed hU_closed
  have hmem_f : [false] ∈ selfDualPrefixTree A₂ := by
    rw [mem_selfDualPrefixTree_iff, hpre_sing false]; exact hA₂_to_A₁
  have hmem_t : [true] ∈ selfDualPrefixTree A₂ := by
    rw [mem_selfDualPrefixTree_iff, hpre_sing true]; exact hA₂_to_A₁
  have hnot_ff : [false, false] ∉ selfDualPrefixTree A₂ := by
    rw [mem_selfDualPrefixTree_iff, hpre_pair false false, hpre_A₁_f]
    intro hle
    exact (SetTheory.WadgeMeasurablePcfGen.wadgeStrictLT_wadgeJoin_bool hU_nsd).2.1.2
      (hA₁_to_A₂.trans hle)
  exact ⟨hA₂_meas, hnot_open, hnot_closed, hA₂_sd, hmem_f, hmem_t, hnot_ff⟩

/-- **Negative Sharpness Witness**: dropping `IsWadgeSelfDual` breaks
`wellFounded_selfDualPrefixTree_of_isWadgeSelfDual`: both `∅` and the nontrivial Borel open
non-closed set `U = {x : ℕ → Bool | ∃ n, x n = true}` fail `IsWadgeSelfDual` and admit an
infinite branch in `selfDualPrefixTree`. -/
theorem nonSelfDual_infiniteBranch_sharpness_witness :
    (¬ Descriptive.IsWadgeSelfDual (∅ : Set (ℕ → Bool)) ∧
        selfDualPrefixTree (∅ : Set (ℕ → Bool)) = Set.univ ∧
        ∃ y : ℕ → Bool, ∀ n : ℕ,
          List.ofFn (fun i : Fin n ↦ y i) ∈ selfDualPrefixTree (∅ : Set (ℕ → Bool))) ∧
      (let U : Set (ℕ → Bool) := {x | ∃ n, x n = true}
       MeasurableSet U ∧ ¬ Descriptive.IsWadgeSelfDual U ∧
         ∃ y : ℕ → Bool, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ y i) ∈ selfDualPrefixTree U) := by
  refine ⟨⟨Descriptive.not_isWadgeSelfDual_empty_bool, ?_, fun _ ↦ false, fun n ↦ ?_⟩, ?_⟩
  · ext w; simp [mem_selfDualPrefixTree_iff]
  · simp [mem_selfDualPrefixTree_iff]
  · intro U
    obtain ⟨hU_open, _, hU_nsd⟩ := SetTheory.WadgeMeasurablePcfGen.open_nonSelfDual_witness_bool
    refine ⟨hU_open.measurableSet, hU_nsd, fun _ ↦ false, fun n ↦ ?_⟩
    rw [mem_selfDualPrefixTree_iff]
    have heq : prependWord (List.ofFn (fun _ : Fin n ↦ (false : Bool))) ⁻¹' U = U := by
      ext x
      simp only [mem_preimage, U, mem_ofPred_eq]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨n + k, ?_⟩⟩
      · rcases lt_or_ge m n with hlt | hge
        · have hlt' : m < (List.ofFn (fun _ : Fin n ↦ (false : Bool))).length := by simpa using hlt
          rw [prependWord_apply_of_lt hlt'] at hm
          simp at hm
        · have hge' : (List.ofFn (fun _ : Fin n ↦ (false : Bool))).length ≤ m := by simpa using hge
          rw [prependWord_apply_of_le hge'] at hm
          exact ⟨m - n, by simpa using hm⟩
      · have hrep : List.ofFn (fun _ : Fin n ↦ (false : Bool)) = List.replicate n false := by simp
        rw [hrep]
        have hadd := prependWord_apply_length_add (List.replicate n (false : Bool)) x k
        rw [List.length_replicate] at hadd
        rwa [hadd]
    rw [heq]

/-- **Concrete Closed Non-Clopen Witnesses on `Descriptive.baireTree`**: exhibits both a closed
non-open set won explicitly by `StrategyTwo Descriptive.baireTree` and a closed non-open set won
explicitly by `StrategyOne Descriptive.baireTree`, verified alongside
`closedOpenUnfolding_martinStep_determinacy`. -/
theorem baireTree_closedNonClopen_unfolding_witness :
    let F₂ : Set (ℕ → ℕ) := {x | ∀ n, x n = 0}
    let F₁ : Set (ℕ → ℕ) := {x | x 0 = 0 ∧ ∀ k, x (2 * k + 2) = 0}
    IsClosed F₂ ∧ ¬ IsOpen F₂ ∧ ¬ Descriptive.IsWadgeSelfDual F₂ ∧
      (∃ τ : Descriptive.StrategyTwo Descriptive.baireTree,
        Descriptive.Tree.body τ.tree ⊆ F₂ᶜ) ∧
      IsClosed F₁ ∧ ¬ IsOpen F₁ ∧
      (∃ σ : Descriptive.StrategyOne Descriptive.baireTree,
        Descriptive.Tree.body σ.tree ⊆ F₁) ∧
      Descriptive.IsDeterminedIn Descriptive.baireTree F₂ ∧
      Descriptive.IsDeterminedIn Descriptive.baireTree F₁ := by
  intro F₂ F₁
  have hF₂_compl : F₂ᶜ = {x : ℕ → ℕ | ∃ n, x n ≠ 0} := by ext x; simp [F₂]
  obtain ⟨hU_open, hU_notclosed, hU_nsd⟩ :=
    SetTheory.WadgeMeasurablePcfGen.open_nonSelfDual_witness_nat
  have hF₂_closed : IsClosed F₂ := by
    rw [← compl_compl F₂, hF₂_compl]; exact hU_open.isClosed_compl
  have hF₂_notopen : ¬ IsOpen F₂ := fun ho ↦
    hU_notclosed (hF₂_compl ▸ ho.isClosed_compl)
  have hF₂_nsd : ¬ Descriptive.IsWadgeSelfDual F₂ := by
    intro hsd
    rw [← compl_compl F₂, hF₂_compl] at hsd
    exact hU_nsd ((SetTheory.WadgeMeasurablePcfGen.isWadgeSelfDual_compl_iff).mp hsd)
  let T₂ : Descriptive.tree ℕ :=
    ⟨{u : List ℕ | ∀ j, (hj : 2 * j + 1 < u.length) → u[2 * j + 1] = 1},
      fun u a h j hj ↦ by
        have h1 := h j (by simp; omega)
        rwa [List.getElem_append_left hj] at h1⟩
  let τ : Descriptive.StrategyTwo Descriptive.baireTree :=
    { tree := T₂
      sub := fun _ _ ↦ trivial
      nonempty := fun _ hj ↦ absurd hj (by simp)
      even_all := fun u hu he a _ j hj ↦ by
        rcases he with ⟨r, hr⟩
        have hlt : 2 * j + 1 < u.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        rw [List.getElem_append_left hlt]
        exact hu j hlt
      odd_unique := fun u hu ho ↦ by
        refine ⟨1, fun j hj ↦ ?_, fun b hb ↦ ?_⟩
        · rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt | heq
          · rw [List.getElem_append_left hlt]; exact hu j hlt
          · rw [List.getElem_append_right (by omega), List.getElem_singleton]
        · rcases ho with ⟨r, hr⟩
          have hStep := hb r (by simp; omega)
          have hlen : u.length = 2 * r + 1 := hr
          rw [List.getElem_append_right (by omega), List.getElem_singleton] at hStep
          exact hStep }
  have hτ_win : Descriptive.Tree.body τ.tree ⊆ F₂ᶜ := by
    intro x hx hxF₂
    have h1 := (hx 2) 0 (by simp)
    rw [Descriptive.getElem_seqPrefix] at h1
    exact absurd (hxF₂ 1) (by simp [h1])
  have hF₁_closed : IsClosed F₁ := by
    have heq : F₁ = {x : ℕ → ℕ | x 0 = 0} ∩ ⋂ k : ℕ, {x : ℕ → ℕ | x (2 * k + 2) = 0} := by
      ext x; simp [F₁]
    rw [heq]
    exact (isClosed_eval_pred 0 (· = 0)).inter
      (isClosed_iInter fun k ↦ isClosed_eval_pred (2 * k + 2) (· = 0))
  have hF₁_notopen : ¬ IsOpen F₁ := by
    intro ho
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset ho
      (show (fun _ : ℕ ↦ 0) ∈ F₁ by simp [F₁])
    let y : ℕ → ℕ := fun n ↦ if n < N then 0 else 1
    have hy_mem : y ∈ wordCylinder (Descriptive.seqPrefix (fun _ ↦ 0) N) :=
      mem_wordCylinder_seqPrefix_of_lt fun i hi ↦ by simp [y, hi]
    have hyF₁ := hN hy_mem
    have hbad := hyF₁.2 N
    have hnot : ¬ 2 * N + 2 < N := by omega
    simp [y, hnot] at hbad
  let T₁ : Descriptive.tree ℕ :=
    ⟨{u : List ℕ | ∀ j, (hj : 2 * j < u.length) → u[2 * j] = 0},
      fun u a h j hj ↦ by
        have h1 := h j (by simp; omega)
        rwa [List.getElem_append_left hj] at h1⟩
  let σ : Descriptive.StrategyOne Descriptive.baireTree :=
    { tree := T₁
      sub := fun _ _ ↦ trivial
      nonempty := fun _ hj ↦ absurd hj (by simp)
      even_unique := fun u hu he ↦ by
        refine ⟨0, fun j hj ↦ ?_, fun b hb ↦ ?_⟩
        · rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt | heq
          · rw [List.getElem_append_left hlt]; exact hu j hlt
          · rw [List.getElem_append_right (by omega), List.getElem_singleton]
        · rcases he with ⟨r, hr⟩
          have hStep := hb r (by simp; omega)
          have hlen : u.length = 2 * r := by omega
          rw [List.getElem_append_right (by omega), List.getElem_singleton] at hStep
          exact hStep
      odd_all := fun u hu ho b _ j hj ↦ by
        rcases ho with ⟨r, hr⟩
        have hlt : 2 * j < u.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        rw [List.getElem_append_left hlt]
        exact hu j hlt }
  have hσ_win : Descriptive.Tree.body σ.tree ⊆ F₁ := by
    intro x hx
    refine ⟨?_, fun k ↦ ?_⟩
    · have h0 := (hx 1) 0 (by simp)
      rwa [Descriptive.getElem_seqPrefix] at h0
    · have hk := (hx (2 * k + 3)) (k + 1) (by rw [Descriptive.length_seqPrefix]; omega)
      rw [Descriptive.getElem_seqPrefix] at hk
      simpa [Nat.mul_add] using hk
  exact ⟨hF₂_closed, hF₂_notopen, hF₂_nsd, ⟨τ, hτ_win⟩, hF₁_closed, hF₁_notopen, ⟨σ, hσ_win⟩,
    Or.inr ⟨τ, hτ_win⟩, Or.inl ⟨σ, hσ_win⟩⟩

end Witnesses

end SetTheory.HyperfiniteWadgeLusin

end
