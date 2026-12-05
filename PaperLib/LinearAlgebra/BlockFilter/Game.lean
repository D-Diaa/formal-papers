module

public import PaperLib.LinearAlgebra.BlockFilter.Filter

/-!
# Asymptotic Games, Restricted Gowers Games, Trees, and Strategic Block Filters

This module formalizes the infinite block-sequence games (`F[X]`, `G[X]`, and `G_ℱ[X]`),
prefix-closed trees and closed branch sets, strategic and `+`-strategic block filters, and
game characterizations of strong `(p)`-filters over an arbitrary field `F` and an `F`-vector space
`E` equipped with an `ℕ`-indexed basis `e : Module.Basis ℕ F E`:

1. **Prefix extensions and trees (`BlockPrefix.ltVec`, `BlockPrefix.snoc`, `BlockPrefix.dropLast`,
   `IsPrefixTree`, `treeBranches`)**: one-step extensions `BlockPrefix.snoc`, prefix-closed trees
   `IsPrefixTree T`, and closed (Borel measurable, and under `[Countable F]` analytic) branch
   sets `treeBranches T`.
2. **Asymptotic game `F[X]`**: Player I strategies (`AsympOutcomeI`, `AsympIPlaysOutOf`,
   `HasAsympStratOutOf`), Player II strategies (`IsAsympStratII`, `asympOutcomeII`,
   `IsAsympOutcomeII`, `HasAsympStratIntoII`), and mutual exclusivity
   (`not_hasAsympStratIntoII_of_hasAsympStratOutOf`).
3. **Gowers game `G[X]` and restricted Gowers game `G_ℱ[X]`**: unified over an allowed move
   predicate `P : BlockSeq e → Prop` (`IsLegalGowersPlayI`, `IsGowersStratIOn`, `IsGowersStratI`,
   `IsGowersOutcomeI`, `IsGowersStratII`, `IsGowersOutcomeII`, `gowersOutcomeII`), reduction from
   `F[X]` (`asympToGowersStrat`), joint play (`exists_isGowersOutcomeI_and_isGowersOutcomeII`),
   and mutual exclusivity with `HasAsympStratOutOf`.
4. **Strategic filters and restricted-game characterizations**: `Filter.IsStrategicBlockFilter`,
   `Filter.IsPlusStrategicBlockFilter`, `Filter.IsPlusStrategicBlockFilter.isStrategicBlockFilter`,
   `Filter.isStrongPBlockFilter_iff_restrGowersStratI`,
   `Filter.IsStrongPBlockFilter.exists_asympOutcomeI_mem`,
   `LinearAlgebra.exists_dense_tree_subset_restrGowersOutcomesII`, and
   `LinearAlgebra.hasAsympStratIntoII_treeBranches_of_dense`.
5. **Concrete witnesses on `ℕ →₀ ℚ`**.

## Main declarations

- `LinearAlgebra.BlockPrefix.ltVec`, `LinearAlgebra.BlockPrefix.snoc`,
  `LinearAlgebra.BlockPrefix.dropLast`, `LinearAlgebra.IsPrefixTree`,
  `LinearAlgebra.treeBranches`, `LinearAlgebra.isClosed_treeBranches`,
  `LinearAlgebra.analyticSet_treeBranches`
- `LinearAlgebra.AsympOutcomeI`, `LinearAlgebra.AsympIPlaysOutOf`,
  `LinearAlgebra.HasAsympStratOutOf`, `LinearAlgebra.IsAsympStratII`,
  `LinearAlgebra.asympOutcomeII`, `LinearAlgebra.IsAsympOutcomeII`,
  `LinearAlgebra.HasAsympStratIntoII`,
  `LinearAlgebra.not_hasAsympStratIntoII_of_hasAsympStratOutOf`
- `LinearAlgebra.IsLegalGowersPlayI`, `LinearAlgebra.IsGowersStratIOn`,
  `LinearAlgebra.IsGowersStratI`, `LinearAlgebra.IsGowersOutcomeI`,
  `LinearAlgebra.IsGowersStratII`, `LinearAlgebra.IsGowersOutcomeII`,
  `LinearAlgebra.asympToGowersStrat`,
  `LinearAlgebra.exists_isGowersOutcomeI_and_isGowersOutcomeII`,
  `LinearAlgebra.not_gowersStratII_into_of_hasAsympStratOutOf`
- `Filter.IsStrategicBlockFilter`, `Filter.IsPlusStrategicBlockFilter`,
  `Filter.IsPlusStrategicBlockFilter.isStrategicBlockFilter`,
  `Filter.isStrongPBlockFilter_iff_restrGowersStratI`,
  `Filter.IsStrongPBlockFilter.exists_asympOutcomeI_mem`
- `LinearAlgebra.exists_dense_tree_subset_restrGowersOutcomesII`,
  `LinearAlgebra.hasAsympStratIntoII_treeBranches_of_dense`
- `LinearAlgebra.treeBranches_even_rat_witness`, `LinearAlgebra.asympGame_rat_witness`,
  `LinearAlgebra.gowersStratII_rat_witness`
-/

@[expose] public section

namespace LinearAlgebra

section ListHelpers

private lemma ofFn_succ_eq_append {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 1) ↦ f i.1) = (List.ofFn fun i : Fin k ↦ f i.1) ++ [f k] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hik : i < k + 1 := by simpa using hi₁
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hi | rfl
  · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp), List.getElem_singleton]

private lemma take_ofFn_le {α : Type*} (f : ℕ → α) {k n : ℕ} (hkn : k ≤ n) :
    (List.ofFn fun i : Fin n ↦ f i.1).take k = List.ofFn fun i : Fin k ↦ f i.1 := by
  refine List.ext_getElem (by simp [hkn]) fun i hi₁ _ ↦ ?_
  have hik : i < k := by simpa [hkn] using hi₁
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]

private lemma getLastD_eq_getLast {α : Type*} (d : α) :
    ∀ (l : List α) (h : l ≠ []), l.getLastD d = l.getLast h
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | _ :: b :: t, _ => getLastD_eq_getLast d (b :: t) (List.cons_ne_nil b t)

private lemma getLastD_append_singleton {α : Type*} (d : α) (l : List α) (a : α) :
    (l ++ [a]).getLastD d = a := by
  rw [getLastD_eq_getLast d _ (by simp), List.getLast_append_singleton]

end ListHelpers

/-! ### 1. Prefix extension helpers, trees, and closed branch sets -/

section PrefixTrees

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockPrefix

variable {e : Module.Basis ℕ F E}

/-- A vector `v : E` extends `x : BlockPrefix e` if `v ≠ 0` and every support coordinate of `v`
lies strictly above every support coordinate of entries in `x`. -/
def ltVec (x : BlockPrefix e) (v : E) : Prop :=
  v ≠ 0 ∧ ∀ w ∈ x.toList, ∀ a ∈ LinearAlgebra.supp e w, ∀ b ∈ LinearAlgebra.supp e v, a < b

lemma ltVec_def (x : BlockPrefix e) (v : E) :
    x.ltVec v = (v ≠ 0 ∧ ∀ w ∈ x.toList,
      ∀ a ∈ LinearAlgebra.supp e w, ∀ b ∈ LinearAlgebra.supp e v, a < b) := rfl

@[simp, grind =] lemma ltVec_iff {x : BlockPrefix e} {v : E} :
    x.ltVec v ↔ v ≠ 0 ∧ ∀ w ∈ x.toList,
      ∀ a ∈ LinearAlgebra.supp e w, ∀ b ∈ LinearAlgebra.supp e v, a < b := Iff.rfl

@[grind =] lemma empty_ltVec_iff (e : Module.Basis ℕ F E) {v : E} :
    (BlockPrefix.empty e).ltVec v ↔ v ≠ 0 := by
  simp only [ltVec_iff, toList_empty, List.not_mem_nil, false_implies, implies_true, and_true]

lemma isBlockList_append_singleton {x : BlockPrefix e} {v : E} (hv : x.ltVec v) :
    IsBlockList e (x.toList ++ [v]) := by
  rw [isBlockList_iff]
  refine ⟨fun w hw ↦ ?_, fun i hi a ha b hb ↦ ?_⟩
  · rcases List.mem_append.mp hw with hwx | hwv
    · exact x.ne_zero_of_mem hwx
    · exact (List.mem_singleton.mp hwv) ▸ hv.1
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
    · have hi0 : i < x.toList.length := Nat.lt_of_succ_lt hilt
      rw [List.getElem_append_left hi0] at ha
      rw [List.getElem_append_left hilt] at hb
      exact (isBlockList_iff.mp x.isBlockList).2 i hilt a ha b hb
    · have hi0 : i < x.toList.length := by omega
      rw [List.getElem_append_left hi0] at ha
      rw [List.getElem_append_right (by omega), List.getElem_singleton] at hb
      exact hv.2 x.toList[i] (List.getElem_mem hi0) a ha b hb

/-- Append a vector `v` satisfying `x.ltVec v` to the end of `x : BlockPrefix e`. -/
def snoc (x : BlockPrefix e) (v : E) (hv : x.ltVec v) : BlockPrefix e :=
  ⟨x.toList ++ [v], isBlockList_append_singleton hv⟩

lemma snoc_def (x : BlockPrefix e) (v : E) (hv : x.ltVec v) :
    x.snoc v hv = ⟨x.toList ++ [v], isBlockList_append_singleton hv⟩ := rfl

@[simp, grind =] lemma toList_snoc (x : BlockPrefix e) (v : E) (hv : x.ltVec v) :
    (x.snoc v hv).toList = x.toList ++ [v] := rfl

@[simp, grind =] lemma length_snoc (x : BlockPrefix e) (v : E) (hv : x.ltVec v) :
    (x.snoc v hv).length = x.length + 1 := by
  rw [length_def, toList_snoc, List.length_append, List.length_singleton, length_def]

/-- Drop the last vector from `x : BlockPrefix e`. -/
def dropLast (x : BlockPrefix e) : BlockPrefix e := x.take (x.length - 1)

lemma dropLast_def (x : BlockPrefix e) : x.dropLast = x.take (x.length - 1) := rfl

@[simp, grind =] lemma length_dropLast (x : BlockPrefix e) :
    x.dropLast.length = x.length - 1 := by rw [dropLast_def, length_take]; omega

@[simp, grind =] lemma dropLast_snoc (x : BlockPrefix e) (v : E) (hv : x.ltVec v) :
    (x.snoc v hv).dropLast = x := by
  apply BlockPrefix.ext
  rw [dropLast_def, toList_take, length_snoc, Nat.add_sub_cancel, toList_snoc,
    List.take_left' (length_def x).symm]

lemma take_take (x : BlockPrefix e) (m n : ℕ) : (x.take m).take n = x.take (min n m) := by
  apply BlockPrefix.ext; simp [List.take_take]

lemma take_length_eq_self (x : BlockPrefix e) : x.take x.length = x := by
  apply BlockPrefix.ext; simp [BlockPrefix.length_def]

lemma eq_empty_of_length_eq_zero {x : BlockPrefix e} (hx : x.length = 0) :
    x = BlockPrefix.empty e := by
  apply BlockPrefix.ext; rw [BlockPrefix.toList_empty, ← List.length_eq_zero_iff]; exact hx

lemma dropLast_take_succ (X : BlockSeq e) (k : ℕ) : (X.take (k + 1)).dropLast = X.take k := by
  apply BlockPrefix.ext
  rw [dropLast_def, toList_take, BlockSeq.length_take, Nat.add_sub_cancel,
    BlockSeq.toList_take, BlockSeq.toList_take, take_ofFn_le (fun i ↦ X i) (Nat.le_succ k)]

lemma ltVec_of_take_succ (X : BlockSeq e) (k : ℕ) : (X.take k).ltVec (X k) := by
  refine ⟨X.ne_zero k, fun w hw a ha b hb ↦ ?_⟩
  rw [BlockSeq.toList_take, List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw
  exact X.lt_of_lt i.isLt ha hb

lemma take_succ_eq_snoc (X : BlockSeq e) (k : ℕ) :
    X.take (k + 1) = (X.take k).snoc (X k) (ltVec_of_take_succ X k) := by
  apply BlockPrefix.ext; rw [toList_snoc, BlockSeq.toList_take, BlockSeq.toList_take]
  exact ofFn_succ_eq_append X k

end BlockPrefix

/-- A set `T : Set (BlockPrefix e)` is a *prefix tree* if it is closed under initial segments.
-/
def IsPrefixTree {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) : Prop :=
  ∀ x ∈ T, ∀ k : ℕ, x.take k ∈ T

lemma isPrefixTree_def {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) :
    IsPrefixTree T = (∀ x ∈ T, ∀ k : ℕ, x.take k ∈ T) := rfl

@[simp, grind =] lemma isPrefixTree_iff {e : Module.Basis ℕ F E} {T : Set (BlockPrefix e)} :
    IsPrefixTree T ↔ ∀ x ∈ T, ∀ k : ℕ, x.take k ∈ T := Iff.rfl

/-- The set `[T]` of infinite block sequences all of whose finite initial segments lie in `T`. -/
def treeBranches {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) : Set (BlockSeq e) :=
  {X : BlockSeq e | ∀ k : ℕ, X.take k ∈ T}

lemma treeBranches_def {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) :
    treeBranches T = {X : BlockSeq e | ∀ k : ℕ, X.take k ∈ T} := rfl

@[simp, grind =] lemma mem_treeBranches_iff {e : Module.Basis ℕ F E} {T : Set (BlockPrefix e)}
    {X : BlockSeq e} : X ∈ treeBranches T ↔ ∀ k : ℕ, X.take k ∈ T := Iff.rfl

/-- The branch set `treeBranches T` of any `T : Set (BlockPrefix e)` is closed in `BlockSeq e`.
-/
theorem isClosed_treeBranches {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) :
    IsClosed (treeBranches T) := by
  rw [← isOpen_compl_iff]
  have hcompl : (treeBranches T)ᶜ = ⋃ x ∈ {x : BlockPrefix e | x ∉ T}, x.cylinder := by
    ext X
    simp only [Set.mem_compl_iff, mem_treeBranches_iff, not_forall, Set.mem_iUnion,
      Set.mem_ofPred_eq, BlockPrefix.mem_cylinder_iff, exists_prop]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨X.take k, hk, X.take_isPrefixOf k⟩,
      fun ⟨x, hxT, hpre⟩ ↦
        ⟨x.length, by rw [BlockPrefix.isPrefixOf_iff_take_eq.mp hpre]; exact hxT⟩⟩
  rw [hcompl]; exact isOpen_biUnion fun x _ ↦ x.isOpen_cylinder

/-- The branch set `treeBranches T` is Borel measurable in `BlockSeq e`. -/
theorem measurableSet_treeBranches {e : Module.Basis ℕ F E} (T : Set (BlockPrefix e)) :
    MeasurableSet (treeBranches T) := (isClosed_treeBranches T).measurableSet

/-- Under `[Countable F]`, `treeBranches T` is an analytic subset of `BlockSeq e`. -/
theorem analyticSet_treeBranches [Countable F] {e : Module.Basis ℕ F E}
    (T : Set (BlockPrefix e)) : MeasureTheory.AnalyticSet (treeBranches T) :=
  (isClosed_treeBranches T).analyticSet

end PrefixTrees

/-! ### 2. Asymptotic game `F[X]` -/

section AsymptoticGame

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- `AsympOutcomeI X σ Y` means `Y` is a legal outcome in `F[X]` when Player I follows `σ`. -/
def AsympOutcomeI {e : Module.Basis ℕ F E} (X : BlockSeq e) (σ : BlockPrefix e → ℕ)
    (Y : BlockSeq e) : Prop := Y ≤ X ∧ ∀ k : ℕ, ∀ a ∈ supp e (Y k), σ (Y.take k) < a

lemma asympOutcomeI_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (σ : BlockPrefix e → ℕ)
    (Y : BlockSeq e) :
    AsympOutcomeI X σ Y = (Y ≤ X ∧ ∀ k : ℕ, ∀ a ∈ supp e (Y k), σ (Y.take k) < a) := rfl

@[simp, grind =] lemma asympOutcomeI_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {σ : BlockPrefix e → ℕ} {Y : BlockSeq e} :
    AsympOutcomeI X σ Y ↔ Y ≤ X ∧ ∀ k : ℕ, ∀ a ∈ supp e (Y k), σ (Y.take k) < a := Iff.rfl

/-- Player I plays out of `A` in `F[X]` using `σ` if every `AsympOutcomeI X σ Y` avoids `A`. -/
def AsympIPlaysOutOf {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e))
    (σ : BlockPrefix e → ℕ) : Prop := ∀ Y : BlockSeq e, AsympOutcomeI X σ Y → Y ∉ A

lemma asympIPlaysOutOf_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e))
    (σ : BlockPrefix e → ℕ) :
    AsympIPlaysOutOf X A σ = (∀ Y : BlockSeq e, AsympOutcomeI X σ Y → Y ∉ A) := rfl

@[simp, grind =] lemma asympIPlaysOutOf_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {A : Set (BlockSeq e)} {σ : BlockPrefix e → ℕ} :
    AsympIPlaysOutOf X A σ ↔ ∀ Y : BlockSeq e, AsympOutcomeI X σ Y → Y ∉ A := Iff.rfl

/-- Player I has a strategy in `F[X]` to play out of `A`. -/
def HasAsympStratOutOf {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e)) : Prop :=
  ∃ σ : BlockPrefix e → ℕ, AsympIPlaysOutOf X A σ

lemma hasAsympStratOutOf_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e)) :
    HasAsympStratOutOf X A = (∃ σ : BlockPrefix e → ℕ, AsympIPlaysOutOf X A σ) := rfl

@[simp, grind =] lemma hasAsympStratOutOf_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {A : Set (BlockSeq e)} :
    HasAsympStratOutOf X A ↔ ∃ σ : BlockPrefix e → ℕ, AsympIPlaysOutOf X A σ := Iff.rfl

/-- `τ : List ℕ → E` is a legal strategy for Player II in `F[X]`. -/
def IsAsympStratII {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E) : Prop :=
  ∀ (ns : List ℕ) (hne : ns ≠ []),
    let y := τ ns
    y ∈ X.span ∧ (∀ a ∈ supp e y, ns.getLast hne < a) ∧
      ∀ i, i + 1 < ns.length → ∀ a ∈ supp e (τ (ns.take (i + 1))), ∀ b ∈ supp e y, a < b

lemma isAsympStratII_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E) :
    IsAsympStratII X τ = (∀ (ns : List ℕ) (hne : ns ≠ []), let y := τ ns;
      y ∈ X.span ∧ (∀ a ∈ supp e y, ns.getLast hne < a) ∧
        ∀ i, i + 1 < ns.length → ∀ a ∈ supp e (τ (ns.take (i + 1))), ∀ b ∈ supp e y, a < b) := rfl

@[simp, grind =] lemma isAsympStratII_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {τ : List ℕ → E} : IsAsympStratII X τ ↔ (∀ (ns : List ℕ) (hne : ns ≠ []), let y := τ ns;
      y ∈ X.span ∧ (∀ a ∈ supp e y, ns.getLast hne < a) ∧
        ∀ i, i + 1 < ns.length →
          ∀ a ∈ supp e (τ (ns.take (i + 1))), ∀ b ∈ supp e y, a < b) := Iff.rfl

lemma isBlockSeq_asympOutcomeII {e : Module.Basis ℕ F E} {X : BlockSeq e} {τ : List ℕ → E}
    (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) :
    IsBlockSeq e (fun k ↦ τ (List.ofFn fun i : Fin (k + 1) ↦ ns i)) := by
  refine ⟨fun k ↦ ?_, fun k a ha b hb ↦ ?_⟩
  · exact (X.mem_span_iff.mp (hτ (List.ofFn fun i : Fin (k + 1) ↦ ns i) (by simp)).1).2
  · have hlt := (hτ (List.ofFn fun i : Fin (k + 2) ↦ ns i) (by simp)).2.2 k (by simp) a
    rw [take_ofFn_le ns (by omega)] at hlt
    exact hlt ha b hb

/-- The `BlockSeq e` outcome produced by a valid Player II strategy `τ` in `F[X]` against
Player I's move sequence `ns : ℕ → ℕ`. -/
def asympOutcomeII {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) : BlockSeq e :=
  ⟨fun k ↦ τ (List.ofFn fun i : Fin (k + 1) ↦ ns i), isBlockSeq_asympOutcomeII hτ ns⟩

lemma asympOutcomeII_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) :
    asympOutcomeII X τ hτ ns =
      ⟨fun k ↦ τ (List.ofFn fun i : Fin (k + 1) ↦ ns i), isBlockSeq_asympOutcomeII hτ ns⟩ := rfl

@[simp, grind =] lemma asympOutcomeII_apply {e : Module.Basis ℕ F E} (X : BlockSeq e)
    (τ : List ℕ → E) (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) (k : ℕ) :
    asympOutcomeII X τ hτ ns k = τ (List.ofFn fun i : Fin (k + 1) ↦ ns i) := rfl

lemma asympOutcomeII_le {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) : asympOutcomeII X τ hτ ns ≤ X :=
  BlockSeq.le_iff_forall_mem_span.mpr fun k ↦
    (hτ (List.ofFn fun i : Fin (k + 1) ↦ ns i) (by simp)).1

/-- `IsAsympOutcomeII X τ Y` holds if `τ` is a valid Player II strategy in `F[X]` and `Y` arises
from `τ` against some sequence of moves `ns : ℕ → ℕ` by Player I. -/
def IsAsympOutcomeII {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (Y : BlockSeq e) : Prop :=
  IsAsympStratII X τ ∧ ∃ ns : ℕ → ℕ, ∀ k : ℕ, Y k = τ (List.ofFn fun i : Fin (k + 1) ↦ ns i)

lemma isAsympOutcomeII_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (Y : BlockSeq e) : IsAsympOutcomeII X τ Y = (IsAsympStratII X τ ∧
      ∃ ns : ℕ → ℕ, ∀ k : ℕ, Y k = τ (List.ofFn fun i : Fin (k + 1) ↦ ns i)) := rfl

@[simp, grind =] lemma isAsympOutcomeII_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {τ : List ℕ → E} {Y : BlockSeq e} : IsAsympOutcomeII X τ Y ↔ (IsAsympStratII X τ ∧
      ∃ ns : ℕ → ℕ, ∀ k : ℕ, Y k = τ (List.ofFn fun i : Fin (k + 1) ↦ ns i)) := Iff.rfl

lemma asympOutcomeII_isAsympOutcomeII {e : Module.Basis ℕ F E} (X : BlockSeq e) (τ : List ℕ → E)
    (hτ : IsAsympStratII X τ) (ns : ℕ → ℕ) : IsAsympOutcomeII X τ (asympOutcomeII X τ hτ ns) :=
  ⟨hτ, ns, fun _ ↦ rfl⟩

/-- Player II has a strategy in `F[X]` to play into `A`. -/
def HasAsympStratIntoII {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e)) : Prop :=
  ∃ τ : List ℕ → E, IsAsympStratII X τ ∧ ∀ Y : BlockSeq e, IsAsympOutcomeII X τ Y → Y ∈ A

lemma hasAsympStratIntoII_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (A : Set (BlockSeq e)) :
    HasAsympStratIntoII X A = (∃ τ : List ℕ → E, IsAsympStratII X τ ∧
      ∀ Y : BlockSeq e, IsAsympOutcomeII X τ Y → Y ∈ A) := rfl

@[simp, grind =] lemma hasAsympStratIntoII_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {A : Set (BlockSeq e)} : HasAsympStratIntoII X A ↔ (∃ τ : List ℕ → E, IsAsympStratII X τ ∧
      ∀ Y : BlockSeq e, IsAsympOutcomeII X τ Y → Y ∈ A) := Iff.rfl

private def jointAsympPlay {e : Module.Basis ℕ F E} {X : BlockSeq e} (τ : List ℕ → E)
    (hτ : IsAsympStratII X τ) (σ : BlockPrefix e → ℕ) :
    ∀ k : ℕ, {p : List ℕ × BlockPrefix e // p.1.length = k ∧ p.2.length = k ∧
      ∀ i : Fin k, p.2.toList[i.1]? = some (τ (p.1.take (i.1 + 1)))}
  | 0 => ⟨([], BlockPrefix.empty e), rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | k + 1 =>
    let prev := jointAsympPlay τ hτ σ k
    let L' := prev.1.1 ++ [σ prev.1.2]
    have hL1 : prev.1.1.length = k := prev.2.1
    have hL2 : prev.1.2.length = k := prev.2.2.1
    have hspec := hτ L' (by simp [L'])
    have hlt : prev.1.2.ltVec (τ L') := by
      refine ⟨(X.mem_span_iff.mp hspec.1).2, fun w hw a ha b hb ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hik : i < k := by rw [← BlockPrefix.length_def, hL2] at hi; exact hi
      have h_some := prev.2.2.2 ⟨i, hik⟩
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h_some
      have htake : L'.take (i + 1) = prev.1.1.take (i + 1) :=
        List.take_append_of_le_length (by rw [hL1]; omega)
      rw [h_some] at ha
      rw [← htake] at ha
      exact hspec.2.2 i (by simp [L', hL1]; omega) a ha b hb
    ⟨(L', prev.1.2.snoc (τ L') hlt), by simp [L', hL1], by simp [hL2], fun i ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hik | heq
      · have hi_len : i.1 < prev.1.2.toList.length := by
          rw [← BlockPrefix.length_def, hL2]; exact hik
        rw [BlockPrefix.toList_snoc, List.getElem?_append_left hi_len,
          prev.2.2.2 ⟨i.1, hik⟩, show L'.take (i.1 + 1) = prev.1.1.take (i.1 + 1) from
            List.take_append_of_le_length (by rw [hL1]; omega)]
      · have hi_len : prev.1.2.toList.length = i.1 := by
          rw [← BlockPrefix.length_def, hL2, heq]
        rw [BlockPrefix.toList_snoc, List.getElem?_append_right hi_len.le, hi_len, Nat.sub_self,
          List.getElem?_cons_zero, List.take_of_length_le (by simp [L', hL1, heq])]⟩

private lemma jointAsympPlay_fst_eq {e : Module.Basis ℕ F E} {X : BlockSeq e} {τ : List ℕ → E}
    (hτ : IsAsympStratII X τ) (σ : BlockPrefix e → ℕ) (k : ℕ) :
    (jointAsympPlay τ hτ σ k).1.1 =
      List.ofFn (fun i : Fin k ↦ σ (jointAsympPlay τ hτ σ i.1).1.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ofFn_succ_eq_append (fun n ↦ σ (jointAsympPlay τ hτ σ n).1.2) k]
    change (jointAsympPlay τ hτ σ k).1.1 ++ [σ (jointAsympPlay τ hτ σ k).1.2] = _
    rw [ih]

/-- Playing a Player I strategy `σ` against a legal Player II strategy `τ` in `F[X]` yields a
joint outcome `Y`. -/
theorem exists_asympOutcomeI_and_isAsympOutcomeII {e : Module.Basis ℕ F E} {X : BlockSeq e}
    (σ : BlockPrefix e → ℕ) {τ : List ℕ → E} (hτ : IsAsympStratII X τ) :
    ∃ Y : BlockSeq e, AsympOutcomeI X σ Y ∧ IsAsympOutcomeII X τ Y := by
  let ns : ℕ → ℕ := fun k ↦ σ (jointAsympPlay τ hτ σ k).1.2
  let Y : BlockSeq e := asympOutcomeII X τ hτ ns
  have htake : ∀ k : ℕ, Y.take k = (jointAsympPlay τ hτ σ k).1.2 := fun k ↦ by
    apply BlockPrefix.ext
    have hlen_p : (jointAsympPlay τ hτ σ k).1.2.toList.length = k := by
      rw [← BlockPrefix.length_def, (jointAsympPlay τ hτ σ k).2.2.1]
    refine List.ext_getElem (by simp [hlen_p]) fun i hi₁ hi₂ ↦ ?_
    have hik : i < k := by simpa [BlockSeq.toList_take] using hi₁
    have h_some := (jointAsympPlay τ hτ σ k).2.2.2 ⟨i, hik⟩
    rw [List.getElem?_eq_getElem hi₂, Option.some.injEq] at h_some
    rw [jointAsympPlay_fst_eq] at h_some
    rw [take_ofFn_le (fun j ↦ σ (jointAsympPlay τ hτ σ j).1.2) (by dsimp; omega)] at h_some
    simp only [BlockSeq.toList_take, List.getElem_ofFn, Y, asympOutcomeII_apply]
    rw [h_some]
  refine ⟨Y, ⟨asympOutcomeII_le X τ hτ ns, fun k a ha ↦ ?_⟩,
    asympOutcomeII_isAsympOutcomeII X τ hτ ns⟩
  have hList : (List.ofFn fun i : Fin (k + 1) ↦ ns i) =
      (jointAsympPlay τ hτ σ k).1.1 ++ [σ (Y.take k)] := by
    rw [ofFn_succ_eq_append ns k, ← jointAsympPlay_fst_eq, htake k]
  have hY_eq : Y k = τ ((jointAsympPlay τ hτ σ k).1.1 ++ [σ (Y.take k)]) := by rw [← hList]; rfl
  have hspec := (hτ ((jointAsympPlay τ hτ σ k).1.1 ++ [σ (Y.take k)]) (by simp)).2.1
  rw [List.getLast_append_singleton] at hspec
  exact hspec a (hY_eq ▸ ha)

/-- In `F[X]`, Player I and Player II cannot both have winning strategies for `Aᶜ` and `A`. -/
theorem not_hasAsympStratIntoII_of_hasAsympStratOutOf {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {A : Set (BlockSeq e)} (hI : HasAsympStratOutOf X A) : ¬ HasAsympStratIntoII X A := by
  rintro ⟨τ, hτ, hwin⟩; obtain ⟨σ, hσ⟩ := hI
  obtain ⟨Y, hYI, hYII⟩ := exists_asympOutcomeI_and_isAsympOutcomeII σ hτ
  exact hσ Y hYI (hwin Y hYII)

end AsymptoticGame

/-! ### 3. Gowers game `G[X]` and restricted Gowers game `G_ℱ[X]` -/

section GowersGame

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- `IsLegalGowersPlayI P σ x` holds when every entry `x[i]` lies in `(σ (x.take i)).span`
and each move `σ (x.take i)` satisfies `P`. -/
def IsLegalGowersPlayI {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) (x : BlockPrefix e) : Prop :=
  ∀ i : Fin x.length, P (σ (x.take i.1)) ∧ x.toList[i.1] ∈ (σ (x.take i.1)).span

lemma isLegalGowersPlayI_def {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) (x : BlockPrefix e) : IsLegalGowersPlayI P σ x =
      (∀ i : Fin x.length, P (σ (x.take i.1)) ∧ x.toList[i.1] ∈ (σ (x.take i.1)).span) := rfl

@[simp, grind =] lemma isLegalGowersPlayI_iff {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} {x : BlockPrefix e} : IsLegalGowersPlayI P σ x ↔
      ∀ i : Fin x.length, P (σ (x.take i.1)) ∧ x.toList[i.1] ∈ (σ (x.take i.1)).span := Iff.rfl

@[grind .] lemma isLegalGowersPlayI_empty {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) : IsLegalGowersPlayI P σ (BlockPrefix.empty e) :=
  fun i ↦ Fin.elim0 i

lemma isLegalGowersPlayI_take_zero {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) (x : BlockPrefix e) :
    IsLegalGowersPlayI P σ (x.take 0) := fun i ↦ by
  have hi : i.1 < 0 := by simpa using i.isLt
  omega

lemma isLegalGowersPlayI_snoc {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} {x : BlockPrefix e} (hx : IsLegalGowersPlayI P σ x)
    (hP : P (σ x)) {v : E} (hlt : x.ltVec v) (hv : v ∈ (σ x).span) :
    IsLegalGowersPlayI P σ (x.snoc v hlt) := by
  intro i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by
    simpa [BlockPrefix.length_snoc] using i.isLt)) with hlt_i | heq_i
  · have hi_x : i.1 < x.toList.length := hlt_i
    have htake : (x.snoc v hlt).take i.1 = x.take i.1 := by
      apply BlockPrefix.ext
      rw [BlockPrefix.toList_take, BlockPrefix.toList_snoc,
        List.take_append_of_le_length hlt_i.le, BlockPrefix.toList_take]
    rw [htake]
    have h_elt : (x.snoc v hlt).toList[i.1] = x.toList[i.1] := by
      simp [BlockPrefix.toList_snoc, List.getElem_append_left hi_x]
    rw [h_elt]
    exact hx ⟨i.1, hlt_i⟩
  · have htake : (x.snoc v hlt).take i.1 = x := by
      apply BlockPrefix.ext
      rw [BlockPrefix.toList_take, BlockPrefix.toList_snoc, heq_i,
        List.take_left' (BlockPrefix.length_def x).symm]
    have h_elt : (x.snoc v hlt).toList[i.1] = v := by
      have hi_ge : x.toList.length ≤ i.1 := by rw [← BlockPrefix.length_def, heq_i]
      simp [BlockPrefix.toList_snoc, List.getElem_append_right hi_ge]
    rw [htake, h_elt]
    exact ⟨hP, hv⟩

/-- A strategy `σ : BlockPrefix e → BlockSeq e` for Player I is *valid on legal plays* in `G_P`
if `P (σ x)` holds whenever `x` is a valid play against `σ`. -/
def IsGowersStratIOn {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) : Prop :=
  ∀ x : BlockPrefix e, IsLegalGowersPlayI P σ x → P (σ x)

lemma isGowersStratIOn_def {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) :
    IsGowersStratIOn P σ = (∀ x : BlockPrefix e, IsLegalGowersPlayI P σ x → P (σ x)) := rfl

@[simp, grind =] lemma isGowersStratIOn_iff {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} :
    IsGowersStratIOn P σ ↔ ∀ x : BlockPrefix e, IsLegalGowersPlayI P σ x → P (σ x) := Iff.rfl

/-- Total Player I strategy predicate `∀ x, P (σ x)`. -/
def IsGowersStratI {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) : Prop := ∀ x : BlockPrefix e, P (σ x)

lemma isGowersStratI_def {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) : IsGowersStratI P σ = (∀ x : BlockPrefix e, P (σ x)) := rfl

@[simp, grind =] lemma isGowersStratI_iff {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} : IsGowersStratI P σ ↔ ∀ x : BlockPrefix e, P (σ x) := Iff.rfl

lemma IsGowersStratI.isGowersStratIOn {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} (hσ : IsGowersStratI P σ) : IsGowersStratIOn P σ :=
  fun x _ ↦ hσ x

/-- `IsGowersOutcomeI σ Y` means `Y` is a valid outcome of Player I playing `σ`. -/
def IsGowersOutcomeI {e : Module.Basis ℕ F E} (σ : BlockPrefix e → BlockSeq e)
    (Y : BlockSeq e) : Prop := ∀ k : ℕ, Y k ∈ (σ (Y.take k)).span

lemma isGowersOutcomeI_def {e : Module.Basis ℕ F E} (σ : BlockPrefix e → BlockSeq e)
    (Y : BlockSeq e) : IsGowersOutcomeI σ Y = (∀ k : ℕ, Y k ∈ (σ (Y.take k)).span) := rfl

@[simp, grind =] lemma isGowersOutcomeI_iff {e : Module.Basis ℕ F E}
    {σ : BlockPrefix e → BlockSeq e} {Y : BlockSeq e} :
    IsGowersOutcomeI σ Y ↔ ∀ k : ℕ, Y k ∈ (σ (Y.take k)).span := Iff.rfl

private noncomputable def longestValidGowersPrefix {e : Module.Basis ℕ F E}
    (P : BlockSeq e → Prop) (σ : BlockPrefix e → BlockSeq e) (x : BlockPrefix e) :
    BlockPrefix e := by
  classical
  exact x.take (((Finset.range (x.length + 1)).filter
    (fun k ↦ IsLegalGowersPlayI P σ (x.take k))).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      isLegalGowersPlayI_take_zero P σ x⟩⟩)

private lemma isLegalGowersPlayI_longestValid {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (σ : BlockPrefix e → BlockSeq e) (x : BlockPrefix e) :
    IsLegalGowersPlayI P σ (longestValidGowersPrefix P σ x) := by
  classical
  let S := (Finset.range (x.length + 1)).filter (fun k ↦ IsLegalGowersPlayI P σ (x.take k))
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), isLegalGowersPlayI_take_zero P σ x⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2

private lemma longestValidGowersPrefix_eq_self {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} {x : BlockPrefix e} (hx : IsLegalGowersPlayI P σ x) :
    longestValidGowersPrefix P σ x = x := by
  classical
  let S := (Finset.range (x.length + 1)).filter (fun k ↦ IsLegalGowersPlayI P σ (x.take k))
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), isLegalGowersPlayI_take_zero P σ x⟩
  have heq : S.max' ⟨0, h0⟩ = x.length := le_antisymm
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).1))
    (Finset.le_max' S x.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rwa [BlockPrefix.take_length_eq_self]⟩))
  change x.take (S.max' ⟨0, h0⟩) = x
  rw [heq, BlockPrefix.take_length_eq_self]

/-- Any strategy `σ` valid on legal plays converts to a total strategy `σ'` (`IsGowersStratI`)
with the exact same outcomes. -/
theorem IsGowersStratIOn.exists_total_equiv {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} (hσ : IsGowersStratIOn P σ) :
    ∃ σ' : BlockPrefix e → BlockSeq e,
      IsGowersStratI P σ' ∧ ∀ Y : BlockSeq e, IsGowersOutcomeI σ' Y ↔ IsGowersOutcomeI σ Y := by
  let σ' : BlockPrefix e → BlockSeq e := fun x ↦ σ (longestValidGowersPrefix P σ x)
  refine ⟨σ', fun x ↦ hσ _ (isLegalGowersPlayI_longestValid P σ x), fun Y ↦ ?_⟩
  have hvalid : ∀ (h_out : ∀ k : ℕ, Y k ∈ (σ (Y.take k)).span) (k : ℕ),
      IsLegalGowersPlayI P σ (Y.take k) := fun h_out k ↦ by
    induction k with
    | zero => rw [BlockSeq.take_zero]; exact isLegalGowersPlayI_empty P σ
    | succ k ih =>
      rw [BlockPrefix.take_succ_eq_snoc]
      exact isLegalGowersPlayI_snoc ih (hσ _ ih) (BlockPrefix.ltVec_of_take_succ Y k) (h_out k)
  have hvalid' : ∀ (h_out : ∀ k : ℕ, Y k ∈ (σ' (Y.take k)).span) (k : ℕ),
      IsLegalGowersPlayI P σ (Y.take k) := fun h_out k ↦ by
    induction k with
    | zero => rw [BlockSeq.take_zero]; exact isLegalGowersPlayI_empty P σ
    | succ k ih =>
      rw [BlockPrefix.take_succ_eq_snoc]
      have hYk : Y k ∈ (σ (Y.take k)).span := by
        simpa [σ', longestValidGowersPrefix_eq_self ih] using h_out k
      exact isLegalGowersPlayI_snoc ih (hσ _ ih) (BlockPrefix.ltVec_of_take_succ Y k) hYk
  exact ⟨fun h k ↦ by simpa [σ', longestValidGowersPrefix_eq_self (hvalid' h k)] using h k,
    fun h k ↦ by simpa [σ', longestValidGowersPrefix_eq_self (hvalid h k)] using h k⟩

/-- `α : List (BlockSeq e) → E` is a valid Player II strategy in `G_P`. -/
def IsGowersStratII {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (α : List (BlockSeq e) → E) : Prop :=
  ∀ L : List (BlockSeq e), (∀ Z ∈ L, P Z) →
    IsBlockList e (List.ofFn fun i : Fin L.length ↦ α (L.take (i.1 + 1))) ∧
      ∀ i : Fin L.length, α (L.take (i.1 + 1)) ∈ L[i.1].span

lemma isGowersStratII_def {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (α : List (BlockSeq e) → E) : IsGowersStratII P α = (∀ L : List (BlockSeq e), (∀ Z ∈ L, P Z) →
      IsBlockList e (List.ofFn fun i : Fin L.length ↦ α (L.take (i.1 + 1))) ∧
        ∀ i : Fin L.length, α (L.take (i.1 + 1)) ∈ L[i.1].span) := rfl

@[simp, grind =] lemma isGowersStratII_iff {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {α : List (BlockSeq e) → E} : IsGowersStratII P α ↔ (∀ L : List (BlockSeq e), (∀ Z ∈ L, P Z) →
      IsBlockList e (List.ofFn fun i : Fin L.length ↦ α (L.take (i.1 + 1))) ∧
        ∀ i : Fin L.length, α (L.take (i.1 + 1)) ∈ L[i.1].span) := Iff.rfl

lemma IsGowersStratII.mono {e : Module.Basis ℕ F E} {P Q : BlockSeq e → Prop}
    (hPQ : ∀ Z : BlockSeq e, P Z → Q Z) {α : List (BlockSeq e) → E}
    (hα : IsGowersStratII Q α) : IsGowersStratII P α :=
  fun L hL ↦ hα L fun Z hZL ↦ hPQ Z (hL Z hZL)

/-- `IsGowersOutcomeII P α Y` means `Y` is an outcome of Player II playing `α` against some
valid move sequence `Zseq` satisfying `∀ k, P (Zseq k)`. -/
def IsGowersOutcomeII {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (α : List (BlockSeq e) → E) (Y : BlockSeq e) : Prop :=
  ∃ Zseq : ℕ → BlockSeq e,
    (∀ k : ℕ, P (Zseq k)) ∧ ∀ k : ℕ, Y k = α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i)

lemma isGowersOutcomeII_def {e : Module.Basis ℕ F E} (P : BlockSeq e → Prop)
    (α : List (BlockSeq e) → E) (Y : BlockSeq e) : IsGowersOutcomeII P α Y =
      (∃ Zseq : ℕ → BlockSeq e, (∀ k : ℕ, P (Zseq k)) ∧
        ∀ k : ℕ, Y k = α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i)) := rfl

@[simp, grind =] lemma isGowersOutcomeII_iff {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {α : List (BlockSeq e) → E} {Y : BlockSeq e} : IsGowersOutcomeII P α Y ↔
      (∃ Zseq : ℕ → BlockSeq e, (∀ k : ℕ, P (Zseq k)) ∧
        ∀ k : ℕ, Y k = α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i)) := Iff.rfl

lemma IsGowersOutcomeII.mono {e : Module.Basis ℕ F E} {P Q : BlockSeq e → Prop}
    (hPQ : ∀ Z : BlockSeq e, P Z → Q Z) {α : List (BlockSeq e) → E} {Y : BlockSeq e}
    (hY : IsGowersOutcomeII P α Y) : IsGowersOutcomeII Q α Y :=
  let ⟨Zseq, hZ, hEq⟩ := hY; ⟨Zseq, fun k ↦ hPQ _ (hZ k), hEq⟩

lemma isBlockSeq_gowersOutcomeII {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {α : List (BlockSeq e) → E} (hα : IsGowersStratII P α) (Zseq : ℕ → BlockSeq e)
    (hZ : ∀ k : ℕ, P (Zseq k)) :
    IsBlockSeq e (fun k ↦ α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i)) := by
  refine ⟨fun k ↦ ?_, fun k a ha b hb ↦ ?_⟩
  · let L := List.ofFn fun i : Fin (k + 1) ↦ Zseq i.1
    have hmem := (hα L fun Z hZL ↦ by
      rw [List.mem_ofFn] at hZL; obtain ⟨i, rfl⟩ := hZL; exact hZ i).2 ⟨k, by simp [L]⟩
    have htake : L.take (k + 1) = L := List.take_of_length_le (by simp [L])
    have hL_k : L[k]'(by simp [L]) = Zseq k := by simp only [L, List.getElem_ofFn]
    rw [htake, hL_k] at hmem
    exact ((Zseq k).mem_span_iff.mp hmem).2
  · let L := List.ofFn fun i : Fin (k + 2) ↦ Zseq i.1
    have hL := (hα L fun Z hZL ↦ by
      rw [List.mem_ofFn] at hZL; obtain ⟨i, rfl⟩ := hZL; exact hZ i).1
    have hlt := (isBlockList_iff.mp hL).2 k (by simp [L])
    simp only [List.getElem_ofFn, L] at hlt
    rw [take_ofFn_le (fun i ↦ Zseq i) (by omega),
      take_ofFn_le (fun i ↦ Zseq i) (by omega)] at hlt
    exact hlt a ha b hb

/-- The `BlockSeq e` outcome of a valid Player II strategy `α` in `G_P` against `Zseq`. -/
def gowersOutcomeII {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop} (α : List (BlockSeq e) → E)
    (hα : IsGowersStratII P α) (Zseq : ℕ → BlockSeq e) (hZ : ∀ k : ℕ, P (Zseq k)) : BlockSeq e :=
  ⟨fun k ↦ α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i), isBlockSeq_gowersOutcomeII hα Zseq hZ⟩

@[simp, grind =] lemma gowersOutcomeII_apply {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    (α : List (BlockSeq e) → E) (hα : IsGowersStratII P α) (Zseq : ℕ → BlockSeq e)
    (hZ : ∀ k : ℕ, P (Zseq k)) (k : ℕ) :
    gowersOutcomeII α hα Zseq hZ k = α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i) := rfl

lemma gowersOutcomeII_isGowersOutcomeII {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    (α : List (BlockSeq e) → E) (hα : IsGowersStratII P α) (Zseq : ℕ → BlockSeq e)
    (hZ : ∀ k : ℕ, P (Zseq k)) : IsGowersOutcomeII P α (gowersOutcomeII α hα Zseq hZ) :=
  ⟨Zseq, hZ, fun _ ↦ rfl⟩

/-- Convert a Player I strategy `σ : BlockPrefix e → ℕ` in `F[X]` to a Gowers strategy
`x ↦ X.tailAfter (σ x)`. -/
noncomputable def asympToGowersStrat {e : Module.Basis ℕ F E} (X : BlockSeq e)
    (σ : BlockPrefix e → ℕ) : BlockPrefix e → BlockSeq e :=
  fun x ↦ X.tailAfter (σ x)

lemma asympToGowersStrat_def {e : Module.Basis ℕ F E} (X : BlockSeq e) (σ : BlockPrefix e → ℕ) :
    asympToGowersStrat X σ = fun x ↦ X.tailAfter (σ x) := rfl

@[simp, grind =] lemma asympToGowersStrat_apply {e : Module.Basis ℕ F E} (X : BlockSeq e)
    (σ : BlockPrefix e → ℕ) (x : BlockPrefix e) :
    asympToGowersStrat X σ x = X.tailAfter (σ x) := rfl

lemma isGowersStratI_asympToGowersStrat {e : Module.Basis ℕ F E} (X : BlockSeq e)
    (σ : BlockPrefix e → ℕ) : IsGowersStratI (fun Z ↦ Z ≤ X) (asympToGowersStrat X σ) :=
  fun x ↦ X.tailAfter_le (σ x)

lemma isGowersStratI_asympToGowersStrat_mem {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : Filter.IsCoordBlockFilter e ℱ) {X : BlockSeq e} (hX : X.span ∈ ℱ)
    (σ : BlockPrefix e → ℕ) :
    IsGowersStratI (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) (asympToGowersStrat X σ) :=
  fun x ↦ ⟨X.tailAfter_le (σ x), hℱ.tailAfter_span_mem hX (σ x)⟩

/-- Outcomes of `asympToGowersStrat X σ` coincide with outcomes of `σ` in `F[X]`. -/
theorem isGowersOutcomeI_asympToGowersStrat_iff {e : Module.Basis ℕ F E} {X : BlockSeq e}
    {σ : BlockPrefix e → ℕ} {Y : BlockSeq e} :
    IsGowersOutcomeI (asympToGowersStrat X σ) Y ↔ AsympOutcomeI X σ Y := by
  simp only [isGowersOutcomeI_iff, asympToGowersStrat_apply, X.mem_span_tailAfter_iff,
    asympOutcomeI_iff, BlockSeq.le_iff_forall_mem_span, forall_and]

private noncomputable def jointGowersPlay {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} (hσ : IsGowersStratI P σ) {α : List (BlockSeq e) → E}
    (hα : IsGowersStratII P α) :
    ∀ k : ℕ, {p : List (BlockSeq e) × BlockPrefix e // p.1.length = k ∧ p.2.length = k ∧
      (∀ Z ∈ p.1, P Z) ∧ p.2.toList = List.ofFn fun i : Fin k ↦ α (p.1.take (i.1 + 1))}
  | 0 => ⟨([], BlockPrefix.empty e), rfl, rfl, fun _ h ↦ by simp at h, by simp⟩
  | k + 1 =>
    let prev := jointGowersPlay hσ hα k
    let L' := prev.1.1 ++ [σ prev.1.2]
    have hL' : ∀ W ∈ L', P W := fun W hW ↦ by
      rcases List.mem_append.mp hW with hWL | hWZ
      · exact prev.2.2.2.1 W hWL
      · exact (List.mem_singleton.mp hWZ) ▸ hσ prev.1.2
    have hL'len : L'.length = k + 1 := by simp [L', prev.2.1]
    have hblk : IsBlockList e (List.ofFn fun i : Fin (k + 1) ↦ α (L'.take (i.1 + 1))) := by
      have hfn : (List.ofFn fun i : Fin L'.length ↦ α (L'.take (i.1 + 1))) =
          List.ofFn fun i : Fin (k + 1) ↦ α (L'.take (i.1 + 1)) := by
        refine List.ext_getElem (by simp [hL'len]) fun i hi₁ _ ↦ ?_
        have hik : i < k + 1 := by simpa [hL'len] using hi₁
        rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hfn ▸ (hα L' hL').1
    let x' : BlockPrefix e := ⟨List.ofFn fun i : Fin (k + 1) ↦ α (L'.take (i.1 + 1)), hblk⟩
    ⟨(L', x'), hL'len, by rw [BlockPrefix.length_def]; exact List.length_ofFn, hL', rfl⟩

private lemma jointGowersPlay_fst_eq {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    {σ : BlockPrefix e → BlockSeq e} (hσ : IsGowersStratI P σ) {α : List (BlockSeq e) → E}
    (hα : IsGowersStratII P α) (k : ℕ) :
    (jointGowersPlay hσ hα k).1.1 =
      List.ofFn fun i : Fin k ↦ σ (jointGowersPlay hσ hα i.1).1.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ofFn_succ_eq_append (fun n ↦ σ (jointGowersPlay hσ hα n).1.2) k]
    dsimp only [jointGowersPlay]
    rw [ih]

/-- Playing any total `IsGowersStratI P σ` against any `IsGowersStratII P α` yields a joint
outcome `Y`. -/
theorem exists_isGowersOutcomeI_and_isGowersOutcomeII {e : Module.Basis ℕ F E}
    {P : BlockSeq e → Prop} {σ : BlockPrefix e → BlockSeq e} (hσ : IsGowersStratI P σ)
    {α : List (BlockSeq e) → E} (hα : IsGowersStratII P α) :
    ∃ Y : BlockSeq e, IsGowersOutcomeI σ Y ∧ IsGowersOutcomeII P α Y := by
  let Zseq : ℕ → BlockSeq e := fun k ↦ σ (jointGowersPlay hσ hα k).1.2
  have hZ : ∀ k : ℕ, P (Zseq k) := fun k ↦ hσ _
  let Y := gowersOutcomeII α hα Zseq hZ
  have htake : ∀ k : ℕ, Y.take k = (jointGowersPlay hσ hα k).1.2 := fun k ↦ by
    apply BlockPrefix.ext
    rw [BlockSeq.toList_take, (jointGowersPlay hσ hα k).2.2.2.2]
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hik : i < k := by simpa using hi₁
    have h_pre : (jointGowersPlay hσ hα k).1.1.take (i + 1) =
        List.ofFn fun j : Fin (i + 1) ↦ Zseq j.1 := by
      rw [jointGowersPlay_fst_eq]; exact take_ofFn_le Zseq (by omega)
    simp only [List.getElem_ofFn]
    dsimp only [Y]
    rw [gowersOutcomeII_apply, h_pre]
  refine ⟨Y, fun k ↦ ?_, gowersOutcomeII_isGowersOutcomeII α hα Zseq hZ⟩
  let L := (jointGowersPlay hσ hα (k + 1)).1.1
  have hLlen : L.length = k + 1 := (jointGowersPlay hσ hα (k + 1)).2.1
  have hLmem := (hα L (jointGowersPlay hσ hα (k + 1)).2.2.2.1).2 ⟨k, by omega⟩
  have htakeL : L.take (k + 1) = L := List.take_of_length_le (by omega)
  have hL_k : L[k]'(by omega) = σ (Y.take k) := by
    have hL_eq : L = (jointGowersPlay hσ hα k).1.1 ++ [σ (jointGowersPlay hσ hα k).1.2] := by
      dsimp only [L, jointGowersPlay]
    have hlen_k : (jointGowersPlay hσ hα k).1.1.length = k := (jointGowersPlay hσ hα k).2.1
    simp only [hL_eq, List.getElem_append_right hlen_k.le, hlen_k, Nat.sub_self,
      List.getElem_singleton, htake k]
  have hY_k : Y k = α L := by
    change α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i) = α _
    rw [← jointGowersPlay_fst_eq]
  rw [hY_k]
  dsimp only at hLmem
  rw [htakeL, hL_k] at hLmem
  exact hLmem

/-- In `G_P`, if `∀ n, P (X.tailAfter n)`, Player I winning `Aᶜ` in `F[X]` precludes Player II
winning `A` in `G_P`. -/
theorem not_gowersStratII_into_of_hasAsympStratOutOf {e : Module.Basis ℕ F E}
    {P : BlockSeq e → Prop} {X : BlockSeq e} (hP : ∀ n : ℕ, P (X.tailAfter n))
    {A : Set (BlockSeq e)} (hI : HasAsympStratOutOf X A) :
    ¬ ∃ α : List (BlockSeq e) → E,
      IsGowersStratII P α ∧ ∀ Y : BlockSeq e, IsGowersOutcomeII P α Y → Y ∈ A := by
  rintro ⟨α, hα, hwin⟩; obtain ⟨σ, hσ⟩ := hI
  obtain ⟨Y, hYI, hYII⟩ := exists_isGowersOutcomeI_and_isGowersOutcomeII
    (fun x ↦ hP (σ x) : IsGowersStratI P (asympToGowersStrat X σ)) hα
  exact hσ Y (isGowersOutcomeI_asympToGowersStrat_iff.mp hYI) (hwin Y hYII)

end GowersGame

end LinearAlgebra

/-! ### 4. Strategic filters and restricted-game characterizations -/

namespace Filter

open LinearAlgebra

section StrategicAndStrongP

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A block filter `ℱ` is *strategic* if for every `X` with `X.span ∈ ℱ`, every strategy `α`
for Player II in `G[X]` has an outcome `Y` with `Y.span ∈ ℱ`. -/
def IsStrategicBlockFilter (e : Module.Basis ℕ F E) (ℱ : Filter E) : Prop :=
  IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
    ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X) α →
      ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y ∧ Y.span ∈ ℱ

lemma isStrategicBlockFilter_def (e : Module.Basis ℕ F E) (ℱ : Filter E) :
    IsStrategicBlockFilter e ℱ = (IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
      ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X) α →
        ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y ∧ Y.span ∈ ℱ) := rfl

@[simp, grind =] lemma isStrategicBlockFilter_iff {e : Module.Basis ℕ F E} {ℱ : Filter E} :
    IsStrategicBlockFilter e ℱ ↔ (IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
      ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X) α →
        ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y ∧ Y.span ∈ ℱ) := Iff.rfl

lemma IsStrategicBlockFilter.isBlockFilter {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsStrategicBlockFilter e ℱ) : IsBlockFilter e ℱ := hℱ.1

/-- A block filter `ℱ` is *`+`-strategic* if for every `X` with `X.span ∈ ℱ`, every strategy
`α` for Player II in the restricted Gowers game `G_ℱ[X]` has an outcome `Y` with `Y.span ∈ ℱ`.
-/
def IsPlusStrategicBlockFilter (e : Module.Basis ℕ F E) (ℱ : Filter E) : Prop :=
  IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
    ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α →
      ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y ∧ Y.span ∈ ℱ

lemma isPlusStrategicBlockFilter_def (e : Module.Basis ℕ F E) (ℱ : Filter E) :
    IsPlusStrategicBlockFilter e ℱ = (IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
      ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α →
        ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y ∧
          Y.span ∈ ℱ) := rfl

@[simp, grind =] lemma isPlusStrategicBlockFilter_iff {e : Module.Basis ℕ F E} {ℱ : Filter E} :
    IsPlusStrategicBlockFilter e ℱ ↔ (IsBlockFilter e ℱ ∧ ∀ X : BlockSeq e, X.span ∈ ℱ →
      ∀ α : List (BlockSeq e) → E, IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α →
        ∃ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y ∧
          Y.span ∈ ℱ) := Iff.rfl

lemma IsPlusStrategicBlockFilter.isBlockFilter {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPlusStrategicBlockFilter e ℱ) : IsBlockFilter e ℱ := hℱ.1

/-- Every `+`-strategic block filter is strategic. -/
theorem IsPlusStrategicBlockFilter.isStrategicBlockFilter {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPlusStrategicBlockFilter e ℱ) : IsStrategicBlockFilter e ℱ := by
  refine ⟨hℱ.1, fun X hX α hα ↦ ?_⟩
  obtain ⟨Y, hY_out, hYF⟩ := hℱ.2 X hX α (hα.mono fun _ h ↦ h.1)
  exact ⟨Y, hY_out.mono fun _ h ↦ h.1, hYF⟩

private noncomputable def buildDiagMove {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsBlockFilter e ℱ) (Xfam : BlockPrefix e → BlockSeq e)
    (hXfam : ∀ x : BlockPrefix e, (Xfam x).span ∈ ℱ) :
    ℕ → BlockPrefix e → {Z : BlockSeq e // Z.span ∈ ℱ}
  | 0, _ => ⟨Xfam (BlockPrefix.empty e), hXfam (BlockPrefix.empty e)⟩
  | n + 1, x =>
    let prev := buildDiagMove hℱ Xfam hXfam n x.dropLast
    let hex := hℱ.exists_le_inter prev.2 (hXfam x)
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.2⟩

private lemma buildDiagMove_le {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsBlockFilter e ℱ) (Xfam : BlockPrefix e → BlockSeq e)
    (hXfam : ∀ x : BlockPrefix e, (Xfam x).span ∈ ℱ) (n : ℕ) (x : BlockPrefix e) :
    (buildDiagMove hℱ Xfam hXfam (n + 1) x).1 ≤ (buildDiagMove hℱ Xfam hXfam n x.dropLast).1 ∧
      (buildDiagMove hℱ Xfam hXfam (n + 1) x).1 ≤ Xfam x := by
  let prev := buildDiagMove hℱ Xfam hXfam n x.dropLast
  let hex := hℱ.exists_le_inter prev.2 (hXfam x)
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩

/-- A block filter `ℱ` is strong `(p)` if and only if for every `X` with `X.span ∈ ℱ` and every
strategy `σ` for Player I in `G_ℱ[X]`, there is an outcome `Y` of `σ` with `Y.span ∈ ℱ`. -/
theorem isStrongPBlockFilter_iff_restrGowersStratI {e : Module.Basis ℕ F E} {ℱ : Filter E} :
    IsStrongPBlockFilter e ℱ ↔
      IsBlockFilter e ℱ ∧
        ∀ X : BlockSeq e, X.span ∈ ℱ →
          ∀ σ : BlockPrefix e → BlockSeq e,
            IsGowersStratIOn (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) σ →
              ∃ Y : BlockSeq e, IsGowersOutcomeI σ Y ∧ Y.span ∈ ℱ := by
  constructor
  · intro hℱ
    refine ⟨hℱ.1, fun X hX σ hσ ↦ ?_⟩
    obtain ⟨σ', hσ', h_equiv⟩ := hσ.exists_total_equiv
    obtain ⟨Y, hYF, hdiag⟩ := hℱ.2 σ' fun x ↦ (hσ' x).2
    refine ⟨Y, (h_equiv Y).mp fun k ↦ ?_, hYF⟩
    refine hdiag (Y.take k) (Y.take_isPrefixOf k) ((Y.mem_span_tailAfterPrefix_iff (Y.take k)).mpr
      ⟨Y.apply_mem_span k, fun w hw a ha b hb ↦ ?_⟩)
    rw [BlockSeq.toList_take, List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw
    exact Y.lt_of_lt i.isLt ha hb
  · rintro ⟨hblock, hgame⟩
    refine ⟨hblock, fun Xfam hXfam ↦ ?_⟩
    let σ : BlockPrefix e → BlockSeq e := fun x ↦ (buildDiagMove hblock Xfam hXfam x.length x).1
    have hσ_mem : ∀ x : BlockPrefix e, (σ x).span ∈ ℱ := fun x ↦
      (buildDiagMove hblock Xfam hXfam x.length x).2
    have hσ_le_Xfam : ∀ x : BlockPrefix e, σ x ≤ Xfam x := fun x ↦ by
      cases hx : x.length with
      | zero => rw [BlockPrefix.eq_empty_of_length_eq_zero hx]; exact le_rfl
      | succ n =>
        change (buildDiagMove hblock Xfam hXfam x.length x).1 ≤ Xfam x
        rw [hx]; exact (buildDiagMove_le hblock Xfam hXfam n x).2
    have hσ_step : ∀ x : BlockPrefix e, 0 < x.length → σ x ≤ σ x.dropLast := fun x hx ↦ by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      have hdrop : x.dropLast.length = n := by rw [BlockPrefix.length_dropLast, hn]; omega
      change (buildDiagMove hblock Xfam hXfam x.length x).1 ≤
        (buildDiagMove hblock Xfam hXfam x.dropLast.length x.dropLast).1
      rw [hn, hdrop]; exact (buildDiagMove_le hblock Xfam hXfam n x).1
    have hσ_base : ∀ (n : ℕ) (y : BlockPrefix e),
        y.length = n → σ y ≤ Xfam (BlockPrefix.empty e) := fun n ↦ by
      induction n with
      | zero => intro y hy; rw [BlockPrefix.eq_empty_of_length_eq_zero hy]; exact le_rfl
      | succ n ih =>
        intro y hy
        exact (hσ_step y (by omega)).trans
          (ih y.dropLast (by rw [BlockPrefix.length_dropLast, hy]; omega))
    obtain ⟨Y, hY_out, hYF⟩ := hgame (Xfam (BlockPrefix.empty e)) (hXfam _) σ
      fun x _ ↦ ⟨hσ_base x.length x rfl, hσ_mem x⟩
    have hσ_mono : ∀ i j : ℕ, i ≤ j → σ (Y.take j) ≤ σ (Y.take i) := fun i j hij ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hst := hσ_step (Y.take (i + d + 1)) (by simp)
        rw [BlockPrefix.dropLast_take_succ] at hst
        exact hst.trans (ih (Nat.le_add_right i d))
    refine ⟨Y, hYF, fun x hx_pre ↦ BlockSeq.le_iff_forall_mem_span.mpr fun m ↦ ?_⟩
    have hm_mem := (Y.tailAfterPrefix x).apply_mem_span m
    obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, (Y.tailAfterPrefix x) m = Y j := by
      rw [BlockSeq.tailAfterPrefix_def] at hm_mem ⊢
      split_ifs with h
      · exact ⟨Y.tailAfterIndex (x.supp.max' h) + m, rfl⟩
      · exact ⟨m, rfl⟩
    have hlen_le : x.length ≤ j := by
      by_contra hlt
      have hjx : j < x.length := Nat.lt_of_not_ge hlt
      have hw : Y j ∈ x.toList := by
        rw [hx_pre.eq_get ⟨j, hjx⟩]
        exact List.getElem_mem (BlockPrefix.length_def x ▸ hjx)
      obtain ⟨a, ha⟩ := Y.supp_nonempty j
      exact Nat.lt_irrefl a ((hj_eq ▸ ((Y.mem_span_tailAfterPrefix_iff x).mp hm_mem).2)
        (Y j) hw a ha a ha)
    have htake_x : Y.take x.length = x := BlockPrefix.isPrefixOf_iff_take_eq.mp hx_pre
    have hle : σ (Y.take j) ≤ Xfam x := by
      have h1 := hσ_mono x.length j hlen_le
      rw [htake_x] at h1
      exact h1.trans (hσ_le_Xfam x)
    exact hj_eq ▸ hle (hY_out j)

/-- Every strong `(p)`-block filter admits an outcome in `ℱ` for every Player I strategy in
`F[X]` (`X.span ∈ ℱ`). -/
theorem IsStrongPBlockFilter.exists_asympOutcomeI_mem {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsStrongPBlockFilter e ℱ) {X : BlockSeq e} (hX : X.span ∈ ℱ)
    (σ : BlockPrefix e → ℕ) :
    ∃ Y : BlockSeq e, AsympOutcomeI X σ Y ∧ Y.span ∈ ℱ := by
  have hσ := (isGowersStratI_asympToGowersStrat_mem hℱ.1.isCoordBlockFilter hX σ).isGowersStratIOn
  obtain ⟨Y, hY_out, hYF⟩ :=
    (isStrongPBlockFilter_iff_restrGowersStratI.mp hℱ).2 X hX (asympToGowersStrat X σ) hσ
  exact ⟨Y, isGowersOutcomeI_asympToGowersStrat_iff.mp hY_out, hYF⟩

end StrategicAndStrongP

end Filter

namespace LinearAlgebra

section DenseTreeLemma

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private noncomputable def gowersPlayPrefix {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    (α : List (BlockSeq e) → E) (hα : IsGowersStratII P α) (L : List (BlockSeq e))
    (hL : ∀ Z ∈ L, P Z) : BlockPrefix e :=
  ⟨List.ofFn fun i : Fin L.length ↦ α (L.take (i.1 + 1)), (hα L hL).1⟩

private lemma gowersPlayPrefix_append {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop}
    (α : List (BlockSeq e) → E) (hα : IsGowersStratII P α) (L : List (BlockSeq e))
    (hL : ∀ Z ∈ L, P Z) (Z : BlockSeq e) (hL' : ∀ W ∈ L ++ [Z], P W) :
    (gowersPlayPrefix α hα (L ++ [Z]) hL').toList =
      (gowersPlayPrefix α hα L hL).toList ++ [α (L ++ [Z])] := by
  dsimp only [gowersPlayPrefix]
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hik : i < L.length + 1 := by simpa using hi₁
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hi | rfl
  · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hi), List.getElem_ofFn,
      List.take_append_of_le_length (Nat.succ_le_of_lt hi)]
  · rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl),
      List.getElem_singleton, List.take_of_length_le (by simp)]

private noncomputable def levelWitness {e : Module.Basis ℕ F E} (X : BlockSeq e) (ℱ : Filter E)
    (α : List (BlockSeq e) → E) (hα : IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α) :
    ∀ n : ℕ, BlockPrefix e →
      Option {L : List (BlockSeq e) // L.length = n ∧ ∀ Z ∈ L, Z ≤ X ∧ Z.span ∈ ℱ}
  | 0, x => by classical exact if x.length = 0 then some ⟨[], rfl, fun _ h ↦ by simp at h⟩ else none
  | n + 1, x => by
    classical
    exact if x.length = n + 1 then
      match levelWitness X ℱ α hα n x.dropLast with
      | none => none
      | some ⟨L, hlen, _⟩ =>
        if hex : ∃ (Z : BlockSeq e) (_ : Z ≤ X ∧ Z.span ∈ ℱ),
            ∃ hL' : (∀ W ∈ L ++ [Z], W ≤ X ∧ W.span ∈ ℱ),
              gowersPlayPrefix α hα (L ++ [Z]) hL' = x then
          some ⟨L ++ [Classical.choose hex], by simp [hlen],
            (Classical.choose_spec (Classical.choose_spec hex)).choose⟩
        else none
    else none

private lemma levelWitness_spec {e : Module.Basis ℕ F E} {X : BlockSeq e} {ℱ : Filter E}
    {α : List (BlockSeq e) → E} (hα : IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α) :
    ∀ (n : ℕ) (x : BlockPrefix e)
      (w : {L : List (BlockSeq e) // L.length = n ∧ ∀ Z ∈ L, Z ≤ X ∧ Z.span ∈ ℱ}),
      levelWitness X ℱ α hα n x = some w → gowersPlayPrefix α hα w.1 w.2.2 = x := by
  classical
  intro n
  cases n with
  | zero =>
    intro x w hw
    dsimp only [levelWitness] at hw
    split_ifs at hw with hx
    simp only [Option.some.injEq] at hw; subst hw
    apply BlockPrefix.ext
    rw [gowersPlayPrefix, BlockPrefix.eq_empty_of_length_eq_zero hx, BlockPrefix.toList_empty]
    simp
  | succ n =>
    intro x w hw
    dsimp only [levelWitness] at hw
    split_ifs at hw with hx
    cases hprev : levelWitness X ℱ α hα n x.dropLast with
    | none => simp [hprev] at hw
    | some p =>
      rw [hprev] at hw; dsimp only at hw
      split_ifs at hw with hex
      simp only [Option.some.injEq] at hw; subst hw
      exact (Classical.choose_spec (Classical.choose_spec hex)).choose_spec

private lemma levelWitness_dropLast_prefix {e : Module.Basis ℕ F E} {X : BlockSeq e} {ℱ : Filter E}
    {α : List (BlockSeq e) → E} (hα : IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α)
    {n : ℕ} {x : BlockPrefix e}
    {w : {L : List (BlockSeq e) // L.length = n + 1 ∧ ∀ Z ∈ L, Z ≤ X ∧ Z.span ∈ ℱ}}
    (hw : levelWitness X ℱ α hα (n + 1) x = some w) :
    ∃ p : {L : List (BlockSeq e) // L.length = n ∧ ∀ Z ∈ L, Z ≤ X ∧ Z.span ∈ ℱ},
      levelWitness X ℱ α hα n x.dropLast = some p ∧ ∃ Z : BlockSeq e, w.1 = p.1 ++ [Z] := by
  classical
  dsimp only [levelWitness] at hw
  split_ifs at hw with hx
  cases hprev : levelWitness X ℱ α hα n x.dropLast with
  | none => simp [hprev] at hw
  | some p =>
    rw [hprev] at hw; dsimp only at hw
    split_ifs at hw with hex
    simp only [Option.some.injEq] at hw
    exact ⟨p, rfl, Classical.choose hex, by rw [← hw]⟩

/-- For any coordinate-tail block filter `ℱ`, any `X` with `X.span ∈ ℱ`, and any strategy `α`
for Player II in `G_ℱ[X]`, there exists a prefix tree `T ⊆ BlockPrefix e` whose branches lie
inside the `G_ℱ[X]`-outcomes of `α` and which is `ℱ`-dense. -/
theorem exists_dense_tree_subset_restrGowersOutcomesII {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : Filter.IsCoordBlockFilter e ℱ) {X : BlockSeq e} (hX : X.span ∈ ℱ)
    {α : List (BlockSeq e) → E} (hα : IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α) :
    ∃ T : Set (BlockPrefix e),
      BlockPrefix.empty e ∈ T ∧
      IsPrefixTree T ∧
      treeBranches T ⊆ {Y : BlockSeq e | IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y} ∧
      ∀ x ∈ T, ∀ Y : BlockSeq e, Y.span ∈ ℱ →
        ∃ y ∈ Y.span, ∃ hlt : x.ltVec y, x.snoc y hlt ∈ T := by
  classical
  let T : Set (BlockPrefix e) := {x : BlockPrefix e | (levelWitness X ℱ α hα x.length x).isSome}
  have hT_empty : BlockPrefix.empty e ∈ T := by simp [T, levelWitness]
  have hT_drop : ∀ x ∈ T, x.dropLast ∈ T := fun x hx ↦ by
    cases hlen : x.length with
    | zero =>
      have hdrop : x.dropLast = BlockPrefix.empty e :=
        BlockPrefix.ext (by rw [BlockPrefix.eq_empty_of_length_eq_zero hlen]; rfl)
      rwa [hdrop]
    | succ n =>
      have hx' : (levelWitness X ℱ α hα (n + 1) x).isSome := by
        change (levelWitness X ℱ α hα x.length x).isSome at hx
        rwa [hlen] at hx
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx'
      obtain ⟨p, hp, _⟩ := levelWitness_dropLast_prefix hα hw
      change (levelWitness X ℱ α hα x.dropLast.length x.dropLast).isSome
      rw [show x.dropLast.length = n by rw [BlockPrefix.length_dropLast, hlen]; omega, hp]
      rfl
  have hT_tree : IsPrefixTree T := fun x hx k ↦ by
    by_cases hk : x.length ≤ k
    · have htake : x.take k = x := BlockPrefix.ext (by
        rw [BlockPrefix.toList_take, List.take_of_length_le (BlockPrefix.length_def x ▸ hk)])
      rwa [htake]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hk)
      have hdrop_iter : ∀ (m : ℕ) (y : BlockPrefix e), y ∈ T → m ≤ y.length →
          y.take (y.length - m) ∈ T := fun m ↦ by
        induction m with
        | zero => intro y hy _; rwa [Nat.sub_zero, BlockPrefix.take_length_eq_self]
        | succ m ih =>
          intro y hy hm
          have h1 := ih y.dropLast (hT_drop y hy) (by rw [BlockPrefix.length_dropLast]; omega)
          have hlen_drop : y.dropLast.length = y.length - 1 := BlockPrefix.length_dropLast y
          rw [hlen_drop, BlockPrefix.dropLast_def, BlockPrefix.take_take] at h1
          rwa [show min (y.length - 1 - m) (y.length - 1) = y.length - (m + 1) by omega] at h1
      rw [show k = x.length - d by omega]
      exact hdrop_iter d x hx (by omega)
  refine ⟨T, hT_empty, hT_tree, fun Y hY ↦ ?_, fun x hx Y hY ↦ ?_⟩
  · have hmem : ∀ k : ℕ, (levelWitness X ℱ α hα k (Y.take k)).isSome := fun k ↦ by
      have hk : Y.take k ∈ T := hY k
      change (levelWitness X ℱ α hα (Y.take k).length (Y.take k)).isSome at hk
      rwa [BlockSeq.length_take] at hk
    let wAt : ∀ k : ℕ, {L : List (BlockSeq e) // L.length = k ∧ ∀ Z ∈ L, Z ≤ X ∧ Z.span ∈ ℱ} :=
      fun k ↦ (levelWitness X ℱ α hα k (Y.take k)).get (hmem k)
    have hwAt_some : ∀ k : ℕ, levelWitness X ℱ α hα k (Y.take k) = some (wAt k) := fun k ↦
      (Option.some_get (hmem k)).symm
    have hwAt_step : ∀ k : ℕ, ∃ Z : BlockSeq e, (wAt (k + 1)).1 = (wAt k).1 ++ [Z] := fun k ↦ by
      obtain ⟨p, hp, Z, hZ⟩ := levelWitness_dropLast_prefix hα (hwAt_some (k + 1))
      rw [BlockPrefix.dropLast_take_succ, hwAt_some k] at hp
      cases Option.some.inj hp; exact ⟨Z, hZ⟩
    let Zseq : ℕ → BlockSeq e := fun k ↦ (wAt (k + 1)).1[k]'(by rw [(wAt (k + 1)).2.1]; omega)
    have hwAt_eq : ∀ k : ℕ, (wAt k).1 = List.ofFn fun i : Fin k ↦ Zseq i.1 := fun k ↦ by
      induction k with
      | zero => exact List.length_eq_zero_iff.mp (wAt 0).2.1
      | succ k ih =>
        obtain ⟨Z, hZ⟩ := hwAt_step k
        have hZk : Zseq k = Z := by
          have hlen_k : (wAt k).1.length = k := (wAt k).2.1
          simp only [Zseq, hZ, List.getElem_append_right hlen_k.le, hlen_k, Nat.sub_self,
            List.getElem_singleton]
        rw [ofFn_succ_eq_append, hZ, ih, hZk]
    refine ⟨Zseq, fun k ↦ (wAt (k + 1)).2.2 _ (List.getElem_mem _), fun k ↦ ?_⟩
    have hplay := levelWitness_spec hα (k + 1) (Y.take (k + 1)) (wAt (k + 1)) (hwAt_some (k + 1))
    have hget := congrArg (fun p : BlockPrefix e ↦ p.toList[k]?) hplay
    have h_lhs : (gowersPlayPrefix α hα (wAt (k + 1)).1 (wAt (k + 1)).2.2).toList[k]? =
        some (α (List.ofFn fun i : Fin (k + 1) ↦ Zseq i)) := by
      have hlen_w : (wAt (k + 1)).1.length = k + 1 := (wAt (k + 1)).2.1
      rw [gowersPlayPrefix, List.getElem?_eq_getElem (by simp [hlen_w]), List.getElem_ofFn]
      have htake : (wAt (k + 1)).1.take
          (↑(⟨k, by simp [hlen_w]⟩ : Fin (wAt (k + 1)).1.length) + 1) = (wAt (k + 1)).1 :=
        List.take_of_length_le (by dsimp; omega)
      rw [htake, hwAt_eq (k + 1)]
    have h_rhs : (Y.take (k + 1)).toList[k]? = some (Y k) := by
      rw [BlockSeq.toList_take, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    rw [h_lhs, h_rhs] at hget
    exact (Option.some.inj hget).symm
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
    have hplay := levelWitness_spec hα x.length x w hw
    obtain ⟨Z, hZX, hZY, hZF⟩ := hℱ.exists_le_inter hX hY
    let L' := w.1 ++ [Z]
    have hL' : ∀ W ∈ L', W ≤ X ∧ W.span ∈ ℱ := fun W hW ↦ by
      rcases List.mem_append.mp hW with hWw | hWZ
      · exact w.2.2 W hWw
      · exact (List.mem_singleton.mp hWZ) ▸ ⟨hZX, hZF⟩
    let x' := gowersPlayPrefix α hα L' hL'
    have hx'_toList : x'.toList = x.toList ++ [α L'] := by
      rw [← hplay]; exact gowersPlayPrefix_append α hα w.1 w.2.2 Z hL'
    have hy_mem : α L' ∈ Z.span := by
      have hmem := (hα L' hL').2 ⟨w.1.length, by simp [L']⟩
      have htake : L'.take (w.1.length + 1) = L' := List.take_of_length_le (by simp [L'])
      have hL'_last : L'[w.1.length]'(by simp [L']) = Z := by simp [L']
      rwa [htake, hL'_last] at hmem
    have hlt : x.ltVec (α L') := by
      refine ⟨(Z.mem_span_iff.mp hy_mem).2, fun u hu a ha b hb ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hi_len : i < x'.toList.length := by rw [hx'_toList, List.length_append]; omega
      have hlast_len : x.toList.length < x'.toList.length := by
        rw [hx'_toList, List.length_append, List.length_singleton]; omega
      have h1 : x'.toList[i]'hi_len = x.toList[i] := by
        simp only [hx'_toList, List.getElem_append_left hi]
      have h2 : x'.toList[x.toList.length]'hlast_len = α L' := by
        simp only [hx'_toList, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
      rw [← h1] at ha; rw [← h2] at hb
      exact x'.isBlockList.lt_of_lt hi hlast_len ha hb
    have hx'_eq : x.snoc (α L') hlt = x' :=
      BlockPrefix.ext (by rw [BlockPrefix.toList_snoc, hx'_toList])
    refine ⟨α L', hZY hy_mem, hlt, ?_⟩
    rw [hx'_eq]
    have hx'_len : x'.length = x.length + 1 := by
      rw [BlockPrefix.length_def, hx'_toList, List.length_append, List.length_singleton,
        BlockPrefix.length_def]
    have hx'_drop : x'.dropLast = x := by rw [← hx'_eq, BlockPrefix.dropLast_snoc]
    change (levelWitness X ℱ α hα x'.length x').isSome
    rw [hx'_len]; dsimp only [levelWitness]
    simp only [hx'_len, ↓reduceIte, hx'_drop, hw]
    have hex : ∃ (Z₀ : BlockSeq e) (_ : Z₀ ≤ X ∧ Z₀.span ∈ ℱ),
        ∃ hL'₀ : (∀ W ∈ w.1 ++ [Z₀], W ≤ X ∧ W.span ∈ ℱ),
          gowersPlayPrefix α hα (w.1 ++ [Z₀]) hL'₀ = x' := ⟨Z, ⟨hZX, hZF⟩, hL', rfl⟩
    rw [dite_eq_left hex]; rfl

private noncomputable def treePlayStep {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : Filter.IsCoordBlockFilter e ℱ) {Y : BlockSeq e} (hY : Y.span ∈ ℱ)
    {T : Set (BlockPrefix e)} (hT_empty : BlockPrefix.empty e ∈ T)
    (hT_dense : ∀ x ∈ T, ∀ Z : BlockSeq e, Z.span ∈ ℱ →
      ∃ (y : E) (_ : y ∈ Z.span) (hlt : x.ltVec y), x.snoc y hlt ∈ T) :
    ℕ → List ℕ → {x : BlockPrefix e // x ∈ T}
  | 0, _ => ⟨BlockPrefix.empty e, hT_empty⟩
  | n + 1, ns =>
    let prev := treePlayStep hℱ hY hT_empty hT_dense n ns.dropLast
    let hex := hT_dense prev.1 prev.2 (Y.tailAfter (ns.getLastD 0))
      (hℱ.tailAfter_span_mem hY (ns.getLastD 0))
    ⟨prev.1.snoc (Classical.choose hex) (Classical.choose_spec (Classical.choose_spec hex)).1,
      (Classical.choose_spec (Classical.choose_spec hex)).2⟩

private lemma treePlayStep_length {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : Filter.IsCoordBlockFilter e ℱ) {Y : BlockSeq e} (hY : Y.span ∈ ℱ)
    {T : Set (BlockPrefix e)} (hT_empty : BlockPrefix.empty e ∈ T)
    (hT_dense : ∀ x ∈ T, ∀ Z : BlockSeq e, Z.span ∈ ℱ →
      ∃ (y : E) (_ : y ∈ Z.span) (hlt : x.ltVec y), x.snoc y hlt ∈ T)
    (n : ℕ) (ns : List ℕ) : (treePlayStep hℱ hY hT_empty hT_dense n ns).1.length = n := by
  induction n generalizing ns with
  | zero => simp [treePlayStep]
  | succ n ih => dsimp only [treePlayStep]; rw [BlockPrefix.length_snoc, ih ns.dropLast]

/-- Under the `ℱ`-density property of a prefix tree `T`, for every `Y` with `Y.span ∈ ℱ`, Player II
has a strategy in `F[Y]` to play into `treeBranches T`. -/
theorem hasAsympStratIntoII_treeBranches_of_dense {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : Filter.IsCoordBlockFilter e ℱ) {Y : BlockSeq e} (hY : Y.span ∈ ℱ)
    {T : Set (BlockPrefix e)} (hT_empty : BlockPrefix.empty e ∈ T)
    (hT_dense : ∀ x ∈ T, ∀ Z : BlockSeq e, Z.span ∈ ℱ →
      ∃ (y : E) (_ : y ∈ Z.span) (hlt : x.ltVec y), x.snoc y hlt ∈ T) :
    HasAsympStratIntoII Y (treeBranches T) := by
  classical
  let τ : List ℕ → E := fun ns ↦
    (treePlayStep hℱ hY hT_empty hT_dense ns.length ns).1.toList.getLastD 0
  have hτ_last : ∀ (ns : List ℕ) (hne : ns ≠ []),
      let prev := treePlayStep hℱ hY hT_empty hT_dense (ns.length - 1) ns.dropLast
      let hex := hT_dense prev.1 prev.2 (Y.tailAfter (ns.getLast hne))
        (hℱ.tailAfter_span_mem hY (ns.getLast hne))
      τ ns = Classical.choose hex ∧
        (treePlayStep hℱ hY hT_empty hT_dense ns.length ns).1 =
          prev.1.snoc (Classical.choose hex)
            (Classical.choose_spec (Classical.choose_spec hex)).1 := by
    intro ns hne
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hne).ne'
    have hk : ns.getLastD 0 = ns.getLast hne := getLastD_eq_getLast 0 ns hne
    have h_eq : treePlayStep hℱ hY hT_empty hT_dense ns.length ns =
        treePlayStep hℱ hY hT_empty hT_dense (m + 1) ns := by rw [hm]
    have hprev_eq : treePlayStep hℱ hY hT_empty hT_dense (ns.length - 1) ns.dropLast =
        treePlayStep hℱ hY hT_empty hT_dense m ns.dropLast := by
      rw [show ns.length - 1 = m by omega]
    dsimp only [τ]; rw [h_eq, hprev_eq]; dsimp only [treePlayStep]
    simp only [hk, BlockPrefix.toList_snoc, getLastD_append_singleton, and_self]
  have hτ_list : ∀ (n : ℕ) (ns : List ℕ), ns.length = n → ∀ i < n,
      (treePlayStep hℱ hY hT_empty hT_dense n ns).1.toList[i]? = some (τ (ns.take (i + 1))) := by
    intro n
    induction n with
    | zero => intro ns _ i hi; omega
    | succ n ih =>
      intro ns hn i hi
      have hne : ns ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hstep := hτ_last ns hne
      rw [hn] at hstep
      simp only [Nat.add_sub_cancel] at hstep
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · have hlen_prev : (treePlayStep hℱ hY hT_empty hT_dense n ns.dropLast).1.toList.length =
            n := by
          rw [← BlockPrefix.length_def, treePlayStep_length]
        have hdrop_len : ns.dropLast.length = n := by simp [hn]
        have ih' := ih ns.dropLast hdrop_len i hilt
        have htake : (ns.dropLast).take (i + 1) = ns.take (i + 1) := by
          rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
        rw [hstep.2, BlockPrefix.toList_snoc, List.getElem?_append_left (by omega), ih', htake]
      · rw [List.take_of_length_le (by omega)]
        have hlen_prev : (treePlayStep hℱ hY hT_empty hT_dense i ns.dropLast).1.toList.length =
            i := by
          rw [← BlockPrefix.length_def, treePlayStep_length]
        rw [hstep.1, hstep.2, BlockPrefix.toList_snoc,
          List.getElem?_append_right hlen_prev.le, hlen_prev, Nat.sub_self,
          List.getElem?_cons_zero]
  have hτ : IsAsympStratII Y τ := fun ns hne ↦ by
    obtain ⟨hlast, _⟩ := hτ_last ns hne
    let prev := treePlayStep hℱ hY hT_empty hT_dense (ns.length - 1) ns.dropLast
    let hex := hT_dense prev.1 prev.2 (Y.tailAfter (ns.getLast hne))
      (hℱ.tailAfter_span_mem hY (ns.getLast hne))
    have hy_spec := (Y.mem_span_tailAfter_iff (ns.getLast hne)).mp
      (hlast ▸ (Classical.choose_spec hex).1)
    refine ⟨hy_spec.1, hy_spec.2, fun i hi a ha b hb ↦ ?_⟩
    have hlt_prev := (Classical.choose_spec (Classical.choose_spec hex)).1
    have hdrop_len : ns.dropLast.length = ns.length - 1 := by simp
    have hi_len : i < ns.dropLast.length := by omega
    have htake : ns.take (i + 1) = (ns.dropLast).take (i + 1) := by
      rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
    have h_some := hτ_list (ns.length - 1) ns.dropLast hdrop_len i (by omega)
    have hi_prev : i < prev.1.toList.length := by
      rw [← BlockPrefix.length_def, treePlayStep_length]; omega
    rw [List.getElem?_eq_getElem hi_prev, Option.some.injEq, ← htake] at h_some
    rw [← h_some] at ha
    exact hlt_prev.2 _ (List.getElem_mem hi_prev) a ha b (hlast ▸ hb)
  refine ⟨τ, hτ, fun W ⟨_, seq, hW⟩ k ↦ ?_⟩
  have hWk : W.take k = (treePlayStep hℱ hY hT_empty hT_dense k
      (List.ofFn fun i : Fin k ↦ seq i.1)).1 := by
    apply BlockPrefix.ext
    have hlen_step : (treePlayStep hℱ hY hT_empty hT_dense k
        (List.ofFn fun i : Fin k ↦ seq i.1)).1.toList.length = k := by
      rw [← BlockPrefix.length_def, treePlayStep_length]
    refine List.ext_getElem (by simp [hlen_step]) fun i hi₁ hi₂ ↦ ?_
    have hik : i < k := by simpa [BlockSeq.toList_take] using hi₁
    have h_some := hτ_list k (List.ofFn fun j : Fin k ↦ seq j.1) (by simp) i hik
    rw [List.getElem?_eq_getElem hi₂, Option.some.injEq,
      take_ofFn_le seq (by omega : i + 1 ≤ k)] at h_some
    simp only [BlockSeq.toList_take, List.getElem_ofFn, hW i]
    exact h_some.symm
  rw [hWk]; exact (treePlayStep hℱ hY hT_empty hT_dense k _).2

end DenseTreeLemma

/-! ### 5. Concrete witnesses on `ℕ →₀ ℚ` -/

section Witnesses

/-- Closed prefix-tree witness on `ℕ →₀ ℚ` (`Finsupp.basisSingleOne`): vectors supported on even
coordinates form a prefix tree whose closed, analytic branch set contains `n ↦ e (2 * n)` and
excludes `BlockSeq.basisSeq e`. -/
theorem treeBranches_even_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let T : Set (BlockPrefix e) :=
      {x : BlockPrefix e | ∀ v ∈ x.toList, ∀ i ∈ supp e v, Even i}
    IsPrefixTree T ∧ IsClosed (treeBranches T) ∧ MeasureTheory.AnalyticSet (treeBranches T) ∧
      ((BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n)
        (fun _ _ h ↦ by dsimp only; omega)) ∈ treeBranches T ∧
      BlockSeq.basisSeq e ∉ treeBranches T := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let T : Set (BlockPrefix e) := {x : BlockPrefix e | ∀ v ∈ x.toList, ∀ i ∈ supp e v, Even i}
  have heven_in : ((BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n)
      (fun _ _ h ↦ by dsimp only; omega)) ∈ treeBranches T := fun k v hv i hi ↦ by
    rw [BlockSeq.toList_take, List.mem_ofFn] at hv; obtain ⟨j, rfl⟩ := hv
    have hj : ((BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n)
        (fun _ _ h ↦ by dsimp only; omega)) j = e (2 * j) :=
      (BlockSeq.compStrictMono_apply _ _ j).trans (BlockSeq.basisSeq_apply e (2 * j))
    rw [hj, supp_basis, Finset.mem_singleton] at hi; exact ⟨j, by omega⟩
  have hnot : BlockSeq.basisSeq e ∉ treeBranches T := fun h ↦ by
    have h2 := h 2 (e 1) (by rw [BlockSeq.toList_take, List.mem_ofFn]; exact ⟨⟨1, by omega⟩, rfl⟩)
      1 (by rw [supp_basis]; simp)
    exact Nat.not_even_one h2
  exact ⟨fun _ hx _ _ hv ↦ hx _ (List.mem_of_mem_take hv),
    isClosed_treeBranches T, analyticSet_treeBranches T, heven_in, hnot⟩

/-- Asymptotic game witness on `ℕ →₀ ℚ`: in `F[basisSeq e]`, Player I can play `0` on the
empty prefix to prevent `Y 0 = e 0`, precluding a Player II strategy into `{Y | Y 0 = e 0}`,
while `τ ns := e (ns.sum + ns.length)` is a valid Player II strategy in `F[basisSeq e]`. -/
theorem asympGame_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let A : Set (BlockSeq e) := {Y : BlockSeq e | Y 0 = e 0}
    HasAsympStratOutOf (BlockSeq.basisSeq e) A ∧
      ¬ HasAsympStratIntoII (BlockSeq.basisSeq e) A ∧
      IsAsympStratII (BlockSeq.basisSeq e) (fun ns ↦ e (ns.sum + ns.length)) := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let A : Set (BlockSeq e) := {Y : BlockSeq e | Y 0 = e 0}
  have hI : HasAsympStratOutOf (BlockSeq.basisSeq e) A := by
    refine ⟨fun _ ↦ 0, fun Y hY hmem ↦ ?_⟩
    have hgt : 0 < 0 := hY.2 0 0 (by rw [show Y 0 = e 0 from hmem, supp_basis]; simp)
    omega
  have hII : IsAsympStratII (BlockSeq.basisSeq e) (fun ns ↦ e (ns.sum + ns.length)) := by
    intro ns hne
    refine ⟨(BlockSeq.basisSeq e).apply_mem_span _, fun a ha ↦ ?_, fun i hi a ha b hb ↦ ?_⟩
    · rw [supp_basis, Finset.mem_singleton] at ha
      have hpos : 0 < ns.length := List.length_pos_iff.mpr hne
      have hle : ns.getLast hne ≤ ns.sum := List.le_sum_of_mem (List.getLast_mem hne)
      omega
    · rw [supp_basis, Finset.mem_singleton] at ha hb
      have hsum : (ns.take (i + 1)).sum ≤ ns.sum :=
        Nat.le_trans (Nat.le_add_right _ _) (by rw [← List.sum_append, List.take_append_drop])
      have hlen : (ns.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      omega
  exact ⟨hI, not_hasAsympStratIntoII_of_hasAsympStratOutOf hI, hII⟩

/-- Gowers Player II strategy witness on `ℕ →₀ ℚ`: `α L := e (L.length)` is not valid,
whereas folding a support upper bound along the prefix produces a valid
`IsGowersStratII (fun Z ↦ Z ≤ BlockSeq.basisSeq e)` strategy. -/
theorem gowersStratII_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    (¬ IsGowersStratII (fun Z ↦ Z ≤ BlockSeq.basisSeq e) (fun L ↦ e L.length)) ∧
      (∃ α : List (BlockSeq e) → (ℕ →₀ ℚ),
        IsGowersStratII (fun Z ↦ Z ≤ BlockSeq.basisSeq e) α) := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  have hbad : ¬ IsGowersStratII (fun Z ↦ Z ≤ BlockSeq.basisSeq e) (fun L ↦ e L.length) := by
    intro h
    let Z := (BlockSeq.basisSeq e).tailAfter 5
    have hmem := (h [Z] (fun _ hW ↦ (List.mem_singleton.mp hW) ▸ Z.le_basisSeq)).2 ⟨0, by simp⟩
    have h5 : 5 < 1 := ((BlockSeq.basisSeq e).mem_span_tailAfter_iff 5).mp hmem |>.2 1
      (by rw [supp_basis]; simp)
    omega
  let stepBound : ℕ → BlockSeq e → ℕ := fun M Z ↦
    suppMax e ((Z.tailAfter M) 0) ((Z.tailAfter M).ne_zero 0)
  let prefixBound : List (BlockSeq e) → ℕ := fun L ↦ L.foldl stepBound 0
  let α : List (BlockSeq e) → (ℕ →₀ ℚ) := fun L ↦
    match L.reverse with | [] => 0 | Z :: rest => (Z.tailAfter (prefixBound rest.reverse)) 0
  have hα_eq : ∀ (L₀ : List (BlockSeq e)) (Z : BlockSeq e),
      α (L₀ ++ [Z]) = (Z.tailAfter (prefixBound L₀)) 0 := fun L₀ Z ↦ by simp [α]
  refine ⟨hbad, α, fun L _ ↦ ?_⟩
  have hterm : ∀ i : Fin L.length, α (L.take (i.1 + 1)) ∈ L[i.1].span ∧
      (∀ a ∈ supp e (α (L.take (i.1 + 1))), prefixBound (L.take i.1) < a) ∧
      (∀ a ∈ supp e (α (L.take (i.1 + 1))), a ≤ prefixBound (L.take (i.1 + 1))) := fun i ↦ by
    have htake : L.take (i.1 + 1) = L.take i.1 ++ [L[i.1]] :=
      List.take_succ_eq_append_getElem i.isLt
    rw [htake, hα_eq]
    refine ⟨L[i.1].tailAfter_le _ ((L[i.1].tailAfter _).apply_mem_span 0),
      fun a ha ↦ L[i.1].lt_supp_tailAfter (prefixBound (L.take i.1)) 0 a ha, fun a ha ↦ ?_⟩
    simp only [prefixBound, List.foldl_concat]
    exact le_suppMax e _ ha
  refine ⟨⟨fun v hv ↦ ?_, fun i hi a ha b hb ↦ ?_⟩, fun i ↦ (hterm i).1⟩
  · rw [List.mem_ofFn] at hv; obtain ⟨i, rfl⟩ := hv
    exact (L[i.1].mem_span_iff.mp (hterm i).1).2
  · rw [List.length_ofFn] at hi; rw [List.getElem_ofFn] at ha hb
    exact ((hterm ⟨i, Nat.lt_of_succ_lt hi⟩).2.2 a ha).trans_lt ((hterm ⟨i + 1, hi⟩).2.1 b hb)

/-- `Filter.tailBlockFilter e` is neither strategic nor `+`-strategic (since it is not a block
filter). -/
theorem not_isStrategicBlockFilter_tailBlockFilter {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (e : Module.Basis ℕ F E) :
    ¬ Filter.IsStrategicBlockFilter e (Filter.tailBlockFilter e) := fun h ↦
  Filter.not_isBlockFilter_tailBlockFilter e h.1

/-- `Filter.tailBlockFilter e` is not `+`-strategic. -/
theorem not_isPlusStrategicBlockFilter_tailBlockFilter {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (e : Module.Basis ℕ F E) :
    ¬ Filter.IsPlusStrategicBlockFilter e (Filter.tailBlockFilter e) := fun h ↦
  Filter.not_isBlockFilter_tailBlockFilter e h.1

end Witnesses

end LinearAlgebra
