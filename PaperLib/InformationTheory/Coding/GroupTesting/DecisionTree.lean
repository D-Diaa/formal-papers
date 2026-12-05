module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Group Testing Decision Trees, Reasonableness, and Shannon Entropy Bounds

Error-free disjunctive pool tests (`PaperLib.InformationTheory.poolTest`), deterministic adaptive
group testing decision trees (`PaperLib.InformationTheory.GroupTestingTree`), Sobel–Groll–Ungar
reasonableness (`PaperLib.InformationTheory.classifiedUnits`,
`PaperLib.InformationTheory.GroupTestingTree.IsReasonableOn`,
`PaperLib.InformationTheory.GroupTestingTree.IsReasonable`), the independent Bernoulli product law
and expected test count (`PaperLib.InformationTheory.pureProb`,
`PaperLib.InformationTheory.bernoulliStateProb`,
`PaperLib.InformationTheory.GroupTestingTree.expectedTests`), the dyadic Kraft inequality/identity,
leaf bijection (`PaperLib.InformationTheory.GroupTestingTree.leafPathEquiv`), binary Shannon entropy
lower bound, and the two-unit classical versus modified Dorfman separation.

## Main declarations

- `PaperLib.InformationTheory.poolTest`, `PaperLib.InformationTheory.poolTest_mono`,
  `PaperLib.InformationTheory.poolTest_congr`, `PaperLib.InformationTheory.poolTest_map`.
- `PaperLib.InformationTheory.GroupTestingTree`,
  `PaperLib.InformationTheory.GroupTestingTree.declaredState`,
  `PaperLib.InformationTheory.GroupTestingTree.numTests`,
  `PaperLib.InformationTheory.GroupTestingTree.numLeaves`,
  `PaperLib.InformationTheory.GroupTestingTree.numPools`,
  `PaperLib.InformationTheory.GroupTestingTree.IdentifiesAllStates`,
  `PaperLib.InformationTheory.GroupTestingTree.reachedPath`,
  `PaperLib.InformationTheory.GroupTestingTree.leafPaths`.
- `PaperLib.InformationTheory.classifiedUnits`,
  `PaperLib.InformationTheory.GroupTestingTree.IsReasonableOn`,
  `PaperLib.InformationTheory.GroupTestingTree.IsReasonable`.
- `PaperLib.InformationTheory.pureProb`, `PaperLib.InformationTheory.bernoulliStateProb`,
  `PaperLib.InformationTheory.sum_bernoulliStateProb_mul_of_dependsOn`,
  `PaperLib.InformationTheory.sum_bernoulliStateProb_filter_poolTest_eq_false`,
  `PaperLib.InformationTheory.sum_bernoulliStateProb_filter_poolTest_eq_true`,
  `PaperLib.InformationTheory.GroupTestingTree.expectedTests`.
- `PaperLib.InformationTheory.GroupTestingTree.IdentifiesAllStates.sum_half_pow_numTests_le_one`,
  `PaperLib.InformationTheory.GroupTestingTree.IdentifiesAllStates.two_pow_card_le_numLeaves`,
  `PaperLib.InformationTheory.GroupTestingTree.IdentifiesAllStates.exists_card_le_numTests`,
  `GroupTestingTree.IdentifiesAllStates.sum_binEntropy_div_log_two_le_expectedTests`,
  `PaperLib.InformationTheory.GroupTestingTree.leafPathEquiv`,
  `PaperLib.InformationTheory.GroupTestingTree.numLeaves_eq_two_pow_card`,
  `PaperLib.InformationTheory.GroupTestingTree.numPools_eq_two_pow_card_sub_one`,
  `PaperLib.InformationTheory.GroupTestingTree.sum_half_pow_numTests_eq_one`.
- `PaperLib.InformationTheory.classicalDorfmanTwo`,
  `PaperLib.InformationTheory.modifiedDorfmanTwo`,
  `PaperLib.InformationTheory.not_isReasonable_classicalDorfmanTwo`,
  `PaperLib.InformationTheory.isReasonable_modifiedDorfmanTwo`.
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### 1. Error-Free Disjunctive Pool Tests -/

section PoolTest
variable {U : Type*}

/-- Error-free disjunctive pool test outcome on `S : Finset U` and state `x : U → Bool`. -/
def poolTest (S : Finset U) (x : U → Bool) : Bool := decide (∃ u ∈ S, x u = true)

/-- Definitional unfolding of `PaperLib.InformationTheory.poolTest`. -/
theorem poolTest_def (S : Finset U) (x : U → Bool) :
    poolTest S x = decide (∃ u ∈ S, x u = true) := by rfl

@[grind =] theorem poolTest_eq_true_iff {S : Finset U} {x : U → Bool} :
    poolTest S x = true ↔ ∃ u ∈ S, x u = true := by exact decide_eq_true_iff

@[grind =] theorem poolTest_eq_false_iff {S : Finset U} {x : U → Bool} :
    poolTest S x = false ↔ ∀ u ∈ S, x u = false := by simp [poolTest]

@[simp] theorem poolTest_empty (x : U → Bool) :
    poolTest (∅ : Finset U) x = false := by simp [poolTest]

@[simp] theorem poolTest_singleton (u : U) (x : U → Bool) :
    poolTest ({u} : Finset U) x = x u := by cases hx : x u <;> simp [poolTest, hx]

/-- Enlarging a tested pool preserves positive outcomes (`false ≤ true` in `Bool`). -/
theorem poolTest_mono {S₁ S₂ : Finset U} (h : S₁ ⊆ S₂) (x : U → Bool) :
    poolTest S₁ x ≤ poolTest S₂ x := by
  cases h₁ : poolTest S₁ x
  · exact Bool.false_le _
  · obtain ⟨u, hu, hxu⟩ := poolTest_eq_true_iff.mp h₁
    rw [poolTest_eq_true_iff.mpr ⟨u, h hu, hxu⟩]

/-- Positive pool outcome persists on any superset pool. -/
theorem poolTest_eq_true_of_subset {S₁ S₂ : Finset U} (h : S₁ ⊆ S₂) {x : U → Bool}
    (hx : poolTest S₁ x = true) : poolTest S₂ x = true := by
  obtain ⟨u, hu, hxu⟩ := poolTest_eq_true_iff.mp hx; exact poolTest_eq_true_iff.mpr ⟨u, h hu, hxu⟩

/-- Negative pool outcome restricts to any subset pool. -/
theorem poolTest_eq_false_of_subset {S₁ S₂ : Finset U} (h : S₁ ⊆ S₂) {x : U → Bool}
    (hx : poolTest S₂ x = false) : poolTest S₁ x = false :=
  poolTest_eq_false_iff.mpr fun u hu ↦ (poolTest_eq_false_iff.mp hx) u (h hu)

/-- Disjunctive pool test on `insert u S` splits as `x u || poolTest S x`. -/
theorem poolTest_insert [DecidableEq U] (u : U) (S : Finset U) (x : U → Bool) :
    poolTest (insert u S) x = (x u || poolTest S x) := by
  cases hx : x u <;> cases hp : poolTest S x <;>
    simp_all [poolTest_eq_true_iff, poolTest_eq_false_iff]

/-- Disjunctive pool test converts finite set union into Boolean disjunction. -/
theorem poolTest_union [DecidableEq U] (S₁ S₂ : Finset U) (x : U → Bool) :
    poolTest (S₁ ∪ S₂) x = (poolTest S₁ x || poolTest S₂ x) := by
  cases h : (poolTest S₁ x || poolTest S₂ x)
  · obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp h
    exact poolTest_eq_false_iff.mpr fun u hu ↦ (Finset.mem_union.mp hu).elim
      (poolTest_eq_false_iff.mp h₁ u) (poolTest_eq_false_iff.mp h₂ u)
  · simp only [Bool.or_eq_true] at h
    rcases h with h₁ | h₂
    · exact poolTest_eq_true_of_subset Finset.subset_union_left h₁
    · exact poolTest_eq_true_of_subset Finset.subset_union_right h₂

/-- `poolTest S x` depends on `x` only through its restriction to `S`. -/
theorem poolTest_congr {S : Finset U} {x y : U → Bool}
    (h : ∀ u ∈ S, x u = y u) : poolTest S x = poolTest S y := by
  cases hx : poolTest S x
  · exact (poolTest_eq_false_iff.mpr fun u hu ↦
      (h u hu).symm.trans (poolTest_eq_false_iff.mp hx u hu)).symm
  · obtain ⟨u, hu, hxu⟩ := poolTest_eq_true_iff.mp hx
    exact (poolTest_eq_true_iff.mpr ⟨u, hu, (h u hu).symm.trans hxu⟩).symm

/-- Pushing a pool forward along an embedding `e : U ↪ U'` pulls the state back along `e`. -/
theorem poolTest_map {U' : Type*} (e : U ↪ U') (S : Finset U) (x' : U' → Bool) :
    poolTest (S.map e) x' = poolTest S (x' ∘ e) := by
  cases h : poolTest S (x' ∘ e) <;>
    simp_all [poolTest_eq_true_iff, poolTest_eq_false_iff]

end PoolTest

/-! ### 2. Adaptive Group Testing Decision Trees -/

/-- Deterministic adaptive group testing decision tree over a unit type `U`, generated inductively
by terminal declaration leaves (`leaf`) and internal disjunctive pool-query nodes (`pool`). -/
inductive GroupTestingTree (U : Type*) : Type _
  /-- Terminal declaration leaf outputting `declared : U → Bool`. -/
  | leaf (declared : U → Bool) : GroupTestingTree U
  /-- Internal query node testing pool `S` and branching to `pos` on `true` and `neg` on `false`. -/
  | pool (S : Finset U) (pos neg : GroupTestingTree U) : GroupTestingTree U

namespace GroupTestingTree
section Basic
variable {U : Type*}

/-- Defect configuration declared by `T` when run on true defect configuration `x`. -/
def declaredState : GroupTestingTree U → (U → Bool) → (U → Bool)
  | .leaf declared, _ => declared
  | .pool S pos neg, x => if poolTest S x then pos.declaredState x else neg.declaredState x

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.declaredState`. -/
theorem declaredState_def (T : GroupTestingTree U) (x : U → Bool) :
    T.declaredState x = match T with
      | .leaf declared => declared
      | .pool S pos neg => if poolTest S x then pos.declaredState x else neg.declaredState x := by
  cases T <;> rfl

@[simp, grind =] theorem declaredState_leaf (declared x : U → Bool) :
    (leaf declared).declaredState x = declared := by rfl

@[simp, grind =] theorem declaredState_pool (S : Finset U) (pos neg : GroupTestingTree U)
    (x : U → Bool) : (pool S pos neg).declaredState x =
      if poolTest S x then pos.declaredState x else neg.declaredState x := by rfl

/-- Number of disjunctive pool tests performed by `T` on true defect configuration `x`. -/
def numTests : GroupTestingTree U → (U → Bool) → ℕ
  | .leaf _, _ => 0
  | .pool S pos neg, x => 1 + if poolTest S x then pos.numTests x else neg.numTests x

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.numTests`. -/
theorem numTests_def (T : GroupTestingTree U) (x : U → Bool) :
    T.numTests x = match T with
      | .leaf _ => 0
      | .pool S pos neg => 1 + if poolTest S x then pos.numTests x else neg.numTests x := by
  cases T <;> rfl

@[simp, grind =] theorem numTests_leaf (declared x : U → Bool) :
    (leaf declared).numTests x = 0 := by rfl

@[simp, grind =] theorem numTests_pool (S : Finset U) (pos neg : GroupTestingTree U)
    (x : U → Bool) : (pool S pos neg).numTests x =
      1 + if poolTest S x then pos.numTests x else neg.numTests x := by rfl

/-- Total number of terminal declaration leaves of `T`. -/
def numLeaves : GroupTestingTree U → ℕ
  | .leaf _ => 1
  | .pool _ pos neg => pos.numLeaves + neg.numLeaves

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.numLeaves`. -/
theorem numLeaves_def (T : GroupTestingTree U) :
    T.numLeaves = match T with
      | .leaf _ => 1
      | .pool _ pos neg => pos.numLeaves + neg.numLeaves := by cases T <;> rfl

@[simp, grind =] theorem numLeaves_leaf (declared : U → Bool) :
    (leaf declared).numLeaves = 1 := by rfl

@[simp, grind =] theorem numLeaves_pool (S : Finset U) (pos neg : GroupTestingTree U) :
    (pool S pos neg).numLeaves = pos.numLeaves + neg.numLeaves := by rfl

/-- Every adaptive group testing tree has at least one leaf. -/
theorem numLeaves_pos (T : GroupTestingTree U) : 0 < T.numLeaves := by
  induction T with | leaf _ => simp | pool _ _ _ ih₁ _ => simp; omega

/-- Total number of internal pool-query nodes of `T`. -/
def numPools : GroupTestingTree U → ℕ
  | .leaf _ => 0
  | .pool _ pos neg => 1 + pos.numPools + neg.numPools

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.numPools`. -/
theorem numPools_def (T : GroupTestingTree U) :
    T.numPools = match T with
      | .leaf _ => 0
      | .pool _ pos neg => 1 + pos.numPools + neg.numPools := by cases T <;> rfl

@[simp, grind =] theorem numPools_leaf (declared : U → Bool) :
    (leaf declared).numPools = 0 := by rfl

@[simp, grind =] theorem numPools_pool (S : Finset U) (pos neg : GroupTestingTree U) :
    (pool S pos neg).numPools = 1 + pos.numPools + neg.numPools := by rfl

/-- Every rooted binary decision tree has `numLeaves = numPools + 1`. -/
theorem numLeaves_eq_numPools_add_one (T : GroupTestingTree U) :
    T.numLeaves = T.numPools + 1 := by
  induction T with | leaf _ => rfl | pool _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]; omega

/-- A decision tree `T` identifies all states if it declares `x` on every input `x : U → Bool`. -/
def IdentifiesAllStates (T : GroupTestingTree U) : Prop := ∀ x : U → Bool, T.declaredState x = x

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.IdentifiesAllStates`. -/
theorem identifiesAllStates_def (T : GroupTestingTree U) :
    T.IdentifiesAllStates = ∀ x : U → Bool, T.declaredState x = x := by rfl

@[grind =] theorem identifiesAllStates_iff {T : GroupTestingTree U} :
    T.IdentifiesAllStates ↔ ∀ x : U → Bool, T.declaredState x = x := by exact Iff.rfl

/-- Sequence of Boolean pool-test outcomes recorded from the root to the leaf reached on `x`. -/
def reachedPath : GroupTestingTree U → (U → Bool) → List Bool
  | .leaf _, _ => []
  | .pool S pos neg, x =>
    if poolTest S x then true :: pos.reachedPath x else false :: neg.reachedPath x

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.reachedPath`. -/
theorem reachedPath_def (T : GroupTestingTree U) (x : U → Bool) :
    T.reachedPath x = match T with
      | .leaf _ => []
      | .pool S pos neg =>
        if poolTest S x then true :: pos.reachedPath x else false :: neg.reachedPath x := by
  cases T <;> rfl

@[simp, grind =] theorem reachedPath_leaf (declared x : U → Bool) :
    (leaf declared).reachedPath x = [] := by rfl

@[simp, grind =] theorem reachedPath_pool (S : Finset U) (pos neg : GroupTestingTree U)
    (x : U → Bool) : (pool S pos neg).reachedPath x =
      if poolTest S x then true :: pos.reachedPath x else false :: neg.reachedPath x := by rfl

/-- Ordered list of root-to-leaf outcome paths across all leaves of `T`. -/
def leafPaths : GroupTestingTree U → List (List Bool)
  | .leaf _ => [[]]
  | .pool _ pos neg => pos.leafPaths.map (true :: ·) ++ neg.leafPaths.map (false :: ·)

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.leafPaths`. -/
theorem leafPaths_def (T : GroupTestingTree U) :
    T.leafPaths = match T with
      | .leaf _ => [[]]
      | .pool _ pos neg => pos.leafPaths.map (true :: ·) ++ neg.leafPaths.map (false :: ·) := by
  cases T <;> rfl

@[simp, grind =] theorem leafPaths_leaf (declared : U → Bool) :
    (leaf declared).leafPaths = [[]] := by rfl

@[simp, grind =] theorem leafPaths_pool (S : Finset U) (pos neg : GroupTestingTree U) :
    (pool S pos neg).leafPaths =
      pos.leafPaths.map (true :: ·) ++ neg.leafPaths.map (false :: ·) := by rfl

/-- `leafPaths` enumerates one path per leaf of `T`. -/
theorem length_leafPaths (T : GroupTestingTree U) : T.leafPaths.length = T.numLeaves := by
  induction T with | leaf _ => rfl | pool _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Root-to-leaf outcome paths in `T.leafPaths` are pairwise distinct. -/
theorem nodup_leafPaths (T : GroupTestingTree U) : T.leafPaths.Nodup := by
  induction T with
  | leaf _ => simp
  | pool _ pos neg ih₁ ih₂ =>
    rw [leafPaths_pool, List.nodup_append]
    refine ⟨ih₁.map (fun _ _ h ↦ (List.cons.inj h).2),
      ih₂.map (fun _ _ h ↦ (List.cons.inj h).2), fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₂; cases heq

/-- For every state `x`, `T.reachedPath x` belongs to `T.leafPaths`. -/
theorem mem_leafPaths_reachedPath (T : GroupTestingTree U) (x : U → Bool) :
    T.reachedPath x ∈ T.leafPaths := by
  induction T with
  | leaf _ => simp
  | pool S pos neg ih₁ ih₂ =>
    rw [reachedPath_pool, leafPaths_pool]
    cases hp : poolTest S x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      exact Or.inr ⟨neg.reachedPath x, ih₂, rfl⟩
    · simp only [↓reduceIte, List.mem_append, List.mem_map]
      exact Or.inl ⟨pos.reachedPath x, ih₁, rfl⟩

/-- Length of `T.reachedPath x` equals the number of pool tests performed on `x`. -/
theorem length_reachedPath (T : GroupTestingTree U) (x : U → Bool) :
    (T.reachedPath x).length = T.numTests x := by
  induction T with
  | leaf _ => rfl
  | pool S pos neg ih₁ ih₂ => cases hp : poolTest S x <;> simp [hp, ih₁, ih₂, Nat.add_comm]

/-- Two states following the same root-to-leaf path receive the same declared state. -/
theorem declaredState_eq_of_reachedPath_eq {T : GroupTestingTree U} {x y : U → Bool}
    (h : T.reachedPath x = T.reachedPath y) : T.declaredState x = T.declaredState y := by
  induction T with
  | leaf _ => rfl
  | pool S pos neg ih₁ ih₂ =>
    rw [reachedPath_pool, reachedPath_pool] at h
    cases hx : poolTest S x <;> cases hy : poolTest S y <;> simp only [hx, hy] at h
    · exact by simp [hx, hy, ih₂ (List.cons.inj h).2]
    · cases h
    · cases h
    · exact by simp [hx, hy, ih₁ (List.cons.inj h).2]

/-- If `T` identifies all states, `T.reachedPath` is injective on `U → Bool`. -/
theorem IdentifiesAllStates.reachedPath_injective {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) : Function.Injective T.reachedPath :=
  fun x y h ↦ (hId x).symm.trans ((declaredState_eq_of_reachedPath_eq h).trans (hId y))

end Basic
end GroupTestingTree

/-! ### 3. Sobel–Groll–Ungar Reasonableness -/

section Reasonableness
variable {U : Type*}

/-- Set of units whose defect status is already constant across all states in `K`. -/
def classifiedUnits (K : Set (U → Bool)) : Set U := {u : U | ∀ x ∈ K, ∀ y ∈ K, x u = y u}

/-- Definitional unfolding of `PaperLib.InformationTheory.classifiedUnits`. -/
theorem classifiedUnits_def (K : Set (U → Bool)) :
    classifiedUnits K = {u : U | ∀ x ∈ K, ∀ y ∈ K, x u = y u} := by rfl

@[grind =] theorem mem_classifiedUnits_iff {K : Set (U → Bool)} {u : U} :
    u ∈ classifiedUnits K ↔ ∀ x ∈ K, ∀ y ∈ K, x u = y u := by exact Iff.rfl

/-- Shrinking the consistent state set can only enlarge the set of classified units. -/
theorem classifiedUnits_anti {K₁ K₂ : Set (U → Bool)} (h : K₁ ⊆ K₂) :
    classifiedUnits K₂ ⊆ classifiedUnits K₁ := fun _ hu x hx y hy ↦ hu x (h hx) y (h hy)

@[simp] theorem classifiedUnits_empty :
    classifiedUnits (∅ : Set (U → Bool)) = Set.univ := by ext; simp [mem_classifiedUnits_iff]

@[simp] theorem classifiedUnits_singleton (x : U → Bool) :
    classifiedUnits ({x} : Set (U → Bool)) = Set.univ := by ext; simp [mem_classifiedUnits_iff]

@[simp] theorem classifiedUnits_univ :
    classifiedUnits (Set.univ : Set (U → Bool)) = ∅ := by
  ext u; simp only [mem_classifiedUnits_iff, Set.mem_univ, forall_const, Set.mem_empty_iff_false,
    iff_false, not_forall]; exact ⟨fun _ ↦ true, fun _ ↦ false, Bool.noConfusion⟩

namespace GroupTestingTree

/-- Sobel–Groll–Ungar reasonableness of `T` relative to a consistent state set `K`. -/
def IsReasonableOn : Set (U → Bool) → GroupTestingTree U → Prop
  | _, .leaf _ => True
  | K, .pool S pos neg =>
    (K.Nonempty → Disjoint (↑S : Set U) (classifiedUnits K) ∧
      (∃ x ∈ K, poolTest S x = true) ∧ (∃ x ∈ K, poolTest S x = false)) ∧
    pos.IsReasonableOn {x ∈ K | poolTest S x = true} ∧
    neg.IsReasonableOn {x ∈ K | poolTest S x = false}

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.IsReasonableOn`. -/
theorem isReasonableOn_def (K : Set (U → Bool)) (T : GroupTestingTree U) :
    T.IsReasonableOn K = match T with
      | .leaf _ => True
      | .pool S pos neg =>
        (K.Nonempty → Disjoint (↑S : Set U) (classifiedUnits K) ∧
          (∃ x ∈ K, poolTest S x = true) ∧ (∃ x ∈ K, poolTest S x = false)) ∧
        pos.IsReasonableOn {x ∈ K | poolTest S x = true} ∧
        neg.IsReasonableOn {x ∈ K | poolTest S x = false} := by cases T <;> rfl

@[simp, grind =] theorem isReasonableOn_leaf (K : Set (U → Bool)) (declared : U → Bool) :
    (leaf declared).IsReasonableOn K ↔ True := by exact Iff.rfl

@[simp, grind =] theorem isReasonableOn_pool (K : Set (U → Bool)) (S : Finset U)
    (pos neg : GroupTestingTree U) : (pool S pos neg).IsReasonableOn K ↔
      (K.Nonempty → Disjoint (↑S : Set U) (classifiedUnits K) ∧
        (∃ x ∈ K, poolTest S x = true) ∧ (∃ x ∈ K, poolTest S x = false)) ∧
      pos.IsReasonableOn {x ∈ K | poolTest S x = true} ∧
      neg.IsReasonableOn {x ∈ K | poolTest S x = false} := by exact Iff.rfl

/-- Unconditional Sobel–Groll–Ungar reasonableness of `T` starting from `K = Set.univ`. -/
def IsReasonable (T : GroupTestingTree U) : Prop := T.IsReasonableOn Set.univ

/-- Definitional unfolding of `PaperLib.InformationTheory.GroupTestingTree.IsReasonable`. -/
theorem isReasonable_def (T : GroupTestingTree U) :
    T.IsReasonable = T.IsReasonableOn Set.univ := by rfl

@[simp, grind =] theorem isReasonable_iff {T : GroupTestingTree U} :
    T.IsReasonable ↔ T.IsReasonableOn Set.univ := by exact Iff.rfl

/-- Every terminal declaration leaf is vacuously reasonable. -/
theorem isReasonable_leaf (declared : U → Bool) : (leaf declared).IsReasonable := by trivial

/-- On a nonempty consistent set `K`, reasonableness makes every leaf path reachable from `K`. -/
theorem IsReasonableOn.exists_reachedPath_eq {K : Set (U → Bool)} {T : GroupTestingTree U}
    (hReas : T.IsReasonableOn K) (hK : K.Nonempty) {path : List Bool}
    (hpath : path ∈ T.leafPaths) : ∃ x ∈ K, T.reachedPath x = path := by
  induction T generalizing K path with
  | leaf _ =>
    simp only [leafPaths_leaf, List.mem_singleton] at hpath
    obtain ⟨x, hx⟩ := hK; exact ⟨x, hx, by simp [hpath]⟩
  | pool S pos neg ih₁ ih₂ =>
    obtain ⟨hcur, hpos, hneg⟩ := hReas
    obtain ⟨_, ⟨x₁, hx₁, hp₁⟩, ⟨x₀, hx₀, hp₀⟩⟩ := hcur hK
    rw [leafPaths_pool, List.mem_append, List.mem_map, List.mem_map] at hpath
    rcases hpath with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨x, ⟨hxK, hxS⟩, hreach⟩ := ih₁ hpos ⟨x₁, hx₁, hp₁⟩ hq
      exact ⟨x, hxK, by simp [hxS, hreach]⟩
    · obtain ⟨x, ⟨hxK, hxS⟩, hreach⟩ := ih₂ hneg ⟨x₀, hx₀, hp₀⟩ hq
      exact ⟨x, hxK, by simp [hxS, hreach]⟩

/-- Every leaf path of a reasonable tree is reached by some defect configuration `x : U → Bool`. -/
theorem IsReasonable.exists_reachedPath_eq {T : GroupTestingTree U}
    (hReas : T.IsReasonable) {path : List Bool} (hpath : path ∈ T.leafPaths) :
    ∃ x : U → Bool, T.reachedPath x = path := by
  obtain ⟨x, _, hx⟩ :=
    IsReasonableOn.exists_reachedPath_eq hReas ⟨fun _ ↦ false, Set.mem_univ _⟩ hpath
  exact ⟨x, hx⟩

end GroupTestingTree
end Reasonableness

/-! ### 4. Independent Bernoulli Product Law and Expected Test Count -/

section Bernoulli
variable {U : Type*}

/-- Joint probability `∏ u ∈ S, (1 - p u)` that every unit in `S` is pure under priors `p`. -/
def pureProb (p : U → ℝ) (S : Finset U) : ℝ := ∏ u ∈ S, (1 - p u)

/-- Definitional unfolding of `PaperLib.InformationTheory.pureProb`. -/
theorem pureProb_def (p : U → ℝ) (S : Finset U) : pureProb p S = ∏ u ∈ S, (1 - p u) := by rfl

@[simp] theorem pureProb_empty (p : U → ℝ) : pureProb p (∅ : Finset U) = 1 := by simp [pureProb]

@[simp] theorem pureProb_singleton (p : U → ℝ) (u : U) :
    pureProb p {u} = 1 - p u := by simp [pureProb]

/-- `pureProb` factors multiplicatively across disjoint pools. -/
theorem pureProb_union_disjoint [DecidableEq U] (p : U → ℝ) {S₁ S₂ : Finset U}
    (h : Disjoint S₁ S₂) : pureProb p (S₁ ∪ S₂) = pureProb p S₁ * pureProb p S₂ := by
  simp [pureProb, Finset.prod_union h]

/-- `pureProb` pulls back along any unit embedding `e : U ↪ U'`. -/
theorem pureProb_map {U' : Type*} (e : U ↪ U') (p' : U' → ℝ) (S : Finset U) :
    pureProb p' (S.map e) = pureProb (p' ∘ e) S := by simp [pureProb]

/-- Nonnegativity of `pureProb p S` when `p u ≤ 1` on `S`. -/
theorem pureProb_nonneg {p : U → ℝ} {S : Finset U} (hp : ∀ u ∈ S, p u ≤ 1) :
    0 ≤ pureProb p S := Finset.prod_nonneg fun u hu ↦ sub_nonneg.mpr (hp u hu)

/-- Strict positivity of `pureProb p S` when `p u < 1` on `S`. -/
theorem pureProb_pos {p : U → ℝ} {S : Finset U} (hp : ∀ u ∈ S, p u < 1) :
    0 < pureProb p S := Finset.prod_pos fun u hu ↦ sub_pos.mpr (hp u hu)

/-- Upper bound `pureProb p S ≤ 1` when `p u ∈ [0, 1]` on `S`. -/
theorem pureProb_le_one {p : U → ℝ} {S : Finset U}
    (hp : ∀ u ∈ S, p u ∈ Set.Icc 0 1) : pureProb p S ≤ 1 := by
  classical
  rw [pureProb_def]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ht_nn : 0 ≤ ∏ u ∈ t, (1 - p u) :=
      Finset.prod_nonneg fun u hu ↦ sub_nonneg.mpr (hp u (Finset.mem_insert_of_mem hu)).2
    simpa using mul_le_mul (sub_le_self 1 (hp a (Finset.mem_insert_self a t)).1)
      (ih fun u hu ↦ hp u (Finset.mem_insert_of_mem hu)) ht_nn zero_le_one

/-- Independent Bernoulli product probability `∏ u : U, if x u then p u else 1 - p u` on `U`. -/
def bernoulliStateProb [Fintype U] (p : U → ℝ) (x : U → Bool) : ℝ :=
  ∏ u : U, if x u then p u else 1 - p u

/-- Definitional unfolding of `PaperLib.InformationTheory.bernoulliStateProb`. -/
theorem bernoulliStateProb_def [Fintype U] (p : U → ℝ) (x : U → Bool) :
    bernoulliStateProb p x = ∏ u : U, if x u then p u else 1 - p u := by rfl

/-- Nonnegativity of `bernoulliStateProb p x` for `p u ∈ [0, 1]`. -/
theorem bernoulliStateProb_nonneg [Fintype U] {p : U → ℝ}
    (hp : ∀ u : U, p u ∈ Set.Icc 0 1) (x : U → Bool) : 0 ≤ bernoulliStateProb p x := by
  refine Finset.prod_nonneg fun u _ ↦ ?_
  rcases hp u with ⟨h0, h1⟩; cases x u <;> simp <;> linarith

/-- Strict positivity of `bernoulliStateProb p x` for interior priors `p u ∈ (0, 1)`. -/
theorem bernoulliStateProb_pos [Fintype U] {p : U → ℝ}
    (hp : ∀ u : U, p u ∈ Set.Ioo 0 1) (x : U → Bool) : 0 < bernoulliStateProb p x := by
  refine Finset.prod_pos fun u _ ↦ ?_
  rcases hp u with ⟨h0, h1⟩; cases x u <;> simp <;> linarith

/-- Bijection invariance of `bernoulliStateProb` under any relabelling `e : U ≃ U'`. -/
theorem bernoulliStateProb_equiv {U' : Type*} [Fintype U] [Fintype U'] (e : U ≃ U')
    (p' : U' → ℝ) (x' : U' → Bool) :
    bernoulliStateProb p' x' = bernoulliStateProb (p' ∘ e) (x' ∘ e) :=
  (Equiv.prod_comp e fun u' ↦ if x' u' then p' u' else 1 - p' u').symm

@[simp] theorem sum_bernoulliStateProb [Fintype U] [DecidableEq U] (p : U → ℝ) :
    ∑ x : U → Bool, bernoulliStateProb p x = 1 := by
  simp_rw [bernoulliStateProb_def]
  rw [← Fintype.prod_sum (fun u (b : Bool) ↦ if b then p u else 1 - p u)]
  exact Finset.prod_eq_one fun u _ ↦ by simp

/-- Coordinate-independence factorization under `bernoulliStateProb` across `B` and `Bᶜ`. -/
theorem sum_bernoulliStateProb_mul_of_dependsOn [Fintype U] [DecidableEq U]
    (p : U → ℝ) (B : Finset U) {f g : (U → Bool) → ℝ}
    (hf : ∀ x y : U → Bool, (∀ u ∈ B, x u = y u) → f x = f y)
    (hg : ∀ x y : U → Bool, (∀ u ∉ B, x u = y u) → g x = g y) :
    (∑ x : U → Bool, bernoulliStateProb p x * (f x * g x)) =
      (∑ x : U → Bool, bernoulliStateProb p x * f x) *
        (∑ x : U → Bool, bernoulliStateProb p x * g x) := by
  let splice : (U → Bool) × (U → Bool) → (U → Bool) × (U → Bool) := fun q ↦
    (fun u ↦ if u ∈ B then q.1 u else q.2 u, fun u ↦ if u ∈ B then q.2 u else q.1 u)
  have hsplice_inv : Function.Involutive splice := fun ⟨y, z⟩ ↦
    Prod.ext (funext fun u ↦ by by_cases hu : u ∈ B <;> simp [splice, hu])
      (funext fun u ↦ by by_cases hu : u ∈ B <;> simp [splice, hu])
  let Φ : ((U → Bool) × (U → Bool)) ≃ ((U → Bool) × (U → Bool)) := hsplice_inv.toPerm
  have hprob : ∀ q : (U → Bool) × (U → Bool),
      bernoulliStateProb p q.1 * bernoulliStateProb p q.2 =
        bernoulliStateProb p (Φ q).1 * bernoulliStateProb p (Φ q).2 := fun q ↦ by
    simp only [bernoulliStateProb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ B <;> simp [Φ, splice, hu, mul_comm]
  symm
  calc
    (∑ y : U → Bool, bernoulliStateProb p y * f y) *
        (∑ z : U → Bool, bernoulliStateProb p z * g z)
      = ∑ q : (U → Bool) × (U → Bool),
          (bernoulliStateProb p q.1 * bernoulliStateProb p q.2) * (f q.1 * g q.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ q : (U → Bool) × (U → Bool),
          (bernoulliStateProb p (Φ q).1 * bernoulliStateProb p (Φ q).2) *
            (f (Φ q).1 * g (Φ q).1) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hprob q, hf q.1 (Φ q).1 (fun u hu ↦ by simp [Φ, splice, hu]),
          hg q.2 (Φ q).1 (fun u hu ↦ by simp [Φ, splice, hu])]
    _ = ∑ r : (U → Bool) × (U → Bool),
          (bernoulliStateProb p r.1 * bernoulliStateProb p r.2) * (f r.1 * g r.1) :=
        Equiv.sum_comp Φ fun r ↦
          (bernoulliStateProb p r.1 * bernoulliStateProb p r.2) * (f r.1 * g r.1)
    _ = (∑ x : U → Bool, bernoulliStateProb p x * (f x * g x)) *
          (∑ w : U → Bool, bernoulliStateProb p w) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x : U → Bool, bernoulliStateProb p x * (f x * g x) := by
        rw [sum_bernoulliStateProb, mul_one]

/-- Marginal probability of a negative pool outcome `poolTest S x = false` equals `pureProb p S`. -/
theorem sum_bernoulliStateProb_filter_poolTest_eq_false [Fintype U] [DecidableEq U]
    (p : U → ℝ) (S : Finset U) :
    (∑ x ∈ Finset.univ.filter (fun x : U → Bool ↦ poolTest S x = false),
      bernoulliStateProb p x) = pureProb p S := by
  let factor : U → Bool → ℝ := fun u b ↦
    if u ∈ S then (if b then 0 else 1 - p u) else (if b then p u else 1 - p u)
  have hpoint : ∀ x : U → Bool,
      (if poolTest S x = false then bernoulliStateProb p x else 0) =
        ∏ u : U, factor u (x u) := fun x ↦ by
    cases hS : poolTest S x
    · simp only [↓reduceIte, bernoulliStateProb]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · simp [factor, hu, poolTest_eq_false_iff.mp hS u hu]
      · simp [factor, hu]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨u₀, hu₀, hxu₀⟩ := poolTest_eq_true_iff.mp hS
      exact (Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [factor, hu₀, hxu₀])).symm
  rw [Finset.sum_filter]; simp_rw [hpoint]; rw [← Fintype.prod_sum factor]
  have hsum_u : ∀ u : U, (∑ b : Bool, factor u b) = if u ∈ S then 1 - p u else 1 :=
    fun u ↦ by by_cases hu : u ∈ S <;> simp [factor, hu]
  simp_rw [hsum_u]; rw [Finset.prod_ite_mem, Finset.univ_inter, pureProb_def]

/-- Marginal probability of a positive pool outcome `poolTest S x = true` is `1 - pureProb p S`. -/
theorem sum_bernoulliStateProb_filter_poolTest_eq_true [Fintype U] [DecidableEq U]
    (p : U → ℝ) (S : Finset U) :
    (∑ x ∈ Finset.univ.filter (fun x : U → Bool ↦ poolTest S x = true),
      bernoulliStateProb p x) = 1 - pureProb p S := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (U → Bool))
    (fun x : U → Bool ↦ poolTest S x = true) (bernoulliStateProb p)
  simp only [Bool.not_eq_true] at hpart
  rw [sum_bernoulliStateProb_filter_poolTest_eq_false, sum_bernoulliStateProb] at hpart; linarith

/-- Marginal probability that unit `u` is pure (`x u = false`) equals `1 - p u`. -/
theorem sum_bernoulliStateProb_filter_coord_eq_false [Fintype U] [DecidableEq U]
    (p : U → ℝ) (u : U) :
    (∑ x ∈ Finset.univ.filter (fun x : U → Bool ↦ x u = false),
      bernoulliStateProb p x) = 1 - p u := by
  simpa [poolTest_singleton, pureProb_singleton] using
    sum_bernoulliStateProb_filter_poolTest_eq_false p {u}

/-- Marginal probability that unit `u` is defective (`x u = true`) equals `p u`. -/
theorem sum_bernoulliStateProb_filter_coord_eq_true [Fintype U] [DecidableEq U]
    (p : U → ℝ) (u : U) :
    (∑ x ∈ Finset.univ.filter (fun x : U → Bool ↦ x u = true),
      bernoulliStateProb p x) = p u := by
  simpa [poolTest_singleton, pureProb_singleton] using
    sum_bernoulliStateProb_filter_poolTest_eq_true p {u}

namespace GroupTestingTree

/-- Expected number of pool tests performed by `T` under `bernoulliStateProb p`. -/
noncomputable def expectedTests [Fintype U] (p : U → ℝ) (T : GroupTestingTree U) : ℝ :=
  by classical exact ∑ x : U → Bool, bernoulliStateProb p x * (T.numTests x : ℝ)

/-- Unfolding of `PaperLib.InformationTheory.GroupTestingTree.expectedTests` as a sum over
`U → Bool`. -/
theorem expectedTests_def [Fintype U] [DecidableEq U] (p : U → ℝ) (T : GroupTestingTree U) :
    T.expectedTests p = ∑ x : U → Bool, bernoulliStateProb p x * (T.numTests x : ℝ) := by
  rw [expectedTests]
  exact congrArg
    (fun inst : Fintype (U → Bool) ↦
      @Finset.sum _ _ _ (@Finset.univ _ inst) fun x ↦ bernoulliStateProb p x * (T.numTests x : ℝ))
    (Subsingleton.elim _ _)

@[simp] theorem expectedTests_leaf [Fintype U] (p : U → ℝ) (declared : U → Bool) :
    (leaf declared).expectedTests p = 0 := by classical simp [expectedTests_def]

/-- Nonnegativity of `T.expectedTests p` when `p u ∈ [0, 1]` for all `u : U`. -/
theorem expectedTests_nonneg [Fintype U] {p : U → ℝ}
    (hp : ∀ u : U, p u ∈ Set.Icc 0 1) (T : GroupTestingTree U) : 0 ≤ T.expectedTests p := by
  classical
  rw [expectedTests_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (bernoulliStateProb_nonneg hp x) (Nat.cast_nonneg _)

end GroupTestingTree
end Bernoulli

/-! ### 5. Leaf Bijection, Dyadic Kraft Identity, and Shannon Entropy Bound -/

namespace GroupTestingTree
section KraftEntropy
variable {U : Type*}

private lemma sum_half_pow_length_leafPaths (T : GroupTestingTree U) :
    (T.leafPaths.map fun path ↦ (1 / 2 : ℝ) ^ path.length).sum = 1 := by
  induction T with
  | leaf _ => simp
  | pool _ pos neg ih₁ ih₂ =>
    rw [leafPaths_pool, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hcons : ∀ (b : Bool) (l : List (List Bool)),
        (l.map ((fun path : List Bool ↦ (1 / 2 : ℝ) ^ path.length) ∘ (b :: ·))).sum =
          (1 / 2 : ℝ) * (l.map fun path ↦ (1 / 2 : ℝ) ^ path.length).sum := fun b l ↦ by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun path _ ↦ by simp [pow_succ', mul_comm])
    rw [hcons, hcons, ih₁, ih₂]; norm_num

private lemma sum_toFinset_leafPaths_half_pow (T : GroupTestingTree U) :
    (∑ path ∈ T.leafPaths.toFinset, (1 / 2 : ℝ) ^ path.length) = 1 :=
  (List.sum_toFinset _ T.nodup_leafPaths).trans (sum_half_pow_length_leafPaths T)

/-- **Dyadic Kraft inequality**: if `T` identifies all states on `U`, then
`∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x ≤ 1`. -/
theorem IdentifiesAllStates.sum_half_pow_numTests_le_one [Fintype U] [DecidableEq U]
    {T : GroupTestingTree U} (hId : T.IdentifiesAllStates) :
    ∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x ≤ 1 := by
  have hsub : (Finset.univ : Finset (U → Bool)).image T.reachedPath ⊆ T.leafPaths.toFinset := by
    intro path hpath; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hpath
    exact List.mem_toFinset.mpr (T.mem_leafPaths_reachedPath x)
  calc
    (∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x)
      = ∑ x : U → Bool, (1 / 2 : ℝ) ^ (T.reachedPath x).length := by simp_rw [T.length_reachedPath]
    _ = ∑ path ∈ (Finset.univ : Finset (U → Bool)).image T.reachedPath,
          (1 / 2 : ℝ) ^ path.length :=
        (Finset.sum_image (f := fun path : List Bool ↦ (1 / 2 : ℝ) ^ path.length)
          fun _ _ _ _ h ↦ hId.reachedPath_injective h).symm
    _ ≤ ∑ path ∈ T.leafPaths.toFinset, (1 / 2 : ℝ) ^ path.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (by norm_num) _
    _ = 1 := sum_toFinset_leafPaths_half_pow T

/-- Every decision tree identifying all states on `U` has at least `2 ^ Fintype.card U` leaves. -/
theorem IdentifiesAllStates.two_pow_card_le_numLeaves [Fintype U]
    {T : GroupTestingTree U} (hId : T.IdentifiesAllStates) :
    2 ^ Fintype.card U ≤ T.numLeaves := by
  classical
  have hsub : (Finset.univ : Finset (U → Bool)).image T.reachedPath ⊆ T.leafPaths.toFinset := by
    intro path hpath; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hpath
    exact List.mem_toFinset.mpr (T.mem_leafPaths_reachedPath x)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hId.reachedPath_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, List.toFinset_card_of_nodup T.nodup_leafPaths,
    T.length_leafPaths] at hcard
  exact hcard

/-- Worst-case lower bound: any decision tree identifying all states on `U` performs at least
`Fintype.card U` tests on some defect configuration `x : U → Bool`. -/
theorem IdentifiesAllStates.exists_card_le_numTests [Fintype U]
    {T : GroupTestingTree U} (hId : T.IdentifiesAllStates) :
    ∃ x : U → Bool, Fintype.card U ≤ T.numTests x := by
  classical
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset (U → Bool)) T.numTests
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  refine ⟨x₀, ?_⟩
  have hsum_le : (2 : ℝ) ^ Fintype.card U * (1 / 2 : ℝ) ^ T.numTests x₀ ≤ 1 := by
    calc
      (2 : ℝ) ^ Fintype.card U * (1 / 2 : ℝ) ^ T.numTests x₀
        = ∑ _x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x₀ := by simp [Fintype.card_bool]
      _ ≤ ∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x :=
          Finset.sum_le_sum fun x hx ↦
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (hx₀ x hx)
      _ ≤ 1 := hId.sum_half_pow_numTests_le_one
  have hpow_le : (2 : ℝ) ^ Fintype.card U ≤ (2 : ℝ) ^ T.numTests x₀ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ T.numTests x₀ := pow_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hpos.le
    rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one,
      one_mul] at hmul
    exact hmul
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_le

private lemma negMulLog_prod_finset [DecidableEq U] (s : Finset U) (g : U → ℝ) :
    Real.negMulLog (∏ u ∈ s, g u) =
      ∑ u ∈ s, (∏ v ∈ s.erase u, g v) * Real.negMulLog (g u) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hu ha).symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma sum_negMulLog_bernoulliStateProb [Fintype U] [DecidableEq U] (p : U → ℝ) :
    ∑ x : U → Bool, Real.negMulLog (bernoulliStateProb p x) =
      ∑ u : U, Real.binEntropy (p u) := by
  simp_rw [bernoulliStateProb_def, negMulLog_prod_finset]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let e := Equiv.piSplitAt u (fun _ : U ↦ Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ (b : Bool) (y : {v : U // v ≠ u} → Bool),
      (∏ v ∈ Finset.univ.erase u, if e.symm (b, y) v then p v else 1 - p v) *
        Real.negMulLog (if e.symm (b, y) u then p u else 1 - p u) =
      bernoulliStateProb (fun v : {v : U // v ≠ u} ↦ p v.1) y *
        Real.negMulLog (if b then p u else 1 - p u) := fun b y ↦ by
    have hu : e.symm (b, y) u = b := by simp [e]
    rw [hu]; congr 1
    rw [bernoulliStateProb_def, ← Finset.prod_attach (Finset.univ.erase u)]
    refine Finset.prod_bij (fun (v : {w // w ∈ Finset.univ.erase u}) _ ↦
        (⟨v.1, (Finset.mem_erase.mp v.2).1⟩ : {v : U // v ≠ u}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun w _ ↦ ⟨⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
      fun v _ ↦ ?_
    have hv : e.symm (b, y) v.1 = y ⟨v.1, (Finset.mem_erase.mp v.2).1⟩ := by
      simp [e, (Finset.mem_erase.mp v.2).1]
    rw [hv]
  simp_rw [hinner, ← Finset.sum_mul, sum_bernoulliStateProb, one_mul, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma negMulLog_sub_mul_log_two_le {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    Real.negMulLog w - w * (k : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) ^ k - w := by
  let r : ℝ := (1 / 2 : ℝ) ^ k
  have hr : 0 < r := pow_pos (by norm_num) k
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · have hlog_r : Real.log r = -(k : ℝ) * Real.log 2 := by
      simp [r, Real.log_pow, one_div, Real.log_inv]
    have hdiv : Real.log (r / w) ≤ r / w - 1 := Real.log_le_sub_one_of_pos (div_pos hr hw_pos)
    have hmul := mul_le_mul_of_nonneg_left hdiv hw_pos.le
    rw [Real.log_div hr.ne' hw_pos.ne', hlog_r, mul_sub, mul_sub, mul_one,
      mul_div_cancel₀ r hw_pos.ne'] at hmul
    rw [Real.negMulLog_def]; linarith

/-- **Shannon entropy lower bound for adaptive group testing**: if `T` identifies all states on `U`
and `p u ∈ [0, 1]` for every `u : U`, then
`(∑ u : U, Real.binEntropy (p u)) / Real.log 2 ≤ T.expectedTests p`. -/
theorem IdentifiesAllStates.sum_binEntropy_div_log_two_le_expectedTests [Fintype U]
    {T : GroupTestingTree U} (hId : T.IdentifiesAllStates) {p : U → ℝ}
    (hp : ∀ u : U, p u ∈ Set.Icc 0 1) :
    (∑ u : U, Real.binEntropy (p u)) / Real.log 2 ≤ T.expectedTests p := by
  classical
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), expectedTests_def,
    ← sum_negMulLog_bernoulliStateProb p]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (U → Bool))) fun x _ ↦
    negMulLog_sub_mul_log_two_le (bernoulliStateProb_nonneg hp x) (T.numTests x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_bernoulliStateProb] at hsum
  linarith [hId.sum_half_pow_numTests_le_one]

/-- **Root-to-leaf bijection for state-identifying reasonable trees**: sending `x : U → Bool` to
`T.reachedPath x` gives an equivalence with `{path : List Bool // path ∈ T.leafPaths}`. -/
noncomputable def leafPathEquiv {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) :
    (U → Bool) ≃ {path : List Bool // path ∈ T.leafPaths} :=
  Equiv.ofBijective (fun x ↦ ⟨T.reachedPath x, T.mem_leafPaths_reachedPath x⟩)
    ⟨fun _ _ h ↦ hId.reachedPath_injective (Subtype.ext_iff.mp h),
      fun p ↦ let ⟨x, hx⟩ := hReas.exists_reachedPath_eq p.2; ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem leafPathEquiv_apply {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) (x : U → Bool) :
    leafPathEquiv hId hReas x = ⟨T.reachedPath x, T.mem_leafPaths_reachedPath x⟩ := by rfl

/-- Underlying `List Bool` of `leafPathEquiv hId hReas x` is `T.reachedPath x`. -/
theorem val_leafPathEquiv_apply {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) (x : U → Bool) :
    (leafPathEquiv hId hReas x).1 = T.reachedPath x := by rfl

@[simp] theorem leafPathEquiv_symm_reachedPath {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) (x : U → Bool) :
    (leafPathEquiv hId hReas).symm ⟨T.reachedPath x, T.mem_leafPaths_reachedPath x⟩ = x :=
  (leafPathEquiv hId hReas).symm_apply_apply x

@[simp] theorem reachedPath_leafPathEquiv_symm {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable)
    (path : {path : List Bool // path ∈ T.leafPaths}) :
    T.reachedPath ((leafPathEquiv hId hReas).symm path) = path.1 :=
  congrArg Subtype.val ((leafPathEquiv hId hReas).apply_symm_apply path)

/-- Every reasonable decision tree identifying all states on `U` has `2 ^ Fintype.card U` leaves. -/
theorem numLeaves_eq_two_pow_card [Fintype U] {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) :
    T.numLeaves = 2 ^ Fintype.card U := by
  classical
  let eFinset : {path : List Bool // path ∈ T.leafPaths} ≃
      {path : List Bool // path ∈ T.leafPaths.toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
  have hcard := Fintype.card_congr ((leafPathEquiv hId hReas).trans eFinset)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    List.toFinset_card_of_nodup T.nodup_leafPaths, T.length_leafPaths] at hcard
  exact hcard.symm

/-- Every reasonable decision tree identifying all states on `U` has `2 ^ Fintype.card U - 1`
internal pool-query nodes. -/
theorem numPools_eq_two_pow_card_sub_one [Fintype U] {T : GroupTestingTree U}
    (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) :
    T.numPools = 2 ^ Fintype.card U - 1 := by
  have hleaves := numLeaves_eq_two_pow_card hId hReas; have hrel := T.numLeaves_eq_numPools_add_one
  omega

/-- **Exact dyadic Kraft identity for reasonable state-identifying decision trees**: if `T`
identifies all states on `U` and is reasonable, then
`∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x = 1`. -/
theorem sum_half_pow_numTests_eq_one [Fintype U] [DecidableEq U]
    {T : GroupTestingTree U} (hId : T.IdentifiesAllStates) (hReas : T.IsReasonable) :
    ∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x = 1 := by
  have himg : (Finset.univ : Finset (U → Bool)).image T.reachedPath = T.leafPaths.toFinset := by
    ext path; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ T.mem_leafPaths_reachedPath x, hReas.exists_reachedPath_eq⟩
  calc
    (∑ x : U → Bool, (1 / 2 : ℝ) ^ T.numTests x)
      = ∑ x : U → Bool, (1 / 2 : ℝ) ^ (T.reachedPath x).length := by simp_rw [T.length_reachedPath]
    _ = ∑ path ∈ (Finset.univ : Finset (U → Bool)).image T.reachedPath,
          (1 / 2 : ℝ) ^ path.length :=
        (Finset.sum_image (f := fun path : List Bool ↦ (1 / 2 : ℝ) ^ path.length)
          fun _ _ _ _ h ↦ hId.reachedPath_injective h).symm
    _ = ∑ path ∈ T.leafPaths.toFinset, (1 / 2 : ℝ) ^ path.length := by rw [himg]
    _ = 1 := sum_toFinset_leafPaths_half_pow T

end KraftEntropy
end GroupTestingTree

/-! ### 6. Classical vs. Modified Dorfman Pooling on Two Units -/

section DorfmanTwo

/-- Two-unit classical Dorfman pooling tree: tests `{0, 1}`, declares all-pure on `false`, and on
`true` tests `{0}` and `{1}` individually on every sub-branch. -/
def classicalDorfmanTwo : GroupTestingTree (Fin 2) :=
  .pool {0, 1}
    (.pool {0}
      (.pool {1} (.leaf fun _ ↦ true) (.leaf fun i ↦ decide (i = 0)))
      (.pool {1} (.leaf fun i ↦ decide (i = 1)) (.leaf fun _ ↦ false)))
    (.leaf fun _ ↦ false)

/-- Two-unit modified Dorfman pooling tree of Sobel and Groll: replaces the redundant query `{1}`
on `{0, 1}` positive and `{0}` negative by immediate declaration of `(false, true)`. -/
def modifiedDorfmanTwo : GroupTestingTree (Fin 2) :=
  .pool {0, 1}
    (.pool {0}
      (.pool {1} (.leaf fun _ ↦ true) (.leaf fun i ↦ decide (i = 0)))
      (.leaf fun i ↦ decide (i = 1)))
    (.leaf fun _ ↦ false)

/-- Classical two-unit Dorfman pooling identifies all `4` defect configurations on `Fin 2`. -/
theorem identifiesAllStates_classicalDorfmanTwo : classicalDorfmanTwo.IdentifiesAllStates := by
  intro x; funext i
  fin_cases i <;> rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with h1 | h1 <;>
    simp [classicalDorfmanTwo, poolTest_insert, h0, h1]

/-- Classical two-unit Dorfman pooling has `5 > 2 ^ 2` leaves. -/
theorem numLeaves_classicalDorfmanTwo : classicalDorfmanTwo.numLeaves = 5 := by rfl

/-- Classical two-unit Dorfman pooling is NOT reasonable: after `{0, 1}` tests positive and `{0}`
tests negative, unit `1` is already classified as defective, violating reasonableness. -/
theorem not_isReasonable_classicalDorfmanTwo : ¬ classicalDorfmanTwo.IsReasonable := by
  intro hReas
  obtain ⟨_, ⟨_, _, ⟨hcur, _, _⟩⟩, _⟩ := hReas
  let x₀ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hx₀ : x₀ ∈ {x ∈ {x ∈ (Set.univ : Set (Fin 2 → Bool)) | poolTest {0, 1} x = true} |
      poolTest {0} x = false} := by simp [x₀, poolTest_insert]
  obtain ⟨_, _, ⟨y, ⟨⟨_, hy01⟩, hy0⟩, hy1⟩⟩ := hcur ⟨x₀, hx₀⟩
  rw [poolTest_singleton] at hy0 hy1
  rw [poolTest_insert, poolTest_singleton, hy0, hy1] at hy01; cases hy01

/-- Modified two-unit Dorfman pooling identifies all `4` defect configurations on `Fin 2`. -/
theorem identifiesAllStates_modifiedDorfmanTwo : modifiedDorfmanTwo.IdentifiesAllStates := by
  intro x; funext i
  fin_cases i <;> rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with h1 | h1 <;>
    simp [modifiedDorfmanTwo, poolTest_insert, h0, h1]

/-- Modified two-unit Dorfman pooling has `4 = 2 ^ 2` leaves. -/
theorem numLeaves_modifiedDorfmanTwo : modifiedDorfmanTwo.numLeaves = 4 := by rfl

/-- Modified two-unit Dorfman pooling satisfies Sobel–Groll–Ungar reasonableness. -/
theorem isReasonable_modifiedDorfmanTwo : modifiedDorfmanTwo.IsReasonable := by
  let x00 : Fin 2 → Bool := fun _ ↦ false
  let x10 : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let x01 : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let x11 : Fin 2 → Bool := fun _ ↦ true
  rw [GroupTestingTree.isReasonable_iff, modifiedDorfmanTwo]
  refine ⟨fun _ ↦ ⟨by simp, ⟨x11, trivial, by simp [x11, poolTest_insert]⟩,
    ⟨x00, trivial, by simp [x00, poolTest_insert]⟩⟩, ?_, trivial⟩
  refine ⟨fun _ ↦ ⟨Set.disjoint_left.mpr fun u hu hcl ↦ ?_,
    ⟨x11, ⟨trivial, by simp [x11, poolTest_insert]⟩, by simp [x11]⟩,
    ⟨x01, ⟨trivial, by simp [x01, poolTest_insert]⟩, by simp [x01]⟩⟩, ?_, trivial⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
    have heq := hcl x11 ⟨trivial, by simp [x11, poolTest_insert]⟩
      x01 ⟨trivial, by simp [x01, poolTest_insert]⟩
    simp [x11, x01] at heq
  · refine ⟨fun _ ↦ ⟨Set.disjoint_left.mpr fun u hu hcl ↦ ?_,
      ⟨x11, ⟨⟨trivial, by simp [x11, poolTest_insert]⟩, by simp [x11]⟩, by simp [x11]⟩,
      ⟨x10, ⟨⟨trivial, by simp [x10, poolTest_insert]⟩, by simp [x10]⟩, by simp [x10]⟩⟩,
      trivial, trivial⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
    have heq := hcl x11 ⟨⟨trivial, by simp [x11, poolTest_insert]⟩, by simp [x11]⟩
      x10 ⟨⟨trivial, by simp [x10, poolTest_insert]⟩, by simp [x10]⟩
    simp [x11, x10] at heq

end DorfmanTwo

end PaperLib.InformationTheory

end


