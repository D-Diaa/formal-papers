module

public import PaperLib.Combinatorics.Digraph.DepthLeveled
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Well-Founded Predecessor Closures, Derivation Depth, and Layer-Prefix Caching

Finite backward predecessor closures (`Digraph.predClosure`, `Digraph.truncPredClosure`),
induced derivation digraphs (`Digraph.predDigraph`, `Digraph.baseRelDigraph`,
`Digraph.truncSubdigraph`), derivation depth (`Digraph.derivationDepth`), acyclicity via
`Digraph.IsDepthFunction`, base-monotonicity, reconstruction bounds, depth strata
(`Digraph.depthStratum`), layer-prefix caching (`Digraph.layerPrefixCache`), and `Fin 4` diamond
witnesses (`Digraph.diamondPred4`) for `{α : Type u}` with `WellFounded fun v u : α ↦ v ∈ pred u`.

## Main declarations

- `Digraph.predClosure`, `Digraph.truncPredClosure`, `Digraph.predClosure_minimal`,
  `Digraph.truncPredClosure_union_leaves`, `Digraph.predDigraph`, `Digraph.baseRelDigraph`,
  `Digraph.truncSubdigraph`, `Digraph.derivationDepth`, `Digraph.isAcyclic_baseRelDigraph`,
  `Digraph.derivationDepth_antitone_base`, `Digraph.derivationDepth_le_add_sup_diff`,
  `Digraph.depthStratum`, `Digraph.layerPrefixCache`,
  `Digraph.derivationDepth_union_layerPrefixCache`, `Digraph.diamondPred4`,
  `Digraph.derivationDepth_diamondPred4_layerPrefixCache_one`.
-/

public section

universe u

open Finset Function Relation

namespace Digraph

/-! ### 1. Finite Backward Predecessor Closures -/

section PredecessorClosure
variable {α : Type u} [DecidableEq α]
  (pred : α → Finset α) (hwf : WellFounded fun v u : α ↦ v ∈ pred u)
/-- Finite backward predecessor closure of `s` under well-founded `pred : α → Finset α`. -/
def predClosure (s : α) : Finset α :=
  WellFounded.fix hwf (fun x r ↦ insert x ((pred x).attach.biUnion fun v ↦ r v.1 v.2)) s

private theorem predClosure_def : predClosure pred hwf = WellFounded.fix hwf
    (fun x r ↦ insert x ((pred x).attach.biUnion fun v ↦ r v.1 v.2)) := by rfl

/-- Recursive unfolding equation for `Digraph.predClosure`. -/
theorem predClosure_eq (s : α) :
    predClosure pred hwf s = insert s ((pred s).biUnion (predClosure pred hwf)) := by
  nth_rw 1 [predClosure_def, WellFounded.fix_eq]; rw [attach_biUnion]; rfl

/-- Every element belongs to its own backward predecessor closure. -/
@[simp] theorem mem_predClosure_self (s : α) : s ∈ predClosure pred hwf s := by
  rw [predClosure_eq]; exact mem_insert_self s _

/-- Base-truncated backward predecessor closure of `s`, stopping expansion upon reaching `B`. -/
def truncPredClosure (B : Set α) [DecidablePred (· ∈ B)] (s : α) : Finset α :=
  WellFounded.fix hwf (fun x r ↦
    if x ∈ B then {x} else insert x ((pred x).attach.biUnion fun v ↦ r v.1 v.2)) s

private theorem truncPredClosure_def (B : Set α) [DecidablePred (· ∈ B)] :
    truncPredClosure pred hwf B = WellFounded.fix hwf (fun x r ↦
      if x ∈ B then {x} else insert x ((pred x).attach.biUnion fun v ↦ r v.1 v.2)) := by rfl
end PredecessorClosure

section PredecessorClosureBase
variable {α : Type u} [DecidableEq α]
  {pred : α → Finset α} {hwf : WellFounded fun v u : α ↦ v ∈ pred u}
/-- Immediate predecessors of `s` belong to `predClosure pred hwf s`. -/
theorem pred_subset_predClosure (s : α) : pred s ⊆ predClosure pred hwf s := fun _ hv ↦ by
  rw [predClosure_eq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, hv, mem_predClosure_self _ _ _⟩)

/-- Backward predecessor closures are upward transitive under membership. -/
theorem predClosure_subset_of_mem {u s : α} (hu : u ∈ predClosure pred hwf s) :
    predClosure pred hwf u ⊆ predClosure pred hwf s := by
  induction s using hwf.induction with | h s ih =>
    rw [predClosure_eq, mem_insert, mem_biUnion] at hu
    rcases hu with rfl | ⟨w, hw, huw⟩; · exact Subset.rfl
    exact (ih w hw huw).trans fun x hx ↦ by
      rw [predClosure_eq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨w, hw, hx⟩)

/-- Backward predecessor closures are closed under immediate predecessors. -/
theorem mem_predClosure_of_mem {u v s : α} (hu : u ∈ predClosure pred hwf s)
    (hv : v ∈ pred u) : v ∈ predClosure pred hwf s :=
  predClosure_subset_of_mem hu (pred_subset_predClosure u hv)

/-- At a base element `s ∈ B`, `truncPredClosure` collapses to `{s}`. -/
@[simp] theorem truncPredClosure_of_mem {B : Set α} [DecidablePred (· ∈ B)] {s : α}
    (hs : s ∈ B) : truncPredClosure pred hwf B s = {s} := by
  rw [truncPredClosure_def, WellFounded.fix_eq]; simp [hs]

/-- Outside the base set `B`, `truncPredClosure` unfolds across immediate predecessors. -/
theorem truncPredClosure_of_notMem {B : Set α} [DecidablePred (· ∈ B)] {s : α} (hs : s ∉ B) :
    truncPredClosure pred hwf B s = insert s ((pred s).biUnion (truncPredClosure pred hwf B)) := by
  nth_rw 1 [truncPredClosure_def, WellFounded.fix_eq]; simp [hs, attach_biUnion]; rfl

/-- `truncPredClosure` depends on the base set extensionally and not on `DecidablePred`. -/
theorem truncPredClosure_congr_base {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hB : ∀ x, x ∈ B₁ ↔ x ∈ B₂) (s : α) :
    truncPredClosure pred hwf B₁ s = truncPredClosure pred hwf B₂ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs : s ∈ B₁
    · rw [truncPredClosure_of_mem hs, truncPredClosure_of_mem ((hB s).mp hs)]
    · rw [truncPredClosure_of_notMem hs, truncPredClosure_of_notMem fun h ↦ hs ((hB s).mpr h)]
      exact congrArg (insert s) (biUnion_congr rfl fun w hw ↦ ih w hw)
end PredecessorClosureBase

section PredecessorClosureExplicit
variable {α : Type u} [DecidableEq α]
  (pred : α → Finset α) (hwf : WellFounded fun v u : α ↦ v ∈ pred u)
/-- Membership in `predClosure` coincides with reflexive-transitive `pred`-reachability. -/
theorem mem_predClosure_iff_reflTransGen (s v : α) :
    v ∈ predClosure pred hwf s ↔ ReflTransGen (fun x y ↦ y ∈ pred x) s v := by
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · induction s using hwf.induction with | h s ih =>
      rw [predClosure_eq, mem_insert, mem_biUnion] at hv
      rcases hv with rfl | ⟨w, hw, hvw⟩; · exact .refl
      exact .head hw (ih w hw hvw)
  · induction h with
    | refl => exact mem_predClosure_self pred hwf s
    | tail _ hxy ih => exact mem_predClosure_of_mem ih hxy

/-- `predClosure pred hwf s` is the smallest set containing `s` and closed under `pred`. -/
theorem predClosure_minimal {s : α} {S : Set α} (hs : s ∈ S)
    (hclosed : ∀ ⦃u v : α⦄, u ∈ S → v ∈ pred u → v ∈ S) :
    (predClosure pred hwf s : Set α) ⊆ S := by
  intro v hv; rw [mem_coe, mem_predClosure_iff_reflTransGen] at hv
  induction hv with | refl => exact hs | tail _ hxy ih => exact hclosed ih hxy

/-- Every vertex belongs to its own base-truncated predecessor closure. -/
@[simp] theorem mem_truncPredClosure_self (B : Set α) [DecidablePred (· ∈ B)] (s : α) :
    s ∈ truncPredClosure pred hwf B s := by
  by_cases hs : s ∈ B; · rw [truncPredClosure_of_mem hs]; exact mem_singleton_self s
  rw [truncPredClosure_of_notMem hs]; exact mem_insert_self s _

/-- With empty base set `∅`, `truncPredClosure` coincides with `predClosure`. -/
@[simp] theorem truncPredClosure_empty (s : α) :
    truncPredClosure pred hwf ∅ s = predClosure pred hwf s := by
  induction s using hwf.induction with | h s ih =>
    rw [truncPredClosure_of_notMem (Set.notMem_empty s), predClosure_eq]
    exact congrArg (insert s) (biUnion_congr rfl fun w hw ↦ ih w hw)

/-- `truncPredClosure pred hwf B s` is minimal containing `s` and `pred`-closed off `B`. -/
theorem truncPredClosure_minimal (B : Set α) [DecidablePred (· ∈ B)] {s : α} {S : Set α}
    (hs : s ∈ S) (hclosed : ∀ ⦃u v : α⦄, u ∈ S → u ∉ B → v ∈ pred u → v ∈ S) :
    (truncPredClosure pred hwf B s : Set α) ⊆ S := by
  induction s using hwf.induction generalizing S with | h s ih =>
    intro x hx; rw [mem_coe] at hx
    by_cases hsB : s ∈ B
    · rw [truncPredClosure_of_mem hsB, mem_singleton] at hx; rwa [hx]
    · rw [truncPredClosure_of_notMem hsB, mem_insert, mem_biUnion] at hx
      rcases hx with rfl | ⟨w, hw, hxw⟩; · exact hs
      exact ih w hw (hclosed hs hsB hw) hclosed hxw
end PredecessorClosureExplicit

section TruncPredClosureOrder
variable {α : Type u} [DecidableEq α]
  {pred : α → Finset α} {hwf : WellFounded fun v u : α ↦ v ∈ pred u}
/-- If `u ∈ truncPredClosure pred hwf B s`, its truncated closure lies in that of `s`. -/
theorem truncPredClosure_subset_of_mem {B : Set α} [DecidablePred (· ∈ B)] {u s : α}
    (hu : u ∈ truncPredClosure pred hwf B s) :
    truncPredClosure pred hwf B u ⊆ truncPredClosure pred hwf B s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs : s ∈ B
    · rw [truncPredClosure_of_mem hs, mem_singleton] at hu; subst hu; exact Subset.rfl
    · rw [truncPredClosure_of_notMem hs, mem_insert, mem_biUnion] at hu
      rcases hu with rfl | ⟨w, hw, huw⟩; · exact Subset.rfl
      exact (ih w hw huw).trans fun x hx ↦ by
        rw [truncPredClosure_of_notMem hs]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨w, hw, hx⟩)

/-- Base-truncated closures expand across immediate predecessors of non-base vertices. -/
theorem mem_truncPredClosure_of_mem_of_notMem {B : Set α} [DecidablePred (· ∈ B)] {u v s : α}
    (hu : u ∈ truncPredClosure pred hwf B s) (huB : u ∉ B) (hv : v ∈ pred u) :
    v ∈ truncPredClosure pred hwf B s :=
  truncPredClosure_subset_of_mem hu <| by
    rw [truncPredClosure_of_notMem huB]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨v, hv, mem_truncPredClosure_self pred hwf B v⟩)

/-- Enlarging the base set shrinks the base-truncated predecessor closure. -/
theorem truncPredClosure_anti_base {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) (s : α) :
    truncPredClosure pred hwf B₂ s ⊆ truncPredClosure pred hwf B₁ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [truncPredClosure_of_mem hs₂, singleton_subset_iff]
      exact mem_truncPredClosure_self pred hwf B₁ s
    · rw [truncPredClosure_of_notMem hs₂, truncPredClosure_of_notMem fun h ↦ hs₂ (hsub h)]
      exact insert_subset_insert s (biUnion_mono fun w hw ↦ ih w hw)

/-- Every base-truncated predecessor closure is contained in the full predecessor closure. -/
theorem truncPredClosure_subset_predClosure (B : Set α) [DecidablePred (· ∈ B)] (s : α) :
    truncPredClosure pred hwf B s ⊆ predClosure pred hwf s :=
  (truncPredClosure_anti_base (Set.empty_subset B) s).trans (truncPredClosure_empty pred hwf s).le

/-- If `B₁ ⊆ B₂` and all `B₂`-leaves of `truncPredClosure pred hwf B₂ s` lie in `B₁`, they agree. -/
theorem truncPredClosure_eq_of_disjoint_leaves {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) {s : α}
    (hleaves : ∀ v ∈ truncPredClosure pred hwf B₂ s, v ∈ B₂ → v ∈ B₁) :
    truncPredClosure pred hwf B₂ s = truncPredClosure pred hwf B₁ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [truncPredClosure_of_mem hs₂,
        truncPredClosure_of_mem (hleaves s (mem_truncPredClosure_self _ _ B₂ s) hs₂)]
    · rw [truncPredClosure_of_notMem hs₂, truncPredClosure_of_notMem fun h ↦ hs₂ (hsub h)]
      refine congrArg (insert s) (biUnion_congr rfl fun w hw ↦ ih w hw fun v hv ↦ ?_)
      rw [truncPredClosure_of_notMem hs₂] at hleaves
      exact hleaves v (mem_insert_of_mem (mem_biUnion.mpr ⟨w, hw, hv⟩))

/-- For `B₁ ⊆ B₂`, expanding `B₂`-leaves under `B₁` recovers `truncPredClosure pred hwf B₁ s`. -/
theorem truncPredClosure_union_biUnion_of_subset {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) (s : α) :
    truncPredClosure pred hwf B₂ s ∪
        ((truncPredClosure pred hwf B₂ s).filter (· ∈ B₂)).biUnion
          (truncPredClosure pred hwf B₁) = truncPredClosure pred hwf B₁ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [truncPredClosure_of_mem hs₂, filter_singleton,
        ite_eq_left_iff.mpr fun h ↦ (h hs₂).elim, singleton_biUnion]
      exact union_eq_right.mpr (singleton_subset_iff.mpr (mem_truncPredClosure_self _ _ B₁ s))
    · rw [truncPredClosure_of_notMem hs₂, truncPredClosure_of_notMem fun h ↦ hs₂ (hsub h),
        filter_insert, ite_eq_right_iff.mpr fun h ↦ (hs₂ h).elim, filter_biUnion,
        biUnion_biUnion, insert_union, ← biUnion_union]
      exact congrArg (insert s) (biUnion_congr rfl fun w hw ↦ ih w hw)

/-- Expanding `B`-leaves of `truncPredClosure` under `predClosure` recovers `predClosure`. -/
theorem truncPredClosure_union_leaves (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B : Set α) [DecidablePred (· ∈ B)] (s : α) :
    truncPredClosure pred hwf B s ∪
        ((truncPredClosure pred hwf B s).filter (· ∈ B)).biUnion (predClosure pred hwf) =
      predClosure pred hwf s := by
  have h := truncPredClosure_union_biUnion_of_subset (pred := pred) (hwf := hwf)
    (Set.empty_subset B) s
  rwa [biUnion_congr rfl fun w _ ↦ truncPredClosure_empty pred hwf w, truncPredClosure_empty] at h
end TruncPredClosureOrder

/-! ### 2. Induced Derivation Digraphs, Depth, and Acyclicity -/

section DigraphAndDepth
variable {α : Type u}
/-- Directed graph on `α` with an arc `u → v` whenever `v ∈ pred u`. -/
def predDigraph (pred : α → Finset α) : Digraph α where Adj u v := v ∈ pred u

theorem predDigraph_def (pred : α → Finset α) :
    predDigraph pred = ⟨fun u v ↦ v ∈ pred u⟩ := by rfl

/-- Adjacency characterization for `Digraph.predDigraph`. -/
@[simp, grind =] theorem predDigraph_adj (pred : α → Finset α) (u v : α) :
    (predDigraph pred).Adj u v ↔ v ∈ pred u := by rw [predDigraph_def]

/-- Base-truncated directed graph on `α` with an arc `u → v` whenever `u ∉ B` and `v ∈ pred u`. -/
def baseRelDigraph (pred : α → Finset α) (B : Set α) : Digraph α where
  Adj u v := u ∉ B ∧ v ∈ pred u

theorem baseRelDigraph_def (pred : α → Finset α) (B : Set α) :
    baseRelDigraph pred B = ⟨fun u v ↦ u ∉ B ∧ v ∈ pred u⟩ := by rfl

/-- Adjacency characterization for `Digraph.baseRelDigraph`. -/
@[simp, grind =] theorem baseRelDigraph_adj (pred : α → Finset α) (B : Set α) (u v : α) :
    (baseRelDigraph pred B).Adj u v ↔ u ∉ B ∧ v ∈ pred u := by rw [baseRelDigraph_def]

/-- With empty base set `∅`, `baseRelDigraph` coincides with `predDigraph`. -/
@[simp] theorem baseRelDigraph_empty (pred : α → Finset α) :
    baseRelDigraph pred ∅ = predDigraph pred := by ext u v; simp

/-- Every base-truncated digraph is a spanning subdigraph of `predDigraph`. -/
theorem baseRelDigraph_le_predDigraph (pred : α → Finset α) (B : Set α) :
    baseRelDigraph pred B ≤ predDigraph pred := fun _ _ h ↦ h.2

/-- Base-truncated digraphs are antitone with respect to base inclusion `B₁ ⊆ B₂`. -/
theorem baseRelDigraph_anti {pred : α → Finset α} {B₁ B₂ : Set α} (hsub : B₁ ⊆ B₂) :
    baseRelDigraph pred B₂ ≤ baseRelDigraph pred B₁ := fun _ _ h ↦ ⟨fun h1 ↦ h.1 (hsub h1), h.2⟩

/-- Well-founded derivation depth of `s : α` relative to `B` (`0` on `B`, `1 + sup` off `B`). -/
def derivationDepth (pred : α → Finset α) (hwf : WellFounded fun v u : α ↦ v ∈ pred u)
    (B : Set α) [DecidablePred (· ∈ B)] (s : α) : ℕ :=
  WellFounded.fix hwf
    (fun x r ↦ if x ∈ B then 0 else 1 + (pred x).attach.sup fun v ↦ r v.1 v.2) s

private theorem derivationDepth_def (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B : Set α) [DecidablePred (· ∈ B)] :
    derivationDepth pred hwf B = WellFounded.fix hwf
      (fun x r ↦ if x ∈ B then 0 else 1 + (pred x).attach.sup fun v ↦ r v.1 v.2) := by rfl

section DepthLemmas
variable {pred : α → Finset α} {hwf : WellFounded fun v u : α ↦ v ∈ pred u}
/-- On any base vertex `s ∈ B`, `derivationDepth` is `0`. -/
@[simp] theorem derivationDepth_of_mem {B : Set α} [DecidablePred (· ∈ B)] {s : α} (hs : s ∈ B) :
    derivationDepth pred hwf B s = 0 := by rw [derivationDepth_def, WellFounded.fix_eq]; simp [hs]

/-- Outside `B`, `derivationDepth` equals `1 + (pred s).sup (derivationDepth pred hwf B)`. -/
theorem derivationDepth_of_notMem {B : Set α} [DecidablePred (· ∈ B)] {s : α} (hs : s ∉ B) :
    derivationDepth pred hwf B s = 1 + (pred s).sup (derivationDepth pred hwf B) := by
  nth_rw 1 [derivationDepth_def, WellFounded.fix_eq]; simp [hs, sup_attach]; rfl

/-- `derivationDepth` depends on the base set extensionally and not on `DecidablePred`. -/
theorem derivationDepth_congr_base {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hB : ∀ x, x ∈ B₁ ↔ x ∈ B₂) (s : α) :
    derivationDepth pred hwf B₁ s = derivationDepth pred hwf B₂ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs : s ∈ B₁
    · rw [derivationDepth_of_mem hs, derivationDepth_of_mem ((hB s).mp hs)]
    · rw [derivationDepth_of_notMem hs, derivationDepth_of_notMem fun h ↦ hs ((hB s).mpr h)]
      exact congrArg (1 + ·) (sup_congr rfl fun w hw ↦ ih w hw)

/-- Unconditional zero-depth characterization: `derivationDepth pred hwf B s = 0 ↔ s ∈ B`. -/
@[simp] theorem derivationDepth_eq_zero_iff {B : Set α} [DecidablePred (· ∈ B)] {s : α} :
    derivationDepth pred hwf B s = 0 ↔ s ∈ B := by
  by_cases hs : s ∈ B; · simp [hs]
  rw [derivationDepth_of_notMem hs]; simp [hs]

/-- Positivity characterization: `0 < derivationDepth pred hwf B s ↔ s ∉ B`. -/
theorem derivationDepth_pos_iff {B : Set α} [DecidablePred (· ∈ B)] {s : α} :
    0 < derivationDepth pred hwf B s ↔ s ∉ B := by
  rw [Nat.pos_iff_ne_zero, ne_eq, derivationDepth_eq_zero_iff]

/-- A non-base vertex with empty immediate predecessors has derivation depth `1`. -/
theorem derivationDepth_of_notMem_of_pred_eq_empty {B : Set α} [DecidablePred (· ∈ B)] {s : α}
    (hs : s ∉ B) (hpred : pred s = ∅) : derivationDepth pred hwf B s = 1 := by
  rw [derivationDepth_of_notMem hs, hpred, sup_empty]; rfl

/-- Every immediate predecessor of `s ∉ B` has strictly smaller derivation depth than `s`. -/
theorem derivationDepth_lt_of_notMem {B : Set α} [DecidablePred (· ∈ B)] {s v : α}
    (hs : s ∉ B) (hv : v ∈ pred s) :
    derivationDepth pred hwf B v < derivationDepth pred hwf B s := by
  rw [derivationDepth_of_notMem hs]; have := Finset.le_sup (f := derivationDepth pred hwf B) hv
  omega
end DepthLemmas

/-- `derivationDepth pred hwf B` is a depth function on `baseRelDigraph pred B`. -/
theorem isDepthFunction_baseRelDigraph (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B : Set α) [DecidablePred (· ∈ B)] :
    (baseRelDigraph pred B).IsDepthFunction (derivationDepth pred hwf B) :=
  fun _ _ huv ↦ derivationDepth_lt_of_notMem huv.1 huv.2

/-- Every base-truncated predecessor digraph `baseRelDigraph pred B` is acyclic. -/
theorem isAcyclic_baseRelDigraph (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B : Set α) :
    (baseRelDigraph pred B).IsAcyclic := by
  classical exact (isDepthFunction_baseRelDigraph pred hwf B).isAcyclic

/-- `derivationDepth pred hwf ∅` is a depth function on `predDigraph pred`. -/
theorem isDepthFunction_predDigraph (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) :
    (predDigraph pred).IsDepthFunction (derivationDepth pred hwf ∅) := by
  simpa only [baseRelDigraph_empty] using isDepthFunction_baseRelDigraph pred hwf ∅

/-- Every well-founded predecessor digraph `predDigraph pred` is acyclic. -/
theorem isAcyclic_predDigraph (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) : (predDigraph pred).IsAcyclic :=
  (isDepthFunction_predDigraph pred hwf).isAcyclic

section InducedSubdigraph
variable [DecidableEq α] (pred : α → Finset α) (hwf : WellFounded fun v u : α ↦ v ∈ pred u)
  (B : Set α) [DecidablePred (· ∈ B)]
/-- Membership in `truncPredClosure` coincides with reachability in `baseRelDigraph pred B`. -/
theorem mem_truncPredClosure_iff_reflTransGen (s v : α) :
    v ∈ truncPredClosure pred hwf B s ↔ ReflTransGen (baseRelDigraph pred B).Adj s v := by
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · induction s using hwf.induction with | h s ih =>
      by_cases hs : s ∈ B
      · rw [truncPredClosure_of_mem hs, mem_singleton] at hv; subst hv; exact .refl
      · rw [truncPredClosure_of_notMem hs, mem_insert, mem_biUnion] at hv
        rcases hv with rfl | ⟨w, hw, hvw⟩; · exact .refl
        exact .head ⟨hs, hw⟩ (ih w hw hvw)
  · induction h with
    | refl => exact mem_truncPredClosure_self pred hwf B s
    | tail _ hxy ih => exact mem_truncPredClosure_of_mem_of_notMem ih hxy.1 hxy.2

/-- Finite induced subdigraph of `baseRelDigraph pred B` on `truncPredClosure pred hwf B s`. -/
def truncSubdigraph (s : α) : Digraph (truncPredClosure pred hwf B s : Set α) :=
  (baseRelDigraph pred B).induce (truncPredClosure pred hwf B s : Set α)

theorem truncSubdigraph_def (s : α) : truncSubdigraph pred hwf B s =
    (baseRelDigraph pred B).induce (truncPredClosure pred hwf B s : Set α) := by rfl

/-- Adjacency characterization for `Digraph.truncSubdigraph`. -/
@[simp, grind =] theorem truncSubdigraph_adj (s : α)
    (u v : (truncPredClosure pred hwf B s : Set α)) :
    (truncSubdigraph pred hwf B s).Adj u v ↔ u.1 ∉ B ∧ v.1 ∈ pred u.1 := by
  rw [truncSubdigraph_def, induce_adj, baseRelDigraph_adj]

/-- Restriction of `derivationDepth` is a depth function on `truncSubdigraph`. -/
theorem isDepthFunction_truncSubdigraph (s : α) :
    (truncSubdigraph pred hwf B s).IsDepthFunction (fun v ↦ derivationDepth pred hwf B v.1) :=
  (isDepthFunction_baseRelDigraph pred hwf B).induce _

/-- Every finite induced subdigraph `truncSubdigraph pred hwf B s` is acyclic. -/
theorem isAcyclic_truncSubdigraph (s : α) : (truncSubdigraph pred hwf B s).IsAcyclic :=
  (isDepthFunction_truncSubdigraph pred hwf B s).isAcyclic
end InducedSubdigraph

/-- Every vertex in `truncPredClosure pred hwf B s` has derivation depth at most that of `s`. -/
theorem derivationDepth_le_of_mem_truncPredClosure [DecidableEq α] {pred : α → Finset α}
    {hwf : WellFounded fun v u : α ↦ v ∈ pred u} {B : Set α} [DecidablePred (· ∈ B)]
    {v s : α} (hv : v ∈ truncPredClosure pred hwf B s) :
    derivationDepth pred hwf B v ≤ derivationDepth pred hwf B s :=
  (isDepthFunction_baseRelDigraph pred hwf B).le_of_reflTransGen
    ((mem_truncPredClosure_iff_reflTransGen pred hwf B s v).mp hv)
end DigraphAndDepth

/-! ### 3. Monotonicity, Reconstruction Bound, Depth Strata, and Layer-Prefix Caching -/

private lemma sup_sub_const_nat {β : Type*} (t : Finset β) (f : β → ℕ) (k : ℕ) :
    t.sup (fun x ↦ f x - k) = t.sup f - k := by
  by_cases ht : t.Nonempty
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_eq_sup t ht f
    exact le_antisymm (Finset.sup_le fun x hx ↦ Nat.sub_le_sub_right (Finset.le_sup hx) k)
      (hx₀_eq ▸ Finset.le_sup (f := fun x ↦ f x - k) hx₀)
  · rw [not_nonempty_iff_eq_empty] at ht; subst ht; simp

section MonotonicityAndCaching
variable {α : Type u} {pred : α → Finset α} {hwf : WellFounded fun v u : α ↦ v ∈ pred u}
/-- Derivation depth is antitone in `B`: enlarging `B₁ ⊆ B₂` can only decrease depth. -/
theorem derivationDepth_antitone_base {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) (s : α) :
    derivationDepth pred hwf B₂ s ≤ derivationDepth pred hwf B₁ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [derivationDepth_of_mem hs₂]; exact Nat.zero_le _
    · rw [derivationDepth_of_notMem hs₂, derivationDepth_of_notMem fun h ↦ hs₂ (hsub h)]
      exact Nat.add_le_add_left (sup_mono_fun fun w hw ↦ ih w hw) 1

section WithDecidableEq
variable [DecidableEq α]
/-- If `B₁ ⊆ B₂` and all `B₂`-leaves of `truncPredClosure pred hwf B₂ s` lie in `B₁`, depth
agrees. -/
theorem derivationDepth_eq_of_disjoint_leaves {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) {s : α}
    (hleaves : ∀ v ∈ truncPredClosure pred hwf B₂ s, v ∈ B₂ → v ∈ B₁) :
    derivationDepth pred hwf B₂ s = derivationDepth pred hwf B₁ s := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [derivationDepth_of_mem hs₂,
        derivationDepth_of_mem (hleaves s (mem_truncPredClosure_self _ _ B₂ s) hs₂)]
    · rw [derivationDepth_of_notMem hs₂, derivationDepth_of_notMem fun h ↦ hs₂ (hsub h)]
      refine congrArg (1 + ·) (sup_congr rfl fun w hw ↦ ih w hw fun v hv ↦ ?_)
      rw [truncPredClosure_of_notMem hs₂] at hleaves
      exact hleaves v (mem_insert_of_mem (mem_biUnion.mpr ⟨w, hw, hv⟩))

/-- If `B₁ ⊆ B₂` and `B₂ \ B₁` is disjoint from `truncPredClosure pred hwf B₁ s`, depth agrees. -/
theorem derivationDepth_eq_of_disjoint_diff {B₁ B₂ : Set α} [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (hsub : B₁ ⊆ B₂) {s : α}
    (hdisj : Disjoint (truncPredClosure pred hwf B₁ s : Set α) (B₂ \ B₁)) :
    derivationDepth pred hwf B₂ s = derivationDepth pred hwf B₁ s := by
  refine derivationDepth_eq_of_disjoint_leaves hsub fun v hv hv₂ ↦ ?_; by_contra hv₁
  exact Set.disjoint_left.mp hdisj (mem_coe.mpr (truncPredClosure_anti_base hsub s hv)) ⟨hv₂, hv₁⟩

/-- Reconstruction depth shift: `B₁`-depth ≤ `B₂`-depth plus sup `B₁`-depth over `B₂`-leaves. -/
theorem derivationDepth_le_add_sup_diff (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B₁ B₂ : Set α)
    [DecidablePred (· ∈ B₁)] [DecidablePred (· ∈ B₂)] (s : α) :
    derivationDepth pred hwf B₁ s ≤ derivationDepth pred hwf B₂ s +
      ((truncPredClosure pred hwf B₂ s).filter (· ∈ B₂)).sup (derivationDepth pred hwf B₁) := by
  induction s using hwf.induction with | h s ih =>
    by_cases hs₂ : s ∈ B₂
    · rw [derivationDepth_of_mem hs₂, Nat.zero_add]
      exact Finset.le_sup (f := derivationDepth pred hwf B₁)
        (mem_filter.mpr ⟨mem_truncPredClosure_self _ _ B₂ s, hs₂⟩)
    · by_cases hs₁ : s ∈ B₁
      · rw [derivationDepth_of_mem hs₁]; exact Nat.zero_le _
      · rw [derivationDepth_of_notMem hs₁, derivationDepth_of_notMem hs₂, Nat.add_assoc]
        refine Nat.add_le_add_left (Finset.sup_le fun w hw ↦ (ih w hw).trans (Nat.add_le_add
          (Finset.le_sup (f := derivationDepth pred hwf B₂) hw) (Finset.sup_mono fun v hv ↦ ?_))) 1
        rw [mem_filter] at hv ⊢; rw [truncPredClosure_of_notMem hs₂]
        exact ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨w, hw, hv.1⟩), hv.2⟩

/-- The leaf supremum over `B₂` equals the leaf supremum over `B₂ \ B₁`. -/
theorem sup_leaves_eq_sup_sdiff (B₁ B₂ : Set α) [DecidablePred (· ∈ B₁)]
    [DecidablePred (· ∈ B₂)] (s : α) :
    ((truncPredClosure pred hwf B₂ s).filter (· ∈ B₂)).sup (derivationDepth pred hwf B₁) =
      ((truncPredClosure pred hwf B₂ s).filter fun v ↦ v ∈ B₂ ∧ v ∉ B₁).sup
        (derivationDepth pred hwf B₁) := by
  refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) (Finset.sup_mono fun v hv ↦ ?_)
  · rw [mem_filter] at hv
    by_cases hv₁ : v ∈ B₁; · rw [derivationDepth_of_mem hv₁]; exact Nat.zero_le _
    exact Finset.le_sup (f := derivationDepth pred hwf B₁) (mem_filter.mpr ⟨hv.1, hv.2, hv₁⟩)
  · rw [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩

section StrataAndCache
variable (pred : α → Finset α) (hwf : WellFounded fun v u : α ↦ v ∈ pred u)
  (B : Set α) [DecidablePred (· ∈ B)] (s : α)
/-- The `ℓ`-th depth stratum of `truncPredClosure pred hwf B s`. -/
def depthStratum (ℓ : ℕ) : Finset α :=
  (truncPredClosure pred hwf B s).filter fun v ↦ derivationDepth pred hwf B v = ℓ

theorem depthStratum_def (ℓ : ℕ) : depthStratum pred hwf B s ℓ =
    (truncPredClosure pred hwf B s).filter fun v ↦ derivationDepth pred hwf B v = ℓ := by rfl

/-- Depth stratum `0` equals the `B`-leaves of `truncPredClosure pred hwf B s`. -/
theorem depthStratum_zero_eq_filter_mem :
    depthStratum pred hwf B s 0 = (truncPredClosure pred hwf B s).filter (· ∈ B) := by
  ext v; simp [depthStratum_def]

/-- Every depth stratum is contained in `truncPredClosure pred hwf B s`. -/
theorem depthStratum_subset_truncPredClosure (ℓ : ℕ) :
    depthStratum pred hwf B s ℓ ⊆ truncPredClosure pred hwf B s := by
  rw [depthStratum_def]; exact filter_subset _ _

/-- Distinct depth levels define pairwise disjoint depth strata. -/
theorem depthStratum_disjoint {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (depthStratum pred hwf B s ℓ₁) (depthStratum pred hwf B s ℓ₂) := by
  rw [disjoint_left]; intro v hv₁ hv₂; rw [depthStratum_def, mem_filter] at hv₁ hv₂
  exact hne (hv₁.2.symm.trans hv₂.2)

/-- Layer-prefix cache up to level `ℓ₀`: vertices in `truncPredClosure` with `1 ≤ depth ≤ ℓ₀`. -/
def layerPrefixCache (ℓ₀ : ℕ) : Finset α := (truncPredClosure pred hwf B s).filter fun v ↦
  1 ≤ derivationDepth pred hwf B v ∧ derivationDepth pred hwf B v ≤ ℓ₀

theorem layerPrefixCache_def (ℓ₀ : ℕ) : layerPrefixCache pred hwf B s ℓ₀ =
    (truncPredClosure pred hwf B s).filter fun v ↦
      1 ≤ derivationDepth pred hwf B v ∧ derivationDepth pred hwf B v ≤ ℓ₀ := by rfl

/-- At prefix threshold `ℓ₀ = 0`, the layer-prefix cache is empty. -/
@[simp] theorem layerPrefixCache_zero : layerPrefixCache pred hwf B s 0 = ∅ := by
  ext v; rw [layerPrefixCache_def, mem_filter]
  simp only [notMem_empty, iff_false, not_and, not_le]; intro _ h1; omega

/-- The layer-prefix cache is contained in `truncPredClosure pred hwf B s`. -/
theorem layerPrefixCache_subset_truncPredClosure (ℓ₀ : ℕ) :
    layerPrefixCache pred hwf B s ℓ₀ ⊆ truncPredClosure pred hwf B s := by
  rw [layerPrefixCache_def]; exact filter_subset _ _

/-- The layer-prefix cache is the union of `depthStratum pred hwf B s ℓ` over `1 ≤ ℓ ≤ ℓ₀`. -/
theorem layerPrefixCache_eq_biUnion_depthStratum (ℓ₀ : ℕ) :
    layerPrefixCache pred hwf B s ℓ₀ = (Icc 1 ℓ₀).biUnion (depthStratum pred hwf B s) := by
  ext v; simp only [layerPrefixCache_def, depthStratum_def, mem_filter, mem_biUnion, mem_Icc]
  exact ⟨fun ⟨hv, h1, h2⟩ ↦ ⟨_, ⟨h1, h2⟩, hv, rfl⟩, fun ⟨_, ⟨h1, h2⟩, hv, rfl⟩ ↦ ⟨hv, h1, h2⟩⟩
end StrataAndCache

/-- Membership characterization for `Digraph.depthStratum`. -/
@[simp] theorem mem_depthStratum {B : Set α} [DecidablePred (· ∈ B)] {s : α} {ℓ : ℕ} {v : α} :
    v ∈ depthStratum pred hwf B s ℓ ↔
      v ∈ truncPredClosure pred hwf B s ∧ derivationDepth pred hwf B v = ℓ := by
  rw [depthStratum_def, mem_filter]

/-- Depth strata vanish above the derivation depth of the root `s`. -/
theorem depthStratum_eq_empty_of_gt {B : Set α} [DecidablePred (· ∈ B)] {s : α} {ℓ : ℕ}
    (hgt : derivationDepth pred hwf B s < ℓ) : depthStratum pred hwf B s ℓ = ∅ := by
  ext v; simp only [mem_depthStratum, notMem_empty, iff_false, not_and]
  intro hv _; have := derivationDepth_le_of_mem_truncPredClosure hv; omega

/-- Membership characterization for `Digraph.layerPrefixCache`. -/
@[simp] theorem mem_layerPrefixCache {B : Set α} [DecidablePred (· ∈ B)] {s : α} {ℓ₀ : ℕ}
    {v : α} : v ∈ layerPrefixCache pred hwf B s ℓ₀ ↔ v ∈ truncPredClosure pred hwf B s ∧
      1 ≤ derivationDepth pred hwf B v ∧ derivationDepth pred hwf B v ≤ ℓ₀ := by
  rw [layerPrefixCache_def, mem_filter]

/-- On `v ∈ truncPredClosure pred hwf B s`, caching `layerPrefixCache` reduces depth by `ℓ₀`. -/
theorem derivationDepth_union_layerPrefixCache_of_mem {B : Set α} [DecidablePred (· ∈ B)]
    (s : α) (ℓ₀ : ℕ) {v : α} (hv : v ∈ truncPredClosure pred hwf B s) :
    derivationDepth pred hwf (B ∪ (layerPrefixCache pred hwf B s ℓ₀ : Set α)) v =
      derivationDepth pred hwf B v - ℓ₀ := by
  induction v using hwf.induction with | h v ih =>
    by_cases hv_u : v ∈ B ∪ (layerPrefixCache pred hwf B s ℓ₀ : Set α)
    · rw [derivationDepth_of_mem hv_u]
      rcases hv_u with hvB | hvC; · rw [derivationDepth_of_mem hvB, Nat.zero_sub]
      exact (Nat.sub_eq_zero_of_le (mem_layerPrefixCache.mp (mem_coe.mp hvC)).2.2).symm
    · have hvB : v ∉ B := fun h ↦ hv_u (Or.inl h)
      have hv_gt : ℓ₀ < derivationDepth pred hwf B v := by
        by_contra! hle
        exact hv_u (Or.inr (mem_coe.mpr (mem_layerPrefixCache.mpr
          ⟨hv, derivationDepth_pos_iff.mpr hvB, hle⟩)))
      rw [derivationDepth_of_notMem hv_u, derivationDepth_of_notMem hvB, sup_congr rfl
        fun w hw ↦ ih w hw (mem_truncPredClosure_of_mem_of_notMem hv hvB hw), sup_sub_const_nat]
      rw [derivationDepth_of_notMem hvB] at hv_gt; omega

/-- Layer-prefix caching on depths `1 ≤ d ≤ ℓ₀` reduces depth of `s` from `d` to `d - ℓ₀`. -/
theorem derivationDepth_union_layerPrefixCache (pred : α → Finset α)
    (hwf : WellFounded fun v u : α ↦ v ∈ pred u) (B : Set α) [DecidablePred (· ∈ B)]
    (s : α) (ℓ₀ : ℕ) :
    derivationDepth pred hwf (B ∪ (layerPrefixCache pred hwf B s ℓ₀ : Set α)) s =
      derivationDepth pred hwf B s - ℓ₀ :=
  derivationDepth_union_layerPrefixCache_of_mem s ℓ₀ (mem_truncPredClosure_self pred hwf B s)
end WithDecidableEq
end MonotonicityAndCaching

/-! ### 4. Concrete Diamond DAG Witnesses on `Fin 4` -/

section Witnesses
/-- Diamond predecessor map on `Fin 4`: `0 ↦ {1, 2}`, `1 ↦ {3}`, `2 ↦ {3}`, `3 ↦ ∅`. -/
def diamondPred4 (u : Fin 4) : Finset (Fin 4) :=
  if u = 0 then {1, 2} else if u = 1 then {3} else if u = 2 then {3} else ∅

theorem diamondPred4_def (u : Fin 4) : diamondPred4 u =
    if u = 0 then {1, 2} else if u = 1 then {3} else if u = 2 then {3} else ∅ := by rfl

@[simp] theorem diamondPred4_zero : diamondPred4 0 = {1, 2} := by rw [diamondPred4_def]; decide

@[simp] theorem diamondPred4_one : diamondPred4 1 = {3} := by rw [diamondPred4_def]; decide

@[simp] theorem diamondPred4_two : diamondPred4 2 = {3} := by rw [diamondPred4_def]; decide

@[simp] theorem diamondPred4_three : diamondPred4 3 = ∅ := by rw [diamondPred4_def]; decide

/-- The diamond predecessor relation on `Fin 4` is well-founded. -/
theorem diamondPred4_wf : WellFounded fun v u : Fin 4 ↦ v ∈ diamondPred4 u := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun x : Fin 4 ↦ 3 - x.1)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro v u hvu; fin_cases u <;> fin_cases v <;> simp_all [InvImage, diamondPred4_def]

private lemma dp4_trunc_zero {B : Set (Fin 4)} [DecidablePred (· ∈ B)]
    (h0 : (0 : Fin 4) ∉ B) (h1 : (1 : Fin 4) ∉ B) (h2 : (2 : Fin 4) ∉ B) :
    truncPredClosure diamondPred4 diamondPred4_wf B 0 = {0, 1, 2, 3} := by
  have hc3 : truncPredClosure diamondPred4 diamondPred4_wf B 3 = {3} := by
    by_cases h3 : (3 : Fin 4) ∈ B; · exact truncPredClosure_of_mem h3
    rw [truncPredClosure_of_notMem h3, diamondPred4_three, biUnion_empty]; rfl
  rw [truncPredClosure_of_notMem h0, diamondPred4_zero, biUnion_insert, singleton_biUnion,
    truncPredClosure_of_notMem h1, diamondPred4_one, singleton_biUnion,
    truncPredClosure_of_notMem h2, diamondPred4_two, singleton_biUnion, hc3]
  ext x; fin_cases x <;> decide

/-- The full predecessor closure from `0` in `diamondPred4` covers all four vertices. -/
theorem predClosure_diamondPred4_zero :
    predClosure diamondPred4 diamondPred4_wf 0 = {0, 1, 2, 3} := by
  rw [← truncPredClosure_empty]; exact dp4_trunc_zero (by simp) (by simp) (by simp)

/-- The base-truncated diamond digraph with base `{3}` is acyclic. -/
theorem isAcyclic_baseRelDigraph_diamondPred4 :
    (baseRelDigraph diamondPred4 ({3} : Set (Fin 4))).IsAcyclic :=
  isAcyclic_baseRelDigraph diamondPred4 diamondPred4_wf ({3} : Set (Fin 4))

/-- Empty-base derivation depths on the `Fin 4` diamond DAG (`3 ↦ 1`, `1, 2 ↦ 2`, `0 ↦ 3`). -/
theorem derivationDepth_diamondPred4_empty :
    derivationDepth diamondPred4 diamondPred4_wf ∅ 3 = 1 ∧
      derivationDepth diamondPred4 diamondPred4_wf ∅ 1 = 2 ∧
      derivationDepth diamondPred4 diamondPred4_wf ∅ 2 = 2 ∧
      derivationDepth diamondPred4 diamondPred4_wf ∅ 0 = 3 := by
  have h3 := derivationDepth_of_notMem_of_pred_eq_empty (hwf := diamondPred4_wf)
    (Set.notMem_empty (3 : Fin 4)) diamondPred4_three
  have h1 : derivationDepth diamondPred4 diamondPred4_wf ∅ 1 = 2 := by
    rw [derivationDepth_of_notMem (Set.notMem_empty 1), diamondPred4_one, sup_singleton, h3]
  have h2 : derivationDepth diamondPred4 diamondPred4_wf ∅ 2 = 2 := by
    rw [derivationDepth_of_notMem (Set.notMem_empty 2), diamondPred4_two, sup_singleton, h3]
  exact ⟨h3, h1, h2, by rw [derivationDepth_of_notMem (Set.notMem_empty 0), diamondPred4_zero,
    sup_insert, sup_singleton, h1, h2]; decide⟩

/-- Exact derivation depths on the `Fin 4` diamond DAG with base `{3}`. -/
theorem derivationDepth_diamondPred4_singleton_three :
    derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 3 = 0 ∧
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 1 = 1 ∧
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 2 = 1 ∧
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 = 2 := by
  have h3 := derivationDepth_of_mem (pred := diamondPred4) (hwf := diamondPred4_wf)
    (Set.mem_singleton (3 : Fin 4))
  have h1 : derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 1 = 1 := by
    rw [derivationDepth_of_notMem (by decide), diamondPred4_one, sup_singleton, h3]
  have h2 : derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 2 = 1 := by
    rw [derivationDepth_of_notMem (by decide), diamondPred4_two, sup_singleton, h3]
  exact ⟨h3, h1, h2, by rw [derivationDepth_of_notMem (by decide), diamondPred4_zero,
    sup_insert, sup_singleton, h1, h2]; decide⟩

/-- At prefix threshold `ℓ₀ = 1` with base `{3}`, `layerPrefixCache` from `0` is `{1, 2}`. -/
theorem layerPrefixCache_diamondPred4_one :
    layerPrefixCache diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 1 = {1, 2} := by
  have hd := derivationDepth_diamondPred4_singleton_three
  ext v; rw [mem_layerPrefixCache, dp4_trunc_zero (by decide) (by decide) (by decide)]
  fin_cases v <;> simp [hd.2.1, hd.2.2.1, hd.2.2.2]

/-- Caching `{1, 2}` at `ℓ₀ = 1` reduces the derivation depth of `0` from `2` to `1`. -/
theorem derivationDepth_diamondPred4_layerPrefixCache_one :
    derivationDepth diamondPred4 diamondPred4_wf (({3} : Set (Fin 4)) ∪ (layerPrefixCache
      diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 1 : Set (Fin 4))) 0 = 1 := by
  rw [derivationDepth_union_layerPrefixCache, derivationDepth_diamondPred4_singleton_three.2.2.2]

/-- Strict base-insertion decrease: inserting `{1, 2}` into `{3}` drops depth of `0` to `1`. -/
theorem derivationDepth_diamondPred4_strict_base_insertion :
    derivationDepth diamondPred4 diamondPred4_wf ({1, 2, 3} : Set (Fin 4)) 0 <
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 := by
  rw [derivationDepth_of_notMem (by decide), diamondPred4_zero, sup_insert, sup_singleton,
    derivationDepth_of_mem (by decide : (1 : Fin 4) ∈ ({1, 2, 3} : Set _)),
    derivationDepth_of_mem (by decide : (2 : Fin 4) ∈ ({1, 2, 3} : Set _)),
    derivationDepth_diamondPred4_singleton_three.2.2.2]; decide

/-- Non-strict base insertion: inserting only `1` into `{3}` keeps depth `2` via `0 → 2 → 3`. -/
theorem derivationDepth_diamondPred4_nonstrict_base_insertion :
    derivationDepth diamondPred4 diamondPred4_wf ({1, 3} : Set (Fin 4)) 0 =
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 := by
  have h2 : derivationDepth diamondPred4 diamondPred4_wf ({1, 3} : Set (Fin 4)) 2 = 1 := by
    rw [derivationDepth_of_notMem (by decide), diamondPred4_two, sup_singleton,
      derivationDepth_of_mem (by decide : (3 : Fin 4) ∈ ({1, 3} : Set _))]
  rw [derivationDepth_of_notMem (by decide), diamondPred4_zero, sup_insert, sup_singleton,
    derivationDepth_of_mem (by decide : (1 : Fin 4) ∈ ({1, 3} : Set _)), h2,
    derivationDepth_diamondPred4_singleton_three.2.2.2]; decide

/-- Sharp equality witness for `derivationDepth_le_add_sup_diff` (`B₁ = ∅`, `B₂ = {3}`). -/
theorem derivationDepth_diamondPred4_add_sup_diff_eq :
    derivationDepth diamondPred4 diamondPred4_wf ∅ 0 =
      derivationDepth diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0 +
        ((truncPredClosure diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0).filter
          (· ∈ ({3} : Set (Fin 4)))).sup (derivationDepth diamondPred4 diamondPred4_wf ∅) := by
  have hfilt : (truncPredClosure diamondPred4 diamondPred4_wf ({3} : Set (Fin 4)) 0).filter
      (· ∈ ({3} : Set (Fin 4))) = {3} := by
    rw [dp4_trunc_zero (by decide) (by decide) (by decide)]; ext x; fin_cases x <;> decide
  rw [hfilt, sup_singleton, derivationDepth_diamondPred4_empty.2.2.2,
    derivationDepth_diamondPred4_singleton_three.2.2.2, derivationDepth_diamondPred4_empty.1]

/-- Strict inequality witness for `derivationDepth_le_add_sup_diff` (`B₁ = ∅`, `B₂ = {1, 3}`). -/
theorem derivationDepth_diamondPred4_add_sup_diff_lt :
    derivationDepth diamondPred4 diamondPred4_wf ∅ 0 <
      derivationDepth diamondPred4 diamondPred4_wf ({1, 3} : Set (Fin 4)) 0 +
        ((truncPredClosure diamondPred4 diamondPred4_wf ({1, 3} : Set (Fin 4)) 0).filter
          (· ∈ ({1, 3} : Set (Fin 4)))).sup (derivationDepth diamondPred4 diamondPred4_wf ∅) := by
  have h1 : (1 : Fin 4) ∈ (truncPredClosure diamondPred4 diamondPred4_wf ({1, 3} : Set (Fin 4))
      0).filter (· ∈ ({1, 3} : Set (Fin 4))) :=
    mem_filter.mpr ⟨mem_truncPredClosure_of_mem_of_notMem
      (mem_truncPredClosure_self diamondPred4 diamondPred4_wf _ 0) (by decide)
      (by rw [diamondPred4_zero]; decide), by decide⟩
  have := derivationDepth_diamondPred4_empty.2.1.symm.trans_le
    (Finset.le_sup (f := derivationDepth diamondPred4 diamondPred4_wf ∅) h1)
  rw [derivationDepth_diamondPred4_empty.2.2.2,
    derivationDepth_diamondPred4_nonstrict_base_insertion,
    derivationDepth_diamondPred4_singleton_three.2.2.2]; omega
end Witnesses

end Digraph
