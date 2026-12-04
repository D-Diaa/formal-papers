module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Descriptive.Tree

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring

/-!
# Infinite Full Trees, Branches, Moore Regularity, and Descriptive-Tree Bridges

This module develops foundational theory for infinite `D`-ary trees over an alphabet `α : Type u`,
together with a bridge to Mathlib's `Descriptive.tree`:

- **Infinite branches and finite prefixes (`Data.Branch`, `Data.Branch.prefix`,
  `Data.Branch.prepend`)**: infinite sequences `ℕ → Fin D` with initial segments
  `List.ofFn (fun i : Fin n ↦ π i)`, prefix-take, monotonicity, and finite-word prepending APIs.
- **Full trees, subtrees, and infinitely often occurring labels (`Data.FullTree`,
  `Data.FullTree.subtree`, `Data.FullTree.infOften`)**: total `List (Fin D) → α` trees, subtree
  shifts `u ↦ fun v ↦ t (u ++ v)`, and the set of labels visited infinitely often along a branch,
  including pigeonhole nonemptiness over finite alphabets
  (`Data.FullTree.infOften_nonempty_of_finite`).
- **Regular trees and Moore-machine equivalence (`Data.FullTree.IsRegular`,
  `Data.FullTree.isRegular_iff_exists_moore`)**: characterization of trees with finitely many
  distinct subtrees via finite-state Moore machines, plus an explicit non-vacuity separation witness
  on `Data.FullTree 2 Bool` (`Data.FullTree.exists_regular_and_not_regular`).
- **Descriptive-tree domain bridge (`Descriptive.Tree.IsSiblingClosed`,
  `Descriptive.Tree.IsTotal`, `Data.InfiniteTree`)**: total and sibling-closed
  `Descriptive.tree (Fin D)` domains, labeled infinite trees `Data.InfiniteTree D α`, embeddings
  from `Data.FullTree`, and branch existence.

## Main declarations

- `Data.Branch`, `Data.Branch.prefix`, `Data.Branch.prepend`: infinite `D`-ary branches, prefixes,
  and prepending.
- `Data.FullTree`, `Data.FullTree.subtree`, `Data.FullTree.infOften`,
  `Data.FullTree.infOften_nonempty_of_finite`: full `D`-ary trees, subtrees, and infinitely often
  occurring branch labels.
- `Data.FullTree.IsRegular`, `Data.FullTree.isRegular_iff_exists_moore`,
  `Data.FullTree.exists_regular_and_not_regular`: regular infinite trees, Moore-machine
  equivalence, and regular/non-regular separation witness.
- `Descriptive.Tree.IsSiblingClosed`, `Descriptive.Tree.IsTotal`, `Data.InfiniteTree`,
  `Data.InfiniteTree.ofFullTree`, `Data.InfiniteTree.IsBranch`, `Data.InfiniteTree.exists_isBranch`:
  `Descriptive.tree` domain conditions and labeled infinite trees.
-/

public section

universe u v

namespace Data

/-! ### Branches and Initial Prefixes -/

/-- An infinite branch in a `D`-branching tree, represented as a sequence `ℕ → Fin D`. -/
abbrev Branch (D : ℕ) : Type := ℕ → Fin D

namespace Branch

/-- The finite initial prefix of length `n` along a branch `π : Branch D`. -/
def «prefix» {D : ℕ} (π : Branch D) (n : ℕ) : List (Fin D) :=
  List.ofFn (fun i : Fin n ↦ π i)

/-- Definitional unfolding of `Branch.prefix`. -/
lemma prefix_def {D : ℕ} (π : Branch D) (n : ℕ) :
    π.prefix n = List.ofFn (fun i : Fin n ↦ π i) := by rfl

@[simp, grind =]
theorem prefix_zero {D : ℕ} (π : Branch D) : π.prefix 0 = [] := by simp [prefix_def]

@[simp, grind =]
theorem prefix_succ {D : ℕ} (π : Branch D) (n : ℕ) :
    π.prefix (n + 1) = π.prefix n ++ [π n] := by
  rw [prefix_def, List.ofFn_succ', List.concat_eq_append, prefix_def]
  rfl

@[simp, grind =]
theorem length_prefix {D : ℕ} (π : Branch D) (n : ℕ) : (π.prefix n).length = n := by
  simp [prefix_def]

@[simp, grind =]
theorem prefix_getElem {D : ℕ} (π : Branch D) (n i : ℕ) (hi : i < (π.prefix n).length) :
    (π.prefix n)[i] = π i := by simp [prefix_def]

@[simp, grind =]
theorem prefix_take {D : ℕ} (π : Branch D) (m n : ℕ) :
    (π.prefix m).take n = π.prefix (min n m) := by
  apply List.ext_getElem <;> simp

/-- The length-1 prefix of `π` is `[π 0]`. -/
theorem prefix_one {D : ℕ} (π : Branch D) : π.prefix 1 = [π 0] := by simp [prefix_def]

/-- Initial prefixes of a branch are ordered by `List.IsPrefix` under `m ≤ n`. -/
theorem prefix_isPrefix_of_le {D : ℕ} (π : Branch D) {m n : ℕ} (hmn : m ≤ n) :
    π.prefix m <+: π.prefix n := by
  simpa [Nat.min_eq_left hmn] using List.take_prefix m (π.prefix n)

/-- Coordinatewise characterization of `π.prefix u.length = u`. -/
theorem prefix_eq_iff {D : ℕ} {π : Branch D} {u : List (Fin D)} :
    π.prefix u.length = u ↔ ∀ i (hi : i < u.length), π i = u[i] := by
  simp [List.ext_getElem_iff]

/-- Two branches with identical finite prefixes at every length are equal. -/
theorem ext_of_prefix {D : ℕ} {π₁ π₂ : Branch D} (h : ∀ n : ℕ, π₁.prefix n = π₂.prefix n) :
    π₁ = π₂ := by
  funext n
  have h' := congrArg (fun l : List (Fin D) ↦ l[n]?) (h (n + 1))
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h'
  simpa using h'

/-- Prepend a finite node `u : List (Fin D)` before an infinite branch `π : Branch D`. -/
def prepend {D : ℕ} (u : List (Fin D)) (π : Branch D) : Branch D :=
  fun n ↦ if h : n < u.length then u[n] else π (n - u.length)

/-- Definitional unfolding of `Branch.prepend`. -/
lemma prepend_def {D : ℕ} (u : List (Fin D)) (π : Branch D) :
    prepend u π = fun n ↦ if h : n < u.length then u[n] else π (n - u.length) := by rfl

@[simp, grind =]
theorem prepend_apply_of_lt {D : ℕ} (u : List (Fin D)) (π : Branch D) {n : ℕ}
    (hn : n < u.length) : prepend u π n = u[n] := by
  rw [prepend_def]; dsimp only; split_ifs; rfl

@[simp, grind =]
theorem prepend_apply_of_le {D : ℕ} (u : List (Fin D)) (π : Branch D) {n : ℕ}
    (hn : u.length ≤ n) : prepend u π n = π (n - u.length) := by
  rw [prepend_def]; dsimp only; split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hn)
  · rfl

@[simp, grind =]
theorem prepend_nil {D : ℕ} (π : Branch D) : prepend [] π = π := by ext n; simp

@[simp, grind =]
theorem prefix_prepend_length {D : ℕ} (u : List (Fin D)) (π : Branch D) :
    (prepend u π).prefix u.length = u := by
  rw [prefix_eq_iff]
  intro i hi
  exact prepend_apply_of_lt u π hi

@[simp, grind =]
theorem prefix_prepend_add {D : ℕ} (u : List (Fin D)) (π : Branch D) (n : ℕ) :
    (prepend u π).prefix (u.length + n) = u ++ π.prefix n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [prefix_getElem]
  rcases lt_or_ge i u.length with hiu | hiu
  · rw [prepend_apply_of_lt u π hiu, List.getElem_append_left hiu]
  · rw [prepend_apply_of_le u π hiu, List.getElem_append_right hiu, prefix_getElem]

end Branch

/-! ### Full Infinite Trees, Subtrees, and Infinitely Often Labels -/

/-- A full `D`-ary infinite tree with node labels in `α`, represented as a total function
`List (Fin D) → α`. -/
abbrev FullTree (D : ℕ) (α : Type u) : Type u := List (Fin D) → α

namespace FullTree

section SubtreeAndInfOften

variable {D : ℕ} {α : Type u}

/-- The subtree of `t : FullTree D α` rooted at node `u : List (Fin D)`. -/
def subtree (t : FullTree D α) (u : List (Fin D)) : FullTree D α := fun v ↦ t (u ++ v)

/-- Definitional unfolding of `FullTree.subtree`. -/
lemma subtree_def (t : FullTree D α) (u : List (Fin D)) :
    t.subtree u = fun v ↦ t (u ++ v) := by rfl

@[simp, grind =]
theorem subtree_apply (t : FullTree D α) (u v : List (Fin D)) :
    t.subtree u v = t (u ++ v) := by rfl

@[simp, grind =]
theorem subtree_nil (t : FullTree D α) : t.subtree [] = t := by ext v; simp

@[simp, grind =]
theorem subtree_append (t : FullTree D α) (u v : List (Fin D)) :
    (t.subtree u).subtree v = t.subtree (u ++ v) := by ext w; simp [List.append_assoc]

/-- The set of labels appearing infinitely often along branch `π` in `t`. -/
def infOften (t : FullTree D α) (π : Branch D) : Set α :=
  {a : α | ∀ N : ℕ, ∃ n ≥ N, t (Branch.prefix π n) = a}

/-- Definitional unfolding of `FullTree.infOften`. -/
lemma infOften_def (t : FullTree D α) (π : Branch D) :
    t.infOften π = {a : α | ∀ N : ℕ, ∃ n ≥ N, t (Branch.prefix π n) = a} := by rfl

@[simp, grind =]
theorem mem_infOften_iff (t : FullTree D α) (π : Branch D) (a : α) :
    a ∈ t.infOften π ↔ ∀ N : ℕ, ∃ n ≥ N, t (π.prefix n) = a := by rfl

/-- Filter characterization of `FullTree.infOften` via `Filter.atTop`. -/
theorem mem_infOften_iff_frequently (t : FullTree D α) (π : Branch D) (a : α) :
    a ∈ t.infOften π ↔ ∃ᶠ n in Filter.atTop, t (π.prefix n) = a := by
  rw [mem_infOften_iff, Filter.frequently_atTop]

/-- Every label occurring infinitely often along `π` lies in `Set.range t`. -/
theorem infOften_subset_range (t : FullTree D α) (π : Branch D) :
    t.infOften π ⊆ Set.range t := fun a ha ↦ by
  obtain ⟨n, _, rfl⟩ := (mem_infOften_iff t π a).mp ha 0
  exact ⟨π.prefix n, rfl⟩

/-- Pigeonhole theorem for finite label alphabets: along any branch `π : Branch D`, at least one
label occurs infinitely often. -/
theorem infOften_nonempty_of_finite [Finite α] (t : FullTree D α) (π : Branch D) :
    (t.infOften π).Nonempty := by
  let f : ℕ → α := fun n ↦ t (π.prefix n)
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  refine ⟨a, (mem_infOften_iff t π a).mpr fun N ↦ ?_⟩
  by_contra hnot
  have hsub : f ⁻¹' {a} ⊆ {n : ℕ | n < N} := fun n hn ↦ by
    by_contra hle
    exact hnot ⟨n, Nat.le_of_not_lt hle, hn⟩
  exact Set.infinite_coe_iff.mp ha ((Set.finite_lt_nat N).subset hsub)

/-- Along any branch, the infinitely often set of a constant tree is `{a}`. -/
theorem infOften_const (a : α) (π : Branch D) :
    infOften (fun _ : List (Fin D) ↦ a) π = {a} := by
  ext b
  simp only [mem_infOften_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h N ↦ ⟨N, le_rfl, h.symm⟩⟩
  obtain ⟨n, _, hn⟩ := h 0
  exact hn.symm

/-- Shifting a tree to `t.subtree u` corresponds to prepending `u` to the branch in
`FullTree.infOften`. -/
@[simp, grind =]
theorem infOften_subtree (t : FullTree D α) (u : List (Fin D)) (π : Branch D) :
    (t.subtree u).infOften π = t.infOften (Branch.prepend u π) := by
  ext a
  simp only [mem_infOften_iff, subtree_apply]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨n, hn, ha⟩ := h N
    refine ⟨u.length + n, Nat.le_trans hn (Nat.le_add_left n u.length), ?_⟩
    simpa [Branch.prefix_prepend_add] using ha
  · obtain ⟨m, hm, ha⟩ := h (u.length + N)
    refine ⟨m - u.length, by omega, ?_⟩
    have hadd : u.length + (m - u.length) = m := Nat.add_sub_of_le (by omega)
    rw [← Branch.prefix_prepend_add, hadd]
    exact ha

end SubtreeAndInfOften

/-! ### Regular Trees and Moore-Machine Equivalence -/

section Regularity

variable {D : ℕ} {α : Type u} {β : Type v}

/-- A full `D`-ary tree `t : FullTree D α` is **regular** if it has only finitely many distinct
subtrees `t.subtree u`. -/
def IsRegular (t : FullTree D α) : Prop := (Set.range t.subtree).Finite

/-- Definitional unfolding of `FullTree.IsRegular`. -/
lemma isRegular_def (t : FullTree D α) :
    t.IsRegular = (Set.range t.subtree).Finite := by rfl

@[simp, grind =]
theorem isRegular_iff (t : FullTree D α) :
    t.IsRegular ↔ (Set.range t.subtree).Finite := by rfl

/-- Every constant full tree is regular. -/
theorem isRegular_const (a : α) : IsRegular (fun _ : List (Fin D) ↦ a) := by
  have hsub : Set.range (subtree (D := D) (α := α) (fun _ ↦ a)) ⊆
      {fun _ : List (Fin D) ↦ a} := by
    rintro _ ⟨u, rfl⟩
    simp [subtree_def]
  exact (Set.finite_singleton _).subset hsub

/-- Every subtree of a regular tree is regular. -/
theorem IsRegular.subtree {t : FullTree D α} (ht : t.IsRegular) (u : List (Fin D)) :
    (t.subtree u).IsRegular := by
  have hsub : Set.range (t.subtree u).subtree ⊆ Set.range t.subtree := by
    rintro _ ⟨v, rfl⟩
    exact ⟨u ++ v, (subtree_append t u v).symm⟩
  exact ht.subset hsub

/-- Post-composing a regular tree with a function `f : α → β` preserves regularity. -/
theorem IsRegular.comp {t : FullTree D α} (ht : t.IsRegular) (f : α → β) :
    IsRegular (fun u ↦ f (t u)) := by
  have hsub : Set.range (FullTree.subtree (D := D) (α := β) (fun u ↦ f (t u))) ⊆
      (fun s : FullTree D α ↦ fun v ↦ f (s v)) '' Set.range t.subtree := by
    rintro _ ⟨u, rfl⟩
    exact ⟨t.subtree u, ⟨u, rfl⟩, rfl⟩
  exact (ht.image _).subset hsub

private lemma foldl_subtree_step {D : ℕ} {α : Type u} {n : ℕ} {t : FullTree D α}
    (e : Set.range t.subtree ≃ Fin n)
    (step : Fin n → Fin D → Fin n)
    (hstep : ∀ q a, step q a = e ⟨(e.symm q).1.subtree [a], by
      obtain ⟨u, hu⟩ := (e.symm q).2
      exact ⟨u ++ [a], by rw [← hu, subtree_append]⟩⟩) :
    ∀ (w u : List (Fin D)),
      w.foldl step (e ⟨t.subtree u, ⟨u, rfl⟩⟩) = e ⟨t.subtree (u ++ w), ⟨u ++ w, rfl⟩⟩ := by
  intro w
  induction w with
  | nil => intro u; simp
  | cons a ws ih =>
    intro u
    simp only [List.foldl_cons]
    have hnext : step (e ⟨t.subtree u, ⟨u, rfl⟩⟩) a =
        e ⟨t.subtree (u ++ [a]), ⟨u ++ [a], rfl⟩⟩ := by
      rw [hstep]
      congr 1
      ext v
      simp [e.symm_apply_apply]
    rw [hnext, ih (u ++ [a])]
    simp [List.append_assoc]

/-- **Moore-machine characterization of regular full trees**: a tree `t : FullTree D α` is regular
if and only if it is computed by a finite-state Moore machine `(Q, q₀, step, out)` running along
tree positions `u : List (Fin D)`. -/
theorem isRegular_iff_exists_moore (t : FullTree D α) :
    t.IsRegular ↔
      ∃ (Q : Type) (_ : Finite Q) (q₀ : Q) (step : Q → Fin D → Q) (out : Q → α),
        ∀ u, t u = out (u.foldl step q₀) := by
  constructor
  · intro ht
    have hfin : Finite (Set.range t.subtree) := ht.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range t.subtree)
    let q₀ : Fin n := e ⟨t.subtree [], ⟨[], rfl⟩⟩
    let step : Fin n → Fin D → Fin n := fun q a ↦
      e ⟨(e.symm q).1.subtree [a], by
        obtain ⟨u, hu⟩ := (e.symm q).2
        exact ⟨u ++ [a], by rw [← hu, subtree_append]⟩⟩
    let out : Fin n → α := fun q ↦ (e.symm q).1 []
    refine ⟨Fin n, inferInstance, q₀, step, out, fun u ↦ ?_⟩
    have hfold := foldl_subtree_step e step (fun _ _ ↦ rfl) u []
    simp only [List.nil_append] at hfold
    change t u = out (u.foldl step q₀)
    rw [hfold]
    simp [out, e.symm_apply_apply]
  · rintro ⟨Q, _, q₀, step, out, h⟩
    let Φ : Q → FullTree D α := fun q v ↦ out (v.foldl step q)
    have hsub : Set.range t.subtree ⊆ Set.range Φ := by
      rintro _ ⟨u, rfl⟩
      refine ⟨u.foldl step q₀, ?_⟩
      ext v
      simp only [subtree_apply, Φ, h (u ++ v), List.foldl_append]
    exact (Set.finite_range Φ).subset hsub

private def squareLengthTree : FullTree 2 Bool :=
  fun u ↦ decide (∃ m ≤ u.length, u.length = m * m)

private lemma squareLengthTree_subtree_ne_of_lt {n m : ℕ} (hlt : n < m) :
    squareLengthTree.subtree (List.replicate (n * n) 0) ≠
      squareLengthTree.subtree (List.replicate (m * m) 0) := by
  intro hsubeq
  let u₁ : List (Fin 2) := List.replicate (n * n) 0
  let u₂ : List (Fin 2) := List.replicate (m * m) 0
  let v : List (Fin 2) := List.replicate (2 * n + 1) 0
  have hlen1 : (u₁ ++ v).length = (n + 1) * (n + 1) := by
    simp only [u₁, v, List.length_append, List.length_replicate]; ring
  have htrue : squareLengthTree.subtree u₁ v = true := by
    simp only [subtree_apply, squareLengthTree, hlen1, decide_eq_true_eq]
    exact ⟨n + 1, Nat.le_mul_self (n + 1), rfl⟩
  have hlen2 : (u₂ ++ v).length = m * m + (2 * n + 1) := by simp [u₂, v]
  have hfalse : squareLengthTree.subtree u₂ v = false := by
    simp only [subtree_apply, squareLengthTree, hlen2, decide_eq_false_iff_not, not_exists,
      not_and]
    intro k _ hk
    rcases le_or_gt k m with hkm | hmk
    · have hk_sq : k * k ≤ m * m := Nat.mul_le_mul hkm hkm
      omega
    · have hk_sq : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hmk hmk
      have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      omega
  have hcontra : (true : Bool) = false := by rw [← htrue, hsubeq, hfalse]
  cases hcontra

private lemma not_isRegular_squareLengthTree : ¬ squareLengthTree.IsRegular := by
  intro hreg
  let f : ℕ → Set.range squareLengthTree.subtree :=
    fun n ↦ ⟨squareLengthTree.subtree (List.replicate (n * n) 0),
      ⟨List.replicate (n * n) 0, rfl⟩⟩
  have hfin : Finite (Set.range squareLengthTree.subtree) := hreg.to_subtype
  obtain ⟨n, m, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hsubeq : squareLengthTree.subtree (List.replicate (n * n) 0) =
      squareLengthTree.subtree (List.replicate (m * m) 0) := congrArg Subtype.val heq
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact squareLengthTree_subtree_ne_of_lt hlt hsubeq
  · exact hne rfl
  · exact squareLengthTree_subtree_ne_of_lt hgt hsubeq.symm

/-- Non-vacuity and separation witness: there exist both a regular and a non-regular full binary
tree with `Bool` labels. -/
theorem exists_regular_and_not_regular :
    ∃ (t₁ t₂ : FullTree 2 Bool), t₁.IsRegular ∧ ¬ t₂.IsRegular :=
  ⟨fun _ ↦ true, squareLengthTree, isRegular_const true, not_isRegular_squareLengthTree⟩

end Regularity

end FullTree

end Data

/-! ### Descriptive-Tree Bridge and Infinite Labeled Trees -/

namespace Descriptive.Tree

section DomainPredicates

variable {D : ℕ}

/-- A descriptive tree `T : Descriptive.tree (Fin D)` is **sibling-closed** if whenever a child
`u ++ [i]` belongs to `T` and `j ≤ i`, then `u ++ [j]` also belongs to `T`. -/
def IsSiblingClosed (T : Descriptive.tree (Fin D)) : Prop :=
  ∀ u : List (Fin D), ∀ i j : Fin D, u ++ [i] ∈ T → j ≤ i → u ++ [j] ∈ T

/-- Definitional unfolding of `Descriptive.Tree.IsSiblingClosed`. -/
lemma isSiblingClosed_def (T : Descriptive.tree (Fin D)) :
    IsSiblingClosed T =
      (∀ u : List (Fin D), ∀ i j : Fin D, u ++ [i] ∈ T → j ≤ i → u ++ [j] ∈ T) := by rfl

@[simp, grind =]
theorem isSiblingClosed_iff (T : Descriptive.tree (Fin D)) :
    IsSiblingClosed T ↔
      ∀ u : List (Fin D), ∀ i j : Fin D, u ++ [i] ∈ T → j ≤ i → u ++ [j] ∈ T := by rfl

/-- The full descriptive tree `⊤` is sibling-closed. -/
theorem isSiblingClosed_top : IsSiblingClosed (⊤ : Descriptive.tree (Fin D)) := by
  intro _ _ _ _ _; simp

/-- The empty descriptive tree `⊥` is vacuously sibling-closed. -/
theorem isSiblingClosed_bot : IsSiblingClosed (⊥ : Descriptive.tree (Fin D)) := by
  intro u i j hui _; simp at hui

/-- Sibling-closedness is preserved by restricting to `Descriptive.Tree.subAt T x`. -/
theorem IsSiblingClosed.subAt {T : Descriptive.tree (Fin D)} (hT : IsSiblingClosed T)
    (x : List (Fin D)) : IsSiblingClosed (subAt T x) := by
  intro u i j hui hji
  simp only [mem_subAt, ← List.append_assoc] at hui ⊢
  exact hT (x ++ u) i j hui hji

/-- A descriptive tree `T : Descriptive.tree (Fin D)` is **total** (infinite / pruned with
nonempty root) if `[] ∈ T` and every `u ∈ T` has at least one extension `u ++ [i] ∈ T`. -/
def IsTotal (T : Descriptive.tree (Fin D)) : Prop :=
  [] ∈ T ∧ ∀ u ∈ T, ∃ i : Fin D, u ++ [i] ∈ T

/-- Definitional unfolding of `Descriptive.Tree.IsTotal`. -/
lemma isTotal_def (T : Descriptive.tree (Fin D)) :
    IsTotal T = ([] ∈ T ∧ ∀ u ∈ T, ∃ i : Fin D, u ++ [i] ∈ T) := by rfl

@[simp, grind =]
theorem isTotal_iff (T : Descriptive.tree (Fin D)) :
    IsTotal T ↔ [] ∈ T ∧ ∀ u ∈ T, ∃ i : Fin D, u ++ [i] ∈ T := by rfl

/-- When `0 < D`, the full descriptive tree `⊤` is total. -/
theorem isTotal_top (hD : 0 < D) : IsTotal (⊤ : Descriptive.tree (Fin D)) :=
  ⟨by simp, fun _ _ ↦ ⟨⟨0, hD⟩, by simp⟩⟩

/-- The empty descriptive tree `⊥` is never total. -/
theorem not_isTotal_bot : ¬ IsTotal (⊥ : Descriptive.tree (Fin D)) := by
  intro h; simpa using h.1

/-- Totality is preserved by restricting `T` to any valid node `x ∈ T` via `subAt`. -/
theorem IsTotal.subAt {T : Descriptive.tree (Fin D)} (hT : IsTotal T) {x : List (Fin D)}
    (hx : x ∈ T) : IsTotal (subAt T x) := by
  refine ⟨by simpa using hx, fun u hu ↦ ?_⟩
  simp only [mem_subAt] at hu
  obtain ⟨i, hi⟩ := hT.2 (x ++ u) hu
  exact ⟨i, by simpa [List.append_assoc] using hi⟩

private noncomputable def totalNodeSeq {D : ℕ} {T : Descriptive.tree (Fin D)} (hT : IsTotal T) :
    ℕ → T
  | 0 => ⟨[], hT.1⟩
  | n + 1 =>
    let cur := totalNodeSeq hT n
    ⟨cur.1 ++ [(hT.2 cur.1 cur.2).choose], (hT.2 cur.1 cur.2).choose_spec⟩

/-- Every total descriptive tree `T : Descriptive.tree (Fin D)` contains at least one infinite
branch `π : Data.Branch D`. -/
theorem IsTotal.exists_branch {T : Descriptive.tree (Fin D)} (hT : IsTotal T) :
    ∃ π : Data.Branch D, ∀ n : ℕ, π.prefix n ∈ T := by
  let π : Data.Branch D := fun n ↦ (hT.2 (totalNodeSeq hT n).1 (totalNodeSeq hT n).2).choose
  refine ⟨π, fun n ↦ ?_⟩
  have hval : ∀ k : ℕ, (totalNodeSeq hT k).1 = π.prefix k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (totalNodeSeq hT k).1 ++ [π k] = π.prefix (k + 1)
      rw [ih, Data.Branch.prefix_succ]
  rw [← hval n]
  exact (totalNodeSeq hT n).2

end DomainPredicates

end Descriptive.Tree

namespace Data

/-- An infinite labeled `D`-ary tree whose domain is a total, sibling-closed descriptive tree
`dom : Descriptive.tree (Fin D)` and whose node labels are given by `label : List (Fin D) → α`. -/
@[ext]
structure InfiniteTree (D : ℕ) (α : Type u) where
  /-- Underlying prefix-closed domain tree in `Descriptive.tree (Fin D)`. -/
  dom : Descriptive.tree (Fin D)
  /-- Root nonemptiness and extendability of every node in `dom`. -/
  total : Descriptive.Tree.IsTotal dom
  /-- Leftward closure among sibling indices in `dom`. -/
  siblingClosed : Descriptive.Tree.IsSiblingClosed dom
  /-- Node labeling function on finite positions `List (Fin D)`. -/
  label : List (Fin D) → α

namespace InfiniteTree

variable {D : ℕ} {α : Type u}

/-- Domain projection of `InfiniteTree.mk`. -/
theorem dom_mk (dom : Descriptive.tree (Fin D)) (ht : Descriptive.Tree.IsTotal dom)
    (hs : Descriptive.Tree.IsSiblingClosed dom) (label : List (Fin D) → α) :
    (InfiniteTree.mk dom ht hs label).dom = dom := rfl

/-- Label projection of `InfiniteTree.mk`. -/
theorem label_mk (dom : Descriptive.tree (Fin D)) (ht : Descriptive.Tree.IsTotal dom)
    (hs : Descriptive.Tree.IsSiblingClosed dom) (label : List (Fin D) → α) :
    (InfiniteTree.mk dom ht hs label).label = label := rfl

/-- Constructor eta expansion for `InfiniteTree`. -/
theorem mk_eta (T : InfiniteTree D α) :
    InfiniteTree.mk T.dom T.total T.siblingClosed T.label = T := rfl

/-- Embed a full `D`-ary tree `t : FullTree D α` into `InfiniteTree D α` over domain `⊤`, given
`0 < D`. -/
def ofFullTree (hD : 0 < D) (t : FullTree D α) : InfiniteTree D α where
  dom := ⊤
  total := Descriptive.Tree.isTotal_top hD
  siblingClosed := Descriptive.Tree.isSiblingClosed_top
  label := t

/-- Definitional unfolding of `InfiniteTree.ofFullTree`. -/
lemma ofFullTree_def (hD : 0 < D) (t : FullTree D α) :
    ofFullTree hD t =
      { dom := ⊤
        total := Descriptive.Tree.isTotal_top hD
        siblingClosed := Descriptive.Tree.isSiblingClosed_top
        label := t } := by rfl

@[simp, grind =]
theorem dom_ofFullTree (hD : 0 < D) (t : FullTree D α) : (ofFullTree hD t).dom = ⊤ := by rfl

@[simp, grind =]
theorem label_ofFullTree (hD : 0 < D) (t : FullTree D α) : (ofFullTree hD t).label = t := by rfl

/-- Predicate stating that an infinite sequence `π : Branch D` is a valid branch of `T`, i.e.,
every finite prefix `π.prefix n` lies in `T.dom`. -/
def IsBranch (T : InfiniteTree D α) (π : Branch D) : Prop := ∀ n : ℕ, π.prefix n ∈ T.dom

/-- Definitional unfolding of `InfiniteTree.IsBranch`. -/
lemma isBranch_def (T : InfiniteTree D α) (π : Branch D) :
    T.IsBranch π = (∀ n : ℕ, π.prefix n ∈ T.dom) := by rfl

@[simp, grind =]
theorem isBranch_iff (T : InfiniteTree D α) (π : Branch D) :
    T.IsBranch π ↔ ∀ n : ℕ, π.prefix n ∈ T.dom := by rfl

/-- Every `π : Branch D` is a valid branch of `InfiniteTree.ofFullTree hD t`. -/
theorem isBranch_ofFullTree (hD : 0 < D) (t : FullTree D α) (π : Branch D) :
    (ofFullTree hD t).IsBranch π := by simp

/-- Every `T : InfiniteTree D α` admits at least one infinite branch. -/
theorem exists_isBranch (T : InfiniteTree D α) : ∃ π : Branch D, T.IsBranch π :=
  T.total.exists_branch

/-- The subtree of `T : InfiniteTree D α` rooted at a valid node `u ∈ T.dom`. -/
def subtree (T : InfiniteTree D α) {u : List (Fin D)} (hu : u ∈ T.dom) : InfiniteTree D α where
  dom := Descriptive.Tree.subAt T.dom u
  total := T.total.subAt hu
  siblingClosed := T.siblingClosed.subAt u
  label := fun v ↦ T.label (u ++ v)

/-- Definitional unfolding of `InfiniteTree.subtree`. -/
lemma subtree_def (T : InfiniteTree D α) {u : List (Fin D)} (hu : u ∈ T.dom) :
    T.subtree hu =
      { dom := Descriptive.Tree.subAt T.dom u
        total := T.total.subAt hu
        siblingClosed := T.siblingClosed.subAt u
        label := fun v ↦ T.label (u ++ v) } := by rfl

@[simp, grind =]
theorem dom_subtree (T : InfiniteTree D α) {u : List (Fin D)} (hu : u ∈ T.dom) :
    (T.subtree hu).dom = Descriptive.Tree.subAt T.dom u := by rfl

@[simp, grind =]
theorem label_subtree (T : InfiniteTree D α) {u : List (Fin D)} (hu : u ∈ T.dom)
    (v : List (Fin D)) : (T.subtree hu).label v = T.label (u ++ v) := by rfl

/-- A branch `π` is valid in `T.subtree hu` if and only if `Branch.prepend u π` is a valid
branch of `T`. -/
theorem isBranch_subtree_iff (T : InfiniteTree D α) {u : List (Fin D)} (hu : u ∈ T.dom)
    (π : Branch D) : (T.subtree hu).IsBranch π ↔ T.IsBranch (Branch.prepend u π) := by
  simp only [isBranch_iff, dom_subtree, Descriptive.Tree.mem_subAt]
  refine ⟨fun h m ↦ ?_, fun h n ↦ ?_⟩
  · rcases lt_or_ge m u.length with hm | hm
    · have hpref : (Branch.prepend u π).prefix m <+: u := by
        nth_rw 2 [← Branch.prefix_prepend_length u π]
        exact Branch.prefix_isPrefix_of_le (Branch.prepend u π) hm.le
      exact Descriptive.Tree.mem_of_prefix hpref hu
    · have hadd : u.length + (m - u.length) = m := Nat.add_sub_of_le hm
      rw [← hadd, Branch.prefix_prepend_add]
      exact h (m - u.length)
  · rw [← Branch.prefix_prepend_add]
    exact h (u.length + n)

end InfiniteTree

end Data
