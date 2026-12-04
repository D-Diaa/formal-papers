module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.SetTheory.Descriptive.Tree
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Pruned Descriptive Trees, Tree Bodies, and Closed Sequence Sets

This module develops pruned descriptive trees, infinite-branch bodies, and the correspondence
between pruned trees and closed subsets of sequence spaces `ℕ → A`, working directly on Mathlib's
canonical `Descriptive.tree A` (`Mathlib.SetTheory.Descriptive.Tree`), `TauCeti`'s
`Descriptive.Tree.IsWellFounded` (`TauCeti.SetTheory.Descriptive.Tree`), and `TauCeti`'s
`PiNat.wordCylinder` (`TauCeti.Topology.Instances.CantorSpace`):

1. **Sequence initial segments (`Descriptive.seqPrefix`)**:
   `Descriptive.seqPrefix x n := List.ofFn (fun i : Fin n ↦ x i)` with `@[simp]` length, indexing,
   zero/one/successor, prefix, and `PiNat.wordCylinder` / `PiNat.res` bridge lemmas.
2. **Tree bodies, terminal nodes, pruned trees, and prefix trees (`Descriptive.Tree`)**:
   `Descriptive.Tree.body`, `Descriptive.Tree.IsTerminal`, `Descriptive.Tree.IsPruned`, and
   `Descriptive.Tree.prefixTree`, with `Descriptive.Tree.not_isWellFounded_iff_nonempty_body`
   and `Descriptive.Tree.isWellFounded_iff_body_eq_empty` bridging `TauCeti`'s well-foundedness
   directly to `body T`, and Dependent Choice infinite branch extraction
   (`Descriptive.Tree.IsPruned.nonempty_body`) for nonempty pruned trees (`[] ∈ T`).
3. **Closed sets and Galois / order correspondence (`Descriptive.Tree`)**:
   closedness `Descriptive.Tree.isClosed_body` over `[DiscreteTopology A]`,
   `Descriptive.Tree.isPruned_prefixTree`, `Descriptive.Tree.body_prefixTree_eq_closure`,
   `Descriptive.Tree.body_prefixTree_eq_of_isClosed`,
   `Descriptive.Tree.prefixTree_body_eq_of_isPruned`,
   the `GaloisConnection` (`Descriptive.Tree.galoisConnection_prefixTree_body`) between
   `Set (ℕ → A)` and `Descriptive.tree A`, and the canonical order isomorphism
   `Descriptive.Tree.prunedTreeOrderIsoCloseds` between `{T : Descriptive.tree A // IsPruned T}`
   and `TopologicalSpace.Closeds (ℕ → A)`.
4. **Levelwise cylinder decomposition, König compactness, and Polish subspaces**:
   `Descriptive.Tree.body_eq_iInter_biUnion_wordCylinder`, compactness
   `Descriptive.Tree.isCompact_body_of_finitelyBranching` for finitely branching trees and
   `Descriptive.Tree.isCompact_body` over `[Finite A]`, Polish subspace structure
   `Descriptive.Tree.polishSpace_body` over countable discrete `A`, and domain-authentic
   `[Nontrivial]` witnesses (`Descriptive.Tree.rootOnlyTree`).

## Main declarations

- `Descriptive.seqPrefix`, `Descriptive.mem_wordCylinder_iff_seqPrefix_eq`,
  `Descriptive.wordCylinder_seqPrefix_eq_cylinder`: finite sequence prefixes and word-cylinder
  bridges.
- `Descriptive.Tree.body`, `Descriptive.Tree.IsTerminal`, `Descriptive.Tree.IsPruned`,
  `Descriptive.Tree.prefixTree`: tree bodies, terminal nodes, pruned trees, and prefix trees on
  `Descriptive.tree A`.
- `Descriptive.Tree.not_isWellFounded_iff_nonempty_body`,
  `Descriptive.Tree.isWellFounded_iff_body_eq_empty`,
  `Descriptive.Tree.IsPruned.branch`, `Descriptive.Tree.IsPruned.nonempty_body`: bridge to
  `Descriptive.Tree.IsWellFounded` and infinite branches in nonempty pruned trees.
- `Descriptive.Tree.isClosed_body`, `Descriptive.Tree.isPruned_prefixTree`,
  `Descriptive.Tree.body_prefixTree_eq_closure`, `Descriptive.Tree.body_prefixTree_eq_of_isClosed`,
  `Descriptive.Tree.prefixTree_body_eq_of_isPruned`,
  `Descriptive.Tree.galoisConnection_prefixTree_body`,
  `Descriptive.Tree.prunedTreeOrderIsoCloseds`: closed-set duality, Galois connection, and order
  isomorphism between pruned trees and closed sets.
- `Descriptive.Tree.body_eq_iInter_biUnion_wordCylinder`,
  `Descriptive.Tree.isCompact_body_of_finitelyBranching`, `Descriptive.Tree.isCompact_body`,
  `Descriptive.Tree.polishSpace_body`, `Descriptive.Tree.rootOnlyTree`: cylinder decomposition,
  compactness, Polishness, and `[Nontrivial]` witnesses.
-/

@[expose] public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace Descriptive

section SeqPrefix

variable {A : Type*}

/-- The finite initial segment `List.ofFn (fun i : Fin n ↦ x i)` of length `n` of an infinite
sequence `x : ℕ → A`. -/
def seqPrefix (x : ℕ → A) (n : ℕ) : List A :=
  List.ofFn (fun i : Fin n ↦ x i)

lemma seqPrefix_def (x : ℕ → A) (n : ℕ) : seqPrefix x n = List.ofFn (fun i : Fin n ↦ x i) :=
  rfl

@[simp, grind =]
lemma length_seqPrefix (x : ℕ → A) (n : ℕ) : (seqPrefix x n).length = n := by
  simp [seqPrefix]

@[simp, grind =]
lemma getElem_seqPrefix (x : ℕ → A) (n i : ℕ) (hi : i < (seqPrefix x n).length) :
    (seqPrefix x n)[i] = x i := by
  simp [seqPrefix]

@[simp, grind =]
lemma seqPrefix_zero (x : ℕ → A) : seqPrefix x 0 = [] := by
  simp [seqPrefix]

@[simp, grind =]
lemma seqPrefix_one (x : ℕ → A) : seqPrefix x 1 = [x 0] := by
  simp [seqPrefix]

/-- The initial prefix of length `n + 1` appends `x n` to `seqPrefix x n`. -/
lemma seqPrefix_succ (x : ℕ → A) (n : ℕ) :
    seqPrefix x (n + 1) = seqPrefix x n ++ [x n] := by
  rw [seqPrefix, List.ofFn_succ', List.concat_eq_append]
  rfl

@[simp, grind =]
lemma take_seqPrefix (x : ℕ → A) (m n : ℕ) :
    (seqPrefix x n).take m = seqPrefix x (min m n) := by
  apply List.ext_getElem <;> simp

/-- Initial prefixes grow monotonically in the prefix order `List.IsPrefix`. -/
lemma seqPrefix_prefix_of_le (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    seqPrefix x m <+: seqPrefix x n := by
  simpa [Nat.min_eq_left h] using List.take_prefix m (seqPrefix x n)

/-- `seqPrefix x n` equals the reversal of Mathlib's `PiNat.res x n`. -/
lemma seqPrefix_eq_reverse_res (x : ℕ → A) (n : ℕ) :
    seqPrefix x n = (PiNat.res x n).reverse :=
  (PiNat.reverse_res x n).symm

/-- Coordinatewise characterization of `seqPrefix x u.length = u`. -/
lemma seqPrefix_eq_iff {x : ℕ → A} {u : List A} :
    seqPrefix x u.length = u ↔ ∀ i (hi : i < u.length), x i = u[i] := by
  simp [List.ext_getElem_iff]

/-- Bridge between `PiNat.wordCylinder` and `Descriptive.seqPrefix`: a sequence `x` lies in
`PiNat.wordCylinder u` if and only if `seqPrefix x u.length = u`. -/
theorem mem_wordCylinder_iff_seqPrefix_eq {u : List A} {x : ℕ → A} :
    x ∈ wordCylinder u ↔ seqPrefix x u.length = u := by
  rw [mem_wordCylinder_iff, seqPrefix_eq_iff]

/-- Every sequence belongs to the word cylinder of each of its initial prefixes. -/
@[grind .]
lemma self_mem_wordCylinder_seqPrefix (x : ℕ → A) (n : ℕ) :
    x ∈ wordCylinder (seqPrefix x n) := by
  rw [mem_wordCylinder_iff_seqPrefix_eq, length_seqPrefix]

/-- Prepending a word `u` to `x` produces a sequence whose `u.length`-prefix is `u`. -/
@[simp, grind =]
lemma seqPrefix_prependWord_length (u : List A) (x : ℕ → A) :
    seqPrefix (prependWord u x) u.length = u :=
  mem_wordCylinder_iff_seqPrefix_eq.mp (prependWord_mem_wordCylinder u x)

/-- The word cylinder of `seqPrefix x n` coincides with Mathlib's `PiNat.cylinder x n`. -/
@[simp, grind =]
theorem wordCylinder_seqPrefix_eq_cylinder (x : ℕ → A) (n : ℕ) :
    wordCylinder (seqPrefix x n) = PiNat.cylinder x n := by
  rw [seqPrefix_eq_reverse_res, wordCylinder_reverse_res]

/-- Every neighborhood of `x` in the product topology on `ℕ → A` contains a prefix word cylinder
`PiNat.wordCylinder (seqPrefix x n)`. -/
lemma exists_wordCylinder_seqPrefix_subset [TopologicalSpace A] {U : Set (ℕ → A)} (hU : IsOpen U)
    {x : ℕ → A} (hx : x ∈ U) : ∃ n : ℕ, wordCylinder (seqPrefix x n) ⊆ U := by
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I, t, ht, hsub⟩
  refine ⟨I.sup id + 1, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  have hi_lt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hi_len : i < (seqPrefix x (I.sup id + 1)).length := by simpa using hi_lt
  have hyx : y i = x i :=
    (mem_wordCylinder_iff.mp hy i hi_len).trans (getElem_seqPrefix x (I.sup id + 1) i hi_len)
  rw [hyx]
  exact mem_of_mem_nhds (ht i)

end SeqPrefix

namespace Tree

section BodyAndPruned

variable {A : Type*} {S T : tree A}

/-- The **body** `[T]` (`Descriptive.Tree.body T`) of a descriptive tree `T : Descriptive.tree A`,
consisting of all infinite branches `x : ℕ → A` whose finite prefixes `seqPrefix x n` belong to `T`
for all `n : ℕ`. -/
def body (T : tree A) : Set (ℕ → A) :=
  {x : ℕ → A | ∀ n : ℕ, seqPrefix x n ∈ T}

lemma body_def (T : tree A) : body T = {x : ℕ → A | ∀ n : ℕ, seqPrefix x n ∈ T} :=
  rfl

@[simp, grind =]
lemma mem_body_iff {x : ℕ → A} : x ∈ body T ↔ ∀ n : ℕ, seqPrefix x n ∈ T :=
  Iff.rfl

/-- Inclusion of descriptive trees induces inclusion of their bodies. -/
@[gcongr]
lemma body_mono (hST : S ≤ T) : body S ⊆ body T :=
  fun _ hx n ↦ hST (hx n)

/-- If `body T` is nonempty, then the root `[]` belongs to `T`. -/
lemma nil_mem_of_nonempty_body (h : (body T).Nonempty) : [] ∈ T := by
  rcases h with ⟨x, hx⟩
  simpa using hx 0

@[simp, grind =]
lemma body_bot : body (⊥ : tree A) = ∅ := by
  ext x
  simp

@[simp, grind =]
lemma body_top : body (⊤ : tree A) = univ := by
  ext x
  simp

/-- Body of an infimum of two descriptive trees is the intersection of their bodies. -/
@[simp, grind =]
lemma body_inf (S T : tree A) : body (S ⊓ T) = body S ∩ body T := by
  ext x
  simp [forall_and]

/-- Body of the residual subtree `subAt T u` is the preimage of `body T` under `prependWord u`. -/
@[simp, grind =]
lemma body_subAt (T : tree A) (u : List A) :
    body (subAt T u) = prependWord u ⁻¹' body T := by
  ext x
  simp only [mem_body_iff, mem_subAt, mem_preimage]
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · have hlen : n ≤ (u ++ seqPrefix x n).length := by simp
    have hpref : seqPrefix (prependWord u x) n <+: u ++ seqPrefix x n := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [getElem_seqPrefix, List.getElem_take]
      rcases lt_or_ge i u.length with hiu | hiu
      · rw [prependWord_apply_of_lt hiu, List.getElem_append_left hiu]
      · rw [prependWord_apply_of_le hiu, List.getElem_append_right hiu, getElem_seqPrefix]
    exact mem_of_prefix hpref (h n)
  · have heq : u ++ seqPrefix x n = seqPrefix (prependWord u x) (u.length + n) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [getElem_seqPrefix]
      rcases lt_or_ge i u.length with hiu | hiu
      · rw [List.getElem_append_left hiu, prependWord_apply_of_lt hiu]
      · rw [List.getElem_append_right hiu, prependWord_apply_of_le hiu, getElem_seqPrefix]
    rw [heq]
    exact h (u.length + n)

/-- **Bridge to `TauCeti`'s `Descriptive.Tree.IsWellFounded`**: a descriptive tree `T` fails to be
well-founded if and only if its body `body T` is nonempty. -/
theorem not_isWellFounded_iff_nonempty_body :
    ¬ IsWellFounded T ↔ (body T).Nonempty := by
  rw [not_isWellFounded_iff]
  rfl

/-- **Well-foundedness via empty body**: a descriptive tree `T` is well-founded if and only if
`body T = ∅`. -/
theorem isWellFounded_iff_body_eq_empty :
    IsWellFounded T ↔ body T = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_isWellFounded_iff_nonempty_body, not_not]

/-- A node `u` is **terminal** in `T` (`Descriptive.Tree.IsTerminal T u`) if `u ∈ T` and `u` has no
one-step extension `u ++ [a] ∈ T`. -/
def IsTerminal (T : tree A) (u : List A) : Prop :=
  u ∈ T ∧ ¬ ∃ a : A, u ++ [a] ∈ T

lemma isTerminal_def (T : tree A) (u : List A) :
    IsTerminal T u = (u ∈ T ∧ ¬ ∃ a : A, u ++ [a] ∈ T) :=
  rfl

@[simp, grind =]
lemma isTerminal_iff {u : List A} :
    IsTerminal T u ↔ u ∈ T ∧ ¬ ∃ a : A, u ++ [a] ∈ T :=
  Iff.rfl

/-- A descriptive tree `T : Descriptive.tree A` is **pruned** (`Descriptive.Tree.IsPruned T`) if
every node `u ∈ T` has at least one immediate extension `u ++ [a] ∈ T`. -/
def IsPruned (T : tree A) : Prop :=
  ∀ ⦃u : List A⦄, u ∈ T → ∃ a : A, u ++ [a] ∈ T

lemma isPruned_def (T : tree A) :
    IsPruned T = ∀ ⦃u : List A⦄, u ∈ T → ∃ a : A, u ++ [a] ∈ T :=
  rfl

@[simp, grind =]
lemma isPruned_iff : IsPruned T ↔ ∀ ⦃u : List A⦄, u ∈ T → ∃ a : A, u ++ [a] ∈ T :=
  Iff.rfl

/-- A descriptive tree is pruned if and only if it has no terminal nodes. -/
lemma isPruned_iff_forall_not_isTerminal : IsPruned T ↔ ∀ u : List A, ¬ IsTerminal T u := by
  simp [IsPruned, IsTerminal]

/-- The empty tree `⊥` is vacuously pruned. -/
@[grind .]
lemma isPruned_bot : IsPruned (⊥ : tree A) :=
  fun _ hu ↦ False.elim hu

/-- Over a nonempty alphabet `A`, the full tree `⊤ : tree A` is pruned. -/
@[grind .]
lemma isPruned_top [Nonempty A] : IsPruned (⊤ : tree A) :=
  fun _ _ ↦ ⟨Classical.arbitrary A, trivial⟩

/-- Every residual subtree `Tree.subAt T x` of a pruned tree is pruned. -/
lemma IsPruned.subAt (hT : IsPruned T) (x : List A) : IsPruned (Tree.subAt T x) := by
  intro u hu
  obtain ⟨a, ha⟩ := hT ((mem_subAt T x u).mp hu)
  exact ⟨a, by simpa [List.append_assoc] using ha⟩

/-- Recursive sequence of length-`n` nodes in a nonempty pruned tree (`[] ∈ T`). -/
noncomputable def IsPruned.prefixNodeSeq (hP : IsPruned T) (h0 : [] ∈ T) : ℕ → T
  | 0 => ⟨[], h0⟩
  | n + 1 =>
    let u := hP.prefixNodeSeq h0 n
    ⟨u.1 ++ [(hP u.2).choose], (hP u.2).choose_spec⟩

/-- Canonical infinite branch extracted from a nonempty pruned tree (`[] ∈ T`) by Dependent
Choice. -/
noncomputable def IsPruned.branch (hP : IsPruned T) (h0 : [] ∈ T) (n : ℕ) : A :=
  (hP (hP.prefixNodeSeq h0 n).2).choose

lemma IsPruned.branch_def (hP : IsPruned T) (h0 : [] ∈ T) (n : ℕ) :
    hP.branch h0 n = (hP (hP.prefixNodeSeq h0 n).2).choose :=
  rfl

@[simp]
lemma IsPruned.val_prefixNodeSeq_zero (hP : IsPruned T) (h0 : [] ∈ T) :
    (hP.prefixNodeSeq h0 0).1 = [] :=
  rfl

@[simp]
lemma IsPruned.val_prefixNodeSeq_succ (hP : IsPruned T) (h0 : [] ∈ T) (n : ℕ) :
    (hP.prefixNodeSeq h0 (n + 1)).1 = (hP.prefixNodeSeq h0 n).1 ++ [hP.branch h0 n] :=
  rfl

lemma IsPruned.val_prefixNodeSeq_eq_seqPrefix (hP : IsPruned T) (h0 : [] ∈ T) (n : ℕ) :
    (hP.prefixNodeSeq h0 n).1 = seqPrefix (hP.branch h0) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [val_prefixNodeSeq_succ, ih, seqPrefix_succ]

/-- The branch `hP.branch h0` of a pruned tree `T` with `[] ∈ T` belongs to `body T`. -/
theorem IsPruned.branch_mem_body (hP : IsPruned T) (h0 : [] ∈ T) :
    hP.branch h0 ∈ body T := by
  intro n
  rw [← hP.val_prefixNodeSeq_eq_seqPrefix h0 n]
  exact (hP.prefixNodeSeq h0 n).2

/-- Every nonempty pruned tree (`[] ∈ T`) has a nonempty body. -/
theorem IsPruned.nonempty_body (hP : IsPruned T) (h0 : [] ∈ T) : (body T).Nonempty :=
  ⟨hP.branch h0, hP.branch_mem_body h0⟩

/-- For a pruned tree `T`, `body T` is nonempty if and only if `[] ∈ T`. -/
theorem IsPruned.nonempty_body_iff (hP : IsPruned T) : (body T).Nonempty ↔ [] ∈ T :=
  ⟨nil_mem_of_nonempty_body, hP.nonempty_body⟩

/-- A pruned tree is well-founded if and only if it is the empty tree `⊥`. -/
theorem IsPruned.isWellFounded_iff_eq_bot (hP : IsPruned T) : IsWellFounded T ↔ T = ⊥ := by
  rw [isWellFounded_iff_body_eq_empty, ← not_nonempty_iff_eq_empty, hP.nonempty_body_iff,
    tree_eq_bot]

/-- In a pruned tree `T`, a finite word `u` belongs to `T` if and only if `wordCylinder u` meets
`body T`. -/
theorem IsPruned.mem_iff_nonempty_wordCylinder_inter_body (hP : IsPruned T) {u : List A} :
    u ∈ T ↔ (wordCylinder u ∩ body T).Nonempty := by
  refine ⟨fun hu ↦ ?_, fun ⟨x, hxu, hxT⟩ ↦ ?_⟩
  · have hnil : [] ∈ Tree.subAt T u := by simpa using hu
    obtain ⟨y, hy⟩ := (hP.subAt u).nonempty_body hnil
    rw [body_subAt] at hy
    exact ⟨prependWord u y, prependWord_mem_wordCylinder u y, hy⟩
  · rw [← mem_wordCylinder_iff_seqPrefix_eq.mp hxu]
    exact hxT u.length

end BodyAndPruned

section ClosedCorrespondence

variable {A : Type*}

/-- Complement of `body T` as the union of word cylinders `wordCylinder u` over words `u ∉ T`. -/
lemma compl_body_eq_biUnion_wordCylinder (T : tree A) :
    (body T)ᶜ = ⋃ u ∉ T, wordCylinder u := by
  ext x
  simp only [mem_compl_iff, mem_body_iff, not_forall, mem_iUnion, exists_prop,
    mem_wordCylinder_iff_seqPrefix_eq]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨seqPrefix x n, hn, by simp⟩,
    fun ⟨u, hu, hxu⟩ ↦ ⟨u.length, hxu.symm ▸ hu⟩⟩

/-- Over a discrete alphabet `A`, the body `body T` of every descriptive tree `T` is closed in the
product topology on `ℕ → A`. -/
theorem isClosed_body [TopologicalSpace A] [DiscreteTopology A] (T : tree A) :
    IsClosed (body T) := by
  rw [← isOpen_compl_iff, compl_body_eq_biUnion_wordCylinder]
  exact isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder u

/-- The **prefix tree** `Descriptive.Tree.prefixTree s : Descriptive.tree A` of a subset
`s ⊆ (ℕ → A)`, consisting of all finite prefixes `seqPrefix x n` of sequences `x ∈ s`. -/
def prefixTree (s : Set (ℕ → A)) : tree A where
  val := {u : List A | ∃ x ∈ s, ∃ n : ℕ, seqPrefix x n = u}
  property := by
    rintro u a ⟨x, hxs, n, hxn⟩
    have hpref : u <+: seqPrefix x n := hxn ▸ List.prefix_append u [a]
    exact ⟨x, hxs, min u.length n, by simpa using (List.prefix_iff_eq_take.mp hpref).symm⟩

lemma prefixTree_def (s : Set (ℕ → A)) :
    (prefixTree s : Set (List A)) = {u : List A | ∃ x ∈ s, ∃ n : ℕ, seqPrefix x n = u} :=
  rfl

@[simp, grind =]
lemma mem_prefixTree_iff {s : Set (ℕ → A)} {u : List A} :
    u ∈ prefixTree s ↔ ∃ x ∈ s, ∃ n : ℕ, seqPrefix x n = u :=
  Iff.rfl

/-- Fixed-length characterization of membership in `prefixTree s`. -/
lemma mem_prefixTree_iff_length {s : Set (ℕ → A)} {u : List A} :
    u ∈ prefixTree s ↔ ∃ x ∈ s, seqPrefix x u.length = u := by
  refine ⟨?_, fun ⟨x, hxs, h⟩ ↦ ⟨x, hxs, u.length, h⟩⟩
  rintro ⟨x, hxs, n, rfl⟩
  exact ⟨x, hxs, by simp⟩

/-- Word-cylinder intersection characterization of `u ∈ prefixTree s`. -/
lemma mem_prefixTree_iff_nonempty_wordCylinder_inter {s : Set (ℕ → A)} {u : List A} :
    u ∈ prefixTree s ↔ (wordCylinder u ∩ s).Nonempty := by
  rw [mem_prefixTree_iff_length]
  simp only [Set.Nonempty, mem_inter_iff, mem_wordCylinder_iff_seqPrefix_eq, and_comm]

@[simp, grind =]
lemma prefixTree_empty : prefixTree (∅ : Set (ℕ → A)) = ⊥ := by
  ext u
  simp

@[gcongr]
lemma prefixTree_mono {s t : Set (ℕ → A)} (hst : s ⊆ t) : prefixTree s ≤ prefixTree t :=
  fun _ ⟨x, hxs, n, hxn⟩ ↦ ⟨x, hst hxs, n, hxn⟩

/-- For every subset `s ⊆ (ℕ → A)`, `prefixTree s` is a pruned descriptive tree. -/
theorem isPruned_prefixTree (s : Set (ℕ → A)) : IsPruned (prefixTree s) := by
  rintro u ⟨x, hxs, n, rfl⟩
  exact ⟨x n, x, hxs, n + 1, seqPrefix_succ x n⟩

/-- Every subset `s ⊆ (ℕ → A)` is contained in `body (prefixTree s)`. -/
theorem subset_body_prefixTree (s : Set (ℕ → A)) : s ⊆ body (prefixTree s) :=
  fun x hxs n ↦ ⟨x, hxs, n, rfl⟩

/-- **Galois connection** between subsets of `ℕ → A` and descriptive trees on `A`:
`prefixTree s ≤ T ↔ s ⊆ body T`. -/
theorem prefixTree_le_iff_subset_body {s : Set (ℕ → A)} {T : tree A} :
    prefixTree s ≤ T ↔ s ⊆ body T := by
  refine ⟨fun h x hxs n ↦ h ⟨x, hxs, n, rfl⟩, fun h u ⟨x, hxs, n, hxn⟩ ↦ hxn ▸ h hxs n⟩

/-- Bundled `GaloisConnection` `prefixTree ⊣ body` between `Set (ℕ → A)` and `Descriptive.tree A`.
-/
theorem galoisConnection_prefixTree_body (A : Type*) :
    GaloisConnection (prefixTree : Set (ℕ → A) → tree A) body :=
  fun _ _ ↦ prefixTree_le_iff_subset_body

/-- For any descriptive tree `T`, `prefixTree (body T)` is the largest pruned subtree of `T`, and
equality `prefixTree (body T) = T` holds if and only if `T` is pruned. -/
theorem prefixTree_body_le (T : tree A) : prefixTree (body T) ≤ T :=
  (galoisConnection_prefixTree_body A).l_u_le T

/-- If `T` is pruned, recovering prefixes from `body T` returns `T` identically. -/
theorem prefixTree_body_eq_of_isPruned {T : tree A} (hT : IsPruned T) :
    prefixTree (body T) = T := by
  ext u
  rw [mem_prefixTree_iff_nonempty_wordCylinder_inter, hT.mem_iff_nonempty_wordCylinder_inter_body]

/-- A descriptive tree `T` is pruned if and only if `prefixTree (body T) = T`. -/
theorem isPruned_iff_prefixTree_body_eq {T : tree A} :
    IsPruned T ↔ prefixTree (body T) = T :=
  ⟨prefixTree_body_eq_of_isPruned, fun h ↦ h ▸ isPruned_prefixTree (body T)⟩

/-- Over a discrete alphabet `A`, the body of `prefixTree s` equals the topological closure
`closure s` in `ℕ → A`. -/
theorem body_prefixTree_eq_closure [TopologicalSpace A] [DiscreteTopology A] (s : Set (ℕ → A)) :
    body (prefixTree s) = closure s := by
  refine Subset.antisymm (fun y hy ↦ mem_closure_iff.mpr fun U hU hyU ↦ ?_)
    (closure_minimal (subset_body_prefixTree s) (isClosed_body (prefixTree s)))
  obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hyU
  obtain ⟨x, hxy, hxs⟩ := mem_prefixTree_iff_nonempty_wordCylinder_inter.mp (hy n)
  exact ⟨x, hn hxy, hxs⟩

/-- Over a discrete alphabet `A`, if `s ⊆ (ℕ → A)` is closed, then `body (prefixTree s) = s`. -/
theorem body_prefixTree_eq_of_isClosed [TopologicalSpace A] [DiscreteTopology A]
    {s : Set (ℕ → A)} (hs : IsClosed s) : body (prefixTree s) = s := by
  rw [body_prefixTree_eq_closure, hs.closure_eq]

/-- Over a discrete alphabet `A`, a subset `s ⊆ (ℕ → A)` is closed if and only if it is the body
of some pruned descriptive tree on `A`. -/
theorem isClosed_iff_exists_isPruned_body_eq [TopologicalSpace A] [DiscreteTopology A]
    {s : Set (ℕ → A)} : IsClosed s ↔ ∃ T : tree A, IsPruned T ∧ s = body T :=
  ⟨fun hs ↦ ⟨prefixTree s, isPruned_prefixTree s, (body_prefixTree_eq_of_isClosed hs).symm⟩,
    fun ⟨T, _, hs⟩ ↦ hs ▸ isClosed_body T⟩

/-- **Order isomorphism between pruned descriptive trees and closed subsets of `ℕ → A`** over a
discrete alphabet `A`, mapping `T` to `⟨body T, isClosed_body T⟩` and `F` to
`⟨prefixTree F, isPruned_prefixTree F⟩`. -/
def prunedTreeOrderIsoCloseds (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    {T : tree A // IsPruned T} ≃o Closeds (ℕ → A) where
  toFun T := ⟨body T.1, isClosed_body T.1⟩
  invFun F := ⟨prefixTree F.1, isPruned_prefixTree F.1⟩
  left_inv T := Subtype.ext (prefixTree_body_eq_of_isPruned T.2)
  right_inv F := Closeds.ext (body_prefixTree_eq_of_isClosed F.2)
  map_rel_iff' {T₁ T₂} := by
    change body T₁.1 ⊆ body T₂.1 ↔ T₁.1 ≤ T₂.1
    refine ⟨fun h ↦ ?_, body_mono⟩
    rw [← prefixTree_body_eq_of_isPruned T₁.2, prefixTree_le_iff_subset_body]
    exact h

@[simp, grind =]
lemma coe_prunedTreeOrderIsoCloseds_apply [TopologicalSpace A] [DiscreteTopology A]
    (T : {T : tree A // IsPruned T}) :
    ((prunedTreeOrderIsoCloseds A T : Closeds (ℕ → A)) : Set (ℕ → A)) = body T.1 :=
  rfl

@[simp, grind =]
lemma coe_prunedTreeOrderIsoCloseds_symm_apply [TopologicalSpace A] [DiscreteTopology A]
    (F : Closeds (ℕ → A)) :
    ((prunedTreeOrderIsoCloseds A).symm F).1 = prefixTree (F : Set (ℕ → A)) :=
  rfl

end ClosedCorrespondence

section CompactAndPolish

variable {A : Type*}

/-- **Levelwise word-cylinder decomposition**: for every descriptive tree `T : Descriptive.tree A`,
its body `body T` is the countable intersection over levels `n : ℕ` of the union of
`PiNat.wordCylinder u` over words `u ∈ T` of length `n`. -/
theorem body_eq_iInter_biUnion_wordCylinder (T : tree A) :
    body T = ⋂ n : ℕ, ⋃ u ∈ {w : List A | w ∈ T ∧ w.length = n}, wordCylinder u := by
  ext x
  simp only [mem_body_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
    mem_wordCylinder_iff_seqPrefix_eq, exists_prop]
  refine ⟨fun hx n ↦ ⟨seqPrefix x n, ⟨hx n, length_seqPrefix x n⟩, by simp⟩,
    fun hx n ↦ ?_⟩
  rcases hx n with ⟨u, ⟨huT, rfl⟩, hxu⟩
  rwa [hxu]

/-- Every level `{u ∈ T | u.length = n}` of a finitely branching descriptive tree is finite. -/
lemma finite_level_of_finitelyBranching {T : tree A}
    (hfin : ∀ u ∈ T, {a : A | u ++ [a] ∈ T}.Finite) (n : ℕ) :
    {u : List A | u ∈ T ∧ u.length = n}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton ([] : List A)).subset ?_
    rintro u ⟨-, hlen⟩
    exact List.length_eq_zero_iff.mp hlen
  | succ n ih =>
    refine (ih.biUnion fun u hu ↦ (hfin u hu.1).image fun a ↦ u ++ [a]).subset ?_
    rintro v ⟨hvT, hvlen⟩
    have hne : v ≠ [] := by
      rintro rfl
      simp at hvlen
    have hv_eq : v.dropLast ++ [v.getLast hne] = v := List.dropLast_append_getLast hne
    have hmem : v.dropLast ++ [v.getLast hne] ∈ T := hv_eq.symm ▸ hvT
    exact mem_biUnion ⟨mem_of_append hmem, by simp [hvlen]⟩ ⟨v.getLast hne, hmem, hv_eq⟩

/-- **König–Tychonoff compactness for finitely branching trees**: over a discrete alphabet `A`, if
every node `u ∈ T` has only finitely many immediate children `{a : A | u ++ [a] ∈ T}`, then
`body T` is compact in `ℕ → A`. -/
theorem isCompact_body_of_finitelyBranching [TopologicalSpace A] [DiscreteTopology A] {T : tree A}
    (hfin : ∀ u ∈ T, {a : A | u ++ [a] ∈ T}.Finite) : IsCompact (body T) := by
  let S : ℕ → Set A := fun n ↦
    ⋃ u ∈ {w : List A | w ∈ T ∧ w.length = n}, {a : A | u ++ [a] ∈ T}
  have hS_fin (n : ℕ) : (S n).Finite :=
    (finite_level_of_finitelyBranching hfin n).biUnion fun u hu ↦ hfin u hu.1
  have hS_compact : IsCompact (univ.pi S) :=
    isCompact_univ_pi fun n ↦ (hS_fin n).isCompact
  refine hS_compact.of_isClosed_subset (isClosed_body T) fun x hx n _ ↦ ?_
  refine mem_biUnion ⟨hx n, length_seqPrefix x n⟩ ?_
  simpa only [mem_ofPred_eq, ← seqPrefix_succ] using hx (n + 1)

/-- Over a finite discrete alphabet `A`, the body `body T` of every descriptive tree `T` is compact
in `ℕ → A`. -/
theorem isCompact_body [TopologicalSpace A] [DiscreteTopology A] [Finite A] (T : tree A) :
    IsCompact (body T) :=
  isCompact_body_of_finitelyBranching fun _ _ ↦ toFinite _

/-- Over a finite discrete alphabet `A`, `body T` is a `CompactSpace` in the subspace topology. -/
theorem compactSpace_body [TopologicalSpace A] [DiscreteTopology A] [Finite A] (T : tree A) :
    CompactSpace (body T) :=
  isCompact_iff_compactSpace.mp (isCompact_body T)

/-- Over a countable discrete alphabet `A`, the body `body T` of every descriptive tree `T` is a
`PolishSpace` in the subspace topology. -/
theorem polishSpace_body [TopologicalSpace A] [DiscreteTopology A] [Countable A] (T : tree A) :
    PolishSpace (body T) :=
  have : PolishSpace A := inferInstance
  (isClosed_body T).polishSpace

end CompactAndPolish

section Witnesses

/-- The root-only descriptive tree `{[]}` on an alphabet `A`, containing only the empty word. -/
def rootOnlyTree (A : Type*) : tree A where
  val := {[]}
  property := by
    rintro u a h
    simp at h

lemma rootOnlyTree_def (A : Type*) : (rootOnlyTree A : Set (List A)) = {[]} :=
  rfl

@[simp, grind =]
lemma mem_rootOnlyTree_iff {A : Type*} {u : List A} : u ∈ rootOnlyTree A ↔ u = [] :=
  mem_singleton_iff

@[simp, grind =]
lemma body_rootOnlyTree (A : Type*) : body (rootOnlyTree A) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using hx 1

/-- In `rootOnlyTree A`, the root `[]` is a terminal node. -/
lemma isTerminal_nil_rootOnlyTree (A : Type*) : IsTerminal (rootOnlyTree A) [] := by
  simp

/-- `rootOnlyTree A` is a nonempty descriptive tree (`[] ∈ rootOnlyTree A`) that is not pruned. -/
lemma not_isPruned_rootOnlyTree (A : Type*) : ¬ IsPruned (rootOnlyTree A) :=
  fun h ↦ isPruned_iff_forall_not_isTerminal.mp h [] (isTerminal_nil_rootOnlyTree A)

/-- Positive `[Nontrivial]` witness: on Cantor alphabet `Bool`, the full tree `⊤ : tree Bool` is
a nonempty pruned tree with nonempty compact Polish body. -/
lemma isPruned_and_nonempty_body_top_bool :
    IsPruned (⊤ : tree Bool) ∧ (body (⊤ : tree Bool)).Nonempty :=
  ⟨isPruned_top, ⟨fun _ ↦ false, by simp⟩⟩

/-- Negative `[Nontrivial]` witness: on `ℕ`, the body `(⊤ : tree ℕ).body = univ` of Baire space is
Polish (`polishSpace_body`) and pruned, whereas Baire space is not compact (not finitely
branching). -/
lemma not_isCompact_body_top_nat : ¬ IsCompact (body (⊤ : tree ℕ)) := by
  rw [body_top]
  intro hcomp
  have hproj : IsCompact (range fun x : ℕ → ℕ ↦ x 0) := by
    rw [← image_univ]
    exact hcomp.image (continuous_apply 0)
  have huniv : (range fun x : ℕ → ℕ ↦ x 0) = univ :=
    eq_univ_of_forall fun k ↦ ⟨fun _ ↦ k, rfl⟩
  rw [huniv] at hproj
  exact infinite_univ (isCompact_iff_finite.mp hproj)

end Witnesses

end Tree

end Descriptive
