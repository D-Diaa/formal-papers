/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.PrunedTree
public import Mathlib.Data.ENat.Lattice

/-!
# Longest Common Prefixes, Splitting Numbers, Tree Height, and Sticky Maps

This module develops splitting vertices, maximal rays, splitting numbers, tree height, and
length- and prefix-preserving maps on descriptive trees `Descriptive.tree α` (`Descriptive.Tree`).
All results in this module are proved under standard Lean axioms.

1. **Longest common prefixes and splitting vertices**: `lcp` (recursive longest common prefix),
   prefix-order and commutativity lemmas, and `IsSplittingVertex` with comparability bridge
   `isSplittingVertex_lcp_of_incomparable`.
2. **Maximal rays and `ℕ∞`-valued splitting numbers**: `Ray`, `raySplittingNumber`,
   `vertexSplittingNumber`, `splittingNumber`, the inductive binary-splitting predicate
   `HasSplitAtLeast`, the unconditional characterization
   `natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast`, prefix antitonicity,
   incomparable-branch lower bounds, the highest-splitting locus `highestSplitSet`
   (`isChain_highestSplitSet`, `highestSplitSet_downward_closed`,
   `exists_ray_eq_highestSplitSet`), and `[Nontrivial]` witnesses.
3. **Tree height, sticky maps, and sticky isomorphisms**: `height`, `IsStickyMap`, `StickyMap`,
   and `StickyIso`, with invariance `StickyIso.height_eq` and `StickyIso.splittingNumber_eq`.

## Main definitions

- `Descriptive.Tree.lcp`, `Descriptive.Tree.IsSplittingVertex`: recursive longest common prefix
  and splitting vertices of a descriptive tree.
- `Descriptive.Tree.Ray`, `Descriptive.Tree.raySplittingNumber`,
  `Descriptive.Tree.vertexSplittingNumber`, `Descriptive.Tree.splittingNumber`,
  `Descriptive.Tree.HasSplitAtLeast`, `Descriptive.Tree.highestSplitSet`: maximal rays,
  `ℕ∞`-valued splitting numbers, binary-splitting witness depth, and highest-splitting locus.
- `Descriptive.Tree.height`, `Descriptive.Tree.IsStickyMap`, `Descriptive.Tree.StickyMap`,
  `Descriptive.Tree.StickyIso`: tree height and length- and prefix-preserving maps and
  isomorphisms.

## Main results

- `Descriptive.Tree.lcp_prefix_left`, `Descriptive.Tree.lcp_prefix_right`,
  `Descriptive.Tree.prefix_lcp_iff`, `Descriptive.Tree.lcp_comm`,
  `Descriptive.Tree.isSplittingVertex_lcp_of_incomparable`: prefix characterization of `lcp` and
  splitting at incomparable nodes.
- `Descriptive.Tree.natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast`,
  `Descriptive.Tree.vertexSplittingNumber_antitone_prefix`,
  `Descriptive.Tree.vertexSplittingNumber_add_one_le_of_incomparable`,
  `Descriptive.Tree.splittingNumber_eq_vertexSplittingNumber_nil`,
  `Descriptive.Tree.splittingNumber_mono`: unconditional binary-splitting characterization and
  monotonicity of splitting numbers.
- `Descriptive.Tree.isChain_highestSplitSet`, `Descriptive.Tree.highestSplitSet_downward_closed`,
  `Descriptive.Tree.exists_ray_eq_highestSplitSet`,
  `Descriptive.Tree.splittingNumber_rootOnlyTree`,
  `Descriptive.Tree.splittingNumber_top_of_nontrivial`: highest-splitting ray classification and
  extreme tree witnesses.
- `Descriptive.Tree.StickyIso.height_eq`, `Descriptive.Tree.StickyIso.splittingNumber_eq`:
  invariance of tree height and splitting numbers under sticky isomorphisms.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995, Section 2 / Section 21 (trees, bodies, and splitting/Cantor schemes),
  `doi:10.1007/978-1-4612-4190-4`.
- T. Jech, *Set Theory*, Springer Monographs in Mathematics, Springer, 2003,
  `doi:10.1007/3-540-44761-x`.
-/

public section

open Filter Function PiNat Set

namespace Descriptive.Tree

section LcpAndSplitting

variable {α : Type*} {S T : tree α}

/-- Recursive longest common prefix of two finite sequences `u v : List α`. -/
noncomputable def lcp : List α → List α → List α
  | a :: u, b :: v => by classical exact if a = b then a :: lcp u v else []
  | _, _ => []

lemma lcp_def (u v : List α) :
    lcp u v = match u, v with
      | a :: u', b :: v' => by classical exact if a = b then a :: lcp u' v' else []
      | _, _ => [] := by cases u <;> cases v <;> rfl

@[simp, grind =] lemma lcp_nil_left (v : List α) : lcp [] v = [] := by rfl

@[simp, grind =] lemma lcp_nil_right (u : List α) : lcp u [] = [] := by cases u <;> rfl

@[simp, grind =]
lemma lcp_cons_self (a : α) (u v : List α) : lcp (a :: u) (a :: v) = a :: lcp u v := by
  classical change (if a = a then a :: lcp u v else []) = a :: lcp u v; simp

@[simp, grind =]
lemma lcp_cons_ne {a b : α} (hab : a ≠ b) (u v : List α) : lcp (a :: u) (b :: v) = [] := by
  classical change (if a = b then a :: lcp u v else []) = []; simp [hab]

/-- The longest common prefix `lcp u v` is a prefix of `u`. -/
lemma lcp_prefix_left (u v : List α) : lcp u v <+: u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      by_cases hab : a = b
      · subst hab; simpa using ih v
      · simp [hab]

/-- The longest common prefix `lcp u v` is a prefix of `v`. -/
lemma lcp_prefix_right (u v : List α) : lcp u v <+: v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      by_cases hab : a = b
      · subst hab; simpa using ih v
      · simp [hab]

/-- A word `w` is a prefix of `lcp u v` if and only if `w` is a prefix of both `u` and `v`. -/
lemma prefix_lcp_iff {w u v : List α} : w <+: lcp u v ↔ w <+: u ∧ w <+: v := by
  refine ⟨fun hw ↦ ⟨hw.trans (lcp_prefix_left u v), hw.trans (lcp_prefix_right u v)⟩, ?_⟩
  rintro ⟨hwu, hwv⟩
  induction w generalizing u v with
  | nil => simp
  | cons c w ih =>
    cases u with
    | nil => simp at hwu
    | cons a u =>
      cases v with
      | nil => simp at hwv
      | cons b v =>
        obtain ⟨tu, htu⟩ := hwu; obtain ⟨tv, htv⟩ := hwv
        simp only [List.cons_append, List.cons.injEq] at htu htv
        obtain ⟨rfl, htu'⟩ := htu; obtain ⟨hbc, htv'⟩ := htv; subst hbc
        rw [lcp_cons_self]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨tu, htu'⟩ ⟨tv, htv'⟩⟩

/-- Membership of `lcp u v` in `T` whenever `u ∈ T`. -/
lemma lcp_mem_of_mem_left {u : List α} (hu : u ∈ T) (v : List α) : lcp u v ∈ T :=
  mem_of_prefix (lcp_prefix_left u v) hu

/-- Membership of `lcp u v` in `T` whenever `v ∈ T`. -/
lemma lcp_mem_of_mem_right (u : List α) {v : List α} (hv : v ∈ T) : lcp u v ∈ T :=
  mem_of_prefix (lcp_prefix_right u v) hv

/-- Commutativity of longest common prefix. -/
lemma lcp_comm (u v : List α) : lcp u v = lcp v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      by_cases hab : a = b
      · subst hab; simp [ih v]
      · simp [hab, Ne.symm hab]

@[simp, grind =] lemma lcp_self (u : List α) : lcp u u = u := by
  induction u with | nil => simp | cons _ _ ih => simp [ih]

@[simp] lemma lcp_append_left (w r s : List α) : lcp (w ++ r) (w ++ s) = w ++ lcp r s := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

private lemma exists_ne_append_prefix_lcp_of_incomparable {u v : List α}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    ∃ a b : α, a ≠ b ∧ lcp u v ++ [a] <+: u ∧ lcp u v ++ [b] <+: v := by
  obtain ⟨r, hr⟩ := lcp_prefix_left u v; obtain ⟨s, hs⟩ := lcp_prefix_right u v
  cases r with
  | nil => exact False.elim (huv ((by simpa using hr : lcp u v = u) ▸ lcp_prefix_right u v))
  | cons a r' =>
    cases s with
    | nil => exact False.elim (hvu ((by simpa using hs : lcp u v = v) ▸ lcp_prefix_left u v))
    | cons b s' =>
      have hlcp : lcp (lcp u v ++ a :: r') (lcp u v ++ b :: s') = lcp u v := by rw [hr, hs]
      rw [lcp_append_left] at hlcp
      have hnil : lcp (a :: r') (b :: s') = [] := by
        simpa using congrArg (List.drop (lcp u v).length) hlcp
      have hab : a ≠ b := by rintro rfl; simp at hnil
      exact ⟨a, b, hab, ⟨r', by simpa [List.append_assoc] using hr⟩,
        ⟨s', by simpa [List.append_assoc] using hs⟩⟩

/-- A node `u` is a **splitting vertex** of `T : Descriptive.tree α` if `u ∈ T` and `u` admits
at least two distinct one-step extensions `u ++ [a]` and `u ++ [b]` in `T`. -/
def IsSplittingVertex (T : tree α) (u : List α) : Prop :=
  u ∈ T ∧ ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T

lemma isSplittingVertex_def (T : tree α) (u : List α) :
    IsSplittingVertex T u = (u ∈ T ∧ ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T) := by rfl

@[grind =] lemma isSplittingVertex_iff {u : List α} :
    IsSplittingVertex T u ↔ u ∈ T ∧ ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T := by rfl

/-- Membership of a splitting vertex in its tree. -/
lemma IsSplittingVertex.mem {u : List α} (hu : IsSplittingVertex T u) : u ∈ T := hu.1

/-- Splitting vertices persist to larger descriptive trees. -/
lemma IsSplittingVertex.mono (hST : S ≤ T) {u : List α} (hu : IsSplittingVertex S u) :
    IsSplittingVertex T u :=
  ⟨hST hu.1, let ⟨a, b, hab, ha, hb⟩ := hu.2; ⟨a, b, hab, hST ha, hST hb⟩⟩

/-- The longest common prefix of two prefix-incomparable nodes of `T` is a splitting vertex. -/
theorem isSplittingVertex_lcp_of_incomparable {u v : List α} (hu : u ∈ T) (hv : v ∈ T)
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) : IsSplittingVertex T (lcp u v) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_append_prefix_lcp_of_incomparable huv hvu
  exact ⟨lcp_mem_of_mem_left hu v, a, b, hab, mem_of_prefix ha hu, mem_of_prefix hb hv⟩

end LcpAndSplitting

section RaysAndSplittingNumber

variable {α : Type*} {S T : tree α}

/-- A maximal ray of a descriptive tree `T : Descriptive.tree α`: either a terminal node of `T`
or an infinite branch in `body T`. -/
abbrev Ray (T : tree α) : Type _ :=
  {u : List α // IsTerminal T u} ⊕ {f : ℕ → α // f ∈ body T}

private lemma nonempty_ray_of_nil_mem (h0 : [] ∈ T) : Nonempty (Ray T) := by
  by_cases hP : IsPruned T
  · exact ⟨Sum.inr ⟨hP.branch h0, hP.branch_mem_body h0⟩⟩
  · obtain ⟨u, hu⟩ := not_forall.mp (isPruned_iff_forall_not_isTerminal.not.mp hP)
    exact ⟨Sum.inl ⟨u, not_not.mp hu⟩⟩

/-- Number of splitting vertices of `T` along a maximal ray `r : Ray T`, valued in `ℕ∞`. -/
noncomputable def raySplittingNumber (T : tree α) (r : Ray T) : ℕ∞ := by
  classical
  exact match r with
    | Sum.inl u =>
      (((Finset.range u.1.length).filter
        (fun k ↦ IsSplittingVertex T (u.1.take k))).card : ℕ∞)
    | Sum.inr f =>
      ⨆ m : ℕ, (((Finset.range m).filter
        (fun k ↦ IsSplittingVertex T (seqPrefix f.1 k))).card : ℕ∞)

lemma raySplittingNumber_def (T : tree α) (r : Ray T) :
    raySplittingNumber T r = by
      classical
      exact match r with
        | Sum.inl u =>
          (((Finset.range u.1.length).filter
            (fun k ↦ IsSplittingVertex T (u.1.take k))).card : ℕ∞)
        | Sum.inr f =>
          ⨆ m : ℕ, (((Finset.range m).filter
            (fun k ↦ IsSplittingVertex T (seqPrefix f.1 k))).card : ℕ∞) := by rfl

lemma raySplittingNumber_inl (T : tree α) (u : {u : List α // IsTerminal T u})
    [DecidablePred fun k ↦ IsSplittingVertex T (u.1.take k)] :
    raySplittingNumber T (Sum.inl u) =
      (((Finset.range u.1.length).filter
        (fun k ↦ IsSplittingVertex T (u.1.take k))).card : ℕ∞) := by
  rw [raySplittingNumber_def]; dsimp only
  congr 2; ext k; simp

lemma raySplittingNumber_inr (T : tree α) (f : {f : ℕ → α // f ∈ body T})
    [DecidablePred fun k ↦ IsSplittingVertex T (seqPrefix f.1 k)] :
    raySplittingNumber T (Sum.inr f) =
      ⨆ m : ℕ, (((Finset.range m).filter
        (fun k ↦ IsSplittingVertex T (seqPrefix f.1 k))).card : ℕ∞) := by
  rw [raySplittingNumber_def]; dsimp only
  refine iSup_congr fun m ↦ ?_
  congr 2; ext k; simp

private lemma natCast_le_iSup_enat_iff {ι : Sort*} {f : ι → ℕ∞} {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ ⨆ i, f i ↔ ∃ i, ((n + 1 : ℕ) : ℕ∞) ≤ f i := by
  have hlt : ∀ a : ℕ∞, ((n + 1 : ℕ) : ℕ∞) ≤ a ↔ (n : ℕ∞) < a := fun a ↦ by
    cases a with | top => simp | coe m => norm_cast
  rw [hlt, lt_iSup_iff]; simp_rw [← hlt]

private lemma natCast_le_iSup_natCast_iff {ι : Sort*} [Nonempty ι] {c : ι → ℕ} {n : ℕ} :
    (n : ℕ∞) ≤ ⨆ i, (c i : ℕ∞) ↔ ∃ i, n ≤ c i := by
  cases n with
  | zero => exact ⟨fun _ ↦ ⟨Classical.arbitrary ι, Nat.zero_le _⟩, fun _ ↦ zero_le⟩
  | succ k => exact natCast_le_iSup_enat_iff.trans (by norm_cast)

private lemma raySplittingNumber_eq_zero_of_no_split (hno : ∀ u : List α, ¬ IsSplittingVertex T u)
    (r : Ray T) : raySplittingNumber T r = 0 := by
  classical
  rcases r with u | f
  · rw [raySplittingNumber_inl, Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hno _]; simp
  · rw [raySplittingNumber_inr]
    exact iSup_eq_bot.mpr fun m ↦ by
      rw [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hno _]; simp

/-- Splitting number of a tree `T` at a vertex `v`, defined as the supremum over subtrees
`S ≤ subAt T v` containing `[]` of the infimum of `raySplittingNumber S r` over maximal rays of
`S`. -/
noncomputable def vertexSplittingNumber (T : tree α) (v : List α) : ℕ∞ :=
  ⨆ (S : tree α) (_ : [] ∈ S) (_ : S ≤ subAt T v), ⨅ r : Ray S, raySplittingNumber S r

lemma vertexSplittingNumber_def (T : tree α) (v : List α) :
    vertexSplittingNumber T v =
      ⨆ (S : tree α) (_ : [] ∈ S) (_ : S ≤ subAt T v), ⨅ r : Ray S, raySplittingNumber S r := by
  rfl

/-- Splitting number of a descriptive tree `T`, defined as the supremum of `vertexSplittingNumber`
over all nodes `v ∈ T`. -/
noncomputable def splittingNumber (T : tree α) : ℕ∞ :=
  ⨆ v ∈ T, vertexSplittingNumber T v

lemma splittingNumber_def (T : tree α) :
    splittingNumber T = ⨆ v ∈ T, vertexSplittingNumber T v := by rfl

/-- If `v ∉ T`, then `vertexSplittingNumber T v = 0`. -/
lemma vertexSplittingNumber_eq_zero_of_notMem {v : List α} (hv : v ∉ T) :
    vertexSplittingNumber T v = 0 := by
  rw [vertexSplittingNumber_def]
  refine iSup_eq_bot.mpr fun S ↦ iSup_eq_bot.mpr fun hS0 ↦ iSup_eq_bot.mpr fun hSsub ↦ ?_
  exact False.elim (hv (by simpa using (mem_subAt T v []).mp (hSsub hS0)))

/-- Inductive binary-splitting characterization at depth `n` below vertex `v` in `T`. -/
def HasSplitAtLeast (T : tree α) : List α → ℕ → Prop
  | v, 0 => v ∈ T
  | v, n + 1 =>
    ∃ w ∈ T, v <+: w ∧ ∃ a b : α, a ≠ b ∧
      HasSplitAtLeast T (w ++ [a]) n ∧ HasSplitAtLeast T (w ++ [b]) n

lemma hasSplitAtLeast_def (T : tree α) (v : List α) (n : ℕ) :
    HasSplitAtLeast T v n = match n with
      | 0 => v ∈ T
      | m + 1 =>
        ∃ w ∈ T, v <+: w ∧ ∃ a b : α, a ≠ b ∧
          HasSplitAtLeast T (w ++ [a]) m ∧ HasSplitAtLeast T (w ++ [b]) m := by
  cases n <;> rfl

@[simp, grind =] lemma hasSplitAtLeast_zero (T : tree α) (v : List α) :
    HasSplitAtLeast T v 0 ↔ v ∈ T := by rfl

@[simp, grind =] lemma hasSplitAtLeast_succ (T : tree α) (v : List α) (n : ℕ) :
    HasSplitAtLeast T v (n + 1) ↔
      ∃ w ∈ T, v <+: w ∧ ∃ a b : α, a ≠ b ∧
        HasSplitAtLeast T (w ++ [a]) n ∧ HasSplitAtLeast T (w ++ [b]) n := by rfl

/-- `HasSplitAtLeast T v n` implies `v ∈ T`. -/
lemma HasSplitAtLeast.mem {v : List α} {n : ℕ} (h : HasSplitAtLeast T v n) : v ∈ T := by
  cases n with
  | zero => exact h
  | succ _ => obtain ⟨w, hw, hvw, _⟩ := h; exact mem_of_prefix hvw hw

/-- `HasSplitAtLeast` is monotone with respect to tree inclusion. -/
lemma HasSplitAtLeast.mono (hST : S ≤ T) {v : List α} {n : ℕ} (h : HasSplitAtLeast S v n) :
    HasSplitAtLeast T v n := by
  induction n generalizing v with
  | zero => exact hST h
  | succ _ ih =>
    obtain ⟨w, hw, hvw, a, b, hab, ha, hb⟩ := h
    exact ⟨w, hST hw, hvw, a, b, hab, ih ha, ih hb⟩

/-- `HasSplitAtLeast` is antitone with respect to the prefix order on vertices. -/
lemma HasSplitAtLeast.antitone_prefix {u v : List α} (hvu : v <+: u) {n : ℕ}
    (h : HasSplitAtLeast T u n) : HasSplitAtLeast T v n := by
  cases n with
  | zero => exact mem_of_prefix hvu h
  | succ _ =>
    obtain ⟨w, hw, huw, a, b, hab, ha, hb⟩ := h
    exact ⟨w, hw, hvu.trans huw, a, b, hab, ha, hb⟩

private lemma take_append_add (u z : List α) (j : ℕ) :
    (u ++ z).take (u.length + j) = u ++ z.take j := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma card_insert_image_ge {F G : Finset ℕ} {p0 m n : ℕ}
    (hsub : insert p0 (F.image (fun j ↦ m + j)) ⊆ G)
    (hnot : ∀ j, m + j ≠ p0) (hF : n ≤ F.card) : n + 1 ≤ G.card := by
  have hnot' : p0 ∉ F.image (fun j ↦ m + j) := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun j _ ↦ hnot j
  have hinj : Function.Injective (fun j ↦ m + j) := fun _ _ h ↦ Nat.add_left_cancel h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot', Finset.card_image_of_injective F hinj] at hle
  exact Nat.le_trans (Nat.succ_le_succ hF) hle

private lemma card_subset_insert_image_le {F G : Finset ℕ} {p0 m n : ℕ}
    (hsub : G ⊆ insert p0 (F.image (fun j ↦ m + j))) (hG : n + 1 ≤ G.card) : n ≤ F.card := by
  have hle : G.card ≤ 1 + F.card := calc
    G.card ≤ (insert p0 (F.image (fun j ↦ m + j))).card := Finset.card_le_card hsub
    _ ≤ (F.image (fun j ↦ m + j)).card + 1 := Finset.card_insert_le _ _
    _ ≤ F.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + F.card := Nat.add_comm _ _
  omega

private lemma isSplittingVertex_pullSub {S : tree α} (p u : List α)
    (h : IsSplittingVertex S u) : IsSplittingVertex (pullSub S p) (p ++ u) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.2
  exact ⟨mem_pullSub_append.mpr h.1, a, b, hab,
    by rw [List.append_assoc]; exact mem_pullSub_append.mpr ha,
    by rw [List.append_assoc]; exact mem_pullSub_append.mpr hb⟩

private lemma isSplittingVertex_subAt_of_append {S : tree α} {p u : List α}
    (h : IsSplittingVertex S (p ++ u)) : IsSplittingVertex (subAt S p) u := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.2
  exact ⟨h.1, a, b, hab, by simpa [List.append_assoc] using ha,
    by simpa [List.append_assoc] using hb⟩

private lemma notMem_pullSub_append_ne {Sc : tree α} {p z : List α} {c d : α} (hcd : c ≠ d) :
    (p ++ [c]) ++ z ∉ pullSub Sc (p ++ [d]) := by
  intro hmem
  obtain ⟨_, _, heq⟩ := (mem_pullSub_long (by simp)).mp hmem
  have heq' := congrArg (fun l ↦ l[p.length]?) heq
  simp only [List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at heq'
  exact hcd (Option.some.inj heq')

private lemma seqPrefix_prependWord_add (u : List α) (g : ℕ → α) (j : ℕ) :
    seqPrefix (prependWord u g) (u.length + j) = u ++ seqPrefix g j := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [getElem_seqPrefix]
  rcases lt_or_ge i u.length with hiu | hiu
  · rw [prependWord_apply_of_lt hiu, List.getElem_append_left hiu]
  · rw [prependWord_apply_of_le hiu, List.getElem_append_right hiu, getElem_seqPrefix]

private lemma raySplittingNumber_inl_branch_ge {S Sc : tree α} {p u : List α} {c : α} {n : ℕ}
    (hSc_le : pullSub Sc (p ++ [c]) ≤ S) (hSplit_p : IsSplittingVertex S p)
    (hSc_ray : ∀ r : Ray Sc, (n : ℕ∞) ≤ raySplittingNumber Sc r)
    (hu : IsTerminal S u) (hz_eq : ∃ z, z ∈ Sc ∧ u = (p ++ [c]) ++ z) :
    ((n + 1 : ℕ) : ℕ∞) ≤ raySplittingNumber S (Sum.inl ⟨u, hu⟩) := by
  classical
  obtain ⟨z, hz_mem, rfl⟩ := hz_eq
  have hz_term : IsTerminal Sc z := ⟨hz_mem, fun ⟨e, he⟩ ↦
    hu.2 ⟨e, hSc_le (by rw [List.append_assoc]; exact mem_pullSub_append.mpr he)⟩⟩
  have hF :
      n ≤ ((Finset.range z.length).filter (fun j ↦ IsSplittingVertex Sc (z.take j))).card := by
    simpa [raySplittingNumber_inl] using hSc_ray (Sum.inl ⟨z, hz_term⟩)
  let F := (Finset.range z.length).filter (fun j ↦ IsSplittingVertex Sc (z.take j))
  let G := (Finset.range ((p ++ [c]) ++ z).length).filter
    (fun k ↦ IsSplittingVertex S (((p ++ [c]) ++ z).take k))
  have hsub : insert p.length (F.image (fun j ↦ p.length + 1 + j)) ⊆ G := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk_im
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp), ?_⟩
      simpa [List.append_assoc, List.take_append_of_le_length] using hSplit_p
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk_im
      obtain ⟨hj_len, hj_sp⟩ := Finset.mem_filter.mp hj
      have hj_lt : j < z.length := Finset.mem_range.mp hj_len
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), ?_⟩
      rw [show ((p ++ [c]) ++ z).take (p.length + 1 + j) = (p ++ [c]) ++ z.take j by
        simpa using take_append_add (p ++ [c]) z j]
      exact (isSplittingVertex_pullSub (p ++ [c]) (z.take j) hj_sp).mono hSc_le
  rw [raySplittingNumber_inl]
  exact_mod_cast card_insert_image_ge hsub (fun j ↦ by omega) hF

private lemma raySplittingNumber_inr_branch_ge {S Sc Sd : tree α} {p : List α} {c d : α} {n : ℕ}
    (hcd : c ≠ d) (hS_eq : S = pullSub Sc (p ++ [c]) ⊔ pullSub Sd (p ++ [d]))
    (hSplit_p : IsSplittingVertex S p)
    (hSc_ray : ∀ r : Ray Sc, (n : ℕ∞) ≤ raySplittingNumber Sc r)
    (f : ℕ → α) (hf : f ∈ body S) (hf_pref : seqPrefix f (p.length + 1) = p ++ [c]) :
    ((n + 1 : ℕ) : ℕ∞) ≤ raySplittingNumber S (Sum.inr ⟨f, hf⟩) := by
  classical
  let g : ℕ → α := fun i ↦ f (p.length + 1 + i)
  have hfg : ∀ m : ℕ, seqPrefix f (p.length + 1 + m) = (p ++ [c]) ++ seqPrefix g m := fun m ↦ by
    refine List.ext_getElem (by simp; omega) fun i _ _ ↦ ?_
    rw [getElem_seqPrefix]
    rcases lt_or_ge i (p.length + 1) with hi | hi
    · rw [List.getElem_append_left (by simpa using hi)]
      have hget := congrArg (fun l ↦ l[i]?) hf_pref
      simp only [List.getElem?_eq_getElem (by simpa using hi :
          i < (seqPrefix f (p.length + 1)).length),
        List.getElem?_eq_getElem (by simpa using hi : i < (p ++ [c]).length),
        getElem_seqPrefix] at hget
      exact Option.some.inj hget
    · rw [List.getElem_append_right (by simpa using hi), getElem_seqPrefix]
      simp [g, Nat.add_sub_cancel' hi]
  have hg_body : g ∈ body Sc := fun m ↦ by
    have hmemS : (p ++ [c]) ++ seqPrefix g m ∈ S := hfg m ▸ hf (p.length + 1 + m)
    rw [hS_eq] at hmemS
    rcases hmemS with hc | hd
    · exact mem_pullSub_append.mp hc
    · exact False.elim (notMem_pullSub_append_ne hcd hd)
  have hg_ge := hSc_ray (Sum.inr ⟨g, hg_body⟩)
  rw [raySplittingNumber_inr] at hg_ge ⊢
  obtain ⟨m, hm⟩ := natCast_le_iSup_natCast_iff.mp hg_ge
  let F := (Finset.range m).filter (fun j ↦ IsSplittingVertex Sc (seqPrefix g j))
  let G := (Finset.range (p.length + 1 + m)).filter
    (fun k ↦ IsSplittingVertex S (seqPrefix f k))
  have hSc_le : pullSub Sc (p ++ [c]) ≤ S := by rw [hS_eq]; exact le_sup_left
  have hsub : insert p.length (F.image (fun j ↦ p.length + 1 + j)) ⊆ G := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk_im
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hseq_p : seqPrefix f p.length = p := by
        simpa [take_seqPrefix, List.take_append_of_le_length] using
          congrArg (List.take p.length) hf_pref
      rwa [hseq_p]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk_im
      obtain ⟨hj_len, hj_sp⟩ := Finset.mem_filter.mp hj
      have hj_lt : j < m := Finset.mem_range.mp hj_len
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hfg j]; exact (isSplittingVertex_pullSub (p ++ [c]) (seqPrefix g j) hj_sp).mono hSc_le
  exact le_iSup_of_le (p.length + 1 + m)
    (by exact_mod_cast card_insert_image_ge hsub (fun j ↦ by omega) hm)

private lemma exists_subtree_of_hasSplitAtLeast {T : tree α} {v : List α} {n : ℕ}
    (h : HasSplitAtLeast T v n) :
    ∃ S : tree α, [] ∈ S ∧ S ≤ subAt T v ∧ ∀ r : Ray S, (n : ℕ∞) ≤ raySplittingNumber S r := by
  induction n generalizing v with
  | zero =>
    refine ⟨rootOnlyTree α, by simp, fun u hu ↦ ?_, fun _ ↦ zero_le⟩
    obtain rfl := mem_rootOnlyTree_iff.mp hu
    exact (mem_subAt T v []).mpr (by simpa using h)
  | succ n ih =>
    -- Step 1: Assemble the two inductive child subtrees below `p` into a single subtree `S`.
    obtain ⟨w, _, hvw, a, b, hab, ha, hb⟩ := h; obtain ⟨p, rfl⟩ := hvw
    obtain ⟨Sa, hSa0, hSa_sub, hSa_ray⟩ := ih ha
    obtain ⟨Sb, hSb0, hSb_sub, hSb_ray⟩ := ih hb
    let S : tree α := pullSub Sa (p ++ [a]) ⊔ pullSub Sb (p ++ [b])
    have hSa_le : pullSub Sa (p ++ [a]) ≤ S := le_sup_left
    have hSb_le : pullSub Sb (p ++ [b]) ≤ S := le_sup_right
    have hpa : p ++ [a] ∈ S := hSa_le (mem_pullSub_self.mpr hSa0)
    have hpb : p ++ [b] ∈ S := hSb_le (mem_pullSub_self.mpr hSb0)
    have hSplit_p : IsSplittingVertex S p := ⟨mem_of_append hpa, a, b, hab, hpa, hpb⟩
    refine ⟨S, mem_of_prefix List.nil_prefix hpa, sup_le
      (by rw [pullSub_adjunction, subAt_append, ← List.append_assoc]; exact hSa_sub)
      (by rw [pullSub_adjunction, subAt_append, ← List.append_assoc]; exact hSb_sub), fun r ↦ ?_⟩
    rcases r with ⟨u, hu⟩ | ⟨f, hf⟩
    · -- Step 2: Every terminal ray of `S` extends strictly past `p` into `Sa` or `Sb`.
      have hlong : p.length + 1 ≤ u.length := by
        by_contra! hlt
        have hlt' : u.length < (p ++ [a]).length := by simp; omega
        have hltb : u.length < (p ++ [b]).length := by simp; omega
        have hle : u.length ≤ p.length := Nat.lt_succ_iff.mp hlt
        have hshort : ∀ {Sc : tree α} {c : α}, u.length ≤ (p ++ [c]).length →
            u ∈ pullSub Sc (p ++ [c]) → u <+: p := by
          intro Sc c hlen hmem
          have h1 := ((mem_pullSub_short hlen).mp hmem).1
          rw [List.prefix_iff_eq_take] at h1; rw [h1, List.take_append_of_le_length hle]
          exact List.take_prefix _ _
        have hup : u <+: p := by
          rcases hu.1 with ha_m | hb_m
          · exact hshort hlt'.le ha_m
          · exact hshort hltb.le hb_m
        rcases eq_or_lt_of_le hle with hlen | hlt''
        · rw [hup.eq_of_length hlen] at hu; exact hu.2 ⟨a, hpa⟩
        · obtain ⟨t, ht⟩ := hup
          cases t with
          | nil => rw [List.append_nil] at ht; subst ht; exact absurd hlt'' (Nat.lt_irrefl _)
          | cons d t' =>
            refine hu.2 ⟨d, mem_of_prefix ?_ hSplit_p.1⟩
            exact ⟨t', by simpa [List.append_assoc] using ht⟩
      rcases hu.1 with ha_m | hb_m
      · exact raySplittingNumber_inl_branch_ge hSa_le hSplit_p hSa_ray hu
          ((mem_pullSub_long (by
            rw [List.length_append, List.length_singleton]; exact hlong)).mp ha_m)
      · exact raySplittingNumber_inl_branch_ge hSb_le hSplit_p hSb_ray hu
          ((mem_pullSub_long (by
            rw [List.length_append, List.length_singleton]; exact hlong)).mp hb_m)
    · -- Step 3: Every infinite branch of `S` passes through `p ++ [a]` or `p ++ [b]`.
      have hf_eq : ∀ {Sc : tree α} {c : α},
          seqPrefix f (p.length + 1) ∈ pullSub Sc (p ++ [c]) →
          seqPrefix f (p.length + 1) = p ++ [c] := by
        intro Sc c hmem
        obtain ⟨z, _, hz⟩ := (mem_pullSub_long (by simp)).mp hmem
        have hz_nil : z = [] := by
          have hlen := congrArg List.length hz
          rw [length_seqPrefix, List.length_append, List.length_append,
            List.length_singleton] at hlen
          exact List.length_eq_zero_iff.mp (by omega)
        simpa [hz_nil] using hz
      rcases hf (p.length + 1) with ha_m | hb_m
      · exact raySplittingNumber_inr_branch_ge hab rfl hSplit_p hSa_ray f hf (hf_eq ha_m)
      · exact raySplittingNumber_inr_branch_ge hab.symm (sup_comm _ _) hSplit_p hSb_ray f hf
          (hf_eq hb_m)

private lemma hasSplitAtLeast_child_of_minimal_split {S T : tree α} {v p : List α} {c : α}
    {n : ℕ} (hSsub : S ≤ subAt T v)
    (hmin : ∀ q : List α, IsSplittingVertex S q → p.length ≤ q.length)
    (hS_ray : ∀ r : Ray S, ((n + 1 : ℕ) : ℕ∞) ≤ raySplittingNumber S r) (hpc : p ++ [c] ∈ S)
    (ih : ∀ {T' : tree α} {v' : List α}, v' ∈ T' →
      ((n : ℕ) : ℕ∞) ≤ vertexSplittingNumber T' v' → HasSplitAtLeast T' v' n) :
    HasSplitAtLeast T ((v ++ p) ++ [c]) n := by
  let Sc := subAt S (p ++ [c])
  have hSc0 : [] ∈ Sc := by simpa [Sc] using hpc
  have hSc_sub : Sc ≤ subAt T ((v ++ p) ++ [c]) := by
    rw [List.append_assoc, ← subAt_append]; exact fun _ hu ↦ hSsub hu
  -- Step 1: Show every maximal ray of `Sc := subAt S (p ++ [c])` retains at least `n` splits.
  have hSc_ray : ∀ r : Ray Sc, (n : ℕ∞) ≤ raySplittingNumber Sc r := by
    classical
    intro r
    rcases r with ⟨z, hz⟩ | ⟨g, hg⟩
    · have hz_term : IsTerminal S ((p ++ [c]) ++ z) :=
        ⟨(mem_subAt S (p ++ [c]) z).mp hz.1,
          fun ⟨e, he⟩ ↦ hz.2 ⟨e, by simpa [Sc, List.append_assoc] using he⟩⟩
      have hS_ge := hS_ray (Sum.inl ⟨(p ++ [c]) ++ z, hz_term⟩)
      rw [raySplittingNumber_inl] at hS_ge; rw [raySplittingNumber_inl]
      have hcard_ge : n + 1 ≤ ((Finset.range ((p ++ [c]) ++ z).length).filter
          (fun k ↦ IsSplittingVertex S (((p ++ [c]) ++ z).take k))).card := by
        exact_mod_cast hS_ge
      let G := (Finset.range ((p ++ [c]) ++ z).length).filter
        (fun k ↦ IsSplittingVertex S (((p ++ [c]) ++ z).take k))
      let F := (Finset.range z.length).filter (fun j ↦ IsSplittingVertex Sc (z.take j))
      have hsub : G ⊆ insert p.length (F.image (fun j ↦ p.length + 1 + j)) := by
        intro k hk
        obtain ⟨hk_lt, hk_sp⟩ := Finset.mem_filter.mp hk
        have hk_len : k < p.length + 1 + z.length := by
          have := Finset.mem_range.mp hk_lt; simp at this; omega
        have hnot_lt : ¬ k < p.length := fun hlt ↦
          absurd (hmin _ hk_sp) (not_le_of_gt (by rw [List.length_take]; omega))
        rcases eq_or_lt_of_le (not_lt.mp hnot_lt) with rfl | hk_gt
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨k - (p.length + 1), ?_, by omega⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have htake : ((p ++ [c]) ++ z).take k = (p ++ [c]) ++ z.take (k - (p.length + 1)) := by
            have hlen : (p ++ [c]).length + (k - (p.length + 1)) = k := by simp; omega
            nth_rw 1 [← hlen]; exact take_append_add (p ++ [c]) z (k - (p.length + 1))
          rw [htake] at hk_sp; exact isSplittingVertex_subAt_of_append hk_sp
      exact_mod_cast card_subset_insert_image_le hsub hcard_ge
    · let f := prependWord (p ++ [c]) g
      have hf : f ∈ body S := by rw [← mem_preimage, ← body_subAt]; exact hg
      have hS_ge := hS_ray (Sum.inr ⟨f, hf⟩)
      rw [raySplittingNumber_inr] at hS_ge
      obtain ⟨m, hm⟩ := natCast_le_iSup_natCast_iff.mp hS_ge
      let G := (Finset.range m).filter (fun k ↦ IsSplittingVertex S (seqPrefix f k))
      let F := (Finset.range m).filter (fun j ↦ IsSplittingVertex Sc (seqPrefix g j))
      have hsub : G ⊆ insert p.length (F.image (fun j ↦ p.length + 1 + j)) := by
        intro k hk
        obtain ⟨hk_lt, hk_sp⟩ := Finset.mem_filter.mp hk
        have hk_m : k < m := Finset.mem_range.mp hk_lt
        have hnot_lt : ¬ k < p.length := fun hlt ↦
          absurd (hmin _ hk_sp) (not_le_of_gt (by simpa using hlt))
        rcases eq_or_lt_of_le (not_lt.mp hnot_lt) with rfl | hk_gt
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨k - (p.length + 1), ?_, by omega⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have hseq : seqPrefix f k = (p ++ [c]) ++ seqPrefix g (k - (p.length + 1)) := by
            have hlen : (p ++ [c]).length + (k - (p.length + 1)) = k := by simp; omega
            nth_rw 1 [← hlen]; exact seqPrefix_prependWord_add (p ++ [c]) g (k - (p.length + 1))
          rw [hseq] at hk_sp; exact isSplittingVertex_subAt_of_append hk_sp
      rw [raySplittingNumber_inr]
      exact le_iSup_of_le m (by exact_mod_cast card_subset_insert_image_le hsub hm)
  -- Step 2: Conclude via the lower bound on `vertexSplittingNumber T ((v ++ p) ++ [c])`.
  have hvpc : (v ++ p) ++ [c] ∈ T := by
    rw [List.append_assoc]; exact (mem_subAt T v (p ++ [c])).mp (hSsub hpc)
  have hle_vtx : (n : ℕ∞) ≤ vertexSplittingNumber T ((v ++ p) ++ [c]) := by
    rw [vertexSplittingNumber_def]
    exact le_iSup_of_le Sc <| le_iSup_of_le hSc0 <| le_iSup_of_le hSc_sub <| le_iInf hSc_ray
  exact ih hvpc hle_vtx

private lemma hasSplitAtLeast_of_natCast_le_vertexSplittingNumber :
    ∀ (n : ℕ) {T : tree α} {v : List α}, v ∈ T →
      ((n : ℕ) : ℕ∞) ≤ vertexSplittingNumber T v → HasSplitAtLeast T v n
  | 0, _, _, hv, _ => hv
  | n + 1, T, v, _, hle => by
    classical
    rw [vertexSplittingNumber_def] at hle
    obtain ⟨S, hle⟩ := natCast_le_iSup_enat_iff.mp hle
    obtain ⟨hS0, hle⟩ := natCast_le_iSup_enat_iff.mp hle
    obtain ⟨hSsub, hSinf⟩ := natCast_le_iSup_enat_iff.mp hle
    have hS_ray : ∀ r : Ray S, ((n + 1 : ℕ) : ℕ∞) ≤ raySplittingNumber S r := le_iInf_iff.mp hSinf
    have hex_split : ∃ k : ℕ, ∃ p : List α, IsSplittingVertex S p ∧ p.length = k := by
      by_contra hno; push Not at hno
      obtain ⟨r⟩ := nonempty_ray_of_nil_mem hS0
      have hge := hS_ray r
      rw [raySplittingNumber_eq_zero_of_no_split (fun u hu ↦ hno u.length u hu rfl) r] at hge
      exact absurd hge (by simp)
    obtain ⟨p, hp, hplen⟩ := Nat.find_spec hex_split
    have hmin : ∀ q : List α, IsSplittingVertex S q → p.length ≤ q.length := fun q hq ↦ by
      rw [hplen]; exact Nat.find_min' hex_split ⟨q, hq, rfl⟩
    obtain ⟨a, b, hab, hpa, hpb⟩ := hp.2
    have ha := hasSplitAtLeast_child_of_minimal_split hSsub hmin hS_ray hpa
      (fun hv' hle' ↦ hasSplitAtLeast_of_natCast_le_vertexSplittingNumber n hv' hle')
    have hb := hasSplitAtLeast_child_of_minimal_split hSsub hmin hS_ray hpb
      (fun hv' hle' ↦ hasSplitAtLeast_of_natCast_le_vertexSplittingNumber n hv' hle')
    exact ⟨v ++ p, mem_of_append ha.mem, List.prefix_append v p, a, b, hab, ha, hb⟩

/-- **Unconditional binary-splitting characterization**: for any vertex `v ∈ T`,
`((n : ℕ) : ℕ∞) ≤ vertexSplittingNumber T v` if and only if `HasSplitAtLeast T v n`. -/
theorem natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast (T : tree α) {v : List α}
    (hv : v ∈ T) (n : ℕ) :
    ((n : ℕ) : ℕ∞) ≤ vertexSplittingNumber T v ↔ HasSplitAtLeast T v n := by
  refine ⟨hasSplitAtLeast_of_natCast_le_vertexSplittingNumber n hv, fun h ↦ ?_⟩
  obtain ⟨S, hS0, hSsub, hSray⟩ := exists_subtree_of_hasSplitAtLeast h
  rw [vertexSplittingNumber_def]
  exact le_iSup_of_le S <| le_iSup_of_le hS0 <| le_iSup_of_le hSsub <| le_iInf hSray

/-- Characterization of `HasSplitAtLeast T v n` without a separate membership hypothesis. -/
theorem hasSplitAtLeast_iff_mem_and_natCast_le (T : tree α) (v : List α) (n : ℕ) :
    HasSplitAtLeast T v n ↔ v ∈ T ∧ ((n : ℕ) : ℕ∞) ≤ vertexSplittingNumber T v :=
  ⟨fun h ↦ ⟨h.mem, (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T h.mem n).mpr h⟩,
    fun ⟨hv, hle⟩ ↦ (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T hv n).mp hle⟩

/-- For positive counts `n + 1`, `((n + 1 : ℕ) : ℕ∞) ≤ vertexSplittingNumber T v` is equivalent
to `HasSplitAtLeast T v (n + 1)` for every word `v : List α`. -/
theorem succ_natCast_le_vertexSplittingNumber_iff (T : tree α) (v : List α) (n : ℕ) :
    (((n + 1 : ℕ) : ℕ∞)) ≤ vertexSplittingNumber T v ↔ HasSplitAtLeast T v (n + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((hasSplitAtLeast_iff_mem_and_natCast_le T v (n + 1)).mp h).2⟩
  by_cases hv : v ∈ T
  · exact (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T hv (n + 1)).mp h
  · rw [vertexSplittingNumber_eq_zero_of_notMem hv] at h; exact absurd h (by simp)

private lemma enat_le_iff_forall_natCast_le {x y : ℕ∞} :
    x ≤ y ↔ ∀ n : ℕ, ((n : ℕ) : ℕ∞) ≤ x → ((n : ℕ) : ℕ∞) ≤ y := by
  refine ⟨fun hxy n hnx ↦ hnx.trans hxy, fun h ↦ ?_⟩
  cases x with
  | top =>
    rw [top_le_iff]; by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hle := h (m + 1) le_top; rw [← hm] at hle
    exact absurd (by exact_mod_cast hle : m + 1 ≤ m) (Nat.not_succ_le_self m)
  | coe m => exact h m le_rfl

/-- `vertexSplittingNumber T` is antitone with respect to the prefix order on vertices. -/
theorem vertexSplittingNumber_antitone_prefix {T : tree α} {u v : List α} (hvu : v <+: u) :
    vertexSplittingNumber T u ≤ vertexSplittingNumber T v := by
  refine enat_le_iff_forall_natCast_le.mpr fun n hn ↦ ?_
  cases n with
  | zero => exact zero_le
  | succ k =>
    exact (succ_natCast_le_vertexSplittingNumber_iff T v k).mpr
      (((succ_natCast_le_vertexSplittingNumber_iff T u k).mp hn).antitone_prefix hvu)

/-- If `u, u' ∈ T` are prefix-incomparable extensions of `v`, then
`min (vertexSplittingNumber T u) (vertexSplittingNumber T u') + 1 ≤ vertexSplittingNumber T v`. -/
theorem vertexSplittingNumber_add_one_le_of_incomparable {T : tree α} {u u' v : List α}
    (hu : u ∈ T) (hu' : u' ∈ T) (hvu : v <+: u) (hvu' : v <+: u')
    (h1 : ¬ u <+: u') (h2 : ¬ u' <+: u) :
    min (vertexSplittingNumber T u) (vertexSplittingNumber T u') + 1 ≤
      vertexSplittingNumber T v := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_append_prefix_lcp_of_incomparable h1 h2
  have hvw : v <+: lcp u u' := prefix_lcp_iff.mpr ⟨hvu, hvu'⟩
  refine enat_le_iff_forall_natCast_le.mpr fun n hn ↦ ?_
  cases n with
  | zero => exact zero_le
  | succ k =>
    have hk_min :
        ((k : ℕ) : ℕ∞) ≤ min (vertexSplittingNumber T u) (vertexSplittingNumber T u') := by
      cases hmin : min (vertexSplittingNumber T u) (vertexSplittingNumber T u') with
      | top => simp
      | coe m =>
        rw [hmin] at hn
        exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hn : k + 1 ≤ m + 1)
    have hsp_u := (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T hu k).mp
      (hk_min.trans (min_le_left _ _))
    have hsp_u' := (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T hu' k).mp
      (hk_min.trans (min_le_right _ _))
    exact (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T (mem_of_prefix hvu hu)
      (k + 1)).mpr ⟨lcp u u', lcp_mem_of_mem_left hu u', hvw, a, b, hab,
        hsp_u.antitone_prefix ha, hsp_u'.antitone_prefix hb⟩

/-- On a nonempty tree (`[] ∈ T`), the global splitting number equals
`vertexSplittingNumber T []`. -/
theorem splittingNumber_eq_vertexSplittingNumber_nil (h0 : [] ∈ T) :
    splittingNumber T = vertexSplittingNumber T [] := by
  rw [splittingNumber_def]
  exact le_antisymm (iSup₂_le fun _ _ ↦ vertexSplittingNumber_antitone_prefix List.nil_prefix)
    (le_iSup₂ (f := fun v _ ↦ vertexSplittingNumber T v) [] h0)

/-- Monotonicity of `vertexSplittingNumber` with respect to tree inclusion. -/
@[gcongr]
lemma vertexSplittingNumber_mono (hST : S ≤ T) (v : List α) :
    vertexSplittingNumber S v ≤ vertexSplittingNumber T v := by
  rw [vertexSplittingNumber_def, vertexSplittingNumber_def]
  exact iSup_mono fun R ↦ iSup_mono fun _ ↦
    iSup_le fun hRsub ↦ le_iSup_of_le (hRsub.trans (fun _ hu ↦ hST hu)) le_rfl

/-- Monotonicity of `splittingNumber` with respect to tree inclusion. -/
@[gcongr]
theorem splittingNumber_mono (hST : S ≤ T) : splittingNumber S ≤ splittingNumber T := by
  rw [splittingNumber_def, splittingNumber_def]
  exact iSup₂_le fun v hv ↦ (vertexSplittingNumber_mono hST v).trans
    (le_iSup₂ (f := fun w _ ↦ vertexSplittingNumber T w) v (hST hv))

/-- The set of nodes of `T` whose vertex splitting number equals `N`. -/
def highestSplitSet (T : tree α) (N : ℕ) : Set (List α) :=
  {v ∈ T | vertexSplittingNumber T v = N}

lemma highestSplitSet_def (T : tree α) (N : ℕ) :
    highestSplitSet T N = {v ∈ T | vertexSplittingNumber T v = N} := by rfl

@[simp, grind =]
lemma mem_highestSplitSet_iff {T : tree α} {N : ℕ} {v : List α} :
    v ∈ highestSplitSet T N ↔ v ∈ T ∧ vertexSplittingNumber T v = N := by rfl

/-- If `splittingNumber T = N`, then `highestSplitSet T N` is downward closed under prefixes. -/
theorem highestSplitSet_downward_closed {N : ℕ} (hN : splittingNumber T = N)
    {u v : List α} (hu : u ∈ highestSplitSet T N) (hvu : v <+: u) :
    v ∈ highestSplitSet T N := by
  obtain ⟨huT, huN⟩ := mem_highestSplitSet_iff.mp hu
  have hvT : v ∈ T := mem_of_prefix hvu huT
  have hge : (N : ℕ∞) ≤ vertexSplittingNumber T v :=
    huN ▸ vertexSplittingNumber_antitone_prefix hvu
  have hle : vertexSplittingNumber T v ≤ (N : ℕ∞) := by
    rw [← hN, splittingNumber_def]
    exact le_iSup₂ (f := fun w _ ↦ vertexSplittingNumber T w) v hvT
  exact mem_highestSplitSet_iff.mpr ⟨hvT, le_antisymm hle hge⟩

/-- If `[] ∈ T` and `splittingNumber T = N`, then `highestSplitSet T N` is a chain under
`List.IsPrefix`. -/
theorem isChain_highestSplitSet {N : ℕ} (h0 : [] ∈ T) (hN : splittingNumber T = N) :
    IsChain List.IsPrefix (highestSplitSet T N) := by
  intro u hu u' hu' _
  by_contra hnot; push Not at hnot
  obtain ⟨huT, huN⟩ := mem_highestSplitSet_iff.mp hu
  obtain ⟨hu'T, hu'N⟩ := mem_highestSplitSet_iff.mp hu'
  have hle := vertexSplittingNumber_add_one_le_of_incomparable huT hu'T
    List.nil_prefix List.nil_prefix hnot.1 hnot.2
  rw [huN, hu'N, min_self, ← splittingNumber_eq_vertexSplittingNumber_nil h0, hN] at hle
  exact absurd (by exact_mod_cast hle : N + 1 ≤ N) (Nat.not_succ_le_self N)

/-- If `[] ∈ T` and `splittingNumber T = N`, then `highestSplitSet T N` is either a unique finite
downward-closed prefix `{w | w <+: w₀}` with `w₀ ∈ T`, or the prefix set `Set.range (seqPrefix f)`
of a unique infinite branch `f ∈ body T` (exclusively). -/
theorem exists_ray_eq_highestSplitSet {N : ℕ} (h0 : [] ∈ T) (hN : splittingNumber T = N) :
    Xor
      (∃! w₀ : List α, w₀ ∈ T ∧ highestSplitSet T N = {w | w <+: w₀})
      (∃! f : ℕ → α, f ∈ body T ∧ highestSplitSet T N = Set.range (seqPrefix f)) := by
  have hchain := isChain_highestSplitSet h0 hN
  have hnil : [] ∈ highestSplitSet T N :=
    mem_highestSplitSet_iff.mpr
      ⟨h0, (splittingNumber_eq_vertexSplittingNumber_nil h0).symm.trans hN⟩
  have hdisj : ∀ (w₀ : List α) (f : ℕ → α), highestSplitSet T N = {w | w <+: w₀} →
      highestSplitSet T N = Set.range (seqPrefix f) → False := fun w₀ f hw hf ↦ by
    have hmem : seqPrefix f (w₀.length + 1) ∈ highestSplitSet T N := hf ▸ mem_range_self _
    rw [hw] at hmem; have hlen := hmem.length_le; simp at hlen
  by_cases hmax : ∃ w₀ ∈ highestSplitSet T N, ∀ u ∈ highestSplitSet T N, u <+: w₀
  · -- Step 1: Finite maximal-prefix case (`highestSplitSet T N` has a prefix-maximum `w₀`).
    obtain ⟨w₀, hw₀, htop⟩ := hmax
    have heq : highestSplitSet T N = {w | w <+: w₀} :=
      Set.ext fun w ↦ ⟨fun hw ↦ htop w hw, fun hw ↦ highestSplitSet_downward_closed hN hw₀ hw⟩
    refine Or.inl ⟨⟨w₀, ⟨(mem_highestSplitSet_iff.mp hw₀).1, heq⟩, ?_⟩, ?_⟩
    · rintro w₁ ⟨_, hw₁⟩
      have h1 : w₁ <+: w₀ := by
        change w₁ ∈ ({w | w <+: w₀} : Set (List α)); rw [← heq, hw₁]; exact List.prefix_refl w₁
      have h2 : w₀ <+: w₁ := by
        change w₀ ∈ ({w | w <+: w₁} : Set (List α)); rw [← hw₁, heq]; exact List.prefix_refl w₀
      exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
    · rintro ⟨f, ⟨_, hf⟩, _⟩; exact hdisj w₀ f heq hf
  · -- Step 2: Infinite-chain case — build the unique node of each length and extract `f ∈ body T`.
    push Not at hmax
    have hnext : ∀ u ∈ highestSplitSet T N, ∃ v ∈ highestSplitSet T N, u <+: v ∧ u ≠ v := by
      intro u hu; obtain ⟨v, hv, hnot⟩ := hmax u hu
      rcases eq_or_ne u v with rfl | hne
      · exact False.elim (hnot (List.prefix_refl u))
      · rcases hchain hu hv hne with huv | hvu
        · exact ⟨v, hv, huv, hne⟩
        · exact False.elim (hnot hvu)
    have hex_len : ∀ n : ℕ, ∃! u : List α, u ∈ highestSplitSet T N ∧ u.length = n := fun n ↦ by
      induction n with
      | zero => exact ⟨[], ⟨hnil, rfl⟩, fun _ ⟨_, hu⟩ ↦ List.length_eq_zero_iff.mp hu⟩
      | succ k ih =>
        obtain ⟨u, ⟨hu, hu_len⟩, _⟩ := ih; obtain ⟨v, hv, huv, hne⟩ := hnext u hu
        have hlt : k < v.length :=
          hu_len ▸ lt_of_le_of_ne huv.length_le fun heq ↦ hne (huv.eq_of_length heq)
        let u' := v.take (k + 1)
        have hu'_mem : u' ∈ highestSplitSet T N :=
          highestSplitSet_downward_closed hN hv (List.take_prefix (k + 1) v)
        have hu'_len : u'.length = k + 1 := by simp [u', Nat.min_eq_left hlt]
        refine ⟨u', ⟨hu'_mem, hu'_len⟩, fun w ⟨hw, hw_len⟩ ↦ ?_⟩
        rcases eq_or_ne w u' with rfl | hne'
        · rfl
        · rcases hchain hw hu'_mem hne' with hwu | huw
          · exact hwu.eq_of_length (by rw [hw_len, hu'_len])
          · exact (huw.eq_of_length (by rw [hu'_len, hw_len])).symm
    choose u hu_spec hu_uniq using hex_len
    let f : ℕ → α := fun k ↦ (u (k + 1))[k]'(by rw [(hu_spec (k + 1)).2]; omega)
    have hseq_eq : ∀ n : ℕ, seqPrefix f n = u n := fun n ↦ by
      induction n with
      | zero => rw [seqPrefix_zero]; exact hu_uniq 0 [] ⟨hnil, rfl⟩
      | succ k ih =>
        have htake_mem : (u (k + 1)).take k ∈ highestSplitSet T N :=
          highestSplitSet_downward_closed hN (hu_spec (k + 1)).1 (List.take_prefix k _)
        have htake_len : ((u (k + 1)).take k).length = k := by simp [(hu_spec (k + 1)).2]
        have htake_eq : (u (k + 1)).take k = u k := hu_uniq k _ ⟨htake_mem, htake_len⟩
        have hdrop : u (k + 1) = (u (k + 1)).take k ++ [f k] := by
          refine List.ext_getElem (by simp [(hu_spec (k + 1)).2]) fun i hi₁ _ ↦ ?_
          have hilt_le : i ≤ k :=
            Nat.lt_succ_iff.mp (by simpa [(hu_spec (k + 1)).2] using hi₁)
          rcases lt_or_eq_of_le hilt_le with hilt | rfl
          · rw [List.getElem_append_left (by simp [htake_len, hilt]), List.getElem_take]
          · rw [List.getElem_append_right (by simp [htake_len])]; simp [htake_len, f]
        rw [seqPrefix_succ, ih, ← htake_eq, ← hdrop]
    have hf_body : f ∈ body T := fun n ↦ hseq_eq n ▸ (mem_highestSplitSet_iff.mp (hu_spec n).1).1
    have heq : highestSplitSet T N = Set.range (seqPrefix f) := by
      ext w; exact ⟨fun hw ↦ ⟨w.length, hseq_eq w.length ▸ (hu_uniq w.length w ⟨hw, rfl⟩).symm⟩,
        fun ⟨n, hn⟩ ↦ hn ▸ hseq_eq n ▸ (hu_spec n).1⟩
    refine Or.inr ⟨⟨f, ⟨hf_body, heq⟩, fun g ⟨_, hg⟩ ↦ funext fun k ↦ ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := show seqPrefix f (k + 1) ∈ Set.range (seqPrefix g) from
        hg ▸ heq ▸ mem_range_self (k + 1)
      have hm_len : m = k + 1 := by simpa using congrArg List.length hm
      subst hm_len
      have hget := congrArg (fun l ↦ l[k]?) hm
      simp only [List.getElem?_eq_getElem (by simp : k < (seqPrefix g (k + 1)).length),
        List.getElem?_eq_getElem (by simp : k < (seqPrefix f (k + 1)).length),
        getElem_seqPrefix] at hget
      exact Option.some.inj hget
    · rintro ⟨w₀, ⟨_, hw₀⟩, _⟩; exact hdisj w₀ f hw₀ heq

/-- The root-only descriptive tree has splitting number `0`. -/
theorem splittingNumber_rootOnlyTree (α : Type*) : splittingNumber (rootOnlyTree α) = 0 := by
  rw [splittingNumber_eq_vertexSplittingNumber_nil (by simp)]
  by_contra hne
  obtain ⟨w, _, _, a, _, _, ha, _⟩ :=
    (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast (rootOnlyTree α) (by simp) 1).mp
      (Order.one_le_iff_ne_zero.mpr hne)
  have hmem : w ++ [a] ∈ rootOnlyTree α := ha.mem
  rw [mem_rootOnlyTree_iff] at hmem; simp at hmem

/-- Over a nontrivial alphabet `α`, the full tree `⊤ : tree α` has splitting number `⊤`. -/
theorem splittingNumber_top_of_nontrivial [Nontrivial α] : splittingNumber (⊤ : tree α) = ⊤ := by
  rw [splittingNumber_eq_vertexSplittingNumber_nil trivial]
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hsplit : ∀ (n : ℕ) (v : List α), HasSplitAtLeast (⊤ : tree α) v n := fun n ↦ by
    induction n with
    | zero => intro _; trivial
    | succ n ih => intro v; exact ⟨v, trivial, List.prefix_refl v, a, b, hab, ih _, ih _⟩
  rw [eq_top_iff]
  exact enat_le_iff_forall_natCast_le.mpr fun n _ ↦
    (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast (⊤ : tree α) trivial n).mpr
      (hsplit n [])

end RaysAndSplittingNumber

section HeightAndStickyMaps

variable {α β γ : Type*} {S T : tree α} {T' : tree β} {T'' : tree γ}

/-- Height of a descriptive tree `T : Descriptive.tree α` in `ℕ∞`, defined as the supremum of
node lengths `u.length` over `u ∈ T`. -/
noncomputable def height (T : tree α) : ℕ∞ :=
  ⨆ u ∈ T, (u.length : ℕ∞)

lemma height_def (T : tree α) : height T = ⨆ u ∈ T, (u.length : ℕ∞) := by rfl

@[simp] lemma height_bot : height (⊥ : tree α) = 0 := by
  rw [height_def]; exact iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr fun hu ↦ False.elim hu

@[simp] lemma height_rootOnlyTree (α : Type*) : height (rootOnlyTree α) = 0 := by
  rw [height_def]
  refine iSup_eq_bot.mpr fun u ↦ iSup_eq_bot.mpr fun hu ↦ ?_
  obtain rfl := mem_rootOnlyTree_iff.mp hu; simp

/-- Monotonicity of `height` with respect to tree inclusion. -/
@[gcongr]
lemma height_mono (hST : S ≤ T) : height S ≤ height T := by
  rw [height_def, height_def]
  exact iSup₂_le fun u hu ↦ le_iSup₂ (f := fun v _ ↦ (v.length : ℕ∞)) u (hST hu)

/-- A map `σ : T → T'` between node subtypes of descriptive trees is **sticky** if it preserves
word lengths and prefix order. -/
def IsStickyMap {T : tree α} {T' : tree β} (σ : T → T') : Prop :=
  (∀ u : T, (σ u).1.length = u.1.length) ∧ (∀ u v : T, u.1 <+: v.1 → (σ u).1 <+: (σ v).1)

lemma isStickyMap_def {T : tree α} {T' : tree β} (σ : T → T') :
    IsStickyMap σ =
      ((∀ u : T, (σ u).1.length = u.1.length) ∧
        (∀ u v : T, u.1 <+: v.1 → (σ u).1 <+: (σ v).1)) := by rfl

@[grind =] lemma isStickyMap_iff {T : tree α} {T' : tree β} {σ : T → T'} :
    IsStickyMap σ ↔
      (∀ u : T, (σ u).1.length = u.1.length) ∧
        (∀ u v : T, u.1 <+: v.1 → (σ u).1 <+: (σ v).1) := by rfl

lemma IsStickyMap.length_eq {σ : T → T'} (hσ : IsStickyMap σ) (u : T) :
    (σ u).1.length = u.1.length := hσ.1 u

lemma IsStickyMap.prefix_mono {σ : T → T'} (hσ : IsStickyMap σ) {u v : T} (huv : u.1 <+: v.1) :
    (σ u).1 <+: (σ v).1 := hσ.2 u v huv

lemma isStickyMap_id (T : tree α) : IsStickyMap (id : T → T) := ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

lemma IsStickyMap.comp {σ' : T' → T''} {σ : T → T'} (hσ' : IsStickyMap σ')
    (hσ : IsStickyMap σ) : IsStickyMap (σ' ∘ σ) :=
  ⟨fun u ↦ (hσ'.1 (σ u)).trans (hσ.1 u), fun u v huv ↦ hσ'.2 (σ u) (σ v) (hσ.2 u v huv)⟩

/-- Bundled length- and prefix-preserving morphism between descriptive trees `T : tree α` and
`T' : tree β`. -/
structure StickyMap (T : tree α) (T' : tree β) where
  /-- Underlying function on tree nodes. -/
  toFun : T → T'
  /-- Length preservation. -/
  length_map' : ∀ u : T, (toFun u).1.length = u.1.length
  /-- Prefix preservation. -/
  prefix_map' : ∀ u v : T, u.1 <+: v.1 → (toFun u).1 <+: (toFun v).1

namespace StickyMap

instance instFunLike : FunLike (StickyMap T T') T T' where
  coe σ := σ.toFun
  coe_injective σ₁ σ₂ h := by cases σ₁; cases σ₂; congr

@[ext] theorem ext {σ₁ σ₂ : StickyMap T T'} (h : ∀ u : T, σ₁ u = σ₂ u) : σ₁ = σ₂ :=
  DFunLike.ext σ₁ σ₂ h

@[simp, grind =] lemma coe_mk (f : T → T') (hl : ∀ u : T, (f u).1.length = u.1.length)
    (hp : ∀ u v : T, u.1 <+: v.1 → (f u).1 <+: (f v).1) (u : T) :
    (⟨f, hl, hp⟩ : StickyMap T T') u = f u := by rfl

@[simp, grind =] lemma length_map (σ : StickyMap T T') (u : T) : (σ u).1.length = u.1.length :=
  σ.length_map' u

@[simp] lemma prefix_map (σ : StickyMap T T') {u v : T} (huv : u.1 <+: v.1) :
    (σ u).1 <+: (σ v).1 := σ.prefix_map' u v huv

lemma isStickyMap (σ : StickyMap T T') : IsStickyMap (σ : T → T') :=
  ⟨σ.length_map', σ.prefix_map'⟩

/-- Identity sticky map on a descriptive tree `T`. -/
def id (T : tree α) : StickyMap T T where
  toFun := _root_.id
  length_map' _ := rfl
  prefix_map' _ _ h := h

lemma id_def (T : tree α) : (StickyMap.id T : T → T) = _root_.id := by rfl

@[simp, grind =] lemma id_apply (T : tree α) (u : T) : StickyMap.id T u = u := by rfl

/-- Composition of sticky maps. -/
def comp (σ' : StickyMap T' T'') (σ : StickyMap T T') : StickyMap T T'' where
  toFun := σ' ∘ σ
  length_map' u := (σ'.length_map (σ u)).trans (σ.length_map u)
  prefix_map' _ _ huv := σ'.prefix_map (σ.prefix_map huv)

lemma comp_def (σ' : StickyMap T' T'') (σ : StickyMap T T') :
    (σ'.comp σ : T → T'') = σ' ∘ σ := by rfl

@[simp, grind =] lemma comp_apply (σ' : StickyMap T' T'') (σ : StickyMap T T') (u : T) :
    (σ'.comp σ) u = σ' (σ u) := by rfl

end StickyMap

/-- Bundled sticky isomorphism between descriptive trees `T : tree α` and `T' : tree β`: an
equivalence `T ≃ T'` preserving word length and prefix order in both directions. -/
structure StickyIso (T : tree α) (T' : tree β) where
  /-- Underlying bijection between node subtypes. -/
  toEquiv : T ≃ T'
  /-- Length preservation. -/
  length_map' : ∀ u : T, (toEquiv u).1.length = u.1.length
  /-- Bi-directional preservation of prefix order. -/
  prefix_iff' : ∀ u v : T, (toEquiv u).1 <+: (toEquiv v).1 ↔ u.1 <+: v.1

namespace StickyIso

instance instEquivLike : EquivLike (StickyIso T T') T T' where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : StickyIso T T'} (h : ∀ u : T, e₁ u = e₂ u) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toEquiv (e : StickyIso T T') (u : T) : e.toEquiv u = e u := by rfl

@[simp, grind =] lemma length_map (e : StickyIso T T') (u : T) : (e u).1.length = u.1.length :=
  e.length_map' u

@[simp, grind =] lemma prefix_iff (e : StickyIso T T') (u v : T) :
    (e u).1 <+: (e v).1 ↔ u.1 <+: v.1 := e.prefix_iff' u v

lemma prefix_map (e : StickyIso T T') {u v : T} (huv : u.1 <+: v.1) : (e u).1 <+: (e v).1 :=
  (e.prefix_iff u v).mpr huv

/-- Identity sticky isomorphism on `T`. -/
def refl (T : tree α) : StickyIso T T where
  toEquiv := Equiv.refl T
  length_map' _ := rfl
  prefix_iff' _ _ := Iff.rfl

lemma refl_def (T : tree α) : (StickyIso.refl T).toEquiv = Equiv.refl T := by rfl

@[simp, grind =] lemma refl_apply (T : tree α) (u : T) : StickyIso.refl T u = u := by rfl

/-- Inverse sticky isomorphism from `T'` to `T`. -/
def symm (e : StickyIso T T') : StickyIso T' T where
  toEquiv := e.toEquiv.symm
  length_map' v := by
    have h := e.length_map (e.toEquiv.symm v)
    rw [← e.coe_toEquiv, e.toEquiv.apply_symm_apply] at h; exact h.symm
  prefix_iff' u v := by
    have h := e.prefix_iff (e.toEquiv.symm u) (e.toEquiv.symm v)
    rw [← e.coe_toEquiv, ← e.coe_toEquiv, e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply] at h
    exact h.symm

lemma symm_def (e : StickyIso T T') : e.symm.toEquiv = e.toEquiv.symm := by rfl

lemma symm_apply (e : StickyIso T T') (v : T') : e.symm v = e.toEquiv.symm v := by rfl

@[simp, grind =] lemma symm_toEquiv (e : StickyIso T T') :
    e.symm.toEquiv = e.toEquiv.symm := by rfl

@[simp, grind =] lemma apply_symm_apply (e : StickyIso T T') (v : T') : e (e.symm v) = v :=
  e.toEquiv.apply_symm_apply v

@[simp, grind =] lemma symm_apply_apply (e : StickyIso T T') (u : T) : e.symm (e u) = u :=
  e.toEquiv.symm_apply_apply u

@[simp, grind =] lemma symm_symm (e : StickyIso T T') : e.symm.symm = e := ext fun _ ↦ by rfl

lemma symm_length_map (e : StickyIso T T') (v : T') :
    (e.symm v).1.length = v.1.length := e.symm.length_map v

/-- Composition of sticky isomorphisms. -/
def trans (e₁ : StickyIso T T') (e₂ : StickyIso T' T'') : StickyIso T T'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  length_map' u := (e₂.length_map (e₁ u)).trans (e₁.length_map u)
  prefix_iff' u v := (e₂.prefix_iff (e₁ u) (e₁ v)).trans (e₁.prefix_iff u v)

lemma trans_def (e₁ : StickyIso T T') (e₂ : StickyIso T' T'') :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

@[simp, grind =] lemma trans_apply (e₁ : StickyIso T T') (e₂ : StickyIso T' T'') (u : T) :
    (e₁.trans e₂) u = e₂ (e₁ u) := by rfl

/-- Forget the inverse map of a sticky isomorphism to obtain a `StickyMap`. -/
def toStickyMap (e : StickyIso T T') : StickyMap T T' where
  toFun := e
  length_map' := e.length_map
  prefix_map' _ _ := e.prefix_map

lemma toStickyMap_def (e : StickyIso T T') : (e.toStickyMap : T → T') = e := by rfl

@[simp, grind =] lemma toStickyMap_apply (e : StickyIso T T') (u : T) :
    e.toStickyMap u = e u := by rfl

lemma isStickyMap (e : StickyIso T T') : IsStickyMap (e : T → T') :=
  ⟨e.length_map, fun _ _ ↦ e.prefix_map⟩

/-- Sticky isomorphisms preserve tree height. -/
theorem height_eq (e : StickyIso T T') : height T = height T' := by
  rw [height_def, height_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    have hlen : (u.length : ℕ∞) = ((e ⟨u, hu⟩).1.length : ℕ∞) := by
      exact_mod_cast (e.length_map ⟨u, hu⟩).symm
    rw [hlen]; exact le_iSup₂ (f := fun v _ ↦ (v.length : ℕ∞)) (e ⟨u, hu⟩).1 (e ⟨u, hu⟩).2
  · refine iSup₂_le fun v hv ↦ ?_
    have hlen : (v.length : ℕ∞) = ((e.symm ⟨v, hv⟩).1.length : ℕ∞) := by
      exact_mod_cast (e.symm_length_map ⟨v, hv⟩).symm
    rw [hlen]
    exact le_iSup₂ (f := fun u _ ↦ (u.length : ℕ∞)) (e.symm ⟨v, hv⟩).1 (e.symm ⟨v, hv⟩).2

private lemma hasSplitAtLeast_mp :
    ∀ (n : ℕ) {α β : Type*} {T : tree α} {T' : tree β} (e : StickyIso T T') (u : T),
      HasSplitAtLeast T u.1 n → HasSplitAtLeast T' (e u).1 n
  | 0, _, _, _, _, e, u, _ => (e u).2
  | n + 1, α, β, T, T', e, u, h => by
    obtain ⟨w, hw, huw, a, b, hab, ha, hb⟩ := h
    let w₀ : T := ⟨w, hw⟩; let wa₀ : T := ⟨w ++ [a], ha.mem⟩; let wb₀ : T := ⟨w ++ [b], hb.mem⟩
    have decomp : ∀ {x y : List β}, x <+: y → y.length = x.length + 1 →
        ∃ c : β, y = x ++ [c] := by
      rintro x y ⟨t, rfl⟩ hlen
      cases t with
      | nil => simp at hlen
      | cons c t' => cases t' with | nil => exact ⟨c, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨a', ha'⟩ := decomp (e.prefix_map (u := w₀) (v := wa₀) (List.prefix_append w [a]))
      (by rw [e.length_map wa₀, e.length_map w₀]; simp [wa₀, w₀])
    obtain ⟨b', hb'⟩ := decomp (e.prefix_map (u := w₀) (v := wb₀) (List.prefix_append w [b]))
      (by rw [e.length_map wb₀, e.length_map w₀]; simp [wb₀, w₀])
    have hab' : a' ≠ b' := by
      rintro rfl
      have heq :=
        congrArg (fun x : T ↦ x.1) (e.toEquiv.injective (Subtype.ext (ha'.trans hb'.symm)))
      simp only [wa₀, wb₀, List.append_cancel_left_eq, List.cons.injEq, and_true] at heq
      exact hab heq
    exact ⟨(e w₀).1, (e w₀).2, e.prefix_map huw, a', b', hab',
      ha' ▸ hasSplitAtLeast_mp n e wa₀ ha, hb' ▸ hasSplitAtLeast_mp n e wb₀ hb⟩

/-- Sticky isomorphisms preserve `HasSplitAtLeast`. -/
theorem hasSplitAtLeast_iff (e : StickyIso T T') (u : T) (n : ℕ) :
    HasSplitAtLeast T' (e u).1 n ↔ HasSplitAtLeast T u.1 n :=
  ⟨fun h ↦ by simpa using hasSplitAtLeast_mp n e.symm (e u) h, hasSplitAtLeast_mp n e u⟩

/-- Sticky isomorphisms preserve `vertexSplittingNumber` at corresponding vertices. -/
theorem vertexSplittingNumber_eq (e : StickyIso T T') (u : T) :
    vertexSplittingNumber T u.1 = vertexSplittingNumber T' (e u).1 := by
  refine le_antisymm ?_ ?_ <;> refine enat_le_iff_forall_natCast_le.mpr fun n hn ↦ ?_
  · rw [natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T u.2 n] at hn
    exact (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T' (e u).2 n).mpr
      ((e.hasSplitAtLeast_iff u n).mpr hn)
  · rw [natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T' (e u).2 n] at hn
    exact (natCast_le_vertexSplittingNumber_iff_hasSplitAtLeast T u.2 n).mpr
      ((e.hasSplitAtLeast_iff u n).mp hn)

/-- Sticky isomorphisms preserve global splitting numbers. -/
theorem splittingNumber_eq (e : StickyIso T T') : splittingNumber T = splittingNumber T' := by
  rw [splittingNumber_def, splittingNumber_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    rw [e.vertexSplittingNumber_eq ⟨u, hu⟩]
    exact le_iSup₂ (f := fun v _ ↦ vertexSplittingNumber T' v) (e ⟨u, hu⟩).1 (e ⟨u, hu⟩).2
  · refine iSup₂_le fun v hv ↦ ?_
    have hv' : vertexSplittingNumber T' v = vertexSplittingNumber T (e.symm ⟨v, hv⟩).1 := by
      have h := e.vertexSplittingNumber_eq (e.symm ⟨v, hv⟩)
      rw [e.apply_symm_apply] at h; exact h.symm
    rw [hv']
    exact le_iSup₂ (f := fun u _ ↦ vertexSplittingNumber T u)
      (e.symm ⟨v, hv⟩).1 (e.symm ⟨v, hv⟩).2

end StickyIso

end HeightAndStickyMaps

end Descriptive.Tree
