module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Combinatorics.Enumerative.Kupisch

/-!
# Decreasing Binary Plane Tree Correspondence for 132-Avoiding Permutations

Root-to-node paths, subtree extraction/replacement, inorder enumeration, descendant relations, and
the decreasing binary plane tree bijection between `S_n(132)` and `BinaryTree.treesOfNumNodesEq n`,
characterizing `231`- and `312`-avoidance and `123`/`213`/`231` triples (standard Lean axioms).

## Main definitions

- `PaperLib.BinaryTree.IsPath`, `PaperLib.BinaryTree.subtreeAt`,
  `PaperLib.BinaryTree.replaceSubtreeAt`: root-to-node paths and subtree operations.
- `PaperLib.BinaryTree.inorderPaths`, `PaperLib.BinaryTree.inorderIdx`,
  `PaperLib.BinaryTree.pathAt`, `PaperLib.BinaryTree.inorderEquiv`: inorder bijection with `Fin`.
- `PaperLib.BinaryTree.IsLeftDesc`, `PaperLib.BinaryTree.IsRightDesc`,
  `PaperLib.BinaryTree.lcaPath`: descendant relations and lowest common ancestor paths.
- `PaperLib.BinaryTree.HasAtMostOneChild`, `PaperLib.BinaryTree.NoLeftChild`,
  `PaperLib.BinaryTree.NoLeftChildInRight`: tree classes for `S_n(132, 231)` and `S_n(132, 312)`.
- `PaperLib.BinaryTree.toAvoids132Perm`, `PaperLib.Equiv.Perm.toBinaryTree`,
  `PaperLib.Equiv.Perm.avoids132EquivBinaryTree`: bijection `S_n(132) ≃ treesOfNumNodesEq n`.

## Main results

- `PaperLib.Equiv.Perm.card_avoidsPattern_perm132`,
  `PaperLib.Equiv.Perm.avoids132_231_iff_hasAtMostOneChild`,
  `PaperLib.Equiv.Perm.avoids132_312_iff_noLeftChildInRight`: Catalan count and avoidance classes.
- `PaperLib.Equiv.Perm.isLeftDesc_pathAt_iff`, `PaperLib.Equiv.Perm.perm123_in_avoids132_iff`,
  `PaperLib.Equiv.Perm.perm213_in_avoids132_231_iff`,
  `PaperLib.Equiv.Perm.perm231_in_avoids132_312_iff`: descendant and triple characterizations.

## References

- R. P. Stanley, *Enumerative Combinatorics* Vol. 1 (2012, DOI `10.1017/cbo9781139058520`),
  *Catalan Numbers* (2015, DOI `10.1017/cbo9781139871495`), Cambridge Univ. Press.
- R. Simion and F. W. Schmidt, *Restricted Permutations*, Eur. J. Combin. (1985),
  DOI `10.1016/s0195-6698(85)80052-4`.
- A. Reifegerste, *On the diagram of 132-avoiding permutations*, Eur. J. Combin. **24** (2003),
  no. 6, 759–776, DOI `10.1016/s0195-6698(03)00065-9`.
- A. Claesson and S. Kitaev, *Classification of bijections between 321- and 132-avoiding
  permutations*, DMTCS Proc. (2008), DOI `10.46298/dmtcs.3594`.
-/

public section

open scoped _root_.BinaryTree

namespace PaperLib.BinaryTree

open _root_.BinaryTree

/-! ### 1. Root-to-node paths, subtree extraction, and replacement -/

section PathsAndSubtrees

/-- `IsPath t p` holds when `p : List Bool` addresses an internal node of `t`. -/
@[expose] def IsPath : BinaryTree Unit → List Bool → Prop
  | .nil, _ => False | .node _ _ _, [] => True
  | .node _ l _, false :: p => IsPath l p | .node _ _ r, true :: p => IsPath r p

theorem isPath_def (t : BinaryTree Unit) (p : List Bool) :
    IsPath t p ↔ match t, p with
      | .nil, _ => False | .node _ _ _, [] => True
      | .node _ l _, false :: q => IsPath l q | .node _ _ r, true :: q => IsPath r q := by
  cases t with | nil => rfl | node u _ _ => cases u; cases p with
    | nil => rfl | cons b _ => cases b <;> rfl

/-- Computable decidability of `PaperLib.BinaryTree.IsPath`. -/
instance instDecidablePredIsPath : (t : BinaryTree Unit) → DecidablePred (IsPath t)
  | .nil, _ => isFalse id | .node _ _ _, [] => isTrue trivial
  | .node _ l _, false :: p => instDecidablePredIsPath l p
  | .node _ _ r, true :: p => instDecidablePredIsPath r p

@[simp, grind =] theorem isPath_nil (p : List Bool) : IsPath .nil p ↔ False := Iff.rfl
@[simp, grind =] theorem isPath_empty (t : BinaryTree Unit) : IsPath t [] ↔ t ≠ .nil := by
  cases t with | nil => simp [IsPath] | node u _ _ => cases u; simp [IsPath]
@[simp, grind =] theorem isPath_cons_false (t : BinaryTree Unit) (p : List Bool) :
    IsPath t (false :: p) ↔ IsPath t.left p := by
  cases t with | nil => simp [IsPath] | node u _ _ => cases u; rfl
@[simp, grind =] theorem isPath_cons_true (t : BinaryTree Unit) (p : List Bool) :
    IsPath t (true :: p) ↔ IsPath t.right p := by
  cases t with | nil => simp [IsPath] | node u _ _ => cases u; rfl

/-- Extracts the subtree of `t` rooted at path `p` (returning `.nil` if `p` leaves `t`). -/
@[expose] def subtreeAt : BinaryTree Unit → List Bool → BinaryTree Unit
  | t, [] => t | .nil, _ :: _ => .nil
  | .node _ l _, false :: p => subtreeAt l p | .node _ _ r, true :: p => subtreeAt r p

theorem subtreeAt_def (t : BinaryTree Unit) (p : List Bool) :
    subtreeAt t p = match t, p with
      | t, [] => t | .nil, _ :: _ => .nil
      | .node _ l _, false :: q => subtreeAt l q | .node _ _ r, true :: q => subtreeAt r q := by
  cases t with | nil => cases p <;> rfl | node u _ _ => cases u; cases p with
    | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem subtreeAt_nil (p : List Bool) : subtreeAt .nil p = .nil := by
  cases p <;> rfl
@[simp, grind =] theorem subtreeAt_empty (t : BinaryTree Unit) : subtreeAt t [] = t := by
  cases t <;> rfl
@[simp, grind =] theorem subtreeAt_cons_false (t : BinaryTree Unit) (p : List Bool) :
    subtreeAt t (false :: p) = subtreeAt t.left p := by
  cases t with | nil => simp [subtreeAt] | node u _ _ => cases u; rfl
@[simp, grind =] theorem subtreeAt_cons_true (t : BinaryTree Unit) (p : List Bool) :
    subtreeAt t (true :: p) = subtreeAt t.right p := by
  cases t with | nil => simp [subtreeAt] | node u _ _ => cases u; rfl
@[simp, grind =] theorem subtreeAt_append (t : BinaryTree Unit) (p q : List Bool) :
    subtreeAt t (p ++ q) = subtreeAt (subtreeAt t p) q := by
  induction p generalizing t with | nil => simp | cons b _ ih => cases b <;> simp [ih]

theorem isPath_iff_subtreeAt_ne_nil (t : BinaryTree Unit) (p : List Bool) :
    IsPath t p ↔ subtreeAt t p ≠ .nil := by
  induction p generalizing t with | nil => simp | cons b _ ih => cases b <;> simp [ih]
@[simp, grind =] theorem isPath_append_iff (t : BinaryTree Unit) (p q : List Bool) :
    IsPath t (p ++ q) ↔ IsPath (subtreeAt t p) q := by
  induction p generalizing t with | nil => simp | cons b _ ih => cases b <;> simp [ih]

theorem isPath_of_prefix {t : BinaryTree Unit} {p q : List Bool}
    (hp : IsPath t p) (hq : q <+: p) : IsPath t q := by
  rcases hq with ⟨_, rfl⟩; rw [isPath_append_iff] at hp; rw [isPath_iff_subtreeAt_ne_nil]
  intro hnil; rw [hnil, isPath_nil] at hp; exact hp

theorem numNodes_subtreeAt_le (t : BinaryTree Unit) (p : List Bool) :
    (subtreeAt t p).numNodes ≤ t.numNodes := by
  induction p generalizing t with
  | nil => simp
  | cons b _ ih =>
    cases t with
    | nil => simp
    | node u l r =>
      cases u; cases b <;>
        [exact (ih l).trans (by simp; omega); exact (ih r).trans (by simp; omega)]

/-- Replaces the subtree of `t` at path `p` with `s` (leaving `.nil` unchanged past leaves). -/
@[expose] def replaceSubtreeAt : BinaryTree Unit → List Bool → BinaryTree Unit → BinaryTree Unit
  | _, [], s => s | .nil, _ :: _, _ => .nil
  | .node _ l r, false :: p, s => (replaceSubtreeAt l p s) △ r
  | .node _ l r, true :: p, s => l △ (replaceSubtreeAt r p s)

theorem replaceSubtreeAt_def (t : BinaryTree Unit) (p : List Bool) (s : BinaryTree Unit) :
    replaceSubtreeAt t p s = match t, p with
      | _, [] => s | .nil, _ :: _ => .nil
      | .node _ l r, false :: q => (replaceSubtreeAt l q s) △ r
      | .node _ l r, true :: q => l △ (replaceSubtreeAt r q s) := by
  cases t with | nil => cases p <;> rfl | node u _ _ =>
    cases u; cases p with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem replaceSubtreeAt_empty (t s : BinaryTree Unit) :
    replaceSubtreeAt t [] s = s := by cases t <;> rfl
@[simp, grind =] theorem replaceSubtreeAt_nil_cons (b : Bool) (p : List Bool)
    (s : BinaryTree Unit) : replaceSubtreeAt .nil (b :: p) s = .nil := rfl
@[simp, grind =] theorem replaceSubtreeAt_node_false (l r : BinaryTree Unit) (p : List Bool)
    (s : BinaryTree Unit) :
    replaceSubtreeAt (l △ r) (false :: p) s = (replaceSubtreeAt l p s) △ r := rfl
@[simp, grind =] theorem replaceSubtreeAt_node_true (l r : BinaryTree Unit) (p : List Bool)
    (s : BinaryTree Unit) :
    replaceSubtreeAt (l △ r) (true :: p) s = l △ (replaceSubtreeAt r p s) := rfl
@[simp, grind =] theorem replaceSubtreeAt_subtreeAt (t : BinaryTree Unit) (p : List Bool) :
    replaceSubtreeAt t p (subtreeAt t p) = t := by
  induction p generalizing t with | nil => simp | cons b _ ih =>
    cases t with | nil => simp | node u _ _ => cases u; cases b <;> simp [ih]
@[simp, grind =] theorem replaceSubtreeAt_replaceSubtreeAt (t : BinaryTree Unit) (p : List Bool)
    (s₁ s₂ : BinaryTree Unit) :
    replaceSubtreeAt (replaceSubtreeAt t p s₁) p s₂ = replaceSubtreeAt t p s₂ := by
  induction p generalizing t with | nil => simp | cons b _ ih =>
    cases t with | nil => simp | node u _ _ => cases u; cases b <;> simp [ih]
@[simp, grind =] theorem subtreeAt_replaceSubtreeAt {t : BinaryTree Unit} {p : List Bool}
    (hp : IsPath t p) (s : BinaryTree Unit) : subtreeAt (replaceSubtreeAt t p s) p = s := by
  induction p generalizing t with
  | nil => simp
  | cons b _ ih =>
    cases t with
    | nil => simp at hp
    | node u _ _ => cases u; cases b <;> exact ih (by simpa using hp)

@[simp, grind =] theorem numNodes_replaceSubtreeAt {t : BinaryTree Unit} {p : List Bool}
    (hp : IsPath t p) (s : BinaryTree Unit) :
    (replaceSubtreeAt t p s).numNodes = t.numNodes - (subtreeAt t p).numNodes + s.numNodes := by
  have hadd : ∀ {t : BinaryTree Unit} {p : List Bool}, IsPath t p →
      (replaceSubtreeAt t p s).numNodes + (subtreeAt t p).numNodes = t.numNodes + s.numNodes := by
    intro t p; induction p generalizing t with
    | nil => intro _; simp; omega
    | cons b _ ih =>
      intro hp; cases t with | nil => simp at hp | node u _ _ =>
        cases u; cases b
        · have h := ih (by simpa using hp)
          simp only [replaceSubtreeAt_node_false, subtreeAt_cons_false, left, numNodes] at h ⊢
          omega
        · have h := ih (by simpa using hp)
          simp only [replaceSubtreeAt_node_true, subtreeAt_cons_true, right, numNodes] at h ⊢
          omega
  have h1 := hadd hp; have h2 := numNodes_subtreeAt_le t p; omega

theorem isPath_replaceSubtreeAt_of_not_prefix (t : BinaryTree Unit) {p q : List Bool}
    (hq : ¬ p <+: q) (s : BinaryTree Unit) :
    IsPath (replaceSubtreeAt t p s) q ↔ IsPath t q := by
  induction p generalizing t q with
  | nil => exact absurd List.nil_prefix hq
  | cons b _ ih =>
    cases t with | nil => simp | node u l r =>
      cases u; cases q with
      | nil => cases b <;> simp
      | cons c _ =>
        cases b <;> cases c
        · simpa using ih l fun hp ↦ hq (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        · simp
        · simp
        · simpa using ih r fun hp ↦ hq (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

theorem isPath_replaceSubtreeAt_append {t : BinaryTree Unit} {p : List Bool}
    (hp : IsPath t p) (s : BinaryTree Unit) (r : List Bool) :
    IsPath (replaceSubtreeAt t p s) (p ++ r) ↔ IsPath s r := by
  rw [isPath_append_iff, subtreeAt_replaceSubtreeAt hp]

theorem isPath_replaceSubtreeAt {t : BinaryTree Unit} {p : List Bool}
    (hp : IsPath t p) (s : BinaryTree Unit) (q : List Bool) :
    IsPath (replaceSubtreeAt t p s) q ↔
      if p <+: q then IsPath s (q.drop p.length) else IsPath t q := by
  by_cases hpref : p <+: q
  · rcases hpref with ⟨r, rfl⟩; simp [List.prefix_append, hp]
  · simp [hpref, isPath_replaceSubtreeAt_of_not_prefix t hpref s]

end PathsAndSubtrees

/-! ### 2. Inorder enumeration and path-index equivalence -/

section Inorder

/-- Inorder list of all valid internal-node paths in `t`. -/
@[expose] def inorderPaths : BinaryTree Unit → List (List Bool)
  | .nil => []
  | .node _ l r => (inorderPaths l).map (false :: ·) ++ [] :: (inorderPaths r).map (true :: ·)

@[simp, grind =] theorem inorderPaths_nil : inorderPaths .nil = [] := rfl
@[simp, grind =] theorem inorderPaths_node (l r : BinaryTree Unit) :
    inorderPaths (l △ r) =
      (inorderPaths l).map (false :: ·) ++ [] :: (inorderPaths r).map (true :: ·) := rfl
@[simp, grind =] theorem length_inorderPaths (t : BinaryTree Unit) :
    (inorderPaths t).length = t.numNodes := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => rfl
  | ind _ _ ihl ihr => simp [ihl, ihr]; omega
@[simp, grind =] theorem mem_inorderPaths_iff {t : BinaryTree Unit} {p : List Bool} :
    p ∈ inorderPaths t ↔ IsPath t p := by
  induction t using _root_.BinaryTree.unitRecOn generalizing p with
  | base => simp | ind _ _ ihl ihr => cases p with | nil => simp | cons b _ =>
    cases b <;> simp [ihl, ihr]

theorem nodup_inorderPaths (t : BinaryTree Unit) : (inorderPaths t).Nodup := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ ihl ihr =>
    rw [inorderPaths_node, List.nodup_append]
    refine ⟨ihl.map fun _ _ h ↦ (List.cons.inj h).2,
      List.nodup_cons.mpr ⟨by simp, ihr.map fun _ _ h ↦ (List.cons.inj h).2⟩, ?_⟩
    intro p hp₁ q hp₂ heq; subst heq; simp only [List.mem_map] at hp₁
    rcases hp₁ with ⟨a, _, rfl⟩; simp only [List.mem_cons, List.mem_map] at hp₂
    rcases hp₂ with h | ⟨_, _, h⟩ <;> cases h

/-- Recursive inorder index of a path `p` in `t` (returning `0` on `.nil`). -/
@[expose] def inorderIdx : BinaryTree Unit → List Bool → ℕ
  | .nil, _ => 0 | .node _ l _, [] => l.numNodes
  | .node _ l _, false :: p => inorderIdx l p
  | .node _ l r, true :: p => l.numNodes + 1 + inorderIdx r p

@[simp, grind =] theorem inorderIdx_nil (p : List Bool) : inorderIdx .nil p = 0 := rfl
@[simp, grind =] theorem inorderIdx_node_empty (l r : BinaryTree Unit) :
    inorderIdx (l △ r) [] = l.numNodes := rfl
@[simp, grind =] theorem inorderIdx_node_false (l r : BinaryTree Unit) (p : List Bool) :
    inorderIdx (l △ r) (false :: p) = inorderIdx l p := rfl
@[simp, grind =] theorem inorderIdx_node_true (l r : BinaryTree Unit) (p : List Bool) :
    inorderIdx (l △ r) (true :: p) = l.numNodes + 1 + inorderIdx r p := rfl

theorem inorderIdx_lt_numNodes {t : BinaryTree Unit} {p : List Bool} (hp : IsPath t p) :
    inorderIdx t p < t.numNodes := by
  induction t using _root_.BinaryTree.unitRecOn generalizing p with
  | base => simp at hp
  | ind _ _ ihl ihr =>
    cases p with
    | nil => simp [numNodes]
    | cons b _ =>
      cases b
      · have := ihl (by simpa using hp); simp only [inorderIdx_node_false, numNodes]; omega
      · have := ihr (by simpa using hp); simp only [inorderIdx_node_true, numNodes]; omega

private lemma idxOf_map_cons (b : Bool) (l : List (List Bool)) (q : List Bool) :
    (l.map (b :: ·)).idxOf (b :: q) = l.idxOf q := by
  induction l with | nil => simp | cons a _ ih => by_cases h : a = q <;> simp [h, ih]

theorem inorderIdx_eq_idxOf {t : BinaryTree Unit} {p : List Bool} (hp : IsPath t p) :
    inorderIdx t p = (inorderPaths t).idxOf p := by
  induction t using _root_.BinaryTree.unitRecOn generalizing p with
  | base => simp at hp
  | ind l r ihl ihr =>
    cases p with
    | nil =>
      rw [inorderIdx_node_empty, inorderPaths_node, List.idxOf_append_of_notMem (by simp)]; simp
    | cons b q =>
      cases b
      · have hq : IsPath l q := by simpa using hp
        rw [inorderIdx_node_false, inorderPaths_node,
          List.idxOf_append_of_mem (List.mem_map.mpr ⟨q, mem_inorderPaths_iff.mpr hq, rfl⟩),
          idxOf_map_cons, ihl hq]
      · have hq : IsPath r q := by simpa using hp
        rw [inorderIdx_node_true, inorderPaths_node, List.idxOf_append_of_notMem (by simp),
          List.idxOf_cons_ne _ (by simp), idxOf_map_cons, ihr hq,
          List.length_map, length_inorderPaths]; omega

theorem inorderIdx_append_add {t : BinaryTree Unit} {q : List Bool} (hq : IsPath t q)
    (s : List Bool) :
    inorderIdx t (q ++ s) + (subtreeAt t q).left.numNodes =
      inorderIdx t q + inorderIdx (subtreeAt t q) s := by
  induction q generalizing t with
  | nil => cases t with | nil => simp at hq | node u _ _ => cases u; simp; omega
  | cons b _ ih =>
    cases t with | nil => simp at hq | node u _ _ =>
      cases u; cases b
      · exact ih (by simpa using hq)
      · have hih := ih (by simpa using hq)
        simp only [List.cons_append, inorderIdx_node_true, subtreeAt_cons_true, right] at hih ⊢
        omega

/-- The root-to-node path of the `i`-th internal node of `t` in inorder. -/
@[expose] def pathAt (t : BinaryTree Unit) (i : Fin t.numNodes) : List Bool :=
  (inorderPaths t)[i.val]'(by rw [length_inorderPaths]; exact i.isLt)

theorem pathAt_def (t : BinaryTree Unit) (i : Fin t.numNodes) :
    pathAt t i = (inorderPaths t)[i.val]'(by rw [length_inorderPaths]; exact i.isLt) := rfl
@[simp] theorem isPath_pathAt (t : BinaryTree Unit) (i : Fin t.numNodes) :
    IsPath t (pathAt t i) := mem_inorderPaths_iff.mp (List.getElem_mem _)

theorem pathAt_node_lt (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : i.val < l.numNodes) : pathAt (l △ r) i = false :: pathAt l ⟨i.val, hi⟩ := by
  simp only [pathAt_def, inorderPaths_node]
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem pathAt_node_eq (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : i.val = l.numNodes) : pathAt (l △ r) i = [] := by
  simp only [pathAt_def, inorderPaths_node]
  rw [List.getElem_append_right (by simp [hi])]; simp [hi]

theorem pathAt_node_gt (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : l.numNodes < i.val) :
    pathAt (l △ r) i = true :: pathAt r ⟨i.val - (l.numNodes + 1), by
      have := i.isLt; simp only [numNodes] at this; omega⟩ := by
  simp only [pathAt_def, inorderPaths_node]
  rw [List.getElem_append_right (by simp only [List.length_map, length_inorderPaths]; omega)]
  have hsub : i.val - ((inorderPaths l).map (false :: ·)).length =
      (i.val - (l.numNodes + 1)) + 1 := by simp only [List.length_map, length_inorderPaths]; omega
  simp_rw [hsub, List.getElem_cons_succ, List.getElem_map]

@[simp, grind =] theorem inorderIdx_pathAt (t : BinaryTree Unit) (i : Fin t.numNodes) :
    inorderIdx t (pathAt t i) = i.val := by
  rw [inorderIdx_eq_idxOf (isPath_pathAt t i), pathAt_def]
  exact (nodup_inorderPaths t).idxOf_getElem i.val (by rw [length_inorderPaths]; exact i.isLt)

@[simp, grind =] theorem pathAt_inorderIdx {t : BinaryTree Unit} {p : List Bool}
    (hp : IsPath t p) : pathAt t ⟨inorderIdx t p, inorderIdx_lt_numNodes hp⟩ = p := by
  rw [pathAt_def]; simp_rw [inorderIdx_eq_idxOf hp]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_inorderPaths_iff.mpr hp))

theorem pathAt_injective (t : BinaryTree Unit) : Function.Injective (pathAt t) := fun i j hij ↦
  Fin.ext (by rw [← inorderIdx_pathAt t i, hij, inorderIdx_pathAt t j])
@[simp] theorem pathAt_inj (t : BinaryTree Unit) {i j : Fin t.numNodes} :
    pathAt t i = pathAt t j ↔ i = j := (pathAt_injective t).eq_iff

/-- Canonical inorder bijection between valid root-to-node paths of `t` and `Fin t.numNodes`. -/
@[expose] def inorderEquiv (t : BinaryTree Unit) :
    {p : List Bool // IsPath t p} ≃ Fin t.numNodes where
  toFun p := ⟨inorderIdx t p.1, inorderIdx_lt_numNodes p.2⟩
  invFun i := ⟨pathAt t i, isPath_pathAt t i⟩
  left_inv p := Subtype.ext (pathAt_inorderIdx p.2)
  right_inv i := Fin.ext (inorderIdx_pathAt t i)

@[simp, grind =] theorem inorderEquiv_apply (t : BinaryTree Unit)
    (p : {p : List Bool // IsPath t p}) : (inorderEquiv t p).val = inorderIdx t p.1 := rfl
@[simp, grind =] theorem inorderEquiv_symm_apply (t : BinaryTree Unit) (i : Fin t.numNodes) :
    ((inorderEquiv t).symm i).1 = pathAt t i := rfl

end Inorder

/-! ### 3. Left/right descendants and lowest common ancestors -/

section Descendants

/-- `IsLeftDesc p q` holds when `p` lies in the left subtree of `q`, i.e., `q ++ [false] <+: p`. -/
@[expose] def IsLeftDesc (p q : List Bool) : Prop := q ++ [false] <+: p
/-- `IsRightDesc p q` holds when `p` lies in the right subtree of `q`, i.e., `q ++ [true] <+: p`. -/
@[expose] def IsRightDesc (p q : List Bool) : Prop := q ++ [true] <+: p

theorem isLeftDesc_def (p q : List Bool) : IsLeftDesc p q = (q ++ [false] <+: p) := rfl
theorem isRightDesc_def (p q : List Bool) : IsRightDesc p q = (q ++ [true] <+: p) := rfl

instance instDecidableRelIsLeftDesc : DecidableRel IsLeftDesc :=
  fun p q ↦ inferInstanceAs (Decidable (q ++ [false] <+: p))
instance instDecidableRelIsRightDesc : DecidableRel IsRightDesc :=
  fun p q ↦ inferInstanceAs (Decidable (q ++ [true] <+: p))

theorem IsLeftDesc.prefix {p q : List Bool} (h : IsLeftDesc p q) : q <+: p :=
  (List.prefix_append q [false]).trans h
theorem IsRightDesc.prefix {p q : List Bool} (h : IsRightDesc p q) : q <+: p :=
  (List.prefix_append q [true]).trans h

@[simp] theorem not_isLeftDesc_empty (q : List Bool) : ¬ IsLeftDesc [] q := fun h ↦ by
  have := h.length_le; simp at this
@[simp] theorem not_isRightDesc_empty (q : List Bool) : ¬ IsRightDesc [] q := fun h ↦ by
  have := h.length_le; simp at this
@[simp] theorem isLeftDesc_irrefl (p : List Bool) : ¬ IsLeftDesc p p := fun h ↦ by
  have := h.length_le; simp at this
@[simp] theorem isRightDesc_irrefl (p : List Bool) : ¬ IsRightDesc p p := fun h ↦ by
  have := h.length_le; simp at this
theorem isLeftDesc_empty_iff (p : List Bool) : IsLeftDesc p [] ↔ ∃ r, p = false :: r :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simpa using hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, by simp [hr]⟩⟩
theorem isRightDesc_empty_iff (p : List Bool) : IsRightDesc p [] ↔ ∃ r, p = true :: r :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simpa using hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, by simp [hr]⟩⟩
@[simp] theorem isLeftDesc_cons_cons (b c : Bool) (p q : List Bool) :
    IsLeftDesc (b :: p) (c :: q) ↔ b = c ∧ IsLeftDesc p q := by simp [IsLeftDesc, eq_comm]
@[simp] theorem isRightDesc_cons_cons (b c : Bool) (p q : List Bool) :
    IsRightDesc (b :: p) (c :: q) ↔ b = c ∧ IsRightDesc p q := by simp [IsRightDesc, eq_comm]
@[simp] theorem isLeftDesc_append_false (q r : List Bool) :
    IsLeftDesc (q ++ false :: r) q := ⟨r, by simp⟩
@[simp] theorem isRightDesc_append_true (q r : List Bool) :
    IsRightDesc (q ++ true :: r) q := ⟨r, by simp⟩

theorem IsLeftDesc.trans {p q r : List Bool} (hpq : IsLeftDesc p q) (hqr : IsLeftDesc q r) :
    IsLeftDesc p r := List.IsPrefix.trans hqr hpq.prefix
theorem IsRightDesc.trans {p q r : List Bool} (hpq : IsRightDesc p q) (hqr : IsRightDesc q r) :
    IsRightDesc p r := List.IsPrefix.trans hqr hpq.prefix
theorem IsRightDesc.trans_isLeftDesc {p q r : List Bool}
    (hpq : IsRightDesc p q) (hqr : IsLeftDesc q r) : IsLeftDesc p r :=
  List.IsPrefix.trans hqr hpq.prefix

private lemma subtreeAt_eq_node_of_isPath {t : BinaryTree Unit} {q : List Bool} (hq : IsPath t q) :
    ∃ l r', subtreeAt t q = l △ r' := by
  cases hst : subtreeAt t q with
  | nil => exact absurd hst ((isPath_iff_subtreeAt_ne_nil t q).mp hq)
  | node u l r' => cases u; exact ⟨l, r', rfl⟩

theorem IsLeftDesc.inorderIdx_lt {t : BinaryTree Unit} {p q : List Bool}
    (h : IsLeftDesc p q) (hp : IsPath t p) : inorderIdx t p < inorderIdx t q := by
  rcases h with ⟨r, rfl⟩; simp only [List.append_assoc, List.cons_append, List.nil_append] at hp ⊢
  have hq := isPath_of_prefix hp ⟨false :: r, rfl⟩
  obtain ⟨l, r', hnode⟩ := subtreeAt_eq_node_of_isPath hq
  have hadd := inorderIdx_append_add hq (false :: r)
  have hl_lt := inorderIdx_lt_numNodes
    (by rw [isPath_append_iff, hnode] at hp; simpa using hp : IsPath l r)
  rw [hnode] at hadd; simp only [left, inorderIdx_node_false] at hadd; omega

theorem IsRightDesc.inorderIdx_lt {t : BinaryTree Unit} {p q : List Bool}
    (h : IsRightDesc p q) (hp : IsPath t p) : inorderIdx t q < inorderIdx t p := by
  rcases h with ⟨r, rfl⟩; simp only [List.append_assoc, List.cons_append, List.nil_append] at hp ⊢
  have hq := isPath_of_prefix hp ⟨true :: r, rfl⟩
  obtain ⟨l, r', hnode⟩ := subtreeAt_eq_node_of_isPath hq
  have hadd := inorderIdx_append_add hq (true :: r)
  rw [hnode] at hadd; simp only [left, inorderIdx_node_true] at hadd; omega

/-- Longest common prefix of two root-to-node paths (their lowest common ancestor). -/
@[expose] def lcaPath : List Bool → List Bool → List Bool
  | b :: p, c :: q => if b = c then b :: lcaPath p q else []
  | _, _ => []

@[simp, grind =] theorem lcaPath_nil_left (q : List Bool) : lcaPath [] q = [] := rfl
@[simp, grind =] theorem lcaPath_nil_right (p : List Bool) : lcaPath p [] = [] := by
  cases p <;> rfl

theorem lcaPath_comm (p q : List Bool) : lcaPath p q = lcaPath q p := by
  induction p generalizing q with
  | nil => simp
  | cons b p ih =>
    cases q with
    | nil => simp
    | cons c q =>
      dsimp [lcaPath]
      by_cases h : b = c
      · subst h; simp [ih]
      · simp [h, Ne.symm h]

theorem lcaPath_prefix_left (p q : List Bool) : lcaPath p q <+: p := by
  induction p generalizing q with
  | nil => simp
  | cons b p ih => cases q with | nil => simp | cons c q =>
      dsimp [lcaPath]; split_ifs with hbc
      · subst hbc; exact List.cons_prefix_cons.mpr ⟨rfl, ih q⟩
      · exact List.nil_prefix

theorem lcaPath_prefix_right (p q : List Bool) : lcaPath p q <+: q :=
  lcaPath_comm p q ▸ lcaPath_prefix_left q p

theorem isPath_lcaPath_left {t : BinaryTree Unit} {p : List Bool} (hp : IsPath t p)
    (q : List Bool) : IsPath t (lcaPath p q) := isPath_of_prefix hp (lcaPath_prefix_left p q)

private lemma lcaPath_eq_or_diverges (p q : List Bool) :
    lcaPath p q = p ∨ lcaPath p q = q ∨
      ∃ b c r₁ r₂, b ≠ c ∧ p = lcaPath p q ++ b :: r₁ ∧ q = lcaPath p q ++ c :: r₂ := by
  induction p generalizing q with
  | nil => exact Or.inl rfl
  | cons b p ih =>
    cases q with | nil => exact Or.inr (Or.inl rfl) | cons c q =>
      dsimp [lcaPath]; split_ifs with hbc
      · subst hbc; rcases ih q with h | h | ⟨b', c', r₁, r₂, hne, hp, hq⟩
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr ⟨b', c', r₁, r₂, hne,
            by simp only [List.cons_append]; rw [← hp],
            by simp only [List.cons_append]; rw [← hq]⟩)
      · exact Or.inr (Or.inr ⟨b, c, p, q, hbc, rfl, rfl⟩)

/-- Trichotomy for two paths `p, q` with `inorderIdx t p < inorderIdx t q` around `lcaPath`. -/
theorem lcaPath_trichotomy_of_inorderIdx_lt {t : BinaryTree Unit} {p q : List Bool}
    (hp : IsPath t p) (hq : IsPath t q) (hlt : inorderIdx t p < inorderIdx t q) :
    (lcaPath p q = p ∧ IsRightDesc q p) ∨ (lcaPath p q = q ∧ IsLeftDesc p q) ∨
      (IsLeftDesc p (lcaPath p q) ∧ IsRightDesc q (lcaPath p q)) := by
  have hmk : ∀ {a b : List Bool} {x : Bool} {r : List Bool},
      a ++ x :: r = b → (a ++ [x]) ++ r = b := fun h ↦ by
    simp only [List.append_assoc, List.singleton_append]; exact h
  rcases lcaPath_eq_or_diverges p q with hx | hx | ⟨b, c, r₁, r₂, hbc, hp', hq'⟩
  · rcases (hx ▸ lcaPath_prefix_right p q) with ⟨r, hr⟩
    cases r with
    | nil => simp only [List.append_nil] at hr; subst hr; exact absurd hlt (lt_irrefl _)
    | cons b r' =>
      left; refine ⟨hx, ?_⟩; cases b
      · exact absurd (IsLeftDesc.inorderIdx_lt ⟨r', hmk hr⟩ hq) (not_lt_of_gt hlt)
      · exact ⟨r', hmk hr⟩
  · rcases (hx ▸ lcaPath_prefix_left p q) with ⟨r, hr⟩
    cases r with
    | nil => simp only [List.append_nil] at hr; subst hr; exact absurd hlt (lt_irrefl _)
    | cons b r' =>
      right; left; refine ⟨hx, ?_⟩; cases b
      · exact ⟨r', hmk hr⟩
      · exact absurd (IsRightDesc.inorderIdx_lt ⟨r', hmk hr⟩ hp) (not_lt_of_gt hlt)
  · right; right; cases b <;> cases c
    · exact absurd rfl hbc
    · exact ⟨⟨r₁, hmk hp'.symm⟩, ⟨r₂, hmk hq'.symm⟩⟩
    · have h1 := IsRightDesc.inorderIdx_lt ⟨r₁, hmk hp'.symm⟩ hp
      have h2 := IsLeftDesc.inorderIdx_lt ⟨r₂, hmk hq'.symm⟩ hq; omega
    · exact absurd rfl hbc

end Descendants

/-! ### 4. Tree classes for `(132, 231)` and `(132, 312)` avoidance -/

section TreeClasses

/-- `HasAtMostOneChild t` holds when every internal node of `t` has at most one nonempty child. -/
@[expose] def HasAtMostOneChild : BinaryTree Unit → Prop
  | .nil => True | .node _ l r => (l = .nil ∨ r = .nil) ∧ HasAtMostOneChild l ∧ HasAtMostOneChild r

theorem hasAtMostOneChild_def (t : BinaryTree Unit) :
    HasAtMostOneChild t ↔ match t with
      | .nil => True | .node _ l r => (l = .nil ∨ r = .nil) ∧ HasAtMostOneChild l ∧
          HasAtMostOneChild r := by cases t <;> rfl

instance instDecidablePredHasAtMostOneChild : DecidablePred HasAtMostOneChild
  | .nil => isTrue trivial
  | .node _ l r => @instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ (instDecidablePredHasAtMostOneChild l)
        (instDecidablePredHasAtMostOneChild r))

@[simp, grind =] theorem hasAtMostOneChild_nil : HasAtMostOneChild .nil ↔ True := Iff.rfl
@[simp, grind =] theorem hasAtMostOneChild_node (l r : BinaryTree Unit) :
    HasAtMostOneChild (l △ r) ↔
      (l = .nil ∨ r = .nil) ∧ HasAtMostOneChild l ∧ HasAtMostOneChild r := Iff.rfl

theorem hasAtMostOneChild_iff_forall_prefix_comparable (t : BinaryTree Unit) :
    HasAtMostOneChild t ↔ ∀ p q : List Bool, IsPath t p → IsPath t q → p <+: q ∨ q <+: p := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ ihl ihr =>
    rw [hasAtMostOneChild_node, ihl, ihr]; constructor
    · rintro ⟨hlr, hl, hr⟩ p q hp hq; cases p with
      | nil => exact Or.inl List.nil_prefix
      | cons b p' => cases q with | nil => exact Or.inr List.nil_prefix | cons c q' =>
          cases b <;> cases c
          · simpa using hl p' q' (by simpa using hp) (by simpa using hq)
          · rcases hlr with rfl | rfl <;> simp at hp hq
          · rcases hlr with rfl | rfl <;> simp at hp hq
          · simpa using hr p' q' (by simpa using hp) (by simpa using hq)
    · intro hcomp; refine ⟨?_, fun p' q' hp' hq' ↦ ?_, fun p' q' hp' hq' ↦ ?_⟩
      · by_contra hne; push Not at hne
        rcases hcomp [false] [true] (by simp [hne.1]) (by simp [hne.2]) with h | h <;> simp at h
      · simpa using hcomp (false :: p') (false :: q') (by simpa using hp') (by simpa using hq')
      · simpa using hcomp (true :: p') (true :: q') (by simpa using hp') (by simpa using hq')

/-- `NoLeftChild t` holds when every internal node of `t` has empty left child. -/
@[expose] def NoLeftChild : BinaryTree Unit → Prop
  | .nil => True | .node _ l r => l = .nil ∧ NoLeftChild r

theorem noLeftChild_def (t : BinaryTree Unit) :
    NoLeftChild t ↔ match t with | .nil => True | .node _ l r => l = .nil ∧ NoLeftChild r := by
  cases t <;> rfl

instance instDecidablePredNoLeftChild : DecidablePred NoLeftChild
  | .nil => isTrue trivial
  | .node _ _ r => @instDecidableAnd _ _ inferInstance (instDecidablePredNoLeftChild r)

@[simp, grind =] theorem noLeftChild_nil : NoLeftChild .nil ↔ True := Iff.rfl
@[simp, grind =] theorem noLeftChild_node (l r : BinaryTree Unit) :
    NoLeftChild (l △ r) ↔ l = .nil ∧ NoLeftChild r := Iff.rfl

/-- `NoLeftChild` characterizes right combs `rightComb t.numNodes`. -/
theorem noLeftChild_iff_eq_rightComb (t : BinaryTree Unit) :
    NoLeftChild t ↔ t = rightComb t.numNodes := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr =>
    constructor
    · rintro ⟨rfl, hr⟩
      simp only [numNodes, Nat.zero_add, rightComb_succ]; exact congrArg (.nil △ ·) (ihr.mp hr)
    · intro h
      have h' : l △ r = .nil △ rightComb (l.numNodes + r.numNodes) := by
        simpa [numNodes, rightComb_succ] using h
      rcases _root_.BinaryTree.node.inj h' with ⟨_, rfl, hr⟩
      exact ⟨rfl, ihr.mpr (by simpa [numNodes] using hr)⟩

@[simp] theorem noLeftChild_rightComb (n : ℕ) : NoLeftChild (rightComb n) :=
  (noLeftChild_iff_eq_rightComb _).mpr (by simp)

theorem noLeftChild_iff_isRightComb (t : BinaryTree Unit) : NoLeftChild t ↔ t.IsRightComb :=
  ⟨fun h ↦ ⟨t.numNodes, (noLeftChild_iff_eq_rightComb t).mp h⟩,
   fun ⟨n, h⟩ ↦ h ▸ noLeftChild_rightComb n⟩

theorem noLeftChild_iff_forall_left_eq_nil (t : BinaryTree Unit) :
    NoLeftChild t ↔ ∀ p : List Bool, IsPath t p → (subtreeAt t p).left = .nil := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ _ ihr =>
    rw [noLeftChild_node, ihr]; constructor
    · rintro ⟨rfl, hr⟩ p hp; cases p with
      | nil => rfl | cons b q => cases b <;> [simp at hp; exact hr q (by simpa using hp)]
    · intro hall; refine ⟨by simpa using hall [] trivial, fun q hq ↦ ?_⟩
      simpa using hall (true :: q) (by simpa using hq)

/-- `NoLeftChildInRight t` holds when no right descendant of any node in `t` has a nonempty left
child (equivalently, every right subtree of a node in `t` is a right comb). -/
@[expose] def NoLeftChildInRight : BinaryTree Unit → Prop
  | .nil => True | .node _ l r => NoLeftChildInRight l ∧ NoLeftChild r

theorem noLeftChildInRight_def (t : BinaryTree Unit) :
    NoLeftChildInRight t ↔ match t with
      | .nil => True | .node _ l r => NoLeftChildInRight l ∧ NoLeftChild r := by cases t <;> rfl

instance instDecidablePredNoLeftChildInRight : DecidablePred NoLeftChildInRight
  | .nil => isTrue trivial
  | .node _ l r =>
    @instDecidableAnd _ _ (instDecidablePredNoLeftChildInRight l) (instDecidablePredNoLeftChild r)

@[simp, grind =] theorem noLeftChildInRight_nil : NoLeftChildInRight .nil ↔ True := Iff.rfl
@[simp, grind =] theorem noLeftChildInRight_node (l r : BinaryTree Unit) :
    NoLeftChildInRight (l △ r) ↔ NoLeftChildInRight l ∧ NoLeftChild r := Iff.rfl

theorem noLeftChildInRight_iff_forall_isRightDesc (t : BinaryTree Unit) :
    NoLeftChildInRight t ↔
      ∀ p q : List Bool, IsPath t p → IsRightDesc p q → (subtreeAt t p).left = .nil := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => simp
  | ind _ r ihl _ =>
    rw [noLeftChildInRight_node, ihl, noLeftChild_iff_forall_left_eq_nil]; constructor
    · rintro ⟨hl, hr⟩ p q hp hpq; cases p with | nil => simp at hpq | cons b p' =>
        cases b
        · cases q with | nil => simp [IsRightDesc] at hpq | cons c q' =>
            have hceq := ((isRightDesc_cons_cons false c p' q').mp hpq).1; subst hceq
            exact hl p' q' (by simpa using hp)
              ((isRightDesc_cons_cons false false p' q').mp hpq).2
        · exact hr p' (by simpa using hp)
    · intro hall; refine ⟨fun p' q' hp' hpq' ↦ ?_, fun p' hp' ↦ ?_⟩
      · simpa using hall (false :: p') (false :: q') (by simpa using hp')
          ((isRightDesc_cons_cons false false p' q').mpr ⟨rfl, hpq'⟩)
      · simpa using hall (true :: p') [] (by simpa using hp') ⟨p', rfl⟩

end TreeClasses

/-! ### 5. Decreasing binary plane tree permutation and pattern characterizations -/

section TreeToPerm

/-- Combines left and right block permutations `πL : Equiv.Perm (Fin m)` and
`πR : Equiv.Perm (Fin k)` around a top peak `m + k` at position `m`. -/
@[expose] def permNode {m k : ℕ} (πL : Equiv.Perm (Fin m)) (πR : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (m + k + 1)) where
  toFun i :=
    if hlt : i.val < m then ⟨(πL ⟨i.val, hlt⟩).val + k, by have := (πL ⟨i.val, hlt⟩).isLt; omega⟩
    else if _ : i.val = m then ⟨m + k, by omega⟩
    else ⟨(πR ⟨i.val - (m + 1), by have := i.isLt; omega⟩).val,
      by have := (πR ⟨i.val - (m + 1), by have := i.isLt; omega⟩).isLt; omega⟩
  invFun v :=
    if hlt : v.val < k then ⟨(πR.symm ⟨v.val, hlt⟩).val + (m + 1),
      by have := (πR.symm ⟨v.val, hlt⟩).isLt; omega⟩
    else if _ : v.val = m + k then ⟨m, by omega⟩
    else ⟨(πL.symm ⟨v.val - k, by have := v.isLt; omega⟩).val,
      by have := (πL.symm ⟨v.val - k, by have := v.isLt; omega⟩).isLt; omega⟩
  left_inv i := Fin.ext <| by
    dsimp only; by_cases h1 : i.val < m
    · have hlt := (πL ⟨i.val, h1⟩).isLt
      simp only [h1, ↓reduceDIte, show ¬ (πL ⟨i.val, h1⟩).val + k < k by omega,
        show ¬ (πL ⟨i.val, h1⟩).val + k = m + k by omega]
      rw [show (⟨(πL ⟨i.val, h1⟩).val + k - k, by omega⟩ : Fin m) = πL ⟨i.val, h1⟩ from
        Fin.ext (by dsimp; omega), Equiv.symm_apply_apply]
    · by_cases h2 : i.val = m
      · simp [h2]
      · have hlt := (πR ⟨i.val - (m + 1), by have := i.isLt; omega⟩).isLt
        simp only [h1, h2, ↓reduceDIte, hlt]; rw [Equiv.symm_apply_apply]; dsimp; omega
  right_inv v := Fin.ext <| by
    dsimp only; by_cases h1 : v.val < k
    · have hlt := (πR.symm ⟨v.val, h1⟩).isLt
      simp only [h1, ↓reduceDIte, show ¬ (πR.symm ⟨v.val, h1⟩).val + (m + 1) < m by omega,
        show ¬ (πR.symm ⟨v.val, h1⟩).val + (m + 1) = m by omega]
      rw [show (⟨(πR.symm ⟨v.val, h1⟩).val + (m + 1) - (m + 1), by omega⟩ : Fin k) =
        πR.symm ⟨v.val, h1⟩ from Fin.ext (by dsimp; omega), Equiv.apply_symm_apply]
    · by_cases h2 : v.val = m + k
      · simp [h2]
      · have hlt := (πL.symm ⟨v.val - k, by have := v.isLt; omega⟩).isLt
        simp only [h1, h2, ↓reduceDIte, hlt]; rw [Equiv.apply_symm_apply]; dsimp; omega

/-- Recursively constructs the `132`-avoiding permutation `Π(t) ∈ S_{|t|}(132)`. -/
@[expose] def toAvoids132Perm : (t : BinaryTree Unit) → Equiv.Perm (Fin t.numNodes)
  | .nil => 1
  | .node _ l r => permNode (toAvoids132Perm l) (toAvoids132Perm r)

@[simp, grind =] theorem toAvoids132Perm_nil : toAvoids132Perm .nil = 1 := rfl
@[simp, grind =] theorem toAvoids132Perm_node (l r : BinaryTree Unit) :
    toAvoids132Perm (l △ r) = permNode (toAvoids132Perm l) (toAvoids132Perm r) := rfl

theorem toAvoids132Perm_node_lt (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : i.val < l.numNodes) :
    (toAvoids132Perm (l △ r) i).val = (toAvoids132Perm l ⟨i.val, hi⟩).val + r.numNodes := by
  change (permNode (toAvoids132Perm l) (toAvoids132Perm r) i).val = _; simp [permNode, hi]
theorem toAvoids132Perm_node_eq (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : i.val = l.numNodes) : (toAvoids132Perm (l △ r) i).val = l.numNodes + r.numNodes := by
  change (permNode (toAvoids132Perm l) (toAvoids132Perm r) i).val = _; simp [permNode, hi]
theorem toAvoids132Perm_node_gt (l r : BinaryTree Unit) {i : Fin (l △ r).numNodes}
    (hi : l.numNodes < i.val) :
    (toAvoids132Perm (l △ r) i).val = (toAvoids132Perm r ⟨i.val - (l.numNodes + 1), by
      have := i.isLt; simp only [numNodes] at this; omega⟩).val := by
  change (permNode (toAvoids132Perm l) (toAvoids132Perm r) i).val = _
  simp [permNode, show ¬ i.val < l.numNodes by omega, show i.val ≠ l.numNodes by omega]

private lemma node_lt_iff_lt {l r : BinaryTree Unit} {i j : Fin (l △ r).numNodes}
    (hi : i.val < l.numNodes) (hj : j.val < l.numNodes) :
    toAvoids132Perm (l △ r) i < toAvoids132Perm (l △ r) j ↔
      toAvoids132Perm l ⟨i.val, hi⟩ < toAvoids132Perm l ⟨j.val, hj⟩ := by
  simp only [Fin.lt_def, toAvoids132Perm_node_lt l r hi, toAvoids132Perm_node_lt l r hj]; omega
private lemma node_lt_iff_gt {l r : BinaryTree Unit} {i j : Fin (l △ r).numNodes}
    (hi : l.numNodes < i.val) (hj : l.numNodes < j.val) :
    toAvoids132Perm (l △ r) i < toAvoids132Perm (l △ r) j ↔
      toAvoids132Perm r ⟨i.val - (l.numNodes + 1), by
          have := i.isLt; simp only [numNodes] at this; omega⟩ <
        toAvoids132Perm r ⟨j.val - (l.numNodes + 1), by
          have := j.isLt; simp only [numNodes] at this; omega⟩ := by
  simp only [Fin.lt_def, toAvoids132Perm_node_gt l r hi, toAvoids132Perm_node_gt l r hj]
private lemma node_gt_of_lt_gt {l r : BinaryTree Unit} {i j : Fin (l △ r).numNodes}
    (hi : i.val < l.numNodes) (hj : l.numNodes < j.val) :
    toAvoids132Perm (l △ r) j < toAvoids132Perm (l △ r) i := by
  rw [Fin.lt_def, toAvoids132Perm_node_gt l r hj, toAvoids132Perm_node_lt l r hi]
  have := (toAvoids132Perm r ⟨j.val - (l.numNodes + 1), by
    have := j.isLt; simp only [numNodes] at this; omega⟩).isLt; omega
private lemma node_lt_of_ne {l r : BinaryTree Unit} {i j : Fin (l △ r).numNodes}
    (hi : i.val ≠ l.numNodes) (hj : j.val = l.numNodes) :
    toAvoids132Perm (l △ r) i < toAvoids132Perm (l △ r) j := by
  rw [Fin.lt_def, toAvoids132Perm_node_eq l r hj]
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [toAvoids132Perm_node_lt l r hlt]; have := (toAvoids132Perm l ⟨i.val, hlt⟩).isLt; omega
  · rw [toAvoids132Perm_node_gt l r hgt]
    have := (toAvoids132Perm r ⟨i.val - (l.numNodes + 1), by
      have := i.isLt; simp only [numNodes] at this; omega⟩).isLt; omega

private lemma pathAt_lt_of_prefix_false {l r : BinaryTree Unit} {i : Fin (l △ r).numNodes}
    {x : List Bool} (h : false :: x <+: pathAt (l △ r) i) : i.val < l.numNodes := by
  by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · rw [pathAt_node_eq l r heq.symm] at h; simp at h
  · rw [pathAt_node_gt l r hgt] at h; simp at h

private lemma pathAt_gt_of_prefix_true {l r : BinaryTree Unit} {i : Fin (l △ r).numNodes}
    {x : List Bool} (h : true :: x <+: pathAt (l △ r) i) : l.numNodes < i.val := by
  by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
  · rw [pathAt_node_lt l r hlt] at h; simp at h
  · rw [pathAt_node_eq l r heq] at h; simp at h

/-- Every permutation `toAvoids132Perm t` avoids `132`. -/
theorem avoidsPattern_perm132_toAvoids132Perm (t : BinaryTree Unit) :
    (toAvoids132Perm t).AvoidsPattern PatternPerm.perm132 := by
  rw [_root_.Equiv.Perm.avoidsPattern_perm132_iff]
  induction t using _root_.BinaryTree.unitRecOn with
  | base => intro i; exact Fin.elim0 i
  | ind l r ihl ihr =>
    intro i j k hij hjk ⟨hik, hkj⟩
    rcases lt_trichotomy j.val l.numNodes with hjlt | _ | hjgt
    · have hi := lt_trans (Fin.lt_def.mp hij) hjlt
      rcases lt_trichotomy k.val l.numNodes with hklt | hkeq | hkgt
      · exact ihl ⟨i.val, hi⟩ ⟨j.val, hjlt⟩ ⟨k.val, hklt⟩ hij hjk
          ⟨(node_lt_iff_lt hi hklt).mp hik, (node_lt_iff_lt hklt hjlt).mp hkj⟩
      · exact absurd hkj (not_lt_of_gt (node_lt_of_ne (by omega) hkeq))
      · exact absurd hik (not_lt_of_gt (node_gt_of_lt_gt hi hkgt))
    · exact absurd hik (not_lt_of_gt (node_gt_of_lt_gt
        (by change i.val < j.val at hij; omega) (by change j.val < k.val at hjk; omega)))
    · have hk : l.numNodes < k.val := hjgt.trans hjk
      rcases lt_trichotomy i.val l.numNodes with hilt | hieq | higt
      · exact absurd hik (not_lt_of_gt (node_gt_of_lt_gt hilt hk))
      · exact absurd (hik.trans hkj) (not_lt_of_gt (node_lt_of_ne (by omega) hieq))
      · exact ihr ⟨i.val - (l.numNodes + 1), by have := i.isLt; simp [numNodes] at this; omega⟩
          ⟨j.val - (l.numNodes + 1), by have := j.isLt; simp [numNodes] at this; omega⟩
          ⟨k.val - (l.numNodes + 1), by have := k.isLt; simp [numNodes] at this; omega⟩
          (by change i.val - _ < j.val - _; omega) (by change j.val - _ < k.val - _; omega)
          ⟨(node_lt_iff_gt higt hk).mp hik, (node_lt_iff_gt hk hjgt).mp hkj⟩

/-- In `toAvoids132Perm t`, `i` is a left descendant of `j` iff `i < j` and `π i < π j`. -/
theorem isLeftDesc_pathAt_toAvoids132Perm_iff (t : BinaryTree Unit) (i j : Fin t.numNodes) :
    IsLeftDesc (pathAt t i) (pathAt t j) ↔ i < j ∧ toAvoids132Perm t i < toAvoids132Perm t j := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => exact Fin.elim0 i
  | ind l r ihl ihr =>
    rcases lt_trichotomy j.val l.numNodes with hjlt | hjeq | hjgt
    · rw [pathAt_node_lt l r hjlt]; constructor
      · intro h; have hilt := pathAt_lt_of_prefix_false h.prefix
        rw [pathAt_node_lt l r hilt, isLeftDesc_cons_cons] at h
        have := (ihl ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩).mp h.2
        exact ⟨this.1, (node_lt_iff_lt hilt hjlt).mpr this.2⟩
      · rintro ⟨hij, hlt⟩; have hilt := lt_trans (Fin.lt_def.mp hij) hjlt
        rw [pathAt_node_lt l r hilt, isLeftDesc_cons_cons]
        exact ⟨rfl, (ihl ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩).mpr ⟨hij, (node_lt_iff_lt hilt hjlt).mp hlt⟩⟩
    · rw [pathAt_node_eq l r hjeq, isLeftDesc_empty_iff]; constructor
      · rintro ⟨r', hr'⟩; have hilt := pathAt_lt_of_prefix_false ⟨[], by simpa using hr'.symm⟩
        exact ⟨by change i.val < j.val; omega, node_lt_of_ne (by omega) hjeq⟩
      · rintro ⟨hij, _⟩; have hilt : i.val < l.numNodes := by change i.val < j.val at hij; omega
        rw [pathAt_node_lt l r hilt]; exact ⟨_, rfl⟩
    · rw [pathAt_node_gt l r hjgt]; constructor
      · intro h; have higt := pathAt_gt_of_prefix_true h.prefix
        rw [pathAt_node_gt l r higt, isLeftDesc_cons_cons] at h
        have h' := (ihr _ _).mp h.2
        have h1 : i.val - (l.numNodes + 1) < j.val - (l.numNodes + 1) := h'.1
        exact ⟨Fin.lt_def.mpr (by omega), (node_lt_iff_gt higt hjgt).mpr h'.2⟩
      · rintro ⟨hij, hlt⟩
        have higt : l.numNodes < i.val := by
          by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with h | h
          · exact absurd hlt (not_lt_of_gt (node_gt_of_lt_gt h hjgt))
          · exact absurd hlt (not_lt_of_gt (node_lt_of_ne (by omega) h))
        rw [pathAt_node_gt l r higt, isLeftDesc_cons_cons]
        exact ⟨rfl, (ihr _ _).mpr ⟨Fin.lt_def.mpr (by dsimp; change i.val < j.val at hij; omega),
          (node_lt_iff_gt higt hjgt).mp hlt⟩⟩

theorem toAvoids132Perm_lt_of_isRightDesc (t : BinaryTree Unit) {i j : Fin t.numNodes}
    (h : IsRightDesc (pathAt t i) (pathAt t j)) : toAvoids132Perm t i < toAvoids132Perm t j := by
  induction t using _root_.BinaryTree.unitRecOn with
  | base => exact Fin.elim0 i
  | ind l r ihl ihr =>
    rcases lt_trichotomy j.val l.numNodes with hjlt | hjeq | hjgt
    · rw [pathAt_node_lt l r hjlt] at h; have hilt := pathAt_lt_of_prefix_false h.prefix
      rw [pathAt_node_lt l r hilt, isRightDesc_cons_cons] at h
      exact (node_lt_iff_lt hilt hjlt).mpr (ihl h.2)
    · rw [pathAt_node_eq l r hjeq, isRightDesc_empty_iff] at h; rcases h with ⟨r', hr'⟩
      have higt := pathAt_gt_of_prefix_true ⟨[], by simpa using hr'.symm⟩
      exact node_lt_of_ne (by omega) hjeq
    · rw [pathAt_node_gt l r hjgt] at h; have higt := pathAt_gt_of_prefix_true h.prefix
      rw [pathAt_node_gt l r higt, isRightDesc_cons_cons] at h
      exact (node_lt_iff_gt higt hjgt).mpr (ihr h.2)

theorem toAvoids132Perm_lt_of_isLeftDesc_isRightDesc (t : BinaryTree Unit) {i j : Fin t.numNodes}
    {x : List Bool} (hi : IsLeftDesc (pathAt t i) x) (hj : IsRightDesc (pathAt t j) x) :
    toAvoids132Perm t j < toAvoids132Perm t i := by
  induction t using _root_.BinaryTree.unitRecOn generalizing x with
  | base => exact Fin.elim0 i
  | ind l r ihl ihr =>
    cases x with
    | nil =>
      rw [isLeftDesc_empty_iff] at hi; rw [isRightDesc_empty_iff] at hj
      rcases hi with ⟨_, hs₁⟩; rcases hj with ⟨_, hs₂⟩
      exact node_gt_of_lt_gt (pathAt_lt_of_prefix_false (x := _) ⟨[], by simpa using hs₁.symm⟩)
        (pathAt_gt_of_prefix_true (x := _) ⟨[], by simpa using hs₂.symm⟩)
    | cons b x' =>
      cases b
      · have hilt := pathAt_lt_of_prefix_false (x := x') hi.prefix
        have hjlt := pathAt_lt_of_prefix_false (x := x') hj.prefix
        rw [pathAt_node_lt l r hilt, isLeftDesc_cons_cons] at hi
        rw [pathAt_node_lt l r hjlt, isRightDesc_cons_cons] at hj
        exact (node_lt_iff_lt hjlt hilt).mpr (ihl hi.2 hj.2)
      · have higt := pathAt_gt_of_prefix_true (x := x') hi.prefix
        have hjgt := pathAt_gt_of_prefix_true (x := x') hj.prefix
        rw [pathAt_node_gt l r higt, isLeftDesc_cons_cons] at hi
        rw [pathAt_node_gt l r hjgt, isRightDesc_cons_cons] at hj
        exact (node_lt_iff_gt hjgt higt).mpr (ihr hi.2 hj.2)

/-- `toAvoids132Perm t` avoids `231` iff every node of `t` has at most one child. -/
theorem avoidsPattern_perm231_toAvoids132Perm_iff (t : BinaryTree Unit) :
    (toAvoids132Perm t).AvoidsPattern PatternPerm.perm231 ↔ HasAtMostOneChild t := by
  rw [_root_.Equiv.Perm.avoidsPattern_perm231_iff]
  induction t using _root_.BinaryTree.unitRecOn with | base => simp | ind l r ihl ihr =>
    rw [hasAtMostOneChild_node, ← ihl, ← ihr]; constructor
    · intro h
      have hlr : l = .nil ∨ r = .nil := by
        by_contra hne; push Not at hne
        have hlpos := numNodes_pos_iff_ne_nil.mpr hne.1
        have hrpos := numNodes_pos_iff_ne_nil.mpr hne.2
        exact h ⟨0, by simp⟩ ⟨l.numNodes, by simp⟩ ⟨l.numNodes + 1, by dsimp; omega⟩
          (by change 0 < l.numNodes; omega) (by change l.numNodes < l.numNodes + 1; omega)
          ⟨node_gt_of_lt_gt hlpos (by change l.numNodes < l.numNodes + 1; omega),
           node_lt_of_ne (by change 0 ≠ l.numNodes; omega) rfl⟩
      refine ⟨hlr, fun i j k hij hjk ⟨hki, hij'⟩ ↦ ?_, fun i j k hij hjk ⟨hki, hij'⟩ ↦ ?_⟩
      · exact h ⟨i.val, by simp [numNodes]; omega⟩ ⟨j.val, by simp [numNodes]; omega⟩
          ⟨k.val, by simp [numNodes]; omega⟩ hij hjk
          ⟨(node_lt_iff_lt k.isLt i.isLt).mpr hki, (node_lt_iff_lt i.isLt j.isLt).mpr hij'⟩
      · exact h ⟨l.numNodes + 1 + i.val, by have := i.isLt; simp [numNodes]; omega⟩
          ⟨l.numNodes + 1 + j.val, by have := j.isLt; simp [numNodes]; omega⟩
          ⟨l.numNodes + 1 + k.val, by have := k.isLt; simp [numNodes]; omega⟩
          (by change l.numNodes + 1 + i.val < l.numNodes + 1 + j.val; omega)
          (by change l.numNodes + 1 + j.val < l.numNodes + 1 + k.val; omega)
          ⟨(node_lt_iff_gt (by dsimp; omega) (by dsimp; omega)).mpr (by simpa using hki),
           (node_lt_iff_gt (by dsimp; omega) (by dsimp; omega)).mpr (by simpa using hij')⟩
    · rintro ⟨hlr, hl, hr⟩ i j k hij hjk ⟨hki, hij'⟩; rcases hlr with rfl | rfl
      · have hjgt : (0 : ℕ) < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | higt
        · exact absurd hij' (not_lt_of_gt
            (node_lt_of_ne (l := .nil) (by change j.val ≠ 0; omega) hi0.symm))
        · exact hr ⟨i.val - 1, by have := i.isLt; simp [numNodes] at this ⊢; omega⟩
            ⟨j.val - 1, by have := j.isLt; simp [numNodes] at this ⊢; omega⟩
            ⟨k.val - 1, by have := k.isLt; simp [numNodes] at this ⊢; omega⟩
            (by change i.val - 1 < j.val - 1; omega) (by change j.val - 1 < k.val - 1; omega)
            ⟨(node_lt_iff_gt (l := .nil) (hjgt.trans hjk) higt).mp hki,
             (node_lt_iff_gt (l := .nil) higt hjgt).mp hij'⟩
      · have hilt : i.val < l.numNodes := by
          have := k.isLt; simp [numNodes] at this; have := hij; have := hjk; omega
        have hjlt : j.val < l.numNodes := by
          have := k.isLt; simp [numNodes] at this; have := hjk; omega
        rcases lt_or_eq_of_le (show k.val ≤ l.numNodes by
            have := k.isLt; simp [numNodes] at this; omega) with hklt | hkeq
        · exact hl ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ ⟨k.val, hklt⟩ hij hjk
            ⟨(node_lt_iff_lt hklt hilt).mp hki, (node_lt_iff_lt hilt hjlt).mp hij'⟩
        · exact absurd hki (not_lt_of_gt (node_lt_of_ne (by omega) hkeq))

private lemma strictAnti_toAvoids132Perm_iff_noLeftChild (s : BinaryTree Unit) :
    StrictAnti (toAvoids132Perm s) ↔ NoLeftChild s := by
  induction s using _root_.BinaryTree.unitRecOn with
  | base =>
    simp only [numNodes, toAvoids132Perm_nil, noLeftChild_nil, iff_true]
    exact fun i ↦ Fin.elim0 i
  | ind sl sr _ ihsr =>
    rw [noLeftChild_node]; constructor
    · intro hs
      have hsl : sl = .nil := by
        by_contra hne; have := numNodes_pos_iff_ne_nil.mpr hne
        exact absurd (hs (by change (0 : ℕ) < sl.numNodes; omega :
            (⟨0, by simp⟩ : Fin (sl △ sr).numNodes) < ⟨sl.numNodes, by simp⟩))
          (not_lt_of_gt (node_lt_of_ne (by change 0 ≠ sl.numNodes; omega) rfl))
      subst hsl; refine ⟨rfl, ihsr.mp fun a b hab ↦ ?_⟩
      have hbad := hs (by change a.val + 1 < b.val + 1; omega :
          (⟨a.val + 1, by simp⟩ : Fin (.nil △ sr).numNodes) < ⟨b.val + 1, by simp⟩)
      rw [Fin.lt_def, toAvoids132Perm_node_gt .nil sr (by dsimp; omega),
        toAvoids132Perm_node_gt .nil sr (by dsimp; omega)] at hbad
      simpa using hbad
    · rintro ⟨rfl, hsr⟩ i j hij; rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | higt
      · exact node_lt_of_ne (l := .nil) (by change j.val ≠ 0; omega) hi0.symm
      · exact (node_lt_iff_gt (l := .nil) (higt.trans hij) higt).mpr
          (ihsr.mpr hsr (Fin.lt_def.mpr (by dsimp; change i.val < j.val at hij; omega)))

/-- `toAvoids132Perm t` avoids `312` iff no right descendant in `t` has a left child. -/
theorem avoidsPattern_perm312_toAvoids132Perm_iff (t : BinaryTree Unit) :
    (toAvoids132Perm t).AvoidsPattern PatternPerm.perm312 ↔ NoLeftChildInRight t := by
  rw [_root_.Equiv.Perm.avoidsPattern_perm312_iff]
  induction t using _root_.BinaryTree.unitRecOn with | base => simp | ind l r ihl _ =>
    rw [noLeftChildInRight_node, ← ihl, ← strictAnti_toAvoids132Perm_iff_noLeftChild]; constructor
    · intro h
      refine ⟨fun i j k hij hjk ⟨hjk', hki⟩ ↦ h ⟨i.val, by simp [numNodes]; omega⟩
          ⟨j.val, by simp [numNodes]; omega⟩ ⟨k.val, by simp [numNodes]; omega⟩ hij hjk
          ⟨(node_lt_iff_lt j.isLt k.isLt).mpr hjk', (node_lt_iff_lt k.isLt i.isLt).mpr hki⟩,
        fun a b hab ↦ ?_⟩
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · exact hab.ne ((toAvoids132Perm r).injective heq)
      · exact h ⟨l.numNodes, by simp⟩
          ⟨l.numNodes + 1 + a.val, by have := a.isLt; simp [numNodes]; omega⟩
          ⟨l.numNodes + 1 + b.val, by have := b.isLt; simp [numNodes]; omega⟩
          (by change l.numNodes < l.numNodes + 1 + a.val; omega)
          (by change l.numNodes + 1 + a.val < l.numNodes + 1 + b.val; omega)
          ⟨(node_lt_iff_gt (by dsimp; omega) (by dsimp; omega)).mpr (by simpa using hlt),
           node_lt_of_ne (by change l.numNodes + 1 + b.val ≠ l.numNodes; omega) rfl⟩
    · rintro ⟨hl, hanti⟩ i j k hij hjk ⟨hjk', hki⟩
      have hsub_lt : ∀ (a b : Fin (l △ r).numNodes), l.numNodes < a.val → a < b →
          toAvoids132Perm (l △ r) b < toAvoids132Perm (l △ r) a := fun a b ha hab ↦
        (node_lt_iff_gt (lt_trans ha hab) ha).mpr
          (hanti (Fin.lt_def.mpr (by dsimp; change a.val < b.val at hab; omega)))
      rcases lt_trichotomy i.val l.numNodes with hilt | _ | higt
      · rcases lt_trichotomy k.val l.numNodes with hklt | hkeq | hkgt
        · have hjlt := lt_trans (Fin.lt_def.mp hjk) hklt
          exact hl ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ ⟨k.val, hklt⟩ hij hjk
            ⟨(node_lt_iff_lt hjlt hklt).mp hjk', (node_lt_iff_lt hklt hilt).mp hki⟩
        · exact absurd hki (not_lt_of_gt (node_lt_of_ne (by omega) hkeq))
        · rcases lt_trichotomy j.val l.numNodes with hjlt | hjeq | hjgt
          · exact absurd hjk' (not_lt_of_gt (node_gt_of_lt_gt hjlt hkgt))
          · exact absurd hjk' (not_lt_of_gt (node_lt_of_ne (by omega) hjeq))
          · exact absurd hjk' (not_lt_of_gt (hsub_lt j k hjgt hjk))
      · exact absurd hjk' (not_lt_of_gt (hsub_lt j k (by change i.val < j.val at hij; omega) hjk))
      · exact absurd hjk' (not_lt_of_gt (hsub_lt j k (higt.trans hij) hjk))

theorem perm123_toAvoids132Perm_iff (t : BinaryTree Unit) (i j k : Fin t.numNodes) :
    i < j ∧ j < k ∧ toAvoids132Perm t i < toAvoids132Perm t j ∧
      toAvoids132Perm t j < toAvoids132Perm t k ↔
      IsLeftDesc (pathAt t i) (pathAt t j) ∧ IsLeftDesc (pathAt t j) (pathAt t k) := by
  rw [isLeftDesc_pathAt_toAvoids132Perm_iff, isLeftDesc_pathAt_toAvoids132Perm_iff]; tauto

theorem perm213_toAvoids132Perm_iff {t : BinaryTree Unit} (ht : HasAtMostOneChild t)
    (i j k : Fin t.numNodes) :
    i < j ∧ j < k ∧ toAvoids132Perm t j < toAvoids132Perm t i ∧
      toAvoids132Perm t i < toAvoids132Perm t k ↔
      IsLeftDesc (pathAt t i) (pathAt t k) ∧ IsRightDesc (pathAt t j) (pathAt t i) := by
  constructor
  · rintro ⟨hij, hjk, hji, hik⟩
    refine ⟨(isLeftDesc_pathAt_toAvoids132Perm_iff t i k).mpr ⟨hij.trans hjk, hik⟩, ?_⟩
    rcases (hasAtMostOneChild_iff_forall_prefix_comparable t).mp ht
        (pathAt t i) (pathAt t j) (isPath_pathAt t i) (isPath_pathAt t j) with ⟨r, hr⟩ | ⟨r, hr⟩
    · cases r with
      | nil => simp only [List.append_nil] at hr; exact absurd (pathAt_injective t hr) hij.ne
      | cons b r' =>
        cases b
        · have hlt := IsLeftDesc.inorderIdx_lt ⟨r', by simpa [List.append_assoc] using hr⟩
            (isPath_pathAt t j)
          simp only [inorderIdx_pathAt] at hlt; exact absurd hij (not_lt_of_gt hlt)
        · exact ⟨r', by simpa [List.append_assoc] using hr⟩
    · cases r with
      | nil => simp only [List.append_nil] at hr; exact absurd (pathAt_injective t hr.symm) hij.ne
      | cons b r' =>
        cases b
        · have hlt := (isLeftDesc_pathAt_toAvoids132Perm_iff t i j).mp
            ⟨r', by simpa [List.append_assoc] using hr⟩
          exact absurd hlt.2 (not_lt_of_gt hji)
        · have hlt := IsRightDesc.inorderIdx_lt ⟨r', by simpa [List.append_assoc] using hr⟩
            (isPath_pathAt t i)
          simp only [inorderIdx_pathAt] at hlt; exact absurd hij (not_lt_of_gt hlt)
  · rintro ⟨hik, hji⟩
    have hik' := (isLeftDesc_pathAt_toAvoids132Perm_iff t i k).mp hik
    have hji_idx := hji.inorderIdx_lt (isPath_pathAt t j)
    have hjk_idx := (hji.trans_isLeftDesc hik).inorderIdx_lt (isPath_pathAt t j)
    simp only [inorderIdx_pathAt] at hji_idx hjk_idx
    exact ⟨hji_idx, hjk_idx, toAvoids132Perm_lt_of_isRightDesc t hji, hik'.2⟩

theorem perm231_toAvoids132Perm_iff (t : BinaryTree Unit) (i j k : Fin t.numNodes) :
    i < j ∧ j < k ∧ toAvoids132Perm t k < toAvoids132Perm t i ∧
      toAvoids132Perm t i < toAvoids132Perm t j ↔
      IsLeftDesc (pathAt t i) (pathAt t j) ∧
        ∃ x : List Bool, IsPath t x ∧
          (x = pathAt t j ∨ IsLeftDesc (pathAt t j) x) ∧ IsRightDesc (pathAt t k) x := by
  constructor
  · rintro ⟨hij, hjk, hki, hij'⟩
    refine ⟨(isLeftDesc_pathAt_toAvoids132Perm_iff t i j).mpr ⟨hij, hij'⟩,
      lcaPath (pathAt t j) (pathAt t k), isPath_lcaPath_left (isPath_pathAt t j) _, ?_⟩
    have hlt : inorderIdx t (pathAt t j) < inorderIdx t (pathAt t k) := by
      simpa [inorderIdx_pathAt] using hjk
    rcases lcaPath_trichotomy_of_inorderIdx_lt (isPath_pathAt t j) (isPath_pathAt t k) hlt with
      ⟨hx, hk⟩ | ⟨_, hj⟩ | ⟨hj, hk⟩
    · exact ⟨Or.inl hx, by rw [hx]; exact hk⟩
    · exact absurd (hki.trans hij')
        (not_lt_of_gt ((isLeftDesc_pathAt_toAvoids132Perm_iff t j k).mp hj).2)
    · exact ⟨Or.inr hj, hk⟩
  · rintro ⟨hij, x, _, hxj, hkx⟩
    have hij' := (isLeftDesc_pathAt_toAvoids132Perm_iff t i j).mp hij
    rcases hxj with rfl | hjx
    · have hjk_idx := hkx.inorderIdx_lt (isPath_pathAt t k)
      simp only [inorderIdx_pathAt] at hjk_idx
      exact ⟨hij'.1, hjk_idx, toAvoids132Perm_lt_of_isLeftDesc_isRightDesc t hij hkx, hij'.2⟩
    · have hjx_idx := hjx.inorderIdx_lt (isPath_pathAt t j)
      have hkx_idx := hkx.inorderIdx_lt (isPath_pathAt t k)
      simp only [inorderIdx_pathAt] at hjx_idx hkx_idx
      exact ⟨hij'.1, hjx_idx.trans hkx_idx,
        toAvoids132Perm_lt_of_isLeftDesc_isRightDesc t (hij.trans hjx) hkx, hij'.2⟩

end TreeToPerm

end PaperLib.BinaryTree

/-! ### 6. Inverse bijection `PaperLib.Equiv.Perm.toBinaryTree` and transport -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm apply_symm_apply symm_apply_apply symm_apply_eq)
open _root_.Equiv.Perm
open PaperLib.BinaryTree

private lemma block_lt_of_avoids132 {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) {i j : Fin (k + 1)}
    (hi : i < ω.symm (Fin.last k)) (hj : ω.symm (Fin.last k) < j) : ω j < ω i := by
  by_contra hle; have hlt : ω i < ω j := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦
    (hi.trans hj).ne (ω.injective heq)
  have hj_lt : ω j < ω (ω.symm (Fin.last k)) := by
    rw [apply_symm_apply]; exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
      hj.ne' (ω.injective (heq.trans (ω.apply_symm_apply _).symm))
  exact (avoidsPattern_perm132_iff ω).mp h i _ j hi hj ⟨hlt, hj_lt⟩

theorem leftBlock_bounds {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) (i : Fin (k + 1))
    (hi : i.val < (ω.symm (Fin.last k)).val) :
    k - (ω.symm (Fin.last k)).val ≤ (ω i).val ∧ (ω i).val < k := by
  have hlt_k : (ω i).val < k := by
    have hne : ω i ≠ Fin.last k := fun heq ↦ hi.ne (congrArg Fin.val (ω.eq_symm_apply.mpr heq))
    have := (ω i).isLt; have hne' : (ω i).val ≠ k := fun hval ↦ hne (Fin.ext hval); omega
  refine ⟨?_, hlt_k⟩
  let f : Fin (k - (ω.symm (Fin.last k)).val) → Fin (ω i).val := fun j ↦
    ⟨(ω ⟨(ω.symm (Fin.last k)).val + 1 + j.val, by have := j.isLt; omega⟩).val,
      block_lt_of_avoids132 ω h hi (Fin.lt_def.mpr (by dsimp; omega))⟩
  simpa using Fintype.card_le_of_injective f fun a b hab ↦ Fin.ext <| by
    have hval := congrArg Fin.val hab; dsimp only [f] at hval
    have hinj := congrArg Fin.val (ω.injective (Fin.ext hval)); dsimp only at hinj; omega

theorem rightBlock_bounds {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) (j : Fin (k + 1))
    (hj : (ω.symm (Fin.last k)).val < j.val) :
    (ω j).val < k - (ω.symm (Fin.last k)).val := by
  let m := ω.symm (Fin.last k)
  have hlt_k : (ω j).val < k := by
    have hne : ω j ≠ Fin.last k := fun heq ↦ hj.ne' (congrArg Fin.val (ω.eq_symm_apply.mpr heq))
    have := (ω j).isLt; have hne' : (ω j).val ≠ k := fun hval ↦ hne (Fin.ext hval); omega
  let g : Fin m.val → Fin (k - ((ω j).val + 1)) := fun i ↦
    ⟨(ω ⟨i.val, by omega⟩).val - ((ω j).val + 1), by
      have h1 : (ω j).val < (ω ⟨i.val, by omega⟩).val :=
        block_lt_of_avoids132 ω h (Fin.lt_def.mpr (by dsimp; exact i.isLt)) hj
      have h2 := (leftBlock_bounds ω h ⟨i.val, by omega⟩ i.isLt).2; omega⟩
  have hg : Function.Injective g := fun a b hab ↦ Fin.ext <| by
    have h1 : (ω j).val < (ω ⟨a.val, by omega⟩).val :=
      block_lt_of_avoids132 ω h (Fin.lt_def.mpr (by dsimp; exact a.isLt)) hj
    have h2 : (ω j).val < (ω ⟨b.val, by omega⟩).val :=
      block_lt_of_avoids132 ω h (Fin.lt_def.mpr (by dsimp; exact b.isLt)) hj
    have hval := congrArg Fin.val hab; dsimp only [g] at hval
    have heq : (ω ⟨a.val, by omega⟩).val = (ω ⟨b.val, by omega⟩).val := by omega
    have hinj := congrArg Fin.val (ω.injective (Fin.ext heq)); dsimp only at hinj; exact hinj
  have hcard := Fintype.card_le_of_injective g hg; simp only [Fintype.card_fin] at hcard; omega

/-- Left-block standardization of a `132`-avoiding permutation on `Fin (k + 1)`. -/
@[expose] def leftBlockPerm {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) : Perm (Fin (ω.symm (Fin.last k)).val) where
  toFun i := ⟨(ω ⟨i.val, by omega⟩).val - (k - (ω.symm (Fin.last k)).val), by
    have hb := leftBlock_bounds ω h ⟨i.val, by omega⟩ i.isLt; omega⟩
  invFun v := ⟨(ω.symm ⟨(k - (ω.symm (Fin.last k)).val) + v.val, by omega⟩).val, by
    let x := ω.symm ⟨(k - (ω.symm (Fin.last k)).val) + v.val, by omega⟩
    have hx_val : (ω x).val = (k - (ω.symm (Fin.last k)).val) + v.val :=
      congrArg Fin.val (ω.apply_symm_apply _)
    by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [show x = ω.symm (Fin.last k) from Fin.ext heq.symm, apply_symm_apply] at hx_val
      have := v.isLt; simp only [Fin.val_last] at hx_val; omega
    · have := rightBlock_bounds ω h x hgt; omega⟩
  left_inv i := Fin.ext <| by
    dsimp only; have hb := leftBlock_bounds ω h ⟨i.val, by omega⟩ i.isLt
    rw [show (⟨k - (ω.symm (Fin.last k)).val +
        ((ω ⟨i.val, by omega⟩).val - (k - (ω.symm (Fin.last k)).val)), by omega⟩ :
        Fin (k + 1)) = ω ⟨i.val, by omega⟩ from Fin.ext (by dsimp; omega), symm_apply_apply]
  right_inv v := Fin.ext <| by
    dsimp only; rw [show (⟨(ω.symm ⟨k - (ω.symm (Fin.last k)).val + v.val, by omega⟩).val,
      by omega⟩ : Fin (k + 1)) = ω.symm ⟨k - (ω.symm (Fin.last k)).val + v.val, by omega⟩ from
      Fin.ext rfl, apply_symm_apply]; dsimp; omega

/-- Right-block standardization of a `132`-avoiding permutation on `Fin (k + 1)`. -/
@[expose] def rightBlockPerm {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) : Perm (Fin (k - (ω.symm (Fin.last k)).val)) where
  toFun j := ⟨(ω ⟨(ω.symm (Fin.last k)).val + 1 + j.val, by have := j.isLt; omega⟩).val,
    rightBlock_bounds ω h _ (by dsimp; omega)⟩
  invFun v := ⟨(ω.symm ⟨v.val, by have := v.isLt; omega⟩).val -
      ((ω.symm (Fin.last k)).val + 1), by
    let y := ω.symm ⟨v.val, by have := v.isLt; omega⟩
    have hy_val : (ω y).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
    have hlt := y.isLt
    by_contra hle; rcases lt_or_eq_of_le (show y.val ≤ (ω.symm (Fin.last k)).val by omega) with
      hlt_m | heq_m
    · have := leftBlock_bounds ω h y hlt_m; have := v.isLt; omega
    · rw [show y = ω.symm (Fin.last k) from Fin.ext heq_m, apply_symm_apply] at hy_val
      have := v.isLt; simp only [Fin.val_last] at hy_val; omega⟩
  left_inv j := Fin.ext <| by
    dsimp only; rw [show (⟨(ω ⟨(ω.symm (Fin.last k)).val + 1 + j.val, by omega⟩).val, by omega⟩ :
      Fin (k + 1)) = ω ⟨(ω.symm (Fin.last k)).val + 1 + j.val, by omega⟩ from Fin.ext rfl,
      symm_apply_apply]; dsimp; omega
  right_inv v := Fin.ext <| by
    dsimp only; let y := ω.symm ⟨v.val, by have := v.isLt; omega⟩
    have hy_gt : (ω.symm (Fin.last k)).val < y.val := by
      by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt_m | heq_m
      · have := leftBlock_bounds ω h y hlt_m
        have hy_val : (ω y).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
        have := v.isLt; omega
      · have hy_val : (ω y).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
        rw [show y = ω.symm (Fin.last k) from Fin.ext heq_m, apply_symm_apply] at hy_val
        have := v.isLt; simp only [Fin.val_last] at hy_val; omega
    rw [show (⟨(ω.symm (Fin.last k)).val + 1 + (y.val - ((ω.symm (Fin.last k)).val + 1)),
        by omega⟩ : Fin (k + 1)) = y from Fin.ext (by dsimp; omega), apply_symm_apply]

private lemma leftBlockPerm_apply_val {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) (i : Fin (ω.symm (Fin.last k)).val) :
    (leftBlockPerm ω h i).val = (ω ⟨i.val, by omega⟩).val - (k - (ω.symm (Fin.last k)).val) := rfl
private lemma rightBlockPerm_apply_val {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) (j : Fin (k - (ω.symm (Fin.last k)).val)) :
    (rightBlockPerm ω h j).val = (ω ⟨(ω.symm (Fin.last k)).val + 1 + j.val,
      by have := j.isLt; omega⟩).val := rfl

theorem avoidsPattern_perm132_leftBlockPerm {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) :
    (leftBlockPerm ω h).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]; intro i j p hij hjp ⟨hip, hpj⟩
  have hi := leftBlock_bounds ω h ⟨i.val, by omega⟩ i.isLt
  have hj := leftBlock_bounds ω h ⟨j.val, by omega⟩ j.isLt
  have hp := leftBlock_bounds ω h ⟨p.val, by omega⟩ p.isLt
  rw [Fin.lt_def, leftBlockPerm_apply_val, leftBlockPerm_apply_val] at hip hpj
  exact (avoidsPattern_perm132_iff ω).mp h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    ⟨p.val, by omega⟩ hij hjp ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

theorem avoidsPattern_perm132_rightBlockPerm {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) :
    (rightBlockPerm ω h).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]; intro i j p hij hjp ⟨hip, hpj⟩
  rw [Fin.lt_def, rightBlockPerm_apply_val, rightBlockPerm_apply_val] at hip hpj
  exact (avoidsPattern_perm132_iff ω).mp h ⟨(ω.symm (Fin.last k)).val + 1 + i.val, by omega⟩
    ⟨(ω.symm (Fin.last k)).val + 1 + j.val, by omega⟩
    ⟨(ω.symm (Fin.last k)).val + 1 + p.val, by omega⟩
    (Fin.lt_def.mpr (by dsimp; change i.val < j.val at hij; omega))
    (Fin.lt_def.mpr (by dsimp; change j.val < p.val at hjp; omega))
    ⟨Fin.lt_def.mpr hip, Fin.lt_def.mpr hpj⟩

/-- Recursively constructs the decreasing binary plane tree `T(ω)` of `ω ∈ S_n(132)`. -/
@[expose] def toBinaryTree : {n : ℕ} → (ω : Perm (Fin n)) → ω.AvoidsPattern PatternPerm.perm132 →
    BinaryTree Unit
  | 0, _, _ => .nil
  | _ + 1, ω, h =>
    (toBinaryTree (leftBlockPerm ω h) (avoidsPattern_perm132_leftBlockPerm ω h)) △
      (toBinaryTree (rightBlockPerm ω h) (avoidsPattern_perm132_rightBlockPerm ω h))
termination_by n _ _ => n
decreasing_by all_goals (have := (ω.symm (Fin.last _)).isLt; omega)

@[simp, grind =] theorem toBinaryTree_zero (ω : Perm (Fin 0))
    (h : ω.AvoidsPattern PatternPerm.perm132) : toBinaryTree ω h = .nil := by rw [toBinaryTree]
theorem toBinaryTree_succ {k : ℕ} (ω : Perm (Fin (k + 1)))
    (h : ω.AvoidsPattern PatternPerm.perm132) :
    toBinaryTree ω h =
      toBinaryTree (leftBlockPerm ω h) (avoidsPattern_perm132_leftBlockPerm ω h) △
        toBinaryTree (rightBlockPerm ω h) (avoidsPattern_perm132_rightBlockPerm ω h) := by
  rw [toBinaryTree]

@[simp, grind =] theorem numNodes_toBinaryTree :
    ∀ {n : ℕ} (ω : Perm (Fin n)) (h : ω.AvoidsPattern PatternPerm.perm132),
      (toBinaryTree ω h).numNodes = n := by
  intro n; induction n using Nat.strongRecOn with | ind n ih => intro ω h; cases n with
    | zero => simp
    | succ k =>
      have hm := (ω.symm (Fin.last k)).isLt
      rw [toBinaryTree_succ, _root_.BinaryTree.numNodes, ih _ hm, ih _ (by omega)]; omega

private lemma permCongr_finCast_apply_val {m n : ℕ} (h : m = n) (π : Perm (Fin m)) (i : Fin n) :
    ((Fin.castOrderIso h).toEquiv.permCongr π i).val = (π (i.cast h.symm)).val := rfl

private lemma toAvoids132Perm_cast_val {t₁ t₂ : BinaryTree Unit} (ht : t₁ = t₂) {n : ℕ}
    (h₁ : t₁.numNodes = n) (h₂ : t₂.numNodes = n) (i : Fin n) :
    (toAvoids132Perm t₁ (i.cast h₁.symm)).val = (toAvoids132Perm t₂ (i.cast h₂.symm)).val := by
  subst ht; rfl

theorem avoidsPattern_permCongr_finCast {m n : ℕ} (h : m = n) (π : Perm (Fin m))
    (q : PatternPerm) :
    ((Fin.castOrderIso h).toEquiv.permCongr π).AvoidsPattern q ↔ π.AvoidsPattern q := by
  subst h; have heq : (Fin.castOrderIso rfl).toEquiv.permCongr π = π := by ext i; rfl
  rw [heq]

/-- Left-inverse identity for `avoids132EquivBinaryTree`, proved by strong induction on `n`. -/
theorem permCongr_toAvoids132Perm_toBinaryTree :
    ∀ (n : ℕ) (ω : Perm (Fin n)) (h : ω.AvoidsPattern PatternPerm.perm132),
      (Fin.castOrderIso (numNodes_toBinaryTree ω h)).toEquiv.permCongr
        (toAvoids132Perm (toBinaryTree ω h)) = ω := by
  intro n; induction n using Nat.strongRecOn with | ind n ih => intro ω h; cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k =>
      let m := ω.symm (Fin.last k)
      have ihl := ih m.val m.isLt (leftBlockPerm ω h) (avoidsPattern_perm132_leftBlockPerm ω h)
      have ihr := ih (k - m.val) (by omega) (rightBlockPerm ω h)
        (avoidsPattern_perm132_rightBlockPerm ω h)
      ext i; rw [permCongr_finCast_apply_val]
      let l := toBinaryTree (leftBlockPerm ω h) (avoidsPattern_perm132_leftBlockPerm ω h)
      let r := toBinaryTree (rightBlockPerm ω h) (avoidsPattern_perm132_rightBlockPerm ω h)
      have hl_sz : l.numNodes = m.val := numNodes_toBinaryTree _ _
      have hr_sz : r.numNodes = k - m.val := numNodes_toBinaryTree _ _
      have hsum : (l △ r).numNodes = k + 1 := by
        simp [_root_.BinaryTree.numNodes, hl_sz, hr_sz]; omega
      rw [toAvoids132Perm_cast_val (toBinaryTree_succ ω h) (numNodes_toBinaryTree ω h) hsum]
      rcases lt_trichotomy i.val m.val with hilt | hieq | higt
      · rw [toAvoids132Perm_node_lt l r (by change i.val < l.numNodes; omega), hr_sz]
        have hpt := congrArg Fin.val (DFunLike.congr_fun ihl ⟨i.val, hilt⟩)
        rw [permCongr_finCast_apply_val] at hpt
        have hcast : (⟨(i.cast hsum.symm).val, by change i.val < l.numNodes; omega⟩ :
            Fin l.numNodes) = (⟨i.val, hilt⟩ : Fin m.val).cast hl_sz.symm := Fin.ext rfl
        rw [hcast, hpt, leftBlockPerm_apply_val, show (⟨i.val, by omega⟩ : Fin (k + 1)) = i from
          Fin.ext rfl]
        have hlb := leftBlock_bounds ω h i hilt; dsimp only [m] at hlb ⊢; omega
      · rw [toAvoids132Perm_node_eq l r (by change i.val = l.numNodes; omega), hl_sz, hr_sz]
        have hlast : (ω m).val = k := congrArg Fin.val (ω.apply_symm_apply (Fin.last k))
        rw [show i = m from Fin.ext hieq, hlast]; omega
      · rw [toAvoids132Perm_node_gt l r (by change l.numNodes < i.val; omega)]
        have hpt := congrArg Fin.val (DFunLike.congr_fun ihr ⟨i.val - (m.val + 1), by omega⟩)
        rw [permCongr_finCast_apply_val] at hpt
        have hcast : (⟨(i.cast hsum.symm).val - (l.numNodes + 1), by
            have := (i.cast hsum.symm).isLt; simp [_root_.BinaryTree.numNodes] at this; omega⟩ :
            Fin r.numNodes) = (⟨i.val - (m.val + 1), by omega⟩ : Fin (k - m.val)).cast
            hr_sz.symm := Fin.ext (by simp only [Fin.val_cast, hl_sz])
        rw [hcast, hpt, rightBlockPerm_apply_val]; congr 2; exact Fin.ext (by dsimp [m]; omega)

private lemma toBinaryTree_congr {n : ℕ} {p₁ p₂ : Perm (Fin n)}
    (hp₁ : p₁.AvoidsPattern PatternPerm.perm132)
    (hp₂ : p₂.AvoidsPattern PatternPerm.perm132) (heq : p₁ = p₂) :
    toBinaryTree p₁ hp₁ = toBinaryTree p₂ hp₂ := by subst heq; rfl

/-- Right-inverse identity for `avoids132EquivBinaryTree`, proved by strong induction on `n`. -/
theorem toBinaryTree_permCongr_toAvoids132Perm :
    ∀ (n : ℕ) (t : BinaryTree Unit) (ht : t.numNodes = n)
      (h : ((Fin.castOrderIso ht).toEquiv.permCongr
        (toAvoids132Perm t)).AvoidsPattern PatternPerm.perm132),
      toBinaryTree ((Fin.castOrderIso ht).toEquiv.permCongr (toAvoids132Perm t)) h = t := by
  intro n; induction n using Nat.strongRecOn with | ind n ih => intro t ht h; cases n with
    | zero => cases t with | nil => simp | node u _ _ =>
        cases u; simp [_root_.BinaryTree.numNodes] at ht
    | succ k => cases t with | nil => simp [_root_.BinaryTree.numNodes] at ht | node u l r =>
        cases u; rw [toBinaryTree_succ]
        set ω := (Fin.castOrderIso ht).toEquiv.permCongr (toAvoids132Perm (l △ r))
        have hsum : l.numNodes + r.numNodes = k := by simp [_root_.BinaryTree.numNodes] at ht; omega
        have hm_eq : (ω.symm (Fin.last k)).val = l.numNodes := by
          have hlast : ω ⟨l.numNodes, by omega⟩ = Fin.last k := Fin.ext <| by
            rw [permCongr_finCast_apply_val, toAvoids132Perm_node_eq _ _ rfl]; simp [hsum]
          exact congrArg Fin.val ((symm_apply_eq ω).mpr hlast.symm)
        have hL_eq : leftBlockPerm ω h =
            (Fin.castOrderIso hm_eq.symm).toEquiv.permCongr (toAvoids132Perm l) := by
          ext i; rw [leftBlockPerm_apply_val, permCongr_finCast_apply_val,
            permCongr_finCast_apply_val, toAvoids132Perm_node_lt _ _
              (show ((⟨i.val, by omega⟩ : Fin (k + 1)).cast ht.symm).val < l.numNodes by
                change i.val < l.numNodes; rw [← hm_eq]; exact i.isLt)]
          have harg : (⟨((⟨i.val, by omega⟩ : Fin (k + 1)).cast ht.symm).val, by
              change i.val < l.numNodes; rw [← hm_eq]; exact i.isLt⟩ : Fin l.numNodes) =
              i.cast hm_eq := Fin.ext rfl
          rw [harg]; simp [hm_eq]; omega
        have hr_eq : r.numNodes = k - (ω.symm (Fin.last k)).val := by omega
        have hR_eq : rightBlockPerm ω h =
            (Fin.castOrderIso hr_eq).toEquiv.permCongr (toAvoids132Perm r) := by
          ext j; rw [rightBlockPerm_apply_val, permCongr_finCast_apply_val,
            permCongr_finCast_apply_val, toAvoids132Perm_node_gt _ _
              (show l.numNodes < ((⟨(ω.symm (Fin.last k)).val + 1 + j.val, by
                have := j.isLt; omega⟩ : Fin (k + 1)).cast ht.symm).val by
                  change l.numNodes < (ω.symm (Fin.last k)).val + 1 + j.val; omega)]
          congr 2; exact Fin.ext (by simp only [Fin.val_cast]; omega)
        have hl_av : _ := (avoidsPattern_permCongr_finCast hm_eq.symm (toAvoids132Perm l)
          PatternPerm.perm132).mpr (avoidsPattern_perm132_toAvoids132Perm l)
        have hr_av : _ := (avoidsPattern_permCongr_finCast hr_eq (toAvoids132Perm r)
          PatternPerm.perm132).mpr (avoidsPattern_perm132_toAvoids132Perm r)
        rw [toBinaryTree_congr _ hl_av hL_eq, toBinaryTree_congr _ hr_av hR_eq,
          ih _ (ω.symm (Fin.last k)).isLt l hm_eq.symm hl_av, ih _ (by omega) r hr_eq hr_av]

/-- Explicit bijection
`{ω : Perm (Fin n) // ω.AvoidsPattern perm132} ≃ BinaryTree.treesOfNumNodesEq n`. -/
@[expose] def avoids132EquivBinaryTree (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132} ≃
      _root_.BinaryTree.treesOfNumNodesEq n where
  toFun ω :=
    ⟨toBinaryTree ω.1 ω.2, _root_.BinaryTree.mem_treesOfNumNodesEq.mpr (numNodes_toBinaryTree _ _)⟩
  invFun t :=
    ⟨(Fin.castOrderIso (_root_.BinaryTree.mem_treesOfNumNodesEq.mp t.2)).toEquiv.permCongr
        (toAvoids132Perm t.1),
      (avoidsPattern_permCongr_finCast _ _ _).mpr (avoidsPattern_perm132_toAvoids132Perm t.1)⟩
  left_inv ω := Subtype.ext (permCongr_toAvoids132Perm_toBinaryTree n ω.1 ω.2)
  right_inv t := Subtype.ext (toBinaryTree_permCongr_toAvoids132Perm n t.1
    (_root_.BinaryTree.mem_treesOfNumNodesEq.mp t.2) _)

@[simp, grind =] theorem avoids132EquivBinaryTree_apply {n : ℕ}
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132}) :
    ((avoids132EquivBinaryTree n ω) : BinaryTree Unit) = toBinaryTree ω.1 ω.2 := rfl
@[simp, grind =] theorem avoids132EquivBinaryTree_symm_apply {n : ℕ}
    (t : _root_.BinaryTree.treesOfNumNodesEq n) :
    ((avoids132EquivBinaryTree n).symm t : Perm (Fin n)) =
      (Fin.castOrderIso (_root_.BinaryTree.mem_treesOfNumNodesEq.mp t.2)).toEquiv.permCongr
        (toAvoids132Perm t.1) := rfl

/-- The number of `132`-avoiding permutations of `Fin n` equals the `n`-th Catalan number. -/
theorem card_avoidsPattern_perm132 (n : ℕ) :
    Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132} = catalan n := by
  rw [Fintype.card_congr (avoids132EquivBinaryTree n), Fintype.card_coe,
    _root_.BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Under `toBinaryTree`, `231`-avoidance on `S_n(132)` corresponds to `HasAtMostOneChild`. -/
theorem avoids132_231_iff_hasAtMostOneChild {n : ℕ} (ω : Perm (Fin n))
    (h132 : ω.AvoidsPattern PatternPerm.perm132) :
    ω.AvoidsPattern PatternPerm.perm231 ↔ HasAtMostOneChild (toBinaryTree ω h132) := by
  nth_rw 1 [← permCongr_toAvoids132Perm_toBinaryTree n ω h132]
  rw [avoidsPattern_permCongr_finCast, avoidsPattern_perm231_toAvoids132Perm_iff]

/-- Under `toBinaryTree`, `312`-avoidance on `S_n(132)` corresponds to `NoLeftChildInRight`. -/
theorem avoids132_312_iff_noLeftChildInRight {n : ℕ} (ω : Perm (Fin n))
    (h132 : ω.AvoidsPattern PatternPerm.perm132) :
    ω.AvoidsPattern PatternPerm.perm312 ↔ NoLeftChildInRight (toBinaryTree ω h132) := by
  nth_rw 1 [← permCongr_toAvoids132Perm_toBinaryTree n ω h132]
  rw [avoidsPattern_permCongr_finCast, avoidsPattern_perm312_toAvoids132Perm_iff]

private lemma perm_lt_iff_toAvoids132Perm_lt {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132) (i j : Fin n) :
    ω i < ω j ↔
      toAvoids132Perm (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm) <
        toAvoids132Perm (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm) := by
  have hval : ∀ x : Fin n, (ω x).val = (toAvoids132Perm (toBinaryTree ω h132)
      (x.cast (numNodes_toBinaryTree ω h132).symm)).val := fun x ↦ by
    have hinv := permCongr_toAvoids132Perm_toBinaryTree n ω h132
    conv_lhs => rw [← hinv]
    rfl
  rw [Fin.lt_def, Fin.lt_def, hval i, hval j]

/-- For `ω ∈ S_n(132)`, `i` is a left descendant of `j` in `T(ω)` iff `i < j` and `ω i < ω j`. -/
theorem isLeftDesc_pathAt_iff {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132) (i j : Fin n) :
    IsLeftDesc (pathAt (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm))
        (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm)) ↔
      i < j ∧ ω i < ω j := by
  rw [isLeftDesc_pathAt_toAvoids132Perm_iff, perm_lt_iff_toAvoids132Perm_lt h132]; rfl

/-- Exact descendant characterization of `123`-patterns in `S_n(132)`. -/
theorem perm123_in_avoids132_iff {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132) (i j k : Fin n) :
    i < j ∧ j < k ∧ ω i < ω j ∧ ω j < ω k ↔
      IsLeftDesc (pathAt (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm))
          (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm)) ∧
        IsLeftDesc (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm))
          (pathAt (toBinaryTree ω h132) (k.cast (numNodes_toBinaryTree ω h132).symm)) := by
  rw [perm_lt_iff_toAvoids132Perm_lt h132 i j, perm_lt_iff_toAvoids132Perm_lt h132 j k]
  simpa only [Fin.lt_def, Fin.val_cast] using perm123_toAvoids132Perm_iff (toBinaryTree ω h132)
    (i.cast (numNodes_toBinaryTree ω h132).symm)
    (j.cast (numNodes_toBinaryTree ω h132).symm) (k.cast (numNodes_toBinaryTree ω h132).symm)

/-- Exact descendant characterization of `213`-patterns in `S_n(132, 231)`. -/
theorem perm213_in_avoids132_231_iff {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132)
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (i j k : Fin n) :
    i < j ∧ j < k ∧ ω j < ω i ∧ ω i < ω k ↔
      IsLeftDesc (pathAt (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm))
          (pathAt (toBinaryTree ω h132) (k.cast (numNodes_toBinaryTree ω h132).symm)) ∧
        IsRightDesc (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm))
          (pathAt (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm)) := by
  have ht := (avoids132_231_iff_hasAtMostOneChild ω h132).mp h231
  rw [perm_lt_iff_toAvoids132Perm_lt h132 j i, perm_lt_iff_toAvoids132Perm_lt h132 i k]
  simpa only [Fin.lt_def, Fin.val_cast] using perm213_toAvoids132Perm_iff ht
    (i.cast (numNodes_toBinaryTree ω h132).symm)
    (j.cast (numNodes_toBinaryTree ω h132).symm) (k.cast (numNodes_toBinaryTree ω h132).symm)

/-- Exact descendant characterization of `231`-patterns in `S_n(132)` (and in particular in
`S_n(132, 312)`). -/
theorem perm231_in_avoids132_312_iff {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132) (i j k : Fin n) :
    i < j ∧ j < k ∧ ω k < ω i ∧ ω i < ω j ↔
      IsLeftDesc (pathAt (toBinaryTree ω h132) (i.cast (numNodes_toBinaryTree ω h132).symm))
          (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm)) ∧
        ∃ x : List Bool, IsPath (toBinaryTree ω h132) x ∧
          (x = pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm) ∨
            IsLeftDesc (pathAt (toBinaryTree ω h132) (j.cast (numNodes_toBinaryTree ω h132).symm))
              x) ∧
          IsRightDesc (pathAt (toBinaryTree ω h132) (k.cast (numNodes_toBinaryTree ω h132).symm))
            x := by
  rw [perm_lt_iff_toAvoids132Perm_lt h132 k i, perm_lt_iff_toAvoids132Perm_lt h132 i j]
  simpa only [Fin.lt_def, Fin.val_cast] using perm231_toAvoids132Perm_iff (toBinaryTree ω h132)
    (i.cast (numNodes_toBinaryTree ω h132).symm)
    (j.cast (numNodes_toBinaryTree ω h132).symm) (k.cast (numNodes_toBinaryTree ω h132).symm)

private lemma toBinaryTree_eq_of_toAvoids132Perm_eq {n : ℕ} {ω : Perm (Fin n)}
    (h132 : ω.AvoidsPattern PatternPerm.perm132) {t : BinaryTree Unit} (ht : t.numNodes = n)
    (hperm : (Fin.castOrderIso ht).toEquiv.permCongr (toAvoids132Perm t) = ω) :
    toBinaryTree ω h132 = t := by
  subst hperm; exact toBinaryTree_permCongr_toAvoids132Perm n t ht h132

private theorem perm213_tree_witness :
    let ω : Perm (Fin 3) := PatternPerm.perm213.perm
    let t : BinaryTree Unit := (.nil △ (.nil △ .nil)) △ .nil
    ∃ (h132 : ω.AvoidsPattern PatternPerm.perm132), ω.AvoidsPattern PatternPerm.perm231 ∧
      ω.AvoidsPattern PatternPerm.perm123 ∧ ω.ContainsPattern PatternPerm.perm213 ∧
      toBinaryTree ω h132 = t ∧ HasAtMostOneChild t ∧
      IsLeftDesc (pathAt t ⟨0, by decide⟩) (pathAt t ⟨2, by decide⟩) ∧
      IsRightDesc (pathAt t ⟨1, by decide⟩) (pathAt t ⟨0, by decide⟩) := by
  have h1 : (PatternPerm.perm213.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm132 ∧
      (PatternPerm.perm213.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm231 ∧
      (PatternPerm.perm213.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm123 ∧
      (PatternPerm.perm213.perm : Perm (Fin 3)).ContainsPattern PatternPerm.perm213 := by decide
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, toBinaryTree_eq_of_toAvoids132Perm_eq h1.1 rfl
    (by ext i; fin_cases i <;> rfl), by decide, by decide, by decide⟩

private theorem perm231_tree_witness :
    let ω : Perm (Fin 3) := PatternPerm.perm231.perm
    let t : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
    ∃ (h132 : ω.AvoidsPattern PatternPerm.perm132), ω.AvoidsPattern PatternPerm.perm312 ∧
      ω.ContainsPattern PatternPerm.perm231 ∧ toBinaryTree ω h132 = t ∧ NoLeftChildInRight t ∧
      ¬ HasAtMostOneChild t ∧ IsLeftDesc (pathAt t ⟨0, by decide⟩) (pathAt t ⟨1, by decide⟩) ∧
      IsRightDesc (pathAt t ⟨2, by decide⟩) (pathAt t ⟨1, by decide⟩) := by
  have h1 : (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm132 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm312 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).ContainsPattern PatternPerm.perm231 := by decide
  exact ⟨h1.1, h1.2.1, h1.2.2, toBinaryTree_eq_of_toAvoids132Perm_eq h1.1 rfl
    (by ext i; fin_cases i <;> rfl), by decide, by decide, by decide, by decide⟩

end PaperLib.Equiv.Perm
