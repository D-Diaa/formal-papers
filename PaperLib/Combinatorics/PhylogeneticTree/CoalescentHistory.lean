module

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Coalescent Histories, Extended Histories, and Caterpillar Enumeration

Path-indexed internal branch vertices and ancestry on `BinaryTreeShape α`, partial coalescent
histories (`PartialCoalescentHistory`), Rosenberg's `r`-extended and `m`-rooted coalescent
histories (`ExtendedCoalescentHistory`, `RootedCoalescentHistory`), and caterpillar trees
(`IsCaterpillar`, `caterpillarOf`, `caterpillarNat`) with Degnan's Catalan enumeration.
-/

public section

namespace BinaryTreeShape

/-! ### 1. Internal Branch Vertices and Ancestry -/

section BranchNodes
variable {α : Type*}

/-- Boolean path predicate (`false` = left, `true` = right) for internal branch vertices. -/
def validBranchPath : BinaryTreeShape α → List Bool → Bool
  | .leaf _, _ => false | .branch _ _, [] => true
  | .branch l _, false :: p => l.validBranchPath p | .branch _ r, true :: p => r.validBranchPath p

@[simp, grind =] theorem validBranchPath_leaf (a : α) (p : List Bool) :
    validBranchPath (.leaf a) p = false := by rfl

@[simp, grind =] theorem validBranchPath_branch_nil (l r : BinaryTreeShape α) :
    validBranchPath (.branch l r) [] = true := by rfl

@[simp, grind =] theorem validBranchPath_branch_cons_false (l r : BinaryTreeShape α) (p) :
    validBranchPath (.branch l r) (false :: p) = l.validBranchPath p := by rfl

@[simp, grind =] theorem validBranchPath_branch_cons_true (l r : BinaryTreeShape α) (p) :
    validBranchPath (.branch l r) (true :: p) = r.validBranchPath p := by rfl

theorem validBranchPath_branch_cons (l r : BinaryTreeShape α) (b : Bool) (p : List Bool) :
    validBranchPath (.branch l r) (b :: p) =
      if b then r.validBranchPath p else l.validBranchPath p := by cases b <;> simp

/-- Preorder list of all valid internal branch paths in a `BinaryTreeShape α`. -/
def allBranchPaths : BinaryTreeShape α → List (List Bool)
  | .leaf _ => []
  | .branch l r => [] :: (l.allBranchPaths.map (false :: ·) ++ r.allBranchPaths.map (true :: ·))

@[simp, grind =] theorem allBranchPaths_leaf (a : α) : allBranchPaths (.leaf a) = [] := by rfl

@[simp, grind =] theorem allBranchPaths_branch (l r : BinaryTreeShape α) :
    allBranchPaths (.branch l r) =
      [] :: (l.allBranchPaths.map (false :: ·) ++ r.allBranchPaths.map (true :: ·)) := by rfl

@[simp, grind =] theorem length_allBranchPaths (t : BinaryTreeShape α) :
    t.allBranchPaths.length = t.numBranches := by induction t <;> simp_all

@[simp, grind =] theorem mem_allBranchPaths_iff (t : BinaryTreeShape α) (p : List Bool) :
    p ∈ t.allBranchPaths ↔ t.validBranchPath p = true := by
  induction t generalizing p with | leaf _ => simp | branch _ _ ihl ihr =>
  cases p with | nil => simp | cons b _ => cases b <;> simp [ihl, ihr]

theorem nodup_allBranchPaths (t : BinaryTreeShape α) : t.allBranchPaths.Nodup := by
  induction t with | leaf _ => simp | branch _ _ ihl ihr =>
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr
    ⟨ihl.map fun _ _ h ↦ (List.cons.inj h).2, ihr.map fun _ _ h ↦ (List.cons.inj h).2,
      fun _ hx _ hy ↦ by
        simp only [List.mem_map] at hx hy; rcases hx with ⟨_, _, rfl⟩
        rcases hy with ⟨_, _, rfl⟩; simp⟩⟩

/-- Path-indexed type of internal binary branch vertices of `t : BinaryTreeShape α`. -/
@[expose] def BranchNode (t : BinaryTreeShape α) : Type :=
  { p : List Bool // t.validBranchPath p = true }

namespace BranchNode
variable {t : BinaryTreeShape α}
/-- Extensionality for `BranchNode`: equality of underlying path lists. -/
@[ext] theorem ext {u v : t.BranchNode} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- Decidable equality on `BranchNode`. -/
instance instDecidableEq (t : BinaryTreeShape α) : DecidableEq t.BranchNode :=
  inferInstanceAs (DecidableEq { p : List Bool // t.validBranchPath p = true })

/-- Constructive `Fintype` instance on `t.BranchNode` via `t.allBranchPaths`. -/
instance instFintype (t : BinaryTreeShape α) : Fintype t.BranchNode :=
  Fintype.subtype t.allBranchPaths.toFinset fun _ ↦ by simp

private def subtreeAux : BinaryTreeShape α → List Bool → BinaryTreeShape α
  | .leaf a, _ => .leaf a | t, [] => t
  | .branch l _, false :: p => subtreeAux l p | .branch _ r, true :: p => subtreeAux r p

private theorem subtreeAux_append {t : BinaryTreeShape α} {p q : List Bool}
    (hp : t.validBranchPath p = true) :
    subtreeAux t (p ++ q) = subtreeAux (subtreeAux t p) q := by
  induction t generalizing p with | leaf _ => simp at hp | branch _ _ ihl ihr =>
  cases p with | nil => rfl | cons b _ => cases b <;> [exact ihl hp; exact ihr hp]

private theorem subtreeAux_leafLabels_subset (t : BinaryTreeShape α) (p : List Bool) :
    (subtreeAux t p).leafLabels ⊆ t.leafLabels := by
  induction t generalizing p with | leaf _ => exact List.Subset.refl _ | branch _ _ ihl ihr =>
  cases p with | nil => exact List.Subset.refl _ | cons b _ =>
  cases b <;> [exact List.Subset.trans (ihl _) (List.subset_append_left _ _);
    exact List.Subset.trans (ihr _) (List.subset_append_right _ _)]

private theorem numBranches_subtreeAux_pos {t : BinaryTreeShape α} {p : List Bool}
    (hp : t.validBranchPath p = true) : 0 < (subtreeAux t p).numBranches := by
  induction t generalizing p with | leaf _ => simp at hp | branch _ _ ihl ihr =>
  cases p with | nil => simp [subtreeAux] | cons b _ => cases b <;> [exact ihl hp; exact ihr hp]

/-- The subtree rooted at an internal branch vertex `v : t.BranchNode`. -/
def subtree (v : t.BranchNode) : BinaryTreeShape α := subtreeAux t v.1

@[simp, grind =] theorem subtree_nil {l r : BinaryTreeShape α}
    (v : (.branch l r : BinaryTreeShape α).BranchNode) (hv : v.1 = []) :
    v.subtree = .branch l r := by rcases v with ⟨p, _⟩; cases hv; rfl

theorem numBranches_subtree_pos (v : t.BranchNode) : 0 < v.subtree.numBranches :=
  numBranches_subtreeAux_pos v.2

/-- Left-to-right leaf labels lying in the subtree below an internal branch vertex `v`. -/
def leafLabels (v : t.BranchNode) : List α := v.subtree.leafLabels

theorem leafLabels_def (v : t.BranchNode) : v.leafLabels = v.subtree.leafLabels := by rfl

@[simp] theorem leafLabels_ne_nil (v : t.BranchNode) : v.leafLabels ≠ [] := by
  rw [leafLabels_def]; exact BinaryTreeShape.leafLabels_ne_nil v.subtree

theorem leafLabels_subset (v : t.BranchNode) : v.leafLabels ⊆ t.leafLabels :=
  subtreeAux_leafLabels_subset t v.1

/-- The root internal branch vertex of a non-leaf tree `t`. -/
def root (ht : 0 < t.numBranches) : t.BranchNode :=
  ⟨[], by cases t with | leaf _ => simp at ht | branch _ _ => simp⟩

@[simp, grind =] theorem root_val (ht : 0 < t.numBranches) : (root ht).1 = [] := by rfl

@[simp, grind =] theorem subtree_root (ht : 0 < t.numBranches) : (root ht).subtree = t := by
  cases t with | leaf _ => simp at ht | branch _ _ => rfl

@[simp, grind =] theorem leafLabels_root (ht : 0 < t.numBranches) :
    (root ht).leafLabels = t.leafLabels := by rw [leafLabels_def, subtree_root]

/-- Ancestry relation: `u` is an ancestor of `v` when `u.1` is a prefix of `v.1`. -/
def IsAncestor (u v : t.BranchNode) : Prop := u.1 <+: v.1

theorem isAncestor_def (u v : t.BranchNode) : u.IsAncestor v ↔ u.1 <+: v.1 := Iff.rfl

@[simp, grind =] theorem isAncestor_iff (u v : t.BranchNode) :
    u.IsAncestor v ↔ u.1 <+: v.1 := Iff.rfl

/-- Decidability of ancestry on `BranchNode`. -/
instance instDecidableIsAncestor (u v : t.BranchNode) : Decidable (u.IsAncestor v) :=
  decidable_of_iff (u.1.isPrefixOf v.1 = true)
    (List.isPrefixOf_iff_prefix.trans (isAncestor_iff u v).symm)

/-- Proper ancestry relation: `u` is a strict ancestor of `v`. -/
def IsProperAncestor (u v : t.BranchNode) : Prop := u.IsAncestor v ∧ u ≠ v

theorem isProperAncestor_def (u v : t.BranchNode) :
    u.IsProperAncestor v ↔ u.IsAncestor v ∧ u ≠ v := Iff.rfl

@[simp, grind =] theorem isProperAncestor_iff (u v : t.BranchNode) :
    u.IsProperAncestor v ↔ u.1 <+: v.1 ∧ u ≠ v := Iff.rfl

theorem isAncestor_refl (v : t.BranchNode) : v.IsAncestor v := List.prefix_refl v.1

theorem isAncestor_trans {u v w : t.BranchNode} (h₁ : u.IsAncestor v) (h₂ : v.IsAncestor w) :
    u.IsAncestor w := h₁.trans h₂

theorem isAncestor_antisymm {u v : t.BranchNode} (h₁ : u.IsAncestor v) (h₂ : v.IsAncestor u) :
    u = v := ext (h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le))

theorem root_isAncestor (ht : 0 < t.numBranches) (v : t.BranchNode) :
    (root ht).IsAncestor v := by rw [isAncestor_iff, root_val]; exact List.nil_prefix

theorem leafLabels_subset_of_isAncestor {u v : t.BranchNode} (h : u.IsAncestor v) :
    v.leafLabels ⊆ u.leafLabels := by
  rcases (isAncestor_iff u v).mp h with ⟨q, hq⟩
  rw [leafLabels_def, leafLabels_def, subtree, subtree, ← hq, subtreeAux_append u.2]
  exact subtreeAux_leafLabels_subset _ _

private theorem mem_subtreeAux_leafLabels_disjoint {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {p₁ p₂ : List Bool} (hp₁ : t.validBranchPath p₁ = true)
    (hp₂ : t.validBranchPath p₂ = true) (h12 : ¬ p₁ <+: p₂) (h21 : ¬ p₂ <+: p₁) :
    ∀ a ∈ (subtreeAux t p₁).leafLabels, a ∉ (subtreeAux t p₂).leafLabels := by
  induction t generalizing p₁ p₂ with | leaf _ => simp at hp₁ | branch l r ihl ihr =>
  rw [leafLabels_branch, List.nodup_append] at hd; rcases hd with ⟨hdl, hdr, hdisj⟩
  cases p₁ with | nil => exact absurd List.nil_prefix h12 | cons b₁ _ =>
  cases p₂ with | nil => exact absurd List.nil_prefix h21 | cons b₂ _ =>
  cases b₁ <;> cases b₂
  · exact ihl hdl hp₁ hp₂ (by simpa using h12) (by simpa using h21)
  · exact fun a ha hb ↦ hdisj a (subtreeAux_leafLabels_subset l _ ha) a
      (subtreeAux_leafLabels_subset r _ hb) rfl
  · exact fun a ha hb ↦ hdisj a (subtreeAux_leafLabels_subset l _ hb) a
      (subtreeAux_leafLabels_subset r _ ha) rfl
  · exact ihr hdr hp₁ hp₂ (by simpa using h12) (by simpa using h21)

/-- In a duplicate-free tree, two internal vertices sharing a leaf are ancestrally comparable. -/
theorem isAncestor_or_isAncestor_of_mem_leafLabels (hd : t.leafLabels.Nodup)
    {u v : t.BranchNode} {a : α} (hu : a ∈ u.leafLabels) (hv : a ∈ v.leafLabels) :
    u.IsAncestor v ∨ v.IsAncestor u := by
  by_contra hnot; rw [not_or, isAncestor_iff, isAncestor_iff] at hnot
  exact mem_subtreeAux_leafLabels_disjoint hd u.2 v.2 hnot.1 hnot.2 a hu hv

/-- Embed an internal branch vertex of `l` into `.branch l r`. -/
def liftLeft {l : BinaryTreeShape α} (r : BinaryTreeShape α) (v : l.BranchNode) :
    (.branch l r : BinaryTreeShape α).BranchNode := ⟨false :: v.1, by simpa using v.2⟩

/-- Embed an internal branch vertex of `r` into `.branch l r`. -/
def liftRight (l : BinaryTreeShape α) {r : BinaryTreeShape α} (v : r.BranchNode) :
    (.branch l r : BinaryTreeShape α).BranchNode := ⟨true :: v.1, by simpa using v.2⟩

@[simp, grind =] theorem liftLeft_val {l : BinaryTreeShape α} (r : BinaryTreeShape α)
    (v : l.BranchNode) : (liftLeft r v).1 = false :: v.1 := by rfl

@[simp, grind =] theorem liftRight_val (l : BinaryTreeShape α) {r : BinaryTreeShape α}
    (v : r.BranchNode) : (liftRight l v).1 = true :: v.1 := by rfl

@[simp, grind =] theorem subtree_liftLeft {l : BinaryTreeShape α} (r : BinaryTreeShape α)
    (v : l.BranchNode) : (liftLeft r v).subtree = v.subtree := by rfl

@[simp, grind =] theorem subtree_liftRight (l : BinaryTreeShape α) {r : BinaryTreeShape α}
    (v : r.BranchNode) : (liftRight l v).subtree = v.subtree := by rfl

@[simp, grind =] theorem leafLabels_liftLeft {l : BinaryTreeShape α} (r : BinaryTreeShape α)
    (v : l.BranchNode) : (liftLeft r v).leafLabels = v.leafLabels := by rfl

@[simp, grind =] theorem leafLabels_liftRight (l : BinaryTreeShape α) {r : BinaryTreeShape α}
    (v : r.BranchNode) : (liftRight l v).leafLabels = v.leafLabels := by rfl

theorem isAncestor_liftLeft_iff {l : BinaryTreeShape α} (r : BinaryTreeShape α)
    (u v : l.BranchNode) : (liftLeft r u).IsAncestor (liftLeft r v) ↔ u.IsAncestor v := by simp

theorem isAncestor_liftRight_iff (l : BinaryTreeShape α) {r : BinaryTreeShape α}
    (u v : r.BranchNode) : (liftRight l u).IsAncestor (liftRight l v) ↔ u.IsAncestor v := by simp

theorem not_isAncestor_liftLeft_liftRight {l r : BinaryTreeShape α} (u : l.BranchNode)
    (v : r.BranchNode) : ¬ (liftLeft r u).IsAncestor (liftRight l v) := by simp

theorem not_isAncestor_liftRight_liftLeft {l r : BinaryTreeShape α} (u : r.BranchNode)
    (v : l.BranchNode) : ¬ (liftRight l u).IsAncestor (liftLeft r v) := by simp
end BranchNode

/-- Decomposition of internal branch vertices of `.branch l r` into root, left, and right. -/
def branchNodeEquivUnitSum (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).BranchNode ≃ Unit ⊕ l.BranchNode ⊕ r.BranchNode where
  toFun
    | ⟨[], _⟩ => .inl () | ⟨false :: p, hp⟩ => .inr (.inl ⟨p, hp⟩)
    | ⟨true :: p, hp⟩ => .inr (.inr ⟨p, hp⟩)
  invFun
    | .inl () => BranchNode.root (by simp)
    | .inr (.inl v) => BranchNode.liftLeft r v | .inr (.inr v) => BranchNode.liftRight l v
  left_inv v := by rcases v with ⟨p, _⟩; cases p with | nil => rfl | cons b _ => cases b <;> rfl
  right_inv x := by rcases x with ⟨⟨⟩⟩ | v | v <;> rfl

@[simp, grind =] theorem branchNodeEquivUnitSum_symm_inl (l r : BinaryTreeShape α) :
    (branchNodeEquivUnitSum l r).symm (Sum.inl ()) = BranchNode.root (by simp) := by rfl

@[simp, grind =] theorem branchNodeEquivUnitSum_symm_inr_inl (l r : BinaryTreeShape α)
    (v : l.BranchNode) :
    (branchNodeEquivUnitSum l r).symm (Sum.inr (Sum.inl v)) = BranchNode.liftLeft r v := by rfl

@[simp, grind =] theorem branchNodeEquivUnitSum_symm_inr_inr (l r : BinaryTreeShape α)
    (v : r.BranchNode) :
    (branchNodeEquivUnitSum l r).symm (Sum.inr (Sum.inr v)) = BranchNode.liftRight l v := by rfl

/-- The number of internal branch vertices of `t` equals `t.numBranches`. -/
@[simp] theorem card_branchNode (t : BinaryTreeShape α) :
    Fintype.card t.BranchNode = t.numBranches := by
  let e : t.BranchNode ≃ { p : List Bool // p ∈ t.allBranchPaths.toFinset } :=
    ⟨fun v ↦ ⟨v.1, List.mem_toFinset.mpr ((mem_allBranchPaths_iff t v.1).mpr v.2)⟩,
     fun p ↦ ⟨p.1, (mem_allBranchPaths_iff t p.1).mp (List.mem_toFinset.mp p.2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe,
    List.toFinset_card_of_nodup t.nodup_allBranchPaths, length_allBranchPaths]

private def sumAnc {l r : BinaryTreeShape α} :
    l.BranchNode ⊕ r.BranchNode → l.BranchNode ⊕ r.BranchNode → Prop
  | .inl u, .inl v => u.IsAncestor v | .inr u, .inr v => u.IsAncestor v | _, _ => False

private noncomputable def branchStep {l₁ r₁ l₂ r₂ : BinaryTreeShape α}
    (f : l₁.BranchNode ⊕ r₁.BranchNode ≃ l₂.BranchNode ⊕ r₂.BranchNode)
    (hA : ∀ a b, sumAnc (f a) (f b) ↔ sumAnc a b)
    (hL : ∀ a, (Sum.elim BranchNode.leafLabels BranchNode.leafLabels (f a)).Perm
      (Sum.elim BranchNode.leafLabels BranchNode.leafLabels a))
    (h0 : (.branch l₂ r₂ : BinaryTreeShape α).leafLabels.Perm
      (.branch l₁ r₁ : BinaryTreeShape α).leafLabels) :
    { e : (.branch l₁ r₁ : BinaryTreeShape α).BranchNode ≃
        (.branch l₂ r₂ : BinaryTreeShape α).BranchNode //
      (∀ u v, (e u).IsAncestor (e v) ↔ u.IsAncestor v) ∧
        (∀ v, (e v).leafLabels.Perm v.leafLabels) } :=
  let e := (branchNodeEquivUnitSum l₁ r₁).trans
    ((Equiv.sumCongr (Equiv.refl Unit) f).trans (branchNodeEquivUnitSum l₂ r₂).symm)
  ⟨e, fun u v ↦ by
    obtain ⟨x, rfl⟩ := (branchNodeEquivUnitSum l₁ r₁).symm.surjective u
    obtain ⟨y, rfl⟩ := (branchNodeEquivUnitSum l₁ r₁).symm.surjective v
    have hl {l r : BinaryTreeShape α} (a b : Unit ⊕ l.BranchNode ⊕ r.BranchNode) :
        ((branchNodeEquivUnitSum l r).symm a).IsAncestor ((branchNodeEquivUnitSum l r).symm b) ↔
          match a, b with
          | .inl _, _ => True | .inr _, .inl _ => False | .inr p, .inr q => sumAnc p q := by
      rcases a with ⟨⟨⟩⟩ | (p | p) <;> rcases b with ⟨⟨⟩⟩ | (q | q) <;>
        simp [sumAnc, BranchNode.isAncestor_iff]
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]; rw [hl, hl]
    rcases x with ⟨⟨⟩⟩ | a <;> rcases y with ⟨⟨⟩⟩ | b <;> simp [hA],
  fun v ↦ by
    obtain ⟨x, rfl⟩ := (branchNodeEquivUnitSum l₁ r₁).symm.surjective v
    rcases x with ⟨⟨⟩⟩ | a
    · simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply,
        branchNodeEquivUnitSum_symm_inl, BranchNode.leafLabels_root]; exact h0
    · have h := hL a
      simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr]
      cases ha : f a <;> cases a <;> simpa [ha] using h⟩

private noncomputable def branchNodeIso :
    {t₁ t₂ : BinaryTreeShape α} → SameNonplanarTree t₁ t₂ →
      { e : t₁.BranchNode ≃ t₂.BranchNode //
        (∀ u v, (e u).IsAncestor (e v) ↔ u.IsAncestor v) ∧
          (∀ v, (e v).leafLabels.Perm v.leafLabels) }
  | .leaf _, .leaf _, _ =>
    ⟨@Equiv.equivOfIsEmpty _ _ ⟨fun v ↦ by simpa using v.2⟩ ⟨fun v ↦ by simpa using v.2⟩,
      fun u _ ↦ absurd u.2 (by simp), fun v ↦ absurd v.2 (by simp)⟩
  | .leaf _, .branch _ _, h | .branch _ _, .leaf _, h => False.elim (by cases h)
  | .branch l₁ r₁, .branch l₂ r₂, h => by
    classical by_cases hdir : SameNonplanarTree l₁ l₂ ∧ SameNonplanarTree r₁ r₂
    · let iL := branchNodeIso hdir.1; let iR := branchNodeIso hdir.2
      exact branchStep (Equiv.sumCongr iL.1 iR.1)
        (by rintro (a | a) (b | b) <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          sumAnc] <;> first | exact iL.2.1 _ _ | exact iR.2.1 _ _)
        (by rintro (a | a) <;> simp [iL.2.2, iR.2.2]) h.symm.leafLabels_perm
    · have hswap := (SameNonplanarTree.branch_iff.mp h).resolve_left hdir
      let i1 := branchNodeIso hswap.1; let i2 := branchNodeIso hswap.2
      exact branchStep ((Equiv.sumComm _ _).trans (Equiv.sumCongr i2.1 i1.1))
        (by rintro (a | a) (b | b) <;> simp only [Equiv.trans_apply, Equiv.sumComm_apply,
          Equiv.sumCongr_apply, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr, sumAnc] <;>
          first | exact i1.2.1 _ _ | exact i2.2.1 _ _)
        (by rintro (a | a) <;> simp [i1.2.2, i2.2.2]) h.symm.leafLabels_perm

/-- Nonplanar equivalence induces an explicit bijection on internal branch vertices. -/
noncomputable def SameNonplanarTree.branchNodeEquiv {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : t₁.BranchNode ≃ t₂.BranchNode := (branchNodeIso h).1

/-- `SameNonplanarTree.branchNodeEquiv` preserves and reflects ancestry. -/
theorem SameNonplanarTree.branchNodeEquiv_isAncestor_iff {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (u v : t₁.BranchNode) :
    (h.branchNodeEquiv u).IsAncestor (h.branchNodeEquiv v) ↔ u.IsAncestor v :=
  (branchNodeIso h).2.1 u v

/-- `SameNonplanarTree.branchNodeEquiv` preserves the leaf label multiset of each subtree. -/
theorem SameNonplanarTree.branchNodeEquiv_leafLabels_perm {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (v : t₁.BranchNode) :
    (h.branchNodeEquiv v).leafLabels.Perm v.leafLabels := (branchNodeIso h).2.2 v
end BranchNodes

/-! ### 2. Partial Coalescent Histories and Nonplanar Invariance -/

/-- A partial coalescent history from gene tree `G` into species tree `S`. -/
@[ext] structure PartialCoalescentHistory {α : Type*} [DecidableEq α]
    (G S : BinaryTreeShape α) : Type where
  /-- Image internal vertex in `S` of each internal branch vertex of `G`. -/
  toFun : G.BranchNode → S.BranchNode
  /-- Every leaf label below `v` in `G` appears below `toFun v` in `S`. -/
  leaves_subset : ∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (toFun v).leafLabels
  /-- Ancestral monotonicity: `v₁.IsAncestor v₂ → (toFun v₁).IsAncestor (toFun v₂)`. -/
  anc_mono : ∀ ⦃v₁ v₂ : G.BranchNode⦄, v₁.IsAncestor v₂ → (toFun v₁).IsAncestor (toFun v₂)
namespace PartialCoalescentHistory
variable {α : Type*} [DecidableEq α] {G S : BinaryTreeShape α}
/-- `FunLike` instance viewing a partial coalescent history as a function on vertices. -/
instance instFunLike : FunLike (PartialCoalescentHistory G S) G.BranchNode S.BranchNode where
  coe := PartialCoalescentHistory.toFun; coe_injective _ _ h := PartialCoalescentHistory.ext h

@[simp] theorem toFun_eq_coe (φ : PartialCoalescentHistory G S) :
    φ.toFun = (φ : G.BranchNode → S.BranchNode) := rfl

@[simp, grind =] theorem coe_mk (f : G.BranchNode → S.BranchNode)
    (hl : ∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (f v).leafLabels)
    (ha : ∀ ⦃v₁ v₂ : G.BranchNode⦄, v₁.IsAncestor v₂ → (f v₁).IsAncestor (f v₂)) :
    ⇑(PartialCoalescentHistory.mk f hl ha) = f := rfl

theorem ext_iff_apply {φ₁ φ₂ : PartialCoalescentHistory G S} :
    φ₁ = φ₂ ↔ ∀ v : G.BranchNode, φ₁ v = φ₂ v :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ PartialCoalescentHistory.ext (funext h)⟩

/-- Decidable equality on `PartialCoalescentHistory`. -/
instance instDecidableEq : DecidableEq (PartialCoalescentHistory G S) := fun φ₁ φ₂ ↦
  decidable_of_iff (φ₁.toFun = φ₂.toFun) ⟨fun h ↦ PartialCoalescentHistory.ext h, fun h ↦ h ▸ rfl⟩

/-- Constructive `Fintype` instance on `PartialCoalescentHistory`. -/
instance instFintype : Fintype (PartialCoalescentHistory G S) :=
  Fintype.ofEquiv { f : G.BranchNode → S.BranchNode //
      (∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (f v).leafLabels) ∧
        (∀ v₁ v₂ : G.BranchNode, v₁.IsAncestor v₂ → (f v₁).IsAncestor (f v₂)) }
    ⟨fun f ↦ ⟨f.1, f.2.1, fun _ _ h ↦ f.2.2 _ _ h⟩,
     fun φ ↦ ⟨φ.toFun, φ.leaves_subset, fun _ _ h ↦ φ.anc_mono h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
end PartialCoalescentHistory
private noncomputable def mapPartial {α : Type*} [DecidableEq α]
    {G₁ G₂ S₁ S₂ : BinaryTreeShape α} (eG : G₂.BranchNode ≃ G₁.BranchNode)
    (eS : S₁.BranchNode ≃ S₂.BranchNode)
    (hGa : ∀ u v : G₂.BranchNode, (eG u).IsAncestor (eG v) ↔ u.IsAncestor v)
    (hGl : ∀ v : G₂.BranchNode, v.leafLabels.Perm (eG v).leafLabels)
    (hSa : ∀ u v : S₁.BranchNode, (eS u).IsAncestor (eS v) ↔ u.IsAncestor v)
    (hSl : ∀ v : S₁.BranchNode, (eS v).leafLabels.Perm v.leafLabels)
    (φ : PartialCoalescentHistory G₁ S₁) : PartialCoalescentHistory G₂ S₂ :=
  ⟨fun v ↦ eS (φ (eG v)),
   fun v a ha ↦ (hSl _).symm.subset (φ.leaves_subset _ a ((hGl v).subset ha)),
   fun _ _ hv ↦ (hSa _ _).mpr (φ.anc_mono ((hGa _ _).mpr hv))⟩

/-- Nonplanar equivalence of trees induces a bijection on partial coalescent histories. -/
noncomputable def SameNonplanarTree.partialCoalescentHistoryEquiv {α : Type*} [DecidableEq α]
    {G₁ G₂ S₁ S₂ : BinaryTreeShape α} (hG : SameNonplanarTree G₁ G₂)
    (hS : SameNonplanarTree S₁ S₂) :
    PartialCoalescentHistory G₁ S₁ ≃ PartialCoalescentHistory G₂ S₂ where
  toFun := mapPartial hG.branchNodeEquiv.symm hS.branchNodeEquiv
    (fun u v ↦ by simpa using (hG.branchNodeEquiv_isAncestor_iff
      (hG.branchNodeEquiv.symm u) (hG.branchNodeEquiv.symm v)).symm)
    (fun v ↦ by simpa using hG.branchNodeEquiv_leafLabels_perm (hG.branchNodeEquiv.symm v))
    hS.branchNodeEquiv_isAncestor_iff hS.branchNodeEquiv_leafLabels_perm
  invFun := mapPartial hG.branchNodeEquiv hS.branchNodeEquiv.symm
    hG.branchNodeEquiv_isAncestor_iff (fun v ↦ (hG.branchNodeEquiv_leafLabels_perm v).symm)
    (fun u v ↦ by simpa using (hS.branchNodeEquiv_isAncestor_iff
      (hS.branchNodeEquiv.symm u) (hS.branchNodeEquiv.symm v)).symm)
    (fun v ↦ by simpa using (hS.branchNodeEquiv_leafLabels_perm (hS.branchNodeEquiv.symm v)).symm)
  left_inv φ := by ext v; simp [mapPartial]
  right_inv ψ := by ext v; simp [mapPartial]

/-- Partial coalescent history counts are invariant under nonplanar equivalence. -/
theorem SameNonplanarTree.card_partialCoalescentHistory_eq {α : Type*} [DecidableEq α]
    {G₁ G₂ S₁ S₂ : BinaryTreeShape α} (hG : SameNonplanarTree G₁ G₂)
    (hS : SameNonplanarTree S₁ S₂) :
    Fintype.card (PartialCoalescentHistory G₁ S₁) =
      Fintype.card (PartialCoalescentHistory G₂ S₂) :=
  Fintype.card_congr (hG.partialCoalescentHistoryEquiv hS)

/-! ### 3. r-Extended and m-Rooted Coalescent Histories -/

/-- The edge space of an `r`-extended species tree `S`: non-root internal edges
`{ e : S.BranchNode // e.1 ≠ [] }` or root-branch components `0, ..., r - 1`. -/
@[expose] def ExtendedEdge {α : Type*} (S : BinaryTreeShape α) (r : ℕ) : Type :=
  { e : S.BranchNode // e.1 ≠ [] } ⊕ Fin r
namespace ExtendedEdge
variable {α : Type*} {S : BinaryTreeShape α} {r : ℕ}
/-- Decidable equality on `ExtendedEdge`. -/
instance instDecidableEq : DecidableEq (ExtendedEdge S r) :=
  inferInstanceAs (DecidableEq ({ e : S.BranchNode // e.1 ≠ [] } ⊕ Fin r))

/-- Constructive `Fintype` instance on `ExtendedEdge`. -/
instance instFintype : Fintype (ExtendedEdge S r) :=
  inferInstanceAs (Fintype ({ e : S.BranchNode // e.1 ≠ [] } ⊕ Fin r))

/-- Ancestry relation on `ExtendedEdge S r`. -/
def IsAncestor : ExtendedEdge S r → ExtendedEdge S r → Prop
  | .inl e₁, .inl e₂ => e₁.1.IsAncestor e₂.1 | .inl _, .inr _ => False
  | .inr _, .inl _ => True | .inr j₁, .inr j₂ => j₂ ≤ j₁

theorem isAncestor_def (x y : ExtendedEdge S r) :
    x.IsAncestor y = match x, y with
      | .inl e₁, .inl e₂ => e₁.1.IsAncestor e₂.1 | .inl _, .inr _ => False
      | .inr _, .inl _ => True | .inr j₁, .inr j₂ => j₂ ≤ j₁ := by cases x <;> cases y <;> rfl

@[simp, grind =] theorem isAncestor_inl_inl (e₁ e₂ : { e : S.BranchNode // e.1 ≠ [] }) :
    IsAncestor (S := S) (r := r) (.inl e₁) (.inl e₂) ↔ e₁.1.1 <+: e₂.1.1 := Iff.rfl

@[simp, grind =] theorem isAncestor_inl_inr (e : { e : S.BranchNode // e.1 ≠ [] }) (j : Fin r) :
    IsAncestor (S := S) (r := r) (.inl e) (.inr j) ↔ False := Iff.rfl

@[simp, grind =] theorem isAncestor_inr_inl (j : Fin r) (e : { e : S.BranchNode // e.1 ≠ [] }) :
    IsAncestor (S := S) (r := r) (.inr j) (.inl e) ↔ True := Iff.rfl

@[simp, grind =] theorem isAncestor_inr_inr (j₁ j₂ : Fin r) :
    IsAncestor (S := S) (r := r) (.inr j₁) (.inr j₂) ↔ j₂ ≤ j₁ := Iff.rfl

/-- Decidability of ancestry on `ExtendedEdge`. -/
instance instDecidableIsAncestor (x y : ExtendedEdge S r) : Decidable (x.IsAncestor y) :=
  match x, y with
  | .inl e₁, .inl e₂ => decidable_of_iff (e₁.1.1 <+: e₂.1.1) (isAncestor_inl_inl e₁ e₂).symm
  | .inl e, .inr j => decidable_of_iff False (isAncestor_inl_inr e j).symm
  | .inr j, .inl e => decidable_of_iff True (isAncestor_inr_inl j e).symm
  | .inr j₁, .inr j₂ => decidable_of_iff (j₂ ≤ j₁) (isAncestor_inr_inr j₁ j₂).symm

theorem isAncestor_refl (x : ExtendedEdge S r) : x.IsAncestor x := by cases x <;> simp

theorem isAncestor_trans {x y z : ExtendedEdge S r}
    (h₁ : x.IsAncestor y) (h₂ : y.IsAncestor z) : x.IsAncestor z := by
  cases x <;> cases y <;> cases z <;> first
    | exact False.elim h₁ | exact False.elim h₂ | exact trivial
    | exact BranchNode.isAncestor_trans h₁ h₂ | exact le_trans h₂ h₁

theorem isAncestor_antisymm {x y : ExtendedEdge S r}
    (h₁ : x.IsAncestor y) (h₂ : y.IsAncestor x) : x = y := by
  cases x <;> cases y <;> first
    | exact False.elim h₁ | exact False.elim h₂
    | exact congrArg Sum.inl (Subtype.ext (BranchNode.isAncestor_antisymm h₁ h₂))
    | exact congrArg Sum.inr (le_antisymm h₂ h₁)

/-- Descendant leaf labels beneath an edge in `ExtendedEdge S r`. -/
def leafLabels : ExtendedEdge S r → List α
  | .inl e => e.1.leafLabels | .inr _ => S.leafLabels

theorem leafLabels_def (x : ExtendedEdge S r) :
    x.leafLabels = match x with | .inl e => e.1.leafLabels | .inr _ => S.leafLabels := by
  cases x <;> rfl

@[simp, grind =] theorem leafLabels_inl (e : { e : S.BranchNode // e.1 ≠ [] }) :
    leafLabels (S := S) (r := r) (.inl e) = e.1.leafLabels := by rfl

@[simp, grind =] theorem leafLabels_inr (j : Fin r) :
    leafLabels (S := S) (r := r) (.inr j) = S.leafLabels := by rfl

theorem leafLabels_subset_of_isAncestor {x y : ExtendedEdge S r} (h : x.IsAncestor y) :
    y.leafLabels ⊆ x.leafLabels := by
  cases x <;> cases y <;> first
    | exact False.elim h | exact BranchNode.leafLabels_subset_of_isAncestor h
    | exact BranchNode.leafLabels_subset _ | exact List.Subset.refl _
end ExtendedEdge

/-- An `r`-extended coalescent history from gene tree `G` into species tree `S`. -/
@[ext] structure ExtendedCoalescentHistory {α : Type*} [DecidableEq α]
    (G S : BinaryTreeShape α) (r : ℕ) : Type where
  /-- Edge in `ExtendedEdge S r` assigned to each internal branch vertex of `G`. -/
  toFun : G.BranchNode → ExtendedEdge S r
  /-- Leaf-label containment condition. -/
  leaves_subset : ∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (toFun v).leafLabels
  /-- Ancestral monotonicity condition. -/
  anc_mono : ∀ ⦃v₁ v₂ : G.BranchNode⦄, v₁.IsAncestor v₂ → (toFun v₁).IsAncestor (toFun v₂)
namespace ExtendedCoalescentHistory
variable {α : Type*} [DecidableEq α] {G S : BinaryTreeShape α} {r : ℕ}
/-- `FunLike` instance viewing an `r`-extended history as a function on internal vertices. -/
instance instFunLike :
    FunLike (ExtendedCoalescentHistory G S r) G.BranchNode (ExtendedEdge S r) where
  coe := ExtendedCoalescentHistory.toFun; coe_injective _ _ h := ExtendedCoalescentHistory.ext h

@[simp] theorem toFun_eq_coe (φ : ExtendedCoalescentHistory G S r) :
    φ.toFun = (φ : G.BranchNode → ExtendedEdge S r) := rfl

@[simp, grind =] theorem coe_mk (f : G.BranchNode → ExtendedEdge S r)
    (hl : ∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (f v).leafLabels)
    (ha : ∀ ⦃v₁ v₂ : G.BranchNode⦄, v₁.IsAncestor v₂ → (f v₁).IsAncestor (f v₂)) :
    ⇑(ExtendedCoalescentHistory.mk f hl ha) = f := rfl

theorem ext_iff_apply {φ₁ φ₂ : ExtendedCoalescentHistory G S r} :
    φ₁ = φ₂ ↔ ∀ v : G.BranchNode, φ₁ v = φ₂ v :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ExtendedCoalescentHistory.ext (funext h)⟩

/-- Decidable equality on `ExtendedCoalescentHistory`. -/
instance instDecidableEq : DecidableEq (ExtendedCoalescentHistory G S r) := fun φ₁ φ₂ ↦
  decidable_of_iff (φ₁.toFun = φ₂.toFun)
    ⟨fun h ↦ ExtendedCoalescentHistory.ext h, fun h ↦ h ▸ rfl⟩

/-- Constructive `Fintype` instance on `ExtendedCoalescentHistory`. -/
instance instFintype : Fintype (ExtendedCoalescentHistory G S r) :=
  Fintype.ofEquiv { f : G.BranchNode → ExtendedEdge S r //
      (∀ v : G.BranchNode, ∀ a ∈ v.leafLabels, a ∈ (f v).leafLabels) ∧
        (∀ v₁ v₂ : G.BranchNode, v₁.IsAncestor v₂ → (f v₁).IsAncestor (f v₂)) }
    ⟨fun f ↦ ⟨f.1, f.2.1, fun _ _ h ↦ f.2.2 _ _ h⟩,
     fun φ ↦ ⟨φ.toFun, φ.leaves_subset, fun _ _ h ↦ φ.anc_mono h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
end ExtendedCoalescentHistory

/-- For `r = 1` and `0 < S.numBranches`, `1`-extended coalescent histories correspond bijectively
to partial coalescent histories. -/
def extendedCoalescentHistoryOneEquiv {α : Type*} [DecidableEq α] {G S : BinaryTreeShape α}
    (hS : 0 < S.numBranches) : ExtendedCoalescentHistory G S 1 ≃ PartialCoalescentHistory G S :=
  let e : ExtendedEdge S 1 ≃ S.BranchNode :=
    { toFun := fun | .inl x => x.1 | .inr _ => BranchNode.root hS
      invFun := fun w ↦ if hw : w.1 = [] then .inr 0 else .inl ⟨w, hw⟩
      left_inv := fun
        | .inl x => (by dsimp; simp [x.2]; rfl) | .inr j => by rw [Fin.eq_zero j]; rfl
      right_inv := fun w ↦ by
        by_cases hw : w.1 = [] <;> simp only [hw, ↓reduceDIte]; exact BranchNode.ext hw.symm }
  have hl (x : ExtendedEdge S 1) : (e x).leafLabels = x.leafLabels := by cases x <;> simp [e]
  have ha (x y : ExtendedEdge S 1) : (e x).IsAncestor (e y) ↔ x.IsAncestor y := by
    rcases x with x₁ | j₁ <;> rcases y with x₂ | j₂ <;>
      first | (simp [e]; done) | simpa [e, BranchNode.isAncestor_iff] using x₁.2
  { toFun := fun φ ↦ ⟨fun v ↦ e (φ v), fun v a ha' ↦ (hl _).symm ▸ φ.leaves_subset v a ha',
      fun _ _ hv ↦ (ha _ _).mpr (φ.anc_mono hv)⟩
    invFun := fun ψ ↦ ⟨fun v ↦ e.symm (ψ v),
      fun v a ha' ↦ by rw [← hl, Equiv.apply_symm_apply]; exact ψ.leaves_subset v a ha',
      fun _ _ hv ↦ by
        rw [← ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ψ.anc_mono hv⟩
    left_inv := fun φ ↦ by ext v; simp
    right_inv := fun ψ ↦ by ext v; simp }

/-- When `S = .branch sl sr` has distinct leaf labels and `G` contains a leaf from both `sl` and
`sr`, no `0`-extended coalescent history from `G` into `S` exists. -/
theorem isEmpty_extendedCoalescentHistory_zero {α : Type*} [DecidableEq α]
    {G S sl sr : BinaryTreeShape α} (hG : 0 < G.numBranches) (hS : S.leafLabels.Nodup)
    (heq : S = .branch sl sr) (ha : ∃ a ∈ sl.leafLabels, a ∈ G.leafLabels)
    (hb : ∃ b ∈ sr.leafLabels, b ∈ G.leafLabels) : IsEmpty (ExtendedCoalescentHistory G S 0) := by
  subst heq; rw [leafLabels_branch, List.nodup_append] at hS
  rcases hS with ⟨_, _, hdisj⟩; rcases ha with ⟨a, ha, haG⟩; rcases hb with ⟨b, hb, hbG⟩
  refine ⟨fun φ ↦ ?_⟩
  rcases hroot : φ (BranchNode.root hG) with ⟨⟨p, hp⟩, hne⟩ | j
  · have hmem {x} (hx : x ∈ G.leafLabels) : x ∈ (φ (BranchNode.root hG)).leafLabels :=
      φ.leaves_subset (BranchNode.root hG) x (by simpa using hx)
    rw [hroot, ExtendedEdge.leafLabels_inl] at hmem
    cases p with
    | nil => exact hne rfl
    | cons dir q =>
      cases dir
      · exact hdisj b (BranchNode.leafLabels_subset (t := sl) ⟨q, hp⟩ (hmem hbG)) b hb rfl
      · exact hdisj a ha a (BranchNode.leafLabels_subset (t := sr) ⟨q, hp⟩ (hmem haG)) rfl
  · exact Fin.elim0 j

/-- If `S` has distinct leaf labels and every leaf of `S` occurs in `G`, then
`ExtendedCoalescentHistory G S 0` is empty. -/
theorem isEmpty_extendedCoalescentHistory_zero_of_subset {α : Type*} [DecidableEq α]
    {G S : BinaryTreeShape α} (hG : 0 < G.numBranches) (hS : 0 < S.numBranches)
    (hnd : S.leafLabels.Nodup) (hsub : ∀ a ∈ S.leafLabels, a ∈ G.leafLabels) :
    IsEmpty (ExtendedCoalescentHistory G S 0) := by
  cases heq : S with | leaf _ => rw [heq, numBranches_leaf] at hS; omega | branch sl sr =>
  rw [heq] at hnd hsub
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil sl.leafLabels (leafLabels_ne_nil sl)
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil sr.leafLabels (leafLabels_ne_nil sr)
  exact isEmpty_extendedCoalescentHistory_zero hG hnd rfl
    ⟨a, ha, hsub a (by simp [ha])⟩ ⟨b, hb, hsub b (by simp [hb])⟩

/-- An `m`-rooted coalescent history inside an `r`-extended species tree (`1 ≤ m ≤ r`). -/
@[ext] structure RootedCoalescentHistory {α : Type*} [DecidableEq α]
    (G S : BinaryTreeShape α) (r m : ℕ) : Type where
  /-- Underlying `r`-extended coalescent history. -/
  toHistory : ExtendedCoalescentHistory G S r
  /-- Validity bounds `1 ≤ m ≤ r` on the root component index. -/
  bounds : 1 ≤ m ∧ m ≤ r
  /-- The root branch vertex of `G` maps to component `m - 1`. -/
  root_eq : ∀ hG : 0 < G.numBranches,
    toHistory (BranchNode.root hG) =
      Sum.inr ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt bounds.1 Nat.zero_lt_one) bounds.2⟩
namespace RootedCoalescentHistory
variable {α : Type*} [DecidableEq α] {G S : BinaryTreeShape α} {r m : ℕ}
/-- `FunLike` instance viewing an `m`-rooted history as a function on internal vertices. -/
instance instFunLike :
    FunLike (RootedCoalescentHistory G S r m) G.BranchNode (ExtendedEdge S r) where
  coe φ := ⇑φ.toHistory
  coe_injective _ _ h := RootedCoalescentHistory.ext (DFunLike.coe_injective h)

@[simp] theorem toHistory_coe (φ : RootedCoalescentHistory G S r m) :
    (φ.toHistory : G.BranchNode → ExtendedEdge S r) = φ := by rfl

@[simp, grind =] theorem coe_mk (h : ExtendedCoalescentHistory G S r) (hb : 1 ≤ m ∧ m ≤ r)
    (hr : ∀ hG : 0 < G.numBranches, h (BranchNode.root hG) =
      Sum.inr ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hb.1 Nat.zero_lt_one) hb.2⟩) :
    ⇑(RootedCoalescentHistory.mk h hb hr) = h := by rfl

/-- Decidable equality on `RootedCoalescentHistory`. -/
instance instDecidableEq : DecidableEq (RootedCoalescentHistory G S r m) := fun φ₁ φ₂ ↦
  decidable_of_iff (φ₁.toHistory = φ₂.toHistory)
    ⟨fun h ↦ RootedCoalescentHistory.ext h, fun h ↦ h ▸ rfl⟩

/-- Constructive `Fintype` instance on `RootedCoalescentHistory`. -/
instance instFintype : Fintype (RootedCoalescentHistory G S r m) := by
  by_cases hm : 1 ≤ m ∧ m ≤ r
  · by_cases hG : 0 < G.numBranches
    · have : DecidablePred (fun h : ExtendedCoalescentHistory G S r ↦
          h (BranchNode.root hG) =
            .inr ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hm.1 Nat.zero_lt_one) hm.2⟩) :=
        fun h ↦ ExtendedEdge.instDecidableEq (h (BranchNode.root hG)) _
      exact Fintype.ofEquiv { h : ExtendedCoalescentHistory G S r // h (BranchNode.root hG) =
          .inr ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hm.1 Nat.zero_lt_one) hm.2⟩ }
        ⟨fun h ↦ ⟨h.1, hm, fun _ ↦ h.2⟩, fun φ ↦ ⟨φ.toHistory, φ.root_eq hG⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact Fintype.ofEquiv (ExtendedCoalescentHistory G S r)
        ⟨fun h ↦ ⟨h, hm, fun hG' ↦ absurd hG' hG⟩, fun φ ↦ φ.toHistory, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact @Fintype.ofIsEmpty _ ⟨fun φ ↦ hm φ.bounds⟩
end RootedCoalescentHistory

section
variable {α : Type*} {G S : BinaryTreeShape α} {a b : ℕ}
private def castEdge (hab : a ≤ b) : ExtendedEdge S a → ExtendedEdge S b
  | .inl e => .inl e | .inr j => .inr ⟨j.1, lt_of_lt_of_le j.2 hab⟩

private def restrictEdge : (x : ExtendedEdge S b) →
    (∀ j : Fin b, x = .inr j → j.1 < a) → ExtendedEdge S a
  | .inl e, _ => .inl e | .inr j, h => .inr ⟨j.1, h j rfl⟩

private theorem restrictEdge_leaves (x : ExtendedEdge S b) (hx : ∀ j, x = .inr j → j.1 < a) :
    (restrictEdge x hx).leafLabels = x.leafLabels := by cases x <;> rfl

private theorem restrictEdge_anc (x y : ExtendedEdge S b)
    (hx : ∀ j, x = .inr j → j.1 < a) (hy : ∀ j, y = .inr j → j.1 < a) :
    (restrictEdge x hx).IsAncestor (restrictEdge y hy) ↔ x.IsAncestor y := by
  cases x <;> cases y <;> exact Iff.rfl

private theorem restrictEdge_castEdge (hab : a ≤ b) (x : ExtendedEdge S a) (hx) :
    restrictEdge (castEdge hab x) hx = x := by cases x <;> rfl

private theorem castEdge_restrictEdge (hab : a ≤ b) (x : ExtendedEdge S b) (hx) :
    castEdge hab (restrictEdge x hx) = x := by cases x <;> rfl

private theorem restrictEdge_eq_inr {x : ExtendedEdge S b} (hx : ∀ j, x = .inr j → j.1 < a)
    {j : Fin b} (heq : x = .inr j) (hj : j.1 < a) :
    restrictEdge x hx = .inr ⟨j.1, hj⟩ := by subst heq; rfl

private def liftExtHistory [DecidableEq α] (hab : a ≤ b) (φ : ExtendedCoalescentHistory G S a) :
    ExtendedCoalescentHistory G S b where
  toFun v := castEdge hab (φ v)
  leaves_subset v _ ha := by
    have hs := φ.leaves_subset v _ ha; cases hv : φ v <;> simpa [castEdge, hv] using hs
  anc_mono v₁ v₂ hv := by
    have hanc := φ.anc_mono hv; cases h₁ : φ v₁ <;> cases h₂ : φ v₂ <;> simp_all [castEdge]

private def restrictExtHistory [DecidableEq α] (φ : ExtendedCoalescentHistory G S b)
    (hbd : ∀ v j, φ v = .inr j → j.1 < a) : ExtendedCoalescentHistory G S a where
  toFun v := restrictEdge (φ v) (hbd v)
  leaves_subset v _ hx := by rw [restrictEdge_leaves]; exact φ.leaves_subset v _ hx
  anc_mono _ _ hv := (restrictEdge_anc _ _ _ _).mpr (φ.anc_mono hv)

private theorem ext_root_bound [DecidableEq α] {r : ℕ} (hG : 0 < G.numBranches)
    (φ : ExtendedCoalescentHistory G S r) {j₀ : Fin r} (hr : φ (BranchNode.root hG) = .inr j₀)
    {v : G.BranchNode} {j : Fin r} (hv : φ v = .inr j) : j.1 ≤ j₀.1 := by
  simpa [hr, hv] using φ.anc_mono (BranchNode.root_isAncestor hG v)
end

private noncomputable def extendedCoalescentHistoryEquivSum {α : Type*} [DecidableEq α]
    {G S : BinaryTreeShape α} (hG : 0 < G.numBranches) {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    ExtendedCoalescentHistory G S m ≃
      RootedCoalescentHistory G S r m ⊕ ExtendedCoalescentHistory G S (m - 1) where
  toFun φ := by
    classical
    exact if htop : φ (BranchNode.root hG) = .inr ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩ then
      .inl ⟨liftExtHistory hmr φ, ⟨hm1, hmr⟩, fun _ ↦ by
        change castEdge hmr (φ (BranchNode.root hG)) = _; rw [htop]; rfl⟩
    else .inr (restrictExtHistory φ fun v j hv ↦ by
      rcases hroot : φ (BranchNode.root hG) with _ | j₀
      · have := φ.anc_mono (BranchNode.root_isAncestor hG v); simp [hroot, hv] at this
      · have := ext_root_bound hG φ hroot hv
        have : j₀.1 ≠ m - 1 := fun heq ↦ htop (hroot.trans (congrArg Sum.inr (Fin.ext heq)))
        omega)
  invFun
    | .inl ψ => restrictExtHistory ψ.toHistory fun v j hv ↦ by
      have := ext_root_bound hG ψ.toHistory (ψ.root_eq hG) hv; dsimp at this; omega
    | .inr ψ => liftExtHistory (Nat.sub_le m 1) ψ
  left_inv φ := by
    classical dsimp only; split_ifs <;> ext v
    · exact restrictEdge_castEdge hmr (φ v) _
    · exact castEdge_restrictEdge (Nat.sub_le m 1) (φ v) _
  right_inv x := by
    classical rcases x with ψ | ψ <;> dsimp only <;> split_ifs with htop
    · exact congrArg Sum.inl (by ext v; exact castEdge_restrictEdge hmr (ψ.toHistory v) _)
    · exact absurd (restrictEdge_eq_inr _ (ψ.root_eq hG) (Nat.sub_lt hm1 Nat.zero_lt_one)) htop
    · exfalso; simp only [liftExtHistory, ExtendedCoalescentHistory.coe_mk] at htop
      cases hroot : ψ (BranchNode.root hG) with
      | inl _ => simp [castEdge, hroot] at htop
      | inr j =>
        simp only [castEdge, hroot] at htop
        have : j.1 = m - 1 := congrArg Fin.val (Sum.inr.inj htop); have := j.2; omega
    · exact congrArg Sum.inr (by ext v; exact restrictEdge_castEdge (Nat.sub_le m 1) (ψ v) _)

/-- Additive Rosenberg decomposition for `0 < G.numBranches` and `1 ≤ m ≤ r`. -/
theorem card_rootedCoalescentHistory_add_card_extended {α : Type*} [DecidableEq α]
    {G S : BinaryTreeShape α} (hG : 0 < G.numBranches) {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    Fintype.card (RootedCoalescentHistory G S r m) +
        Fintype.card (ExtendedCoalescentHistory G S (m - 1)) =
      Fintype.card (ExtendedCoalescentHistory G S m) := by
  rw [← Fintype.card_sum, Fintype.card_congr (extendedCoalescentHistoryEquivSum hG hm1 hmr)]

/-- Rosenberg difference formula: `|RCH(G, S, r, m)| = |ECH(G, S, m)| - |ECH(G, S, m - 1)|`. -/
theorem card_rootedCoalescentHistory_eq_sub {α : Type*} [DecidableEq α]
    {G S : BinaryTreeShape α} (hG : 0 < G.numBranches) {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    Fintype.card (RootedCoalescentHistory G S r m) =
      Fintype.card (ExtendedCoalescentHistory G S m) -
        Fintype.card (ExtendedCoalescentHistory G S (m - 1)) := by
  have := card_rootedCoalescentHistory_add_card_extended (S := S) hG hm1 hmr; omega

/-- Base case `m = 1` of the Rosenberg formula. -/
theorem card_rootedCoalescentHistory_one {α : Type*} [DecidableEq α]
    {G S : BinaryTreeShape α} (hG : 0 < G.numBranches) (hS : 0 < S.numBranches)
    {r : ℕ} (hr : 1 ≤ r) (hnd : S.leafLabels.Nodup)
    (hsub : ∀ a ∈ S.leafLabels, a ∈ G.leafLabels) :
    Fintype.card (RootedCoalescentHistory G S r 1) =
      Fintype.card (PartialCoalescentHistory G S) := by
  have hemp : IsEmpty (ExtendedCoalescentHistory G S 0) :=
    isEmpty_extendedCoalescentHistory_zero_of_subset hG hS hnd hsub
  have hemp0 : Fintype.card (ExtendedCoalescentHistory G S 0) = 0 := Fintype.card_eq_zero
  have hsub1 := card_rootedCoalescentHistory_eq_sub (S := S) hG (r := r) (m := 1) le_rfl hr
  rw [Nat.sub_self, hemp0, Nat.sub_zero] at hsub1
  rw [hsub1, Fintype.card_congr (extendedCoalescentHistoryOneEquiv hS)]

/-! ### 4. Caterpillar Trees and Degnan (2005) Enumeration -/

/-- A binary tree shape is a caterpillar when every internal branch vertex is an ancestor of a
single deepest internal branch vertex `c`. -/
def IsCaterpillar {α : Type*} (t : BinaryTreeShape α) : Prop :=
  ∃ c : t.BranchNode, ∀ u : t.BranchNode, u.IsAncestor c

theorem isCaterpillar_def {α : Type*} (t : BinaryTreeShape α) :
    t.IsCaterpillar ↔ ∃ c : t.BranchNode, ∀ u : t.BranchNode, u.IsAncestor c := Iff.rfl

@[simp, grind =] theorem isCaterpillar_iff {α : Type*} (t : BinaryTreeShape α) :
    t.IsCaterpillar ↔ ∃ c : t.BranchNode, ∀ u : t.BranchNode, u.1 <+: c.1 := Iff.rfl

/-- Every caterpillar tree has at least one internal branch vertex. -/
theorem IsCaterpillar.numBranches_pos {α : Type*} {t : BinaryTreeShape α} (h : t.IsCaterpillar) :
    0 < t.numBranches := by
  rcases h with ⟨c, _⟩; cases t with | leaf _ => exact absurd c.2 (by simp) | branch _ _ => simp

/-- Nonplanar equivalence preserves the caterpillar property. -/
theorem SameNonplanarTree.isCaterpillar_iff {α : Type*} {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : t₁.IsCaterpillar ↔ t₂.IsCaterpillar := by
  constructor <;> rintro ⟨c, hc⟩
  · exact ⟨h.branchNodeEquiv c, fun u ↦ by
      have := hc (h.branchNodeEquiv.symm u)
      rwa [← h.branchNodeEquiv_isAncestor_iff, Equiv.apply_symm_apply] at this⟩
  · exact ⟨h.branchNodeEquiv.symm c, fun u ↦ by
      have := hc (h.branchNodeEquiv u)
      rwa [← h.branchNodeEquiv_isAncestor_iff, Equiv.apply_symm_apply]⟩

private theorem cherries_nonempty_of_pos {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (ht : 0 < t.numBranches) : t.cherries.Nonempty := by
  induction t with | leaf _ => simp at ht | branch l r ihl ihr =>
  cases l <;> cases r
  · simp
  · rw [cherries_branch_of_not_leaves (by rintro ⟨_, _, _, ⟨⟩⟩)]
    exact (ihr (by simp)).mono Finset.subset_union_right
  all_goals rw [cherries_branch_of_not_leaves (by rintro ⟨_, _, ⟨⟩, _⟩)]
  all_goals exact (ihl (by simp)).mono Finset.subset_union_left

private theorem nonempty_of_mem_cherries {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} {c : Finset α} (hc : c ∈ t.cherries) : c.Nonempty := by
  induction t with | leaf _ => simp at hc | branch l r ihl ihr =>
  by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
  · rcases hch with ⟨a, b, rfl, rfl⟩; simp only [cherries_cherry, Finset.mem_singleton] at hc
    subst hc; exact ⟨a, by simp⟩
  · rw [cherries_branch_of_not_leaves hch, Finset.mem_union] at hc; exact hc.elim ihl ihr

private theorem isCaterpillar_branch_leaf_right {α : Type*} {ll lr : BinaryTreeShape α} (b : α) :
    (.branch (.branch ll lr) (.leaf b) : BinaryTreeShape α).IsCaterpillar ↔
      (.branch ll lr : BinaryTreeShape α).IsCaterpillar := by
  constructor <;> rintro ⟨c, hc⟩
  · rcases (branchNodeEquivUnitSum (.branch ll lr) (.leaf b)).symm.surjective c with
      ⟨⟨⟨⟩⟩ | c' | u₁, rfl⟩
    · have := hc (BranchNode.liftLeft (.leaf b) (BranchNode.root (by simp)))
      simp [BranchNode.isAncestor_iff] at this
    · exact ⟨c', fun u ↦ (BranchNode.isAncestor_liftLeft_iff (.leaf b) u c').mp (hc _)⟩
    · exact False.elim (by simpa using u₁.2)
  · refine ⟨BranchNode.liftLeft (.leaf b) c, fun u ↦ ?_⟩
    rcases (branchNodeEquivUnitSum (.branch ll lr) (.leaf b)).symm.surjective u with
      ⟨⟨⟨⟩⟩ | u' | u₁, rfl⟩
    · exact BranchNode.root_isAncestor (by simp) _
    · exact (BranchNode.isAncestor_liftLeft_iff (.leaf b) u' c).mpr (hc u')
    · exact False.elim (by simpa using u₁.2)

private theorem isCaterpillar_branch_leaf_left {α : Type*} (a : α) {rl rr : BinaryTreeShape α} :
    (.branch (.leaf a) (.branch rl rr) : BinaryTreeShape α).IsCaterpillar ↔
      (.branch rl rr : BinaryTreeShape α).IsCaterpillar :=
  (SameNonplanarTree.branch_swap_self (.leaf a) (.branch rl rr)).isCaterpillar_iff.trans
    (isCaterpillar_branch_leaf_right a)

private theorem not_isCaterpillar_branch_branch {α : Type*} (l₁ l₂ r₁ r₂ : BinaryTreeShape α) :
    ¬ (.branch (.branch l₁ l₂) (.branch r₁ r₂) : BinaryTreeShape α).IsCaterpillar := by
  rintro ⟨c, hc⟩
  have h1 := hc (BranchNode.liftLeft (.branch r₁ r₂) (BranchNode.root (by simp)))
  have h2 := hc (BranchNode.liftRight (.branch l₁ l₂) (BranchNode.root (by simp)))
  rw [BranchNode.isAncestor_iff] at h1 h2
  rcases hcp : c.1 with _ | ⟨b, _⟩
  · simp [hcp] at h1
  · cases b <;> simp_all

/-- For a duplicate-free binary tree with at least one branch, being a caterpillar is equivalent
to having exactly one cherry. -/
theorem isCaterpillar_iff_card_cherries_eq_one {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (ht : 0 < t.numBranches) :
    t.IsCaterpillar ↔ t.cherries.card = 1 := by
  induction t with | leaf _ => simp at ht | branch l r ihl ihr =>
  rw [leafLabels_branch, List.nodup_append] at hd; rcases hd with ⟨hdl, hdr, hdisj⟩
  cases l with
  | leaf a => cases r with
    | leaf b =>
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨BranchNode.root (by simp), fun ⟨p, hp⟩ ↦ ?_⟩⟩
      cases p with
      | nil => exact BranchNode.isAncestor_refl _ | cons b _ => cases b <;> simp at hp
    | branch rl rr =>
      rw [isCaterpillar_branch_leaf_left, cherries_branch_of_not_leaves (by rintro ⟨_, _, _, ⟨⟩⟩)]
      simp only [cherries_leaf, Finset.empty_union]; exact ihr hdr (by simp)
  | branch ll lr => cases r with
    | leaf b =>
      rw [isCaterpillar_branch_leaf_right,
        cherries_branch_of_not_leaves (by rintro ⟨_, _, ⟨⟩, _⟩)]
      simp only [cherries_leaf, Finset.union_empty]; exact ihl hdl (by simp)
    | branch rl rr =>
      refine ⟨fun h ↦ absurd h (not_isCaterpillar_branch_branch ll lr rl rr), fun h ↦ ?_⟩
      have hdisj_ch : Disjoint (BinaryTreeShape.branch ll lr).cherries
          (BinaryTreeShape.branch rl rr).cherries := Finset.disjoint_left.mpr fun c hcl hcr ↦ by
        obtain ⟨x, hx⟩ := nonempty_of_mem_cherries hcl
        exact hdisj x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries hcl hx))
          x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries hcr hx)) rfl
      rw [cherries_branch_of_not_leaves (by rintro ⟨_, _, ⟨⟩, _⟩),
        Finset.card_union_of_disjoint hdisj_ch] at h
      have := Finset.card_pos.mpr (cherries_nonempty_of_pos (t := .branch ll lr) (by simp))
      have := Finset.card_pos.mpr (cherries_nonempty_of_pos (t := .branch rl rr) (by simp))
      omega

/-- Polymorphic left-branching caterpillar tree shape on leaf labels `a :: xs`. -/
def caterpillarOf {α : Type*} (a : α) (xs : List α) : BinaryTreeShape α :=
  xs.foldl (fun t b ↦ .branch t (.leaf b)) (.leaf a)

theorem caterpillarOf_def {α : Type*} (a : α) (xs : List α) :
    caterpillarOf a xs = xs.foldl (fun t b ↦ .branch t (.leaf b)) (.leaf a) := by rfl

@[simp, grind =] theorem caterpillarOf_nil {α : Type*} (a : α) :
    caterpillarOf a [] = .leaf a := by rfl

@[simp, grind =] theorem caterpillarOf_concat {α : Type*} (a : α) (xs : List α) (b : α) :
    caterpillarOf a (xs ++ [b]) = .branch (caterpillarOf a xs) (.leaf b) := by
  simp [caterpillarOf]

@[simp, grind =] theorem leafLabels_caterpillarOf {α : Type*} (a : α) (xs : List α) :
    (caterpillarOf a xs).leafLabels = a :: xs := by
  induction xs using List.reverseRecOn with
  | nil => simp | append_singleton _ _ ih => rw [caterpillarOf_concat]; simp [ih]

@[simp, grind =] theorem numBranches_caterpillarOf {α : Type*} (a : α) (xs : List α) :
    (caterpillarOf a xs).numBranches = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp | append_singleton _ _ ih => rw [caterpillarOf_concat]; simp [ih]

private theorem validBranchPath_caterpillarOf_iff {α : Type*} (a : α) (xs : List α) (p) :
    (caterpillarOf a xs).validBranchPath p = true ↔
      ∃ d < xs.length, p = List.replicate d false := by
  induction xs using List.reverseRecOn generalizing p with
  | nil => simp
  | append_singleton ys _ ih =>
    rw [caterpillarOf_concat]; cases p with
    | nil => exact ⟨fun _ ↦ ⟨0, by simp, rfl⟩, fun _ ↦ rfl⟩
    | cons dir q => cases dir with
      | false =>
        rw [validBranchPath_branch_cons_false, ih q]
        exact ⟨fun ⟨d, hd, h⟩ ↦ ⟨d + 1, by simp [hd], by simp [h, List.replicate_succ]⟩,
          fun ⟨d, hd, h⟩ ↦ by cases d with | zero => simp at h | succ d' =>
            exact ⟨d', by simp at hd; omega, (List.cons.inj h).2⟩⟩
      | true => exact ⟨fun h ↦ by simp at h,
        fun ⟨d, _, h⟩ ↦ by cases d <;> simp [List.replicate_succ] at h⟩

private theorem replicate_prefix_replicate_of_le {x : Bool} {m n : ℕ} (h : m ≤ n) :
    List.replicate m x <+: List.replicate n x :=
  ⟨List.replicate (n - m) x, by rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩

private theorem subtreeAux_caterpillarOf_replicate {α : Type*} (a : α) (xs : List α) (d : ℕ)
    (hd : d < xs.length) :
    BranchNode.subtreeAux (caterpillarOf a xs) (List.replicate d false) =
      caterpillarOf a (xs.take (xs.length - d)) := by
  induction xs using List.reverseRecOn generalizing d with
  | nil => simp at hd
  | append_singleton ys _ ih => cases d with
    | zero => rw [Nat.sub_zero, List.take_length, List.replicate_zero, caterpillarOf_concat]; rfl
    | succ d' =>
      have hd' : d' < ys.length := by simp at hd; omega
      simp only [caterpillarOf_concat, List.replicate_succ, BranchNode.subtreeAux]
      rw [ih d' hd', List.length_append, List.length_singleton,
        show ys.length + 1 - (d' + 1) = ys.length - d' by omega,
        List.take_append_of_le_length (Nat.sub_le _ _)]

/-- Every polymorphic caterpillar `caterpillarOf a xs` with `xs ≠ []` satisfies
`IsCaterpillar`. -/
theorem isCaterpillar_caterpillarOf {α : Type*} {a : α} {xs : List α} (hxs : xs ≠ []) :
    (caterpillarOf a xs).IsCaterpillar := by
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hxs
  refine ⟨⟨List.replicate (xs.length - 1) false,
    (validBranchPath_caterpillarOf_iff a xs _).mpr ⟨xs.length - 1, by omega, rfl⟩⟩, fun u ↦ ?_⟩
  rcases (validBranchPath_caterpillarOf_iff a xs u.1).mp u.2 with ⟨d, _, hrep⟩
  change u.1 <+: List.replicate (xs.length - 1) false
  rw [hrep]; exact replicate_prefix_replicate_of_le (by omega)

/-- Equivalence between internal branch vertices of `caterpillarOf a xs` and `Fin xs.length`. -/
def caterpillarOfBranchEquivFin {α : Type*} (a : α) (xs : List α) :
    (caterpillarOf a xs).BranchNode ≃ Fin xs.length where
  toFun v := ⟨xs.length - 1 - v.1.length, by
    rcases (validBranchPath_caterpillarOf_iff a xs v.1).mp v.2 with ⟨_, _, h⟩
    rw [h, List.length_replicate]; omega⟩
  invFun j := ⟨List.replicate (xs.length - 1 - j.1) false,
    (validBranchPath_caterpillarOf_iff a xs _).mpr ⟨xs.length - 1 - j.1, by omega, rfl⟩⟩
  left_inv v := by
    apply BranchNode.ext
    rcases (validBranchPath_caterpillarOf_iff a xs v.1).mp v.2 with ⟨_, _, h⟩
    dsimp only; rw [h, List.length_replicate]; congr 1; omega
  right_inv j := by apply Fin.ext; dsimp only; rw [List.length_replicate]; omega

private theorem caterpillarOfBranchEquivFin_symm_val {α : Type*} (a : α) (xs : List α)
    (j : Fin xs.length) :
    ((caterpillarOfBranchEquivFin a xs).symm j).1 = List.replicate (xs.length - 1 - j.1) false :=
  rfl

@[simp, grind =] theorem leafLabels_caterpillarOfBranchEquivFin_symm {α : Type*} (a : α)
    (xs : List α) (j : Fin xs.length) :
    ((caterpillarOfBranchEquivFin a xs).symm j).leafLabels = a :: xs.take (j.1 + 1) := by
  have heq := congrArg BinaryTreeShape.leafLabels
    (subtreeAux_caterpillarOf_replicate a xs (xs.length - 1 - j.1) (by omega))
  rw [BranchNode.leafLabels_def, BranchNode.subtree, caterpillarOfBranchEquivFin_symm_val, heq,
    leafLabels_caterpillarOf, show xs.length - (xs.length - 1 - j.1) = j.1 + 1 by omega]

theorem isAncestor_caterpillarOfBranchEquivFin_symm_iff {α : Type*} (a : α) (xs : List α)
    (j₁ j₂ : Fin xs.length) :
    ((caterpillarOfBranchEquivFin a xs).symm j₁).IsAncestor
        ((caterpillarOfBranchEquivFin a xs).symm j₂) ↔ j₂ ≤ j₁ :=
  ⟨fun h ↦ Fin.mk_le_mk.mpr (by
      have := ((BranchNode.isAncestor_iff _ _).mp h).length_le
      simp only [caterpillarOfBranchEquivFin_symm_val, List.length_replicate] at this; omega),
   fun hle ↦ by
     simp only [BranchNode.isAncestor_iff, caterpillarOfBranchEquivFin_symm_val]
     exact replicate_prefix_replicate_of_le (by have : j₂.1 ≤ j₁.1 := hle; omega)⟩

/-- Standard `n`-leaf caterpillar tree on `{1, ..., n}`. -/
def caterpillarNat (n : ℕ) : BinaryTreeShape ℕ := caterpillarOf 1 (List.range' 2 (n - 1))

theorem caterpillarNat_def (n : ℕ) :
    caterpillarNat n = caterpillarOf 1 (List.range' 2 (n - 1)) := by rfl

@[simp, grind =] theorem caterpillarNat_zero : caterpillarNat 0 = .leaf 1 := by rfl

@[simp, grind =] theorem caterpillarNat_one : caterpillarNat 1 = .leaf 1 := by rfl

@[simp, grind =] theorem caterpillarNat_two :
    caterpillarNat 2 = .branch (.leaf 1) (.leaf 2) := by rfl

theorem caterpillarNat_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    caterpillarNat (k + 1) = .branch (caterpillarNat k) (.leaf (k + 1)) := by
  rw [caterpillarNat_def, caterpillarNat_def, Nat.add_sub_cancel]
  have hr : List.range' 2 k = List.range' 2 (k - 1) ++ [k + 1] := by
    have h := List.range'_concat (s := 2) (n := k - 1) (step := 1)
    rwa [show k - 1 + 1 = k by omega, show 2 + 1 * (k - 1) = k + 1 by omega] at h
  rw [hr, caterpillarOf_concat]

@[simp, grind =] theorem numBranches_caterpillarNat (n : ℕ) :
    (caterpillarNat n).numBranches = n - 1 := by
  rw [caterpillarNat_def, numBranches_caterpillarOf, List.length_range']

@[simp, grind =] theorem leafLabels_caterpillarNat {n : ℕ} (hn : 1 ≤ n) :
    (caterpillarNat n).leafLabels = List.range' 1 n := by
  rw [caterpillarNat_def, leafLabels_caterpillarOf]
  have h := List.range'_succ (s := 1) (n := n - 1) (step := 1)
  rw [show 1 + 1 = 2 by omega, show n - 1 + 1 = n by omega] at h; exact h.symm

theorem isCaterpillar_caterpillarNat {n : ℕ} (hn : 2 ≤ n) : (caterpillarNat n).IsCaterpillar := by
  rw [caterpillarNat_def]; apply isCaterpillar_caterpillarOf
  intro hnil; have hlen := congrArg List.length hnil
  rw [List.length_range', List.length_nil] at hlen; omega

/-- Equivalence between internal branch vertices of `caterpillarNat n` and `Fin (n - 1)`. -/
def caterpillarNatBranchEquivFin (n : ℕ) : (caterpillarNat n).BranchNode ≃ Fin (n - 1) :=
  (caterpillarOfBranchEquivFin 1 (List.range' 2 (n - 1))).trans (finCongr List.length_range')

private theorem take_range' (s n k : ℕ) : (List.range' s n).take k = List.range' s (min k n) := by
  induction n generalizing s k with | zero => simp | succ n ih => cases k with
  | zero => simp
  | succ k' => rw [List.range'_succ, List.take_succ_cons, ih,
      show min (k' + 1) (n + 1) = min k' n + 1 by omega, List.range'_succ]

@[simp, grind =] theorem leafLabels_caterpillarNatBranchEquivFin_symm (n : ℕ) (j : Fin (n - 1)) :
    ((caterpillarNatBranchEquivFin n).symm j).leafLabels = List.range' 1 (j.1 + 2) := by
  have hj : j.1 < (List.range' 2 (n - 1)).length := by rw [List.length_range']; exact j.2
  change ((caterpillarOfBranchEquivFin 1 (List.range' 2 (n - 1))).symm ⟨j.1, hj⟩).leafLabels = _
  rw [leafLabels_caterpillarOfBranchEquivFin_symm, take_range']; dsimp only
  have := j.2; rw [Nat.min_eq_left (by omega)]
  exact (List.range'_succ (s := 1) (n := j.1 + 1) (step := 1)).symm

theorem leafLabels_caterpillarNatBranchEquivFin_symm_perm (n : ℕ) (j : Fin (n - 1)) :
    ((caterpillarNatBranchEquivFin n).symm j).leafLabels.Perm (List.range' 1 (j.1 + 2)) := by
  rw [leafLabels_caterpillarNatBranchEquivFin_symm]

theorem isAncestor_caterpillarNatBranchEquivFin_symm_iff (n : ℕ) (j₁ j₂ : Fin (n - 1)) :
    ((caterpillarNatBranchEquivFin n).symm j₁).IsAncestor
        ((caterpillarNatBranchEquivFin n).symm j₂) ↔ j₂ ≤ j₁ :=
  isAncestor_caterpillarOfBranchEquivFin_symm_iff 1 (List.range' 2 (n - 1))
    ((finCongr List.length_range').symm j₁) ((finCongr List.length_range').symm j₂)

theorem caterpillarNatBranchEquivFin_isAncestor_iff (n : ℕ)
    (u v : (caterpillarNat n).BranchNode) :
    u.IsAncestor v ↔ caterpillarNatBranchEquivFin n v ≤ caterpillarNatBranchEquivFin n u := by
  simpa using isAncestor_caterpillarNatBranchEquivFin_symm_iff n
    (caterpillarNatBranchEquivFin n u) (caterpillarNatBranchEquivFin n v)

private theorem yMax_eq_eastHeight {k : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((k : ℤ), (k : ℤ)))
    (t : Fin (((k : ℤ) - 0).toNat)) : P.yMax (t : ℤ) = P.eastHeight t := by
  have := t.2; rw [P.yMax_def]; split_ifs
  · exact congrArg P.eastHeight (Fin.ext (by dsimp; omega))
  all_goals exact False.elim (by dsimp at *; omega)

private theorem isSlopeSubdiagonal_one_iff_eastHeight {k : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((k : ℤ), (k : ℤ))) :
    PaperLib.Combinatorics.IsSlopeSubdiagonal 1 P ↔
      ∀ t : Fin (((k : ℤ) - 0).toNat), P.eastHeight t ≤ (t : ℤ) := by
  rw [PaperLib.Combinatorics.isSlopeSubdiagonal_iff_vertices]; constructor
  · intro h t; have := t.2; have hy := yMax_eq_eastHeight P t
    simpa using h _ ((P.mem_vertices_iff ((t : ℤ), P.eastHeight t)).mpr
      ⟨by omega, by omega, hy ▸ P.yMin_le_yMax _, hy ▸ le_rfl⟩)
  · intro h p hp; rcases P.mem_vertices_bounds hp with ⟨hx0, _, _, hy⟩
    by_cases hlt : p.1 < (k : ℤ)
    · have ht : p.1.toNat < ((k : ℤ) - 0).toNat := by omega
      have hyM := yMax_eq_eastHeight P ⟨p.1.toNat, ht⟩
      change P.yMax (p.1.toNat : ℤ) = _ at hyM; rw [Int.toNat_of_nonneg hx0] at hyM
      have := h ⟨p.1.toNat, ht⟩; dsimp only at this; omega
    · have heq : p.1 = (k : ℤ) := by omega
      rw [heq, P.yMax_end] at hy; rw [heq]; simpa using hy

private def caterpillarHistoryEquivSlope (m : ℕ) :
    PartialCoalescentHistory (caterpillarNat (m + 1)) (caterpillarNat (m + 1)) ≃
      { P : PaperLib.CylindricPartition.LatticePath (0, 0) ((m : ℤ), (m : ℤ)) //
        PaperLib.Combinatorics.IsSlopeSubdiagonal 1 P } :=
  let e := caterpillarNatBranchEquivFin (m + 1)
  let eMono := PaperLib.CylindricPartition.LatticePath.equivMonotone
    (A := (0, 0)) (E := ((m : ℤ), (m : ℤ))) (by omega) (by omega)
  let eEval (h) (t) : (eMono.symm h).eastHeight t = h.1 t := by
    have := congrArg (fun x ↦ x.1 t) (eMono.apply_symm_apply h)
    rwa [PaperLib.CylindricPartition.LatticePath.equivMonotone_apply] at this
  let idx (v) : Fin ((m : ℤ) - 0).toNat := ⟨m - 1 - (e v).1, by have := (e v).2; omega⟩
  let toH (φ : PartialCoalescentHistory (caterpillarNat (m + 1)) (caterpillarNat (m + 1))) :
      { h : Fin ((m : ℤ) - 0).toNat → ℤ // Monotone h ∧ ∀ t, 0 ≤ h t ∧ h t ≤ (m : ℤ) } :=
    ⟨fun t ↦ ((m - 1 - (e (φ (e.symm ⟨m - 1 - t.1, by have := t.2; omega⟩))).1 : ℕ) : ℤ),
      fun t₁ t₂ ht ↦ Int.ofNat_le.mpr (Nat.sub_le_sub_left
        ((caterpillarNatBranchEquivFin_isAncestor_iff (m + 1) _ _).mp (φ.anc_mono
          ((isAncestor_caterpillarNatBranchEquivFin_symm_iff (m + 1) _ _).mpr
            (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left ht _))))) _),
      fun t ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by have := t.2; omega)⟩⟩
  { toFun := fun φ ↦ ⟨eMono.symm (toH φ), (isSlopeSubdiagonal_one_iff_eastHeight _).mpr fun t ↦ by
      have ht : t.1 < m := by simpa using t.2
      have hsub := φ.leaves_subset (e.symm ⟨m - 1 - t.1, by omega⟩) (m - 1 - t.1 + 2) (by
        rw [leafLabels_caterpillarNatBranchEquivFin_symm, List.mem_range'_1]; dsimp; omega)
      rw [PartialCoalescentHistory.toFun_eq_coe, ← e.symm_apply_apply (φ _),
        leafLabels_caterpillarNatBranchEquivFin_symm, List.mem_range'_1] at hsub
      rw [eEval]; dsimp only [toH]; omega⟩
    invFun := fun P ↦
      { toFun := fun v ↦ e.symm ⟨m - 1 - (P.1.eastHeight (idx v)).toNat, by
          have := (e v).2; omega⟩
        leaves_subset := fun v a ha ↦ by
          rw [← e.symm_apply_apply v, leafLabels_caterpillarNatBranchEquivFin_symm,
            List.mem_range'_1] at ha
          rw [leafLabels_caterpillarNatBranchEquivFin_symm, List.mem_range'_1]
          have := (isSlopeSubdiagonal_one_iff_eastHeight P.1).mp P.2 (idx v)
          have := (P.1.eastHeight_bounds (idx v)).1; have := (e v).2
          dsimp only [idx] at *; exact ⟨ha.1, by omega⟩
        anc_mono := fun v₁ v₂ hv ↦ by
          rw [caterpillarNatBranchEquivFin_isAncestor_iff] at hv
          rw [isAncestor_caterpillarNatBranchEquivFin_symm_iff]; apply Fin.mk_le_mk.mpr
          have := (e v₁).2; have := (e v₂).2; have h12 : (e v₂).1 ≤ (e v₁).1 := hv
          exact Nat.sub_le_sub_left (Int.toNat_le_toNat (P.1.eastHeight_mono
            (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left h12 _)))) _ }
    left_inv := fun φ ↦ by
      apply PartialCoalescentHistory.ext; funext v
      simp only [PartialCoalescentHistory.toFun_eq_coe]
      conv_rhs => rw [← e.symm_apply_apply (φ v)]
      refine congrArg e.symm (Fin.ext ?_)
      change m - 1 - ((eMono.symm (toH φ)).eastHeight (idx v)).toNat = (e (φ v)).1
      rw [eEval]; dsimp only [toH]; rw [Int.toNat_natCast]; have := (e v).2; have := (e (φ v)).2
      rw [show (⟨m - 1 - (idx v).1, by omega⟩ : Fin (m + 1 - 1)) = e v from
        Fin.ext (by dsimp [idx]; omega), e.symm_apply_apply]; omega
    right_inv := fun P ↦ by
      apply Subtype.ext; apply eMono.injective; apply Subtype.ext; funext t
      rw [PaperLib.CylindricPartition.LatticePath.equivMonotone_apply,
        PaperLib.CylindricPartition.LatticePath.equivMonotone_apply, eEval]
      dsimp only [toH]; simp only [PartialCoalescentHistory.coe_mk, e.apply_symm_apply]
      have := t.2; have := (P.1.eastHeight_bounds t).1
      have := (isSlopeSubdiagonal_one_iff_eastHeight P.1).mp P.2 t
      rw [show idx (e.symm ⟨m - 1 - t.1, by omega⟩) = t from
        Fin.ext (by dsimp [idx]; simp; omega)]; omega }

/-- **Degnan (2005) caterpillar theorem.** For `n ≥ 1`, the number of partial coalescent histories
for a matching `n`-leaf caterpillar gene tree and species tree equals `catalan (n - 1)`. -/
theorem card_partialCoalescentHistory_caterpillarNat (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (PartialCoalescentHistory (caterpillarNat n) (caterpillarNat n)) =
      catalan (n - 1) := by
  cases n with | zero => omega | succ m =>
  rw [Fintype.card_congr (caterpillarHistoryEquivSlope m), Nat.add_sub_cancel,
    PaperLib.Combinatorics.card_isSlopeSubdiagonal_one le_rfl,
    PaperLib.Nat.catalanTriangle_self]

/-! ### Concrete Witnesses -/

/-- Witness: the 3-leaf caterpillar `caterpillarNat 3` satisfies `IsCaterpillar`. -/
theorem isCaterpillar_caterpillarNat_three : (caterpillarNat 3).IsCaterpillar :=
  isCaterpillar_caterpillarNat (by omega)

/-- Witness: the balanced 4-leaf tree `((1, 2), (3, 4))` is not a caterpillar. -/
theorem not_isCaterpillar_four_pseudocaterpillar :
    ¬ (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 3) (.leaf 4)) :
      BinaryTreeShape ℕ).IsCaterpillar :=
  not_isCaterpillar_branch_branch (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)

/-- Witness: the 4-leaf matching caterpillar admits `catalan 3 = 5` partial coalescent
histories. -/
theorem card_partialCoalescentHistory_caterpillarNat_four :
    Fintype.card (PartialCoalescentHistory (caterpillarNat 4) (caterpillarNat 4)) = 5 := by
  rw [card_partialCoalescentHistory_caterpillarNat 4 (by omega)]; exact catalan_three

/-- Non-vacuity witness: `RootedCoalescentHistory (caterpillarNat 3) (caterpillarNat 3) 2 2` is
inhabited. -/
theorem exists_rootedCoalescentHistory_caterpillarNat_three :
    Nonempty (RootedCoalescentHistory (caterpillarNat 3) (caterpillarNat 3) 2 2) :=
  ⟨⟨{ toFun := fun _ ↦ (.inr ⟨1, by decide⟩ : ExtendedEdge (caterpillarNat 3) 2)
      leaves_subset := fun v _ ha ↦ by
        rw [ExtendedEdge.leafLabels_inr]; exact BranchNode.leafLabels_subset v ha
      anc_mono := fun _ _ _ ↦ by rw [ExtendedEdge.isAncestor_inr_inr] },
    ⟨by omega, le_rfl⟩, fun _ ↦ rfl⟩⟩

end BinaryTreeShape
