/-
Copyright (c) 2026 Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Data.Finset.Card

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi

/-!
# Path ORAM Core: Tree Model, Protocol, Invariants, and Post-Processing Reduction

Core definitions and deterministic/invariant theorems for Path ORAM (Stefanov et al., CCS '13 /
JACM '18): binary-tree path geometry (`RootSubtree`), protocol state transitions, invariant
preservation (`pathORAM_invariant_preserved`), functional correctness (`pathORAM_correct`),
access-pattern obliviousness (`pathORAM_accessPattern_oblivious`), deterministic post-processing
coupling (`pathORAM_eq_postProcess_infORAM`), and the rooted-subtree characterization of stash
overflow (`postProcess_stash_gt_iff_exists_rootSubtree`).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousRAM

open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv
  uniformOfFintype_prod uniformOfFintype_bind_bind_equiv)

/-! ### Section 1: Binary Tree of Depth `L`, Paths, and Root Subtrees -/

/-- A node in the full binary tree of depth `L` (levels `0` to `L`). -/
abbrev PathNode (L : ℕ) : Type := Σ ℓ : Fin (L + 1), Fin (2 ^ (ℓ : ℕ))
/-- The root node at level `0`. -/
@[expose] def rootNode (L : ℕ) : PathNode L := ⟨0, ⟨0, by simp⟩⟩
/-- The leaf node at level `L` corresponding to `leaf : Fin (2 ^ L)`. -/
@[expose] def leafNode (L : ℕ) (leaf : Fin (2 ^ L)) : PathNode L := ⟨⟨L, Nat.lt_succ_self L⟩, leaf⟩
/-- Ancestor of `leaf` at level `ℓ`. -/
@[expose] def leafAncestor (L : ℕ) (leaf : Fin (2 ^ L)) (ℓ : Fin (L + 1)) : Fin (2 ^ (ℓ : ℕ)) :=
  ⟨leaf.val / 2 ^ (L - ℓ.val), by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _), ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ℓ.isLt)]; exact leaf.isLt⟩
/-- Node on `leaf`'s path at level `ℓ`. -/
abbrev pNode {L : ℕ} (leaf : Fin (2 ^ L)) (ℓ : Fin (L + 1)) : PathNode L :=
  ⟨ℓ, leafAncestor L leaf ℓ⟩
/-- Predicate checking whether node `v` lies on the root-to-leaf path for `leaf`. -/
@[expose] def onPath {L : ℕ} (leaf : Fin (2 ^ L)) (v : PathNode L) : Bool :=
  decide (v.2 = leafAncestor L leaf v.1)
/-- Parent of a node in the binary tree (`rootNode L` maps to itself). -/
@[expose] def parentNode {L : ℕ} (v : PathNode L) : PathNode L :=
  if h : 0 < v.1.val then
    ⟨⟨v.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.1.isLt⟩, ⟨v.2.val / 2, by
      have hp : 2 ^ v.1.val = 2 ^ (v.1.val - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel h, pow_succ]
      rw [Nat.div_lt_iff_lt_mul (by decide), ← hp]; exact v.2.isLt⟩⟩
  else rootNode L
/-- Left child of an internal node (`v.1.val < L`). -/
@[expose] def leftChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) : PathNode L :=
  ⟨⟨v.1.val + 1, Nat.succ_lt_succ h⟩, ⟨2 * v.2.val, by simp [pow_succ', v.2.isLt]⟩⟩
/-- Right child of an internal node (`v.1.val < L`). -/
@[expose] def rightChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) : PathNode L :=
  ⟨⟨v.1.val + 1, Nat.succ_lt_succ h⟩,
    ⟨2 * v.2.val + 1, by have := v.2.isLt; simp [pow_succ']; omega⟩⟩
/-- `isAncestor u v = true` iff `u` is an ancestor of `v` (allowing `u = v`). -/
@[expose] def isAncestor {L : ℕ} (u v : PathNode L) : Bool :=
  decide (u.1.val ≤ v.1.val ∧ u.2.val = v.2.val / 2 ^ (v.1.val - u.1.val))

theorem onPath_rootNode {L : ℕ} (leaf : Fin (2 ^ L)) : onPath leaf (rootNode L) = true := by
  simpa [onPath, rootNode, leafAncestor, Fin.ext_iff] using (Nat.div_eq_of_lt leaf.isLt).symm
theorem onPath_leafNode {L : ℕ} (leaf : Fin (2 ^ L)) : onPath leaf (leafNode L leaf) = true := by
  simp [onPath, leafNode, leafAncestor]
theorem parentNode_fst_val {L : ℕ} (v : PathNode L) : (parentNode v).1.val = v.1.val - 1 := by
  unfold parentNode; split_ifs <;> simp [rootNode]; omega
theorem parentNode_snd_val {L : ℕ} (v : PathNode L) : (parentNode v).2.val = v.2.val / 2 := by
  rcases v with ⟨⟨ℓ, _⟩, ⟨i, hi⟩⟩; cases ℓ with
  | zero => simp [parentNode, rootNode]; have : i < 2 ^ 0 := hi; omega
  | succ _ => simp [parentNode]
theorem parentNode_leftChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) :
    parentNode (leftChild v h) = v := by
  rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp only [parentNode, leftChild, Nat.succ_pos', ↓reduceDIte]
  exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by dsimp only; omega)))
theorem parentNode_rightChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) :
    parentNode (rightChild v h) = v := by
  rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp only [parentNode, rightChild, Nat.succ_pos', ↓reduceDIte]
  exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by dsimp only; omega)))
theorem isAncestor_refl {L : ℕ} (v : PathNode L) : isAncestor v v = true := by simp [isAncestor]
theorem isAncestor_rootNode {L : ℕ} (v : PathNode L) : isAncestor (rootNode L) v = true := by
  simpa [isAncestor, rootNode] using (Nat.div_eq_of_lt v.2.isLt).symm
theorem isAncestor_trans {L : ℕ} {u v w : PathNode L}
    (huv : isAncestor u v = true) (hvw : isAncestor v w = true) : isAncestor u w = true := by
  rw [isAncestor, decide_eq_true_eq] at huv hvw ⊢
  exact ⟨le_trans huv.1 hvw.1, by
    rw [huv.2, hvw.2, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega⟩
theorem isAncestor_eq_of_fst_eq {L : ℕ} {u v : PathNode L}
    (huv : isAncestor u v = true) (hlev : u.1.val = v.1.val) : u = v := by
  rw [isAncestor, decide_eq_true_eq] at huv; have h1 : u.1 = v.1 := Fin.ext hlev
  rcases u with ⟨_, _⟩; rcases v with ⟨_, _⟩; dsimp only at h1 huv; subst h1
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at huv
  exact Sigma.ext rfl (heq_of_eq (Fin.ext huv.2))
theorem isAncestor_antisymm {L : ℕ} {u v : PathNode L}
    (huv : isAncestor u v = true) (hvu : isAncestor v u = true) : u = v := by
  have h1 := huv; have h2 := hvu; rw [isAncestor, decide_eq_true_eq] at h1 h2
  exact isAncestor_eq_of_fst_eq huv (le_antisymm h1.1 h2.1)
theorem isAncestor_parent {L : ℕ} (v : PathNode L) : isAncestor (parentNode v) v = true := by
  by_cases h0 : 0 < v.1.val
  · simp [isAncestor, parentNode_fst_val, parentNode_snd_val, show v.1.val - (v.1.val - 1) = 1
      by omega]
  · simp [parentNode, h0, isAncestor_rootNode]
theorem isAncestor_leftChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) :
    isAncestor v (leftChild v h) = true := by
  simpa [parentNode_leftChild v h] using isAncestor_parent (leftChild v h)
theorem isAncestor_rightChild {L : ℕ} (v : PathNode L) (h : v.1.val < L) :
    isAncestor v (rightChild v h) = true := by
  simpa [parentNode_rightChild v h] using isAncestor_parent (rightChild v h)
theorem isAncestor_leafNode_iff {L : ℕ} (v : PathNode L) (leaf : Fin (2 ^ L)) :
    isAncestor v (leafNode L leaf) = onPath leaf v := by
  apply Bool.eq_iff_iff.mpr; rw [isAncestor, onPath, decide_eq_true_eq, decide_eq_true_eq]
  simp only [leafNode, leafAncestor, Fin.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_iff.mp v.1.isLt, h⟩⟩
theorem onPath_of_isAncestor {L : ℕ} {leaf : Fin (2 ^ L)} {u v : PathNode L}
    (huv : isAncestor u v = true) (hv : onPath leaf v = true) : onPath leaf u = true := by
  rw [← isAncestor_leafNode_iff] at hv ⊢; exact isAncestor_trans huv hv
theorem isAncestor_of_onPath_of_le {L : ℕ} {leaf : Fin (2 ^ L)} {u v : PathNode L}
    (hu : onPath leaf u = true) (hv : onPath leaf v = true) (hle : u.1.val ≤ v.1.val) :
    isAncestor u v = true := by
  simp only [onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff] at hu hv
  rw [isAncestor, decide_eq_true_eq]; refine ⟨hle, ?_⟩
  rw [hu, hv, Nat.div_div_eq_div_mul, ← pow_add]; congr 2
  have := Nat.lt_succ_iff.mp v.1.isLt; omega
theorem isAncestor_iff_cases {L : ℕ} {u v : PathNode L} : isAncestor u v = true ↔ u = v ∨
    ∃ h : u.1.val < L,
      isAncestor (leftChild u h) v = true ∨ isAncestor (rightChild u h) v = true := by
  constructor
  · intro huv; by_cases heq : u = v; · exact Or.inl heq
    · right; have huv' := huv; rw [isAncestor, decide_eq_true_eq] at huv'
      have hlt := lt_of_le_of_ne huv'.1 fun h => heq (isAncestor_eq_of_fst_eq huv h)
      refine ⟨lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp v.1.isLt), ?_⟩
      set q := v.2.val / 2 ^ (v.1.val - (u.1.val + 1))
      have hq : q / 2 = u.2.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show v.1.val - (u.1.val + 1) + 1 =
          v.1.val - u.1.val by omega]; exact huv'.2.symm
      rcases Nat.even_or_odd q with ⟨_, _⟩ | ⟨_, _⟩
      · left; rw [isAncestor, decide_eq_true_eq]; exact ⟨hlt, by change 2 * u.2.val = q; omega⟩
      · right; rw [isAncestor, decide_eq_true_eq]; exact ⟨hlt, by change 2 * u.2.val + 1 = q; omega⟩
  · rintro (rfl | ⟨h, hc | hc⟩); · exact isAncestor_refl _
    · exact isAncestor_trans (isAncestor_leftChild u h) hc
    · exact isAncestor_trans (isAncestor_rightChild u h) hc
/-- Any node on `leaf`'s path equals `pNode leaf v.1`. -/
theorem eq_leafAncestor_of_onPath {L : ℕ} {leaf : Fin (2 ^ L)} {v : PathNode L}
    (hv : onPath leaf v = true) : v = pNode leaf v.1 :=
  Sigma.ext rfl (heq_of_eq (by simpa [onPath] using hv))
private lemma isAncestor_parent_of_ne {L : ℕ} {c u : PathNode L}
    (hc : isAncestor c u = true) (hne : u ≠ c) : isAncestor c (parentNode u) = true := by
  have hc' := hc; rw [isAncestor, decide_eq_true_eq] at hc ⊢
  have hlt := lt_of_le_of_ne hc.1 fun h => hne (isAncestor_eq_of_fst_eq hc' h).symm
  simp only [parentNode_fst_val, parentNode_snd_val]
  exact ⟨by omega, by
    rw [hc.2, show u.1.val - c.1.val = (u.1.val - 1 - c.1.val) + 1 by omega, pow_succ',
      Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm 2]⟩
private lemma mem_of_isAncestor_closed {L : ℕ} {c : PathNode L} {S : Finset (PathNode L)}
    (hcl : ∀ w ∈ S, w ≠ c → parentNode w ∈ S) : ∀ {u}, isAncestor c u = true → u ∈ S → c ∈ S := by
  intro u hu hw
  suffices h : ∀ d w, w.1.val - c.1.val = d → isAncestor c w = true → w ∈ S → c ∈ S from
    h _ u rfl hu hw
  intro d; induction d with
  | zero => intro w _ hcw hw; have h' := hcw; rw [isAncestor, decide_eq_true_eq] at h'
            simpa [isAncestor_eq_of_fst_eq hcw (by omega)] using hw
  | succ d ih =>
    intro w hd hcw hw; have h' := hcw; rw [isAncestor, decide_eq_true_eq] at h'
    exact ih (parentNode w) (by rw [parentNode_fst_val]; omega)
      (isAncestor_parent_of_ne hcw fun h => by subst h; simp at hd)
      (hcl w hw fun h => by subst h; simp at hd)

/-- A nonempty rooted subtree of the depth-`L` binary tree (closed under parents). -/
structure RootSubtree (L : ℕ) where
  /-- The finite set of tree nodes belonging to the subtree. -/
  nodes : Finset (PathNode L)
  /-- A rooted subtree is nonempty (in particular, it contains `rootNode L`). -/
  nonempty : nodes.Nonempty
  /-- A rooted subtree is upward-closed under `parentNode`. -/
  closed_parent : ∀ v ∈ nodes, parentNode v ∈ nodes
  deriving DecidableEq
/-- Cardinality (number of nodes) of a rooted subtree. -/
@[expose] def RootSubtree.card {L : ℕ} (T : RootSubtree L) : ℕ := T.nodes.card
theorem RootSubtree.mem_of_isAncestor {L : ℕ} (T : RootSubtree L) {u v : PathNode L}
    (huv : isAncestor u v = true) (hv : v ∈ T.nodes) : u ∈ T.nodes :=
  mem_of_isAncestor_closed (fun w hw _ => T.closed_parent w hw) huv hv
theorem RootSubtree.root_mem {L : ℕ} (T : RootSubtree L) : rootNode L ∈ T.nodes :=
  let ⟨_, hv⟩ := T.nonempty; T.mem_of_isAncestor (isAncestor_rootNode _) hv
noncomputable instance {L : ℕ} : Fintype (RootSubtree L) :=
  Fintype.ofInjective (fun T : RootSubtree L => T.nodes) fun T₁ T₂ h => by
    cases T₁; cases T₂; simp_all

/-! ### Section 2: Path ORAM State, Protocol, Invariant, and Obliviousness -/

/-- State of a Path ORAM instance with tree depth `L` and `N` logical blocks of type `Val`. -/
structure PathORAMState (L N : ℕ) (Val : Type*) where
  /-- Client-side position map sending each block address to a leaf. -/
  posMap : Fin N → Fin (2 ^ L)
  /-- Server-side binary tree of buckets. -/
  tree : PathNode L → List (Fin N × Val)
  /-- Client-side stash holding overflow blocks. -/
  stash : List (Fin N × Val)
/-- Capacity-`cap` and uniqueness/path-placement invariant relative to logical memory `mem`. -/
@[expose] def ORAMInvariant {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (mem : Fin N → Val) (st : PathORAMState L N Val) : Prop :=
  (∀ Z, cap = some Z → ∀ v, (st.tree v).length ≤ Z) ∧
  (∀ a, st.stash.countP (fun p => p.1 == a) +
      ∑ v : PathNode L, (st.tree v).countP (fun p => p.1 == a) = 1) ∧
  (∀ p ∈ st.stash, p.2 = mem p.1) ∧
  (∀ v, ∀ p ∈ st.tree v, onPath (st.posMap p.1) v = true ∧ p.2 = mem p.1)
/-- Capacity-`Z` and uniqueness/path-placement invariant relative to logical memory `mem`. -/
@[expose] def PathORAMInvariant {L N : ℕ} {Val : Type*}
    (Z : ℕ) (mem : Fin N → Val) (st : PathORAMState L N Val) : Prop :=
  ORAMInvariant (some Z) mem st
/-- Single node step in greedy bottom-up eviction along `path(oldLeaf)`. -/
@[expose] def evictStep {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (ℓ : Fin (L + 1)) (acc : List (Fin N × Val) × (PathNode L → List (Fin N × Val))) :
    List (Fin N × Val) × (PathNode L → List (Fin N × Val)) :=
  let v : PathNode L := ⟨ℓ, leafAncestor L oldLeaf ℓ⟩
  let (elig, rest) := acc.1.partition (fun p => onPath (posMap' p.1) v)
  ((match cap with | some Z => elig.drop Z | none => []) ++ rest,
    fun u => if u = v then match cap with | some Z => elig.take Z | none => elig else acc.2 u)
/-- Greedy bottom-up eviction along `path(oldLeaf)`, optionally capping each bucket at `cap`. -/
@[expose] def evictPath {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (pool : List (Fin N × Val)) (tree : PathNode L → List (Fin N × Val)) :
    List (Fin N × Val) × (PathNode L → List (Fin N × Val)) :=
  (List.finRange (L + 1)).foldr (evictStep cap oldLeaf posMap') (pool, tree)
/-- Single Path ORAM (or `∞`-ORAM when `cap = none`) step on operation `(addr, op)`. -/
@[expose] def oramStep {L N : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st : PathORAMState L N Val)
    (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) : Val × PathORAMState L N Val :=
  let oldLeaf := st.posMap addr; let posMap' := Function.update st.posMap addr newLeaf
  let pool₀ := st.stash ++ ((List.finRange (L + 1)).map fun ℓ =>
    st.tree ⟨ℓ, leafAncestor L oldLeaf ℓ⟩).flatten
  let outVal := ((pool₀.find? (fun p => p.1 == addr)).map Prod.snd).getD default
  let pool₁ := pool₀.map (fun p => if p.1 == addr then (addr, op.getD outVal) else p)
  let (stash', tree') := evictPath cap oldLeaf posMap' pool₁
    (fun v => if onPath oldLeaf v then [] else st.tree v)
  (outVal, ⟨posMap', tree', stash'⟩)
/-- Single `Z`-Path ORAM step. -/
@[expose] def pathORAMStep {L N : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (st : PathORAMState L N Val) (addr : Fin N) (op : Option Val)
    (newLeaf : Fin (2 ^ L)) : Val × PathORAMState L N Val := oramStep (some Z) st addr op newLeaf
/-- Single infinite-bucket ORAM step (`cap = none`). -/
@[expose] def infORAMStep {L N : ℕ} {Val : Type*} [Inhabited Val]
    (st : PathORAMState L N Val) (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) :
    Val × PathORAMState L N Val := oramStep none st addr op newLeaf
/-- Multi-step execution of `oramStep` over a sequence of operations and fresh leaves. -/
@[expose] def oramRun {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ) :
    ∀ {q : ℕ}, PathORAMState L N Val → (Fin q → Fin N × Option Val) → (Fin q → Fin (2 ^ L)) →
      (Fin q → Fin (2 ^ L)) × (Fin q → Val) × PathORAMState L N Val
  | 0, st, _, _ => (Fin.elim0, Fin.elim0, st)
  | _ + 1, st, ops, fresh =>
    let p0 := st.posMap (ops 0).1; let (v0, st1) := oramStep cap st (ops 0).1 (ops 0).2 (fresh 0)
    let (ps, vs, stFinal) := oramRun cap st1 (fun i => ops i.succ) (fun i => fresh i.succ)
    (Fin.cons p0 ps, Fin.cons v0 vs, stFinal)
/-- Sequential logical memory update for an operation sequence `ops`. -/
@[expose] def evalMem {N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → (Fin q → Fin N × Option Val) → (Fin q → Val) × (Fin N → Val)
  | 0, mem, _ => (Fin.elim0, mem)
  | _ + 1, mem, ops =>
    let out0 := mem (ops 0).1
    let (outs, memFinal) := evalMem (Function.update mem (ops 0).1 ((ops 0).2.getD out0))
      (fun i => ops i.succ)
    (Fin.cons out0 outs, memFinal)
/-- Initial infinite-bucket state placing each block `a` at its leaf `⟨L, posMap₀ a⟩`. -/
@[expose] def initInfState {L N : ℕ} {Val : Type*}
    (posMap₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) : PathORAMState L N Val where
  posMap := posMap₀; stash := []
  tree := fun v => if h : v.1.val = L then (List.finRange N).filterMap fun a =>
    if posMap₀ a = ⟨v.2.val, by simpa [h] using v.2.isLt⟩ then some (a, mem₀ a) else none else []
private lemma countP_partition {α : Type*} (p q : α → Bool) (l : List α) :
    l.countP q = (l.partition p).1.countP q + (l.partition p).2.countP q := by
  rw [List.partition_eq_filter_filter]; induction l with
  | nil => simp
  | cons a _ ih => by_cases hp : p a = true <;> by_cases hq : q a = true <;>
      simp [hp, hq, ih] <;> omega
private lemma countP_take_add_drop {α : Type*} (q : α → Bool) (n : ℕ) (l : List α) :
    l.countP q = (l.take n).countP q + (l.drop n).countP q := by
  have := congrArg (List.countP q) (List.take_append_drop n l)
  rw [List.countP_append] at this; omega
private lemma countP_flatten {α : Type*} (q : α → Bool) (ls : List (List α)) :
    ls.flatten.countP q = (ls.map (List.countP q)).sum := by
  induction ls with | nil => simp | cons _ _ ih => simp [List.countP_append, ih]
private lemma sum_finRange {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hto, ← List.sum_toFinset _ (List.nodup_finRange n)]
/-- `countP` is positive iff some element satisfies the predicate. -/
theorem countP_pos_iff_exists {α : Type*} (q : α → Bool) (l : List α) :
    0 < l.countP q ↔ ∃ x ∈ l, q x = true := by
  induction l with | nil => simp | cons a _ ih => by_cases h : q a = true <;> simp [h, ih]
private lemma find?_eq_some_of_countP_eq_one {α : Type*} (q : α → Bool) (l : List α)
    (h1 : l.countP q = 1) : ∃ x ∈ l, q x = true ∧ l.find? q = some x := by
  induction l with
  | nil => simp at h1
  | cons a t ih =>
    by_cases ha : q a = true; · exact ⟨a, List.mem_cons_self, ha, by simp [ha]⟩
    · simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨x, hxt, hqx, hfind⟩ := ih h1
      exact ⟨x, List.mem_cons_of_mem _ hxt, hqx, by simp [ha, hfind]⟩
private lemma mem_partition_iff {α : Type*} (p : α → Bool) (l : List α) (x : α) :
    (x ∈ (l.partition p).1 ↔ x ∈ l ∧ p x = true) ∧
      (x ∈ (l.partition p).2 ↔ x ∈ l ∧ p x = false) := by
  simp [List.partition_eq_filter_filter, List.mem_filter]
private abbrev evFold {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (ℓs : List (Fin (L + 1))) (pool : List (Fin N × Val))
    (tree : PathNode L → List (Fin N × Val)) :=
  ℓs.foldr (evictStep cap oldLeaf pm') (pool, tree)
/-- Specification satisfied by `evictList` / `evictPath`. -/
structure EvictSpec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (ℓs : List (Fin (L + 1))) (pool : List (Fin N × Val))
    (tree : PathNode L → List (Fin N × Val))
    (res : List (Fin N × Val) × (PathNode L → List (Fin N × Val))) : Prop where
  out : ∀ u, (∀ ℓ ∈ ℓs, u ≠ pNode oldLeaf ℓ) → res.2 u = tree u
  cap_le : ∀ Z, cap = some Z → ∀ ℓ ∈ ℓs, (res.2 (pNode oldLeaf ℓ)).length ≤ Z
  none_out : cap = none → ∀ p ∈ res.1, ∀ ℓ ∈ ℓs, onPath (pm' p.1) (pNode oldLeaf ℓ) = false
  onP : ∀ ℓ ∈ ℓs, ∀ p ∈ res.2 (pNode oldLeaf ℓ), onPath (pm' p.1) (pNode oldLeaf ℓ) = true
  src1 : ∀ p ∈ res.1, p ∈ pool
  src2 : ∀ ℓ ∈ ℓs, ∀ p ∈ res.2 (pNode oldLeaf ℓ), p ∈ pool
  cnt : ∀ a : Fin N, res.1.countP (·.1 == a) + ∑ v : PathNode L, (res.2 v).countP (·.1 == a) =
    pool.countP (·.1 == a) + ∑ v : PathNode L, (tree v).countP (·.1 == a)
  bypass : ∀ Z, cap = some Z → ∀ (p : Fin N × Val) (ℓ), ℓ ∈ ℓs →
    onPath (pm' p.1) (pNode oldLeaf ℓ) = true →
    (p ∈ res.1 ∨ ∃ ℓ' ∈ ℓs, ℓ'.val < ℓ.val ∧ p ∈ res.2 (pNode oldLeaf ℓ')) →
    (res.2 (pNode oldLeaf ℓ)).length = Z
  deep : cap = none → ∀ (p : Fin N × Val) (ℓ'), ℓ' ∈ ℓs → p ∈ res.2 (pNode oldLeaf ℓ') →
    ∀ ℓ ∈ ℓs, onPath (pm' p.1) (pNode oldLeaf ℓ) = true → ℓ.val ≤ ℓ'.val
private lemma pairwise_lt_finRange (n : ℕ) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) :=
  List.pairwise_iff_get.mpr fun _ _ hij => by simpa using hij
private lemma evictList_spec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) : ∀ (ℓs : List (Fin (L + 1))), ℓs.Nodup →
      ℓs.Pairwise (fun a b => a.val < b.val) → ∀ (pool : List (Fin N × Val))
      (tree : PathNode L → List (Fin N × Val)), (∀ ℓ ∈ ℓs, tree (pNode oldLeaf ℓ) = []) →
      EvictSpec cap oldLeaf pm' ℓs pool tree (evFold cap oldLeaf pm' ℓs pool tree)
  | [], _, _, _, _, _ => ⟨(fun _ _ => rfl), by simp, by simp, by simp, fun _ h => h,
      by simp, (fun _ => rfl), by simp, by simp⟩
  | ℓ :: rest, hnd, hpw, pool, tree, hempty => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd; obtain ⟨hpw_a, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := evictList_spec cap oldLeaf pm' rest hnd' hpw' pool tree fun ℓ' hℓ' =>
      hempty ℓ' (List.mem_cons_of_mem _ hℓ')
    let v := pNode oldLeaf ℓ; let acc := evFold cap oldLeaf pm' rest pool tree
    let part := acc.1.partition (fun p => onPath (pm' p.1) v)
    let keep := match cap with | some Z => part.1.take Z | none => part.1
    let ov := match cap with | some Z => part.1.drop Z | none => []
    have hv_not : ∀ ℓ' ∈ rest, v ≠ pNode oldLeaf ℓ' := fun ℓ' hℓ' heq =>
      hnot (by have := congrArg Sigma.fst heq; dsimp [v] at this; rwa [this])
    have hev_v : (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).2 v = keep :=
      ite_eq_left_iff.mpr fun h => absurd rfl h
    have hev_r : ∀ ℓ' ∈ rest, (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).2
        (pNode oldLeaf ℓ') = acc.2 (pNode oldLeaf ℓ') :=
      fun ℓ' hℓ' => ite_eq_right_iff.mpr fun h => absurd h (hv_not ℓ' hℓ').symm
    have hmem_acc1 : ∀ q ∈ ov ++ part.2, q ∈ acc.1 := fun q hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · rcases cap with _ | Z; · dsimp only [ov] at h1; cases h1
        exact ((mem_partition_iff _ acc.1 q).1.mp (List.mem_of_mem_drop h1)).1
      · exact ((mem_partition_iff _ acc.1 q).2.mp h2).1
    have hkeep_el : ∀ q ∈ keep, q ∈ part.1 := fun q hq => by
      rcases cap with _ | Z <;> [exact hq; exact List.mem_of_mem_take hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; exact (ite_eq_right_iff.mpr fun h => absurd h (hu ℓ List.mem_cons_self)).trans
        (ih.out u fun ℓ' hℓ' => hu ℓ' (List.mem_cons_of_mem _ hℓ'))
    · intro Z hcap ℓ' hℓ'; rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v]; cases hcap; exact List.length_take_le Z part.1
      · rw [hev_r ℓ' hℓ']; exact ih.cap_le Z hcap ℓ' hℓ'
    · intro hcap p hp ℓ' hℓ'; change p ∈ ov ++ part.2 at hp
      simp only [ov, hcap, List.nil_append] at hp
      have hp' := (mem_partition_iff (fun x => onPath (pm' x.1) v) acc.1 p).2.mp hp
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · exact hp'.2
      · exact ih.none_out hcap p hp'.1 ℓ' hℓ'
    · intro ℓ' hℓ' p hp; rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v] at hp; exact ((mem_partition_iff _ acc.1 p).1.mp (hkeep_el _ hp)).2
      · rw [hev_r ℓ' hℓ'] at hp; exact ih.onP ℓ' hℓ' p hp
    · intro p hp; exact ih.src1 p (hmem_acc1 _ hp)
    · intro ℓ' hℓ' p hp; rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v] at hp; exact ih.src1 p ((mem_partition_iff _ acc.1 p).1.mp (hkeep_el _ hp)).1
      · rw [hev_r ℓ' hℓ'] at hp; exact ih.src2 ℓ' hℓ' p hp
    · intro a; simp only [evFold, List.foldr_cons, evictStep]
      have hsplit : acc.1.countP (·.1 == a) = keep.countP (·.1 == a) +
          (ov ++ part.2).countP (·.1 == a) := by
        rw [countP_partition (fun p => onPath (pm' p.1) v) _ acc.1, List.countP_append]
        rcases cap with _ | Z; · simp [keep, ov, part]
        · rw [countP_take_add_drop (·.1 == a) Z part.1]; simp [keep, ov, part]; omega
      have htrv : acc.2 v = [] := (ih.out v hv_not).trans (hempty ℓ List.mem_cons_self)
      have hsum : ∑ u : PathNode L, (if u = v then keep else acc.2 u).countP (·.1 == a) =
          keep.countP (·.1 == a) + ∑ u, (acc.2 u).countP (·.1 == a) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rw [htrv]; simp only [↓reduceIte, List.countP_nil, zero_add]; congr 1
        exact Finset.sum_congr rfl fun u hu => congrArg (List.countP _)
          (ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hu).1)
      have hcnt' := ih.cnt a; change (ov ++ part.2).countP _ +
        ∑ u, (if u = v then keep else acc.2 u).countP _ = _
      rw [hsum]; dsimp only [acc] at hsplit ⊢; rw [← hcnt', hsplit]; omega
    · intro Z hcap p ℓ' hℓ' hon hby; rcases List.mem_cons.mp hℓ' with rfl | hℓ'_r
      · rw [hev_v]
        have hp1 : p ∈ ov ++ part.2 := hby.elim id fun ⟨ℓ'', hℓ'', _⟩ => by
          rcases List.mem_cons.mp hℓ'' with rfl | hr
          · omega
          · have := hpw_a ℓ'' hr; omega
        have hdrop : p ∈ part.1.drop Z := by
          rcases List.mem_append.mp hp1 with h1 | h2; · simpa [ov, hcap] using h1
          · rw [((mem_partition_iff _ acc.1 p).2.mp h2).2] at hon; cases hon
        have hlen : Z ≤ part.1.length := by
          by_contra hlt; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; simp at hdrop
        dsimp only [keep]; simp only [hcap]; rw [List.length_take, Nat.min_eq_left hlen]
      · rw [hev_r ℓ' hℓ'_r]; refine ih.bypass Z hcap p ℓ' hℓ'_r hon ?_
        rcases hby with hp1 | ⟨ℓ'', hℓ'', hlt, hp2⟩; · exact Or.inl (hmem_acc1 _ hp1)
        · rcases List.mem_cons.mp hℓ'' with rfl | hℓ''_r
          · rw [hev_v] at hp2; exact Or.inl ((mem_partition_iff _ acc.1 p).1.mp (hkeep_el _ hp2)).1
          · rw [hev_r ℓ'' hℓ''_r] at hp2; exact Or.inr ⟨ℓ'', hℓ''_r, hlt, hp2⟩
    · intro hcap p ℓ' hℓ' hp ℓ₀ hℓ₀ hon; rcases List.mem_cons.mp hℓ' with rfl | hℓ'_r
      · rw [hev_v] at hp; have hp_acc := ((mem_partition_iff _ acc.1 p).1.mp (hkeep_el _ hp)).1
        rcases List.mem_cons.mp hℓ₀ with rfl | hℓ₀_r; · exact le_rfl
        · exact absurd hon (by simp [ih.none_out hcap p hp_acc ℓ₀ hℓ₀_r])
      · rw [hev_r ℓ' hℓ'_r] at hp; rcases List.mem_cons.mp hℓ₀ with rfl | hℓ₀_r
        · exact le_of_lt (hpw_a ℓ' hℓ'_r)
        · exact ih.deep hcap p ℓ' hℓ'_r hp ℓ₀ hℓ₀_r hon
/-- Specification of path eviction `evictPath`. -/
theorem evictPath_spec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (pool : List (Fin N × Val))
    (tree : PathNode L → List (Fin N × Val))
    (hempty : ∀ ℓ : Fin (L + 1), tree (pNode oldLeaf ℓ) = []) :
    EvictSpec cap oldLeaf pm' (List.finRange (L + 1)) pool tree
      (evictPath cap oldLeaf pm' pool tree) :=
  evictList_spec cap oldLeaf pm' (List.finRange (L + 1)) (List.nodup_finRange _)
    (pairwise_lt_finRange _) pool tree fun ℓ _ => hempty ℓ
private lemma path_nodes_sum {L : ℕ} (oldLeaf : Fin (2 ^ L)) (f : PathNode L → ℕ) :
    ∑ ℓ : Fin (L + 1), f (pNode oldLeaf ℓ) =
      ∑ v : PathNode L, if onPath oldLeaf v then f v else 0 := by
  symm; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ => v.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ⟨ℓ₁, _⟩ hv₁ ⟨ℓ₂, _⟩ hv₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      onPath, decide_eq_true_eq] at hv₁ hv₂
    subst h; exact Sigma.ext rfl (heq_of_eq (hv₁.trans hv₂.symm))
  · intro ℓ _; exact ⟨pNode oldLeaf ℓ, by simp [onPath], rfl⟩
  · intro ⟨ℓ, _⟩ hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath,
      decide_eq_true_eq] at hv; congr 1; exact Sigma.ext rfl (heq_of_eq hv)
/-- Nodes off the accessed path are unchanged by `oramStep`. -/
theorem oramStep_out {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L))
    {v : PathNode L} (hv : onPath (st.posMap addr) v = false) :
    (oramStep cap st addr op newLeaf).2.tree v = st.tree v := by
  dsimp only [oramStep]
  rw [(evictPath_spec cap _ _ _ _ fun ℓ => by simp [onPath]).out v
    (fun ℓ _ heq => by subst heq; simp [onPath] at hv)]; simp [hv]

theorem oramStep_invariant_preserved {L N : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem : Fin N → Val} {st : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem st) (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) :
    let res := oramStep cap st addr op newLeaf
    let mem' := Function.update mem addr (op.getD (mem addr))
    res.1 = mem addr ∧ ORAMInvariant cap mem' res.2 ∧ (cap = none → res.2.stash = []) := by
  rcases hinv with ⟨h_buck, h_uniq, h_st_mem, h_tr_mem⟩; dsimp only [oramStep]
  set oldLeaf := st.posMap addr; set posMap' := Function.update st.posMap addr newLeaf
  set pool₀ := st.stash ++ ((List.finRange (L + 1)).map fun ℓ => st.tree (pNode oldLeaf ℓ)).flatten
  have hpool₀_cnt : ∀ a : Fin N, pool₀.countP (·.1 == a) +
      ∑ v : PathNode L, (if onPath oldLeaf v then [] else st.tree v).countP (·.1 == a) =
      st.stash.countP (·.1 == a) + ∑ v, (st.tree v).countP (·.1 == a) := by
    intro a; rw [List.countP_append, countP_flatten, List.map_map, sum_finRange]
    dsimp only [Function.comp_def]
    rw [path_nodes_sum oldLeaf (fun v => (st.tree v).countP (·.1 == a)), add_assoc,
      ← Finset.sum_add_distrib]
    exact congrArg (st.stash.countP (·.1 == a) + ·) (Finset.sum_congr rfl fun v _ => by
      cases onPath oldLeaf v <;> simp)
  have hpool₀_mem : ∀ p ∈ pool₀, p.2 = mem p.1 := fun p hp => by
    rcases List.mem_append.mp hp with hpst | hpfl; · exact h_st_mem p hpst
    · rw [List.mem_flatten] at hpfl; obtain ⟨b, hb, hpb⟩ := hpfl
      rw [List.mem_map] at hb; obtain ⟨ℓ, _, rfl⟩ := hb; exact (h_tr_mem _ p hpb).2
  have hpool₀_addr : pool₀.countP (·.1 == addr) = 1 := by
    have h0 : ∀ v : PathNode L, (if onPath oldLeaf v then ([] : List (Fin N × Val))
        else st.tree v).countP (·.1 == addr) = 0 := fun v => by
      by_cases hv : onPath oldLeaf v = true; · simp [hv]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]; by_contra hpos
        obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp (Nat.pos_of_ne_zero hpos)
        exact hv (by simpa [show p.1 = addr by simpa using hpa] using (h_tr_mem v p hp).1)
    have h1 := hpool₀_cnt addr
    simp only [h0, Finset.sum_const_zero, add_zero] at h1; rw [h1, h_uniq]
  obtain ⟨p₀, hp₀, hp₀a, hfind⟩ := find?_eq_some_of_countP_eq_one _ _ hpool₀_addr
  have hout : (((pool₀.find? (·.1 == addr)).map Prod.snd).getD default) = mem addr := by
    rw [hfind]; simp [hpool₀_mem p₀ hp₀, show p₀.1 = addr by simpa using hp₀a]
  set outVal := (((pool₀.find? (·.1 == addr)).map Prod.snd).getD default)
  set pool₁ := pool₀.map (fun p => if p.1 == addr then (addr, op.getD outVal) else p)
  set mem' := Function.update mem addr (op.getD (mem addr))
  have hpool₁_mem : ∀ p ∈ pool₁, p.2 = mem' p.1 := fun p hp => by
    rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; by_cases hqa : q.1 = addr
    · simp [hqa, mem', hout]
    · simp only [beq_iff_eq, hqa, ↓reduceIte, mem']
      rw [Function.update_of_ne hqa]; exact hpool₀_mem q hq
  have hpool₁_cnt : ∀ a : Fin N, pool₁.countP (·.1 == a) = pool₀.countP (·.1 == a) := fun a => by
    simp only [pool₁, List.countP_map]; congr 1; funext q
    simp only [Function.comp_apply, beq_iff_eq]; split_ifs with h <;> simp [h]
  set cleared : PathNode L → List (Fin N × Val) :=
    fun v => if onPath oldLeaf v then [] else st.tree v
  have hev := evictPath_spec cap oldLeaf posMap' pool₁ cleared (fun ℓ => by simp [cleared, onPath])
  refine ⟨hout, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro Z hcap v; by_cases hv : onPath oldLeaf v = true
    · rw [eq_leafAncestor_of_onPath hv]; exact hev.cap_le Z hcap v.1 (List.mem_finRange _)
    · dsimp only
      rw [hev.out v (fun ℓ _ heq => by subst heq; simp [onPath] at hv)]
      simp only [cleared, hv, Bool.false_eq_true, ↓reduceIte]; exact h_buck Z hcap v
  · intro a; rw [hev.cnt a, hpool₁_cnt a, hpool₀_cnt a, h_uniq a]
  · intro p hp; exact hpool₁_mem p (hev.src1 p hp)
  · intro v p hp; by_cases hv : onPath oldLeaf v = true
    · rw [eq_leafAncestor_of_onPath hv] at hp ⊢
      exact ⟨hev.onP v.1 (List.mem_finRange _) p hp,
        hpool₁_mem p (hev.src2 v.1 (List.mem_finRange _) p hp)⟩
    · have hvout := hev.out v fun ℓ _ heq => by subst heq; simp [onPath] at hv
      change p ∈ (evictPath cap oldLeaf posMap' pool₁ cleared).2 v at hp
      rw [hvout] at hp; simp only [cleared, hv, Bool.false_eq_true, ↓reduceIte] at hp
      have hne : p.1 ≠ addr := fun hpa => hv (by have hon := (h_tr_mem v p hp).1; rwa [hpa] at hon)
      exact ⟨by simpa [posMap', Function.update_of_ne hne] using (h_tr_mem v p hp).1,
        by simpa [mem', Function.update_of_ne hne] using (h_tr_mem v p hp).2⟩
  · intro hcap; by_contra hne; obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    have hf := hev.none_out hcap p hp 0 (List.mem_finRange 0)
    have hrt : pNode oldLeaf 0 = rootNode L :=
      Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [leafAncestor, rootNode])))
    rw [hrt, onPath_rootNode] at hf; simp at hf

/-- **Invariant preservation**: every `pathORAMStep` preserves `PathORAMInvariant` and returns
the current logical memory value `mem addr`. -/
theorem pathORAM_invariant_preserved {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {st : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem st)
    (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) :
    let res := pathORAMStep Z st addr op newLeaf
    let mem' := Function.update mem addr (op.getD (mem addr))
    res.1 = mem addr ∧ PathORAMInvariant Z mem' res.2 :=
  ⟨(oramStep_invariant_preserved hinv addr op newLeaf).1,
   (oramStep_invariant_preserved hinv addr op newLeaf).2.1⟩

theorem oramRun_correct {L N q : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem₀ st₀)
    (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun cap st₀ ops fresh; let eval := evalMem mem₀ ops
    res.2.1 = eval.1 ∧ ORAMInvariant cap eval.2 res.2.2 ∧
      (q > 0 → cap = none → res.2.2.stash = []) := by
  induction q generalizing mem₀ st₀ with
  | zero => exact ⟨funext fun i => Fin.elim0 i, hinv, fun h => by omega⟩
  | succ q ih =>
    dsimp only [oramRun, evalMem]
    have hs := oramStep_invariant_preserved hinv (ops 0).1 (ops 0).2 (fresh 0)
    have ih' := ih hs.2.1 (fun i => ops i.succ) (fun i => fresh i.succ)
    refine ⟨funext (Fin.cases (by simp [hs.1]) fun j => by simp [ih'.1]), ih'.2.1, fun _ hcap => ?_⟩
    cases q with | zero => exact hs.2.2 hcap | succ q' => exact ih'.2.2 (Nat.succ_pos q') hcap

/-- **Correctness of Path ORAM**: over any sequence of `q` read/write operations `ops` and
any fresh leaf sequence `fresh`, every step returns the exact sequential memory value and
preserves `PathORAMInvariant`. -/
theorem pathORAM_correct {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem₀ st₀)
    (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun (some Z) st₀ ops fresh; let eval := evalMem mem₀ ops
    res.2.1 = eval.1 ∧ PathORAMInvariant Z eval.2 res.2.2 :=
  ⟨(oramRun_correct hinv ops fresh).1, (oramRun_correct hinv ops fresh).2.1⟩

/-- Pure position-map trace recording accessed leaves and final position map. -/
@[expose] def posMapTrace {L N : ℕ} :
    ∀ {q : ℕ}, (Fin q → Fin N) → (Fin N → Fin (2 ^ L)) → (Fin q → Fin (2 ^ L)) →
      (Fin q → Fin (2 ^ L)) × (Fin N → Fin (2 ^ L))
  | 0, _, pm, _ => (Fin.elim0, pm)
  | _ + 1, addrs, pm, fresh =>
    let (ps, pmFinal) := posMapTrace (fun i => addrs i.succ)
      (Function.update pm (addrs 0) (fresh 0)) (fun i => fresh i.succ)
    (Fin.cons (pm (addrs 0)) ps, pmFinal)

theorem oramRun_posMap_eq_posMapTrace {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st : PathORAMState L N Val)
    (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)) :
    ((oramRun cap st ops fresh).1, (oramRun cap st ops fresh).2.2.posMap) =
      posMapTrace (fun i => (ops i).1) st.posMap fresh := by
  induction q generalizing st with
  | zero => rfl
  | succ q ih =>
    dsimp only [oramRun, posMapTrace]
    have ih' := ih (oramStep cap st (ops 0).1 (ops 0).2 (fresh 0)).2
      (fun i => ops i.succ) (fun i => fresh i.succ)
    exact Prod.ext (funext (Fin.cases rfl fun j => congrFun (congrArg Prod.fst ih') j))
      (funext fun i => congrFun (congrArg Prod.snd ih') i)
private def freshConsEquiv (α : Type*) (q : ℕ) : (Fin (q + 1) → α) ≃ α × (Fin q → α) where
  toFun f := (f 0, fun i => f i.succ); invFun p := Fin.cons p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ => rfl)
  right_inv _ := Prod.ext rfl (funext fun _ => rfl)
private def stepPosMapEquiv (L N : ℕ) (a : Fin N) :
    (Fin N → Fin (2 ^ L)) × Fin (2 ^ L) ≃ Fin (2 ^ L) × (Fin N → Fin (2 ^ L)) where
  toFun p := (p.1 a, Function.update p.1 a p.2); invFun q := (Function.update q.2 a q.1, q.2 a)
  left_inv p := Prod.ext (funext fun x => by by_cases hx : x = a <;> simp [hx]) (by simp)
  right_inv q := Prod.ext (by simp) (funext fun x => by by_cases hx : x = a <;> simp [hx])

theorem posMapTrace_pmf_eq {L N q : ℕ} (addrs : Fin q → Fin N) :
    ((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
      (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        posMapTrace addrs pm₀ fresh) =
      (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun ps =>
        (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm => (ps, pm) := by
  induction q with
  | zero =>
    have h0 : uniformOfFintype (Fin 0 → Fin (2 ^ L)) = PMF.pure Fin.elim0 := by
      ext x; rw [Subsingleton.elim x Fin.elim0]; simp [uniformOfFintype_apply]
    simp only [posMapTrace, h0, PMF.map, PMF.pure_bind, Function.comp_def]
  | succ q ih =>
    have hsplit : uniformOfFintype (Fin (q + 1) → Fin (2 ^ L)) =
        (uniformOfFintype (Fin (2 ^ L))).bind fun v0 =>
          (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
            (freshConsEquiv (Fin (2 ^ L)) q).symm (v0, vr) := by
      rw [show uniformOfFintype (Fin (q + 1) → Fin (2 ^ L)) =
        (uniformOfFintype (Fin (2 ^ L) × (Fin q → Fin (2 ^ L)))).map
          (freshConsEquiv (Fin (2 ^ L)) q).symm from by rw [uniformOfFintype_map_equiv],
        ← uniformOfFintype_prod]
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    have hstep := uniformOfFintype_bind_bind_equiv (stepPosMapEquiv L N (addrs 0))
      (fun x => (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
        let r := posMapTrace (fun i => addrs i.succ) x.2 vr
        (Fin.cons (α := fun _ => Fin (2 ^ L)) x.1 r.1, r.2))
    rw [← uniformOfFintype_prod] at hstep
    simp only [PMF.bind_bind, stepPosMapEquiv, Equiv.coe_fn_mk] at hstep
    calc _ = _ := by
          congr 1; funext pm₀; rw [hsplit]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, freshConsEquiv,
            Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ, posMapTrace]
      _ = _ := hstep
      _ = (uniformOfFintype (Fin (2 ^ L))).bind fun p0 =>
          (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun ps =>
            (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm => (Fin.cons p0 ps, pm) := by
          congr 1; funext p0
          have ih' := congrArg (PMF.map fun r : (Fin q → Fin (2 ^ L)) × (Fin N → Fin (2 ^ L)) =>
            (Fin.cons (α := fun _ => Fin (2 ^ L)) p0 r.1, r.2)) (ih (fun i => addrs i.succ))
          simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using ih'
      _ = _ := by
          rw [hsplit]; simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
            freshConsEquiv, Equiv.coe_fn_symm_mk]

/-- **Access-pattern obliviousness**: starting from a uniform initial `posMap` and drawing
independent uniform fresh leaves at each step, the `q`-step physical leaf-access sequence has
law exactly `uniformOfFintype (Fin q → Fin (2 ^ L))`, independent of `ops`. -/
theorem pathORAM_accessPattern_oblivious {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (tree₀ : (Fin N → Fin (2 ^ L)) → PathNode L → List (Fin N × Val))
    (stash₀ : (Fin N → Fin (2 ^ L)) → List (Fin N × Val)) (ops : Fin q → Fin N × Option Val) :
    ((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
      (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        (oramRun (some Z) ⟨pm₀, tree₀ pm₀, stash₀ pm₀⟩ ops fresh).1) =
      uniformOfFintype (Fin q → Fin (2 ^ L)) := by
  have h1 : ∀ pm₀ fresh, (oramRun (some Z) ⟨pm₀, tree₀ pm₀, stash₀ pm₀⟩ ops fresh).1 =
      (posMapTrace (fun i => (ops i).1) pm₀ fresh).1 := fun pm₀ fresh =>
    congrArg Prod.fst (oramRun_posMap_eq_posMapTrace (some Z) ⟨pm₀, tree₀ pm₀,
      stash₀ pm₀⟩ ops fresh)
  have h2 := congrArg (PMF.map Prod.fst) (posMapTrace_pmf_eq (L := L) (fun i => (ops i).1))
  simp only [h1]
  simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] using h2

/-! ### Section 3: Post-Processing Equivalence (Lemma 1) & Rooted Subtrees (Lemma 2) -/

/-- Bottom-up overflow pool at node `v` when capping every descendant bucket at `Z`. -/
@[expose] def postProcessPool {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Fin N × Val)) (v : PathNode L) : List (Fin N × Val) :=
  if h : v.1.val < L then
    tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
      (postProcessPool Z tree (rightChild v h)).drop Z
  else tree v
termination_by L - v.1.val
decreasing_by all_goals (simp [leftChild, rightChild]; omega)
/-- Bottom-up deterministic post-processing capping each bucket at `Z` and pushing excess up. -/
@[expose] def postProcess {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) : PathORAMState L N Val where
  posMap := st.posMap; tree := fun v => (postProcessPool Z st.tree v).take Z
  stash := st.stash ++ (postProcessPool Z st.tree (rootNode L)).drop Z
/-- Initial capacity-`Z` Path ORAM state obtained by post-processing `initInfState`. -/
@[expose] def initPathORAMState {L N : ℕ} {Val : Type*} (Z : ℕ)
    (posMap₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) : PathORAMState L N Val :=
  postProcess Z (initInfState posMap₀ mem₀)
/-- Overflow count exiting node `v` toward its parent for bucket-count assignment `c`. -/
@[expose] def subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (v : PathNode L) : ℕ :=
  if h : v.1.val < L then
    (c v + subtreeOverflow Z c (leftChild v h) + subtreeOverflow Z c (rightChild v h)) - Z
  else c v - Z
termination_by L - v.1.val
decreasing_by all_goals (simp [leftChild, rightChild]; omega)
/-- Total stash overflow count produced by bottom-up post-processing on `c`. -/
@[expose] def overflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) : ℕ := subtreeOverflow Z c (rootNode L)
private lemma postProcessPool_drop_length {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Fin N × Val)) (v : PathNode L) :
    ((postProcessPool Z tree v).drop Z).length =
      subtreeOverflow Z (fun u => (tree u).length) v := by
  have hgen : ∀ d (u : PathNode L), L - u.1.val = d → ((postProcessPool Z tree u).drop Z).length =
      subtreeOverflow Z (fun w => (tree w).length) u := fun d => by
    induction d using Nat.strong_induction_on with | ind d ih =>
      intro u _; rw [postProcessPool, subtreeOverflow]; split_ifs with h
      · rw [List.length_drop, List.length_append, List.length_append,
          ih _ (by simp [leftChild]; omega) (leftChild u h) rfl,
          ih _ (by simp [rightChild]; omega) (rightChild u h) rfl]
      · simp [List.length_drop]
  exact hgen _ v rfl

theorem postProcess_stash_length_eq_overflow {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) (hstash : st.stash = []) :
    (postProcess Z st).stash.length = overflow Z (fun v => (st.tree v).length) := by
  simp only [postProcess, hstash, List.nil_append, overflow]
  exact postProcessPool_drop_length Z _ _
/-- Subtrees under `leftChild` and `rightChild` are disjoint. -/
theorem isAncestor_leftChild_disjoint_rightChild {L : ℕ} (v : PathNode L) (h : v.1.val < L)
    (u : PathNode L) :
    ¬ (isAncestor (leftChild v h) u = true ∧ isAncestor (rightChild v h) u = true) := by
  rintro ⟨hL, hR⟩; rw [isAncestor, decide_eq_true_eq] at hL hR
  simp [leftChild, rightChild] at hL hR; omega
private lemma isAncestor_sub_cases {L : ℕ} {v u : PathNode L} (h : v.1.val < L) :
    (isAncestor v u = true ∧ u ≠ v) ↔
      isAncestor (leftChild v h) u = true ∨ isAncestor (rightChild v h) u = true := by
  constructor
  · rintro ⟨hvu, hne⟩; exact (isAncestor_iff_cases.mp hvu).elim (absurd ·.symm hne) (·.2)
  · rintro (hL | hR)
    · exact ⟨isAncestor_trans (isAncestor_leftChild v h) hL, fun heq => by
        subst heq; rw [isAncestor, decide_eq_true_eq] at hL; simp [leftChild] at hL⟩
    · exact ⟨isAncestor_trans (isAncestor_rightChild v h) hR, fun heq => by
        subst heq; rw [isAncestor, decide_eq_true_eq] at hR; simp [rightChild] at hR⟩
/-- Any node in a leaf's subtree equals that leaf. -/
theorem isAncestor_leaf_eq {L : ℕ} {v u : PathNode L} (hvL : v.1.val = L)
    (hvu : isAncestor v u = true) : u = v := by
  have : u.1.val ≤ L := Nat.lt_succ_iff.mp u.1.isLt
  have hvu' := hvu; rw [isAncestor, decide_eq_true_eq] at hvu'
  exact (isAncestor_eq_of_fst_eq hvu (by omega)).symm
private abbrev ClosedAt {L : ℕ} (v : PathNode L) (S : Finset (PathNode L)) : Prop :=
  ∀ u ∈ S, isAncestor v u = true ∧ (u ≠ v → parentNode u ∈ S)
private lemma closedAt_insert {L : ℕ} {v : PathNode L} (hvL : v.1.val < L)
    {SL SR : Finset (PathNode L)} (hSL : ClosedAt (leftChild v hvL) SL)
    (hSR : ClosedAt (rightChild v hvL) SR) :
    Disjoint SL SR ∧ v ∉ SL ∪ SR ∧ ClosedAt v (insert v (SL ∪ SR)) := by
  have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun u huL huR =>
    isAncestor_leftChild_disjoint_rightChild v hvL u ⟨(hSL u huL).1, (hSR u huR).1⟩
  have hni : v ∉ SL ∪ SR := fun hm => (Finset.mem_union.mp hm).elim
    (fun h => by have := (hSL v h).1; rw [isAncestor, decide_eq_true_eq] at this
                 simp [leftChild] at this)
    (fun h => by have := (hSR v h).1; rw [isAncestor, decide_eq_true_eq] at this
                 simp [rightChild] at this)
  refine ⟨hdisj, hni, fun u hu => ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | huLR; · exact ⟨isAncestor_refl _, fun h => absurd rfl h⟩
  rcases Finset.mem_union.mp huLR with huL | huR
  · refine ⟨isAncestor_trans (isAncestor_leftChild v hvL) (hSL u huL).1, fun _ => ?_⟩
    by_cases he : u = leftChild v hvL
    · subst he; rw [parentNode_leftChild]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hSL u huL).2 he))
  · refine ⟨isAncestor_trans (isAncestor_rightChild v hvL) (hSR u huR).1, fun _ => ?_⟩
    by_cases he : u = rightChild v hvL
    · subst he; rw [parentNode_rightChild]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hSR u huR).2 he))
private lemma subtreeOverflow_ge_sub {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) :
    ∀ (d : ℕ) (v : PathNode L), L - v.1.val = d → ∀ S : Finset (PathNode L),
      ClosedAt v S → (∑ u ∈ S, c u) ≤ Z * S.card + subtreeOverflow Z c v := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro v _ S hScl; by_cases hSne : S.Nonempty
    · have hvS : v ∈ S := let ⟨_, hu⟩ := hSne; mem_of_isAncestor_closed
        (fun w hw hne => (hScl w hw).2 hne) (hScl _ hu).1 hu
      rw [subtreeOverflow]; split_ifs with hvL
      · set SL := S.filter (isAncestor (leftChild v hvL) · = true)
        set SR := S.filter (isAncestor (rightChild v hvL) · = true)
        have hcl_ch : ∀ (ch : PathNode L), ch.1.val = v.1.val + 1 →
            ClosedAt ch (S.filter (isAncestor ch · = true)) := fun ch _ u hu => by
          simp only [Finset.mem_filter] at hu
          exact ⟨hu.2, fun hune => Finset.mem_filter.mpr ⟨(hScl u hu.1).2 fun heq => by
            subst heq; have := hu.2; rw [isAncestor, decide_eq_true_eq] at this; omega,
            isAncestor_parent_of_ne hu.2 hune⟩⟩
        have hL := ih _ (by simp [leftChild]; omega) (leftChild v hvL) rfl SL
          (hcl_ch _ (by simp [leftChild]))
        have hR := ih _ (by simp [rightChild]; omega) (rightChild v hvL) rfl SR
          (hcl_ch _ (by simp [rightChild]))
        obtain ⟨hdisj, hv_notin, _⟩ := closedAt_insert hvL
          (hcl_ch _ (by simp [leftChild])) (hcl_ch _ (by simp [rightChild]))
        have hSunion : S = insert v (SL ∪ SR) := Finset.ext fun u => by
          simp only [Finset.mem_insert, Finset.mem_union, SL, SR, Finset.mem_filter]
          exact ⟨fun hu => if heq : u = v then Or.inl heq else Or.inr
            (((isAncestor_sub_cases hvL).mp ⟨(hScl u hu).1, heq⟩).elim
              (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩)),
            by rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> assumption⟩
        rw [hSunion, Finset.card_insert_of_notMem hv_notin, Finset.card_union_of_disjoint hdisj,
          Finset.sum_insert hv_notin, Finset.sum_union hdisj, Nat.mul_add, Nat.mul_add, mul_one]
        dsimp only [SL, SR] at hL hR; omega
      · have hv_eq : v.1.val = L := by have := Nat.lt_succ_iff.mp v.1.isLt; omega
        have hS_eq : S = {v} := Finset.ext fun u =>
          ⟨fun hu => by simpa using isAncestor_leaf_eq hv_eq (hScl u hu).1,
           fun h => by simp only [Finset.mem_singleton] at h; exact h ▸ hvS⟩
        subst hS_eq; simp; omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
private lemma exists_subtree_ge_subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) :
    ∀ (d : ℕ) (v : PathNode L), L - v.1.val = d → ∃ S : Finset (PathNode L),
      (0 < subtreeOverflow Z c v → S.Nonempty) ∧ ClosedAt v S ∧
      Z * S.card + subtreeOverflow Z c v ≤ ∑ u ∈ S, c u := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro v _; rw [subtreeOverflow]; split_ifs with hvL
    · obtain ⟨SL, _, hSLcl, _⟩ := ih _ (by simp [leftChild]; omega) (leftChild v hvL) rfl
      obtain ⟨SR, _, hSRcl, _⟩ := ih _ (by simp [rightChild]; omega) (rightChild v hvL) rfl
      by_cases hpos : c v + subtreeOverflow Z c (leftChild v hvL) +
          subtreeOverflow Z c (rightChild v hvL) ≤ Z
      · exact ⟨∅, fun h => by omega, fun _ h => by simp at h, by simp; omega⟩
      · obtain ⟨hdisj, hv_notin, hcl⟩ := closedAt_insert hvL hSLcl hSRcl
        refine ⟨insert v (SL ∪ SR), fun _ => Finset.insert_nonempty _ _, hcl, ?_⟩
        rw [Finset.card_insert_of_notMem hv_notin, Finset.card_union_of_disjoint hdisj,
          Finset.sum_insert hv_notin, Finset.sum_union hdisj, Nat.mul_add, Nat.mul_add, mul_one]
        omega
    · by_cases hpos : c v ≤ Z
      · exact ⟨∅, fun h => by omega, fun _ h => by simp at h, by simp; omega⟩
      · exact ⟨{v}, fun _ => Finset.singleton_nonempty v, fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact ⟨isAncestor_refl v, fun h => absurd rfl h⟩,
          by simp; omega⟩

/-- **Stefanov+ Lemma 2**: bottom-up post-processing overflows capacity `Z` by more than `R`
if and only if some nonempty rooted subtree `T` has total block load strictly greater than
`Z * T.card + R`. -/
theorem postProcess_stash_gt_iff_exists_rootSubtree {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (R : ℕ) :
    overflow Z c > R ↔ ∃ T : RootSubtree L, (∑ v ∈ T.nodes, c v) > Z * T.card + R := by
  rw [overflow]; constructor
  · intro hgt; obtain ⟨S, hSne, hcl, hsum⟩ :=
      exists_subtree_ge_subtreeOverflow Z c (L - (rootNode L).1.val) (rootNode L) rfl
    refine ⟨⟨S, hSne (by omega), fun v hv => ?_⟩, ?_⟩
    · by_cases hvrt : v = rootNode L
      · subst hvrt; rwa [show parentNode (rootNode L) = rootNode L by simp [parentNode, rootNode]]
      · exact (hcl v hv).2 hvrt
    · change ∑ v ∈ S, c v > Z * S.card + R; omega
  · rintro ⟨T, hsum⟩; have hle := subtreeOverflow_ge_sub Z c (L - (rootNode L).1.val) (rootNode L)
      rfl T.nodes fun u hu => ⟨isAncestor_rootNode u, fun _ => T.closed_parent u hu⟩
    change ∑ v ∈ T.nodes, c v > Z * T.nodes.card + R at hsum; omega
/-- Block `a` is currently stored in the bucket at `v`. -/
@[expose] def inBucket {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val)
    (a : Fin N) (v : PathNode L) : Prop := ∃ p ∈ st.tree v, p.1 = a
/-- Block `a` is currently stored in the stash. -/
@[expose] def inStash {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val) (a : Fin N) : Prop :=
  ∃ p ∈ st.stash, p.1 = a
private lemma inBucket_countP_pos {L N : ℕ} {Val : Type*} {st : PathORAMState L N Val}
    {a : Fin N} {v : PathNode L} (hb : inBucket st a v) : 0 < (st.tree v).countP (·.1 == a) :=
  let ⟨p, hp, hpa⟩ := hb; (countP_pos_iff_exists _ _).mpr ⟨p, hp, by simp [hpa]⟩
private lemma isAncestor_total_of_ancestor {L : ℕ} {u v w : PathNode L}
    (hu : isAncestor u w = true) (hv : isAncestor v w = true) (hle : u.1.val ≤ v.1.val) :
    isAncestor u v = true := by
  rw [isAncestor, decide_eq_true_eq] at hu hv ⊢
  exact ⟨hle, by rw [hu.2, hv.2, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega⟩
/-- Block count in an initialized leaf bucket. -/
theorem countP_filterMap_leaf {L N : ℕ} {Val : Type*} (pm₀ : Fin N → Fin (2 ^ L))
    (mem₀ : Fin N → Val) (i : Fin (2 ^ L)) (a : Fin N) : ∀ l : List (Fin N), l.Nodup →
      ((l.filterMap fun b => if pm₀ b = i then some (b, mem₀ b) else none).countP (·.1 == a)) =
      if a ∈ l ∧ pm₀ a = i then 1 else 0
  | [], _ => by simp
  | b :: t, hnd => by
    obtain ⟨hnt, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := countP_filterMap_leaf pm₀ mem₀ i a t hnd'
    by_cases hpm : pm₀ b = i <;> by_cases hba : b = a
    · subst hba; simp [hpm, hnt, ih]
    · simp [hpm, Ne.symm hba, beq_false_of_ne hba, ih]
    · subst hba; simp [hpm, hnt, ih]
    · simp [hpm, Ne.symm hba, ih]
/-- List length decomposes as the sum of per-address counts. -/
theorem length_eq_sum_countP {N : ℕ} {Val : Type*} (l : List (Fin N × Val)) :
    l.length = ∑ a : Fin N, l.countP (·.1 == a) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.countP_cons, Finset.sum_add_distrib, ih, Nat.add_comm]

theorem initInfState_invariant {L N : ℕ} {Val : Type*}
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) :
    ORAMInvariant (L := L) (N := N) none mem₀ (initInfState pm₀ mem₀) := by
  refine ⟨(fun _ h => by cases h), ?_, (fun _ h => by cases h), ?_⟩
  · intro a; rw [show (initInfState pm₀ mem₀).stash = [] from rfl, List.countP_nil, zero_add]
    have hv : ∀ v : PathNode L, ((initInfState pm₀ mem₀).tree v).countP (·.1 == a) =
        if v = leafNode L (pm₀ a) then 1 else 0 := fun v => by
      by_cases hL : v.1.val = L
      · simp only [initInfState, hL, ↓reduceDIte]
        rw [countP_filterMap_leaf pm₀ mem₀ ⟨v.2.val, by simpa [hL] using v.2.isLt⟩ a
          (List.finRange N) (List.nodup_finRange N)]
        by_cases hveq : v = leafNode L (pm₀ a)
        · subst hveq; simp [leafNode]
        · have hne : pm₀ a ≠ ⟨v.2.val, by simpa [hL] using v.2.isLt⟩ := fun heq => hveq (by
            rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩; dsimp only at hL heq; subst hL; exact Sigma.ext rfl
              (heq_of_eq (Fin.ext (by
                have := congrArg Fin.val heq; simp at this; exact this.symm))))
          simp [hveq, hne]
      · simp only [initInfState, hL, ↓reduceDIte, List.countP_nil]
        exact (ite_eq_right_iff.mpr fun h => by subst h; simp [leafNode] at hL).symm
    simp only [hv]; rw [Finset.sum_eq_single (leafNode L (pm₀ a))
      (fun _ _ hb => ite_eq_right_iff.mpr fun h => absurd h hb)
      (fun h => absurd (Finset.mem_univ _) h)]; simp
  · intro v p hp; by_cases hL : v.1.val = L
    · simp only [initInfState, hL, ↓reduceDIte, List.mem_filterMap] at hp; obtain ⟨b, _, hfb⟩ := hp
      by_cases hpm : pm₀ b = ⟨v.2.val, by simpa [hL] using v.2.isLt⟩
      · simp only [hpm, ↓reduceIte, Option.some.injEq] at hfb; rw [← hfb]
        rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩; dsimp only at hL hpm; subst hL
        exact ⟨by simp only [onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff, Nat.sub_self,
          pow_zero, Nat.div_one]; exact (congrArg Fin.val hpm).symm, rfl⟩
      · simp [hpm] at hfb
    · simp [initInfState, hL] at hp
private def CoupledStates {L N : ℕ} {Val : Type*} (Z : ℕ) (mem : Fin N → Val)
    (zSt infSt : PathORAMState L N Val) : Prop :=
  ORAMInvariant (some Z) mem zSt ∧ ORAMInvariant none mem infSt ∧ infSt.stash = [] ∧
  zSt.posMap = infSt.posMap ∧
  (∀ a uInf uZ, inBucket infSt a uInf → inBucket zSt a uZ → isAncestor uZ uInf = true) ∧
  (∀ a uInf v, inBucket infSt a uInf → isAncestor v uInf = true →
    (inStash zSt a ∨ ∃ uZ, inBucket zSt a uZ ∧ uZ ≠ v ∧ isAncestor uZ v = true) →
    (zSt.tree v).length = Z)
/-- Under `ORAMInvariant`, every block resides in the stash or some bucket. -/
theorem oramInv_exists_loc {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (a : Fin N) :
    inStash st a ∨ ∃ v, inBucket st a v := by
  have h1 := hinv.2.1 a; by_cases hs : 0 < st.stash.countP (·.1 == a)
  · obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp hs
    exact Or.inl ⟨p, hp, by simpa using hpa⟩
  · rw [Nat.eq_zero_of_not_pos hs, zero_add] at h1
    obtain ⟨v, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun u : PathNode L =>
      (st.tree u).countP (·.1 == a)) (by rw [h1]; omega)
    obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp (Nat.pos_of_ne_zero hne)
    exact Or.inr ⟨v, p, hp, by simpa using hpa⟩
private lemma oramInv_not_stash_and_bucket {L N : ℕ} {Val : Type*} {cap : Option ℕ}
    {mem : Fin N → Val} {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st)
    {a : Fin N} {v : PathNode L} (hs : inStash st a) (hb : inBucket st a v) : False := by
  rcases hs with ⟨p₁, hp₁, rfl⟩
  have h1 := (countP_pos_iff_exists (·.1 == p₁.1) st.stash).mpr ⟨p₁, hp₁, by simp⟩
  have h2 := inBucket_countP_pos hb; have hle := Finset.single_le_sum (f := fun u : PathNode L =>
    (st.tree u).countP (·.1 == p₁.1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := hinv.2.1 p₁.1; omega
/-- Under `ORAMInvariant`, each block appears in at most one bucket. -/
theorem oramInv_bucket_eq {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) {a : Fin N} {u v : PathNode L}
    (hu : inBucket st a u) (hv : inBucket st a v) : u = v := by
  by_contra hne; have h1 := inBucket_countP_pos hu; have h2 := inBucket_countP_pos hv
  have hsum : (st.tree u).countP (·.1 == a) + (st.tree v).countP (·.1 == a) ≤
      ∑ w : PathNode L, (st.tree w).countP (·.1 == a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun w : PathNode L =>
      (st.tree w).countP (·.1 == a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨fun hc => hne hc.symm, Finset.mem_univ v⟩)) _
  have := hinv.2.1 a; omega
private lemma sum_isAncestor_leaf {L : ℕ} {v : PathNode L} (hvL : v.1.val = L)
    (f : PathNode L → ℕ) : (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    show (if isAncestor v v = true then f v else 0) = f v by simp [isAncestor_refl]]
  have h0 : (∑ u ∈ Finset.univ.erase v, if isAncestor v u then f u else 0) = 0 :=
    Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun hc =>
      absurd (isAncestor_leaf_eq hvL hc) (Finset.mem_erase.mp hu).1
  omega
private lemma sum_isAncestor_split {L : ℕ} (v : PathNode L) (h : v.1.val < L) (f : PathNode L → ℕ) :
    (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v +
      (∑ u : PathNode L, if isAncestor (leftChild v h) u then f u else 0) +
      (∑ u : PathNode L, if isAncestor (rightChild v h) u then f u else 0) := by
  have h0 : ∀ c : PathNode L, c.1.val = v.1.val + 1 → isAncestor c v = false := fun c hc =>
    Bool.eq_false_iff.mpr fun ha => by rw [isAncestor, decide_eq_true_eq] at ha; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_assoc]
  have hvv : (if isAncestor v v = true then f v else 0) = f v := by simp [isAncestor_refl]
  rw [hvv]; congr 1
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [h0 (leftChild v h) rfl, h0 (rightChild v h) rfl, Bool.false_eq_true, ↓reduceIte,
    add_zero, zero_add]
  refine Finset.sum_congr rfl fun u hu => ?_; have hne := (Finset.mem_erase.mp hu).1
  by_cases hL : isAncestor (leftChild v h) u = true
  · have hR := Bool.eq_false_iff.mpr fun hc =>
      isAncestor_leftChild_disjoint_rightChild v h u ⟨hL, hc⟩
    simp [isAncestor_trans (isAncestor_leftChild v h) hL, hL, hR]
  · have hLf := Bool.eq_false_iff.mpr hL; by_cases hR : isAncestor (rightChild v h) u = true
    · simp [isAncestor_trans (isAncestor_rightChild v h) hR, hLf, hR]
    · have hvf := Bool.eq_false_iff.mpr fun hc => by
        rcases (isAncestor_sub_cases h).mp ⟨hc, hne⟩ with h1 | h2 <;> simp_all
      simp [hvf, hLf, Bool.eq_false_iff.mpr hR]
private lemma postProcessPool_props {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Fin N × Val)) :
    ∀ (d : ℕ) (v : PathNode L), L - v.1.val = d →
      (∀ p ∈ postProcessPool Z tree v, ∃ u, isAncestor v u = true ∧ p ∈ tree u) ∧
      (∀ u p, isAncestor v u = true → p ∈ tree u →
        (∃ w, isAncestor v w = true ∧ isAncestor w u = true ∧ w ≠ v ∧
          p ∈ (postProcessPool Z tree w).take Z) ∨ p ∈ postProcessPool Z tree v) ∧
      (∀ q : (Fin N × Val) → Bool, ((postProcessPool Z tree v).drop Z).countP q +
          ∑ u : PathNode L, (if isAncestor v u then
            ((postProcessPool Z tree u).take Z).countP q else 0) =
          ∑ u : PathNode L, if isAncestor v u then (tree u).countP q else 0) := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro v _; rw [postProcessPool]; split_ifs with h
    · have hL := ih _ (by simp [leftChild]; omega) (leftChild v h) rfl
      have hR := ih _ (by simp [rightChild]; omega) (rightChild v h) rfl
      have hch : ∀ {ch u} {p : Fin N × Val}, isAncestor v ch = true → ch.1.val = v.1.val + 1 →
          isAncestor ch u = true → ((∃ w, isAncestor ch w = true ∧ isAncestor w u = true ∧
            w ≠ ch ∧ p ∈ (postProcessPool Z tree w).take Z) ∨ p ∈ postProcessPool Z tree ch) →
          (∃ w, isAncestor v w = true ∧ isAncestor w u = true ∧ w ≠ v ∧
            p ∈ (postProcessPool Z tree w).take Z) ∨ p ∈ (postProcessPool Z tree ch).drop Z := by
        intro ch u p hvc hlev hcu hres
        have hne : ch ≠ v := fun hc => by subst hc; omega
        rcases hres with ⟨w, hcw, hwu, _, hpw⟩ | hpch
        · exact Or.inl ⟨w, isAncestor_trans hvc hcw, hwu,
            fun hew => by subst hew; exact hne (isAncestor_antisymm hvc hcw).symm, hpw⟩
        · by_cases hm : p ∈ (postProcessPool Z tree ch).take Z
          · exact Or.inl ⟨ch, hvc, hcu, hne, hm⟩
          · have hd := List.take_append_drop Z (postProcessPool Z tree ch)
            rw [← hd] at hpch; exact Or.inr ((List.mem_append.mp hpch).resolve_left hm)
      refine ⟨fun p hp => ?_, fun u p hvu hpu => ?_, fun q => ?_⟩
      · rcases List.mem_append.mp hp with hp' | hpR
        · rcases List.mem_append.mp hp' with hpv | hpL; · exact ⟨v, isAncestor_refl v, hpv⟩
          obtain ⟨u, hu, hpu⟩ := hL.1 p (List.mem_of_mem_drop hpL)
          exact ⟨u, isAncestor_trans (isAncestor_leftChild v h) hu, hpu⟩
        · obtain ⟨u, hu, hpu⟩ := hR.1 p (List.mem_of_mem_drop hpR)
          exact ⟨u, isAncestor_trans (isAncestor_rightChild v h) hu, hpu⟩
      · by_cases heq : u = v
        · subst heq; exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hpu))
        · rcases (isAncestor_sub_cases h).mp ⟨hvu, heq⟩ with hLu | hRu
          · exact (hch (isAncestor_leftChild v h) rfl hLu (hL.2.1 u p hLu hpu)).imp_right
              (List.mem_append_left _ ∘ List.mem_append_right _)
          · exact (hch (isAncestor_rightChild v h) rfl hRu (hR.2.1 u p hRu hpu)).imp_right
              (List.mem_append_right _)
      · rw [sum_isAncestor_split v h (fun u => ((postProcessPool Z tree u).take Z).countP q),
          sum_isAncestor_split v h (fun u => (tree u).countP q)]
        set pl := tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
          (postProcessPool Z tree (rightChild v h)).drop Z
        have hpl_eq : postProcessPool Z tree v = pl := by rw [postProcessPool]; split_ifs; rfl
        have hcnt := countP_take_add_drop q Z pl
        have hpl : pl.countP q = (tree v).countP q +
            ((postProcessPool Z tree (leftChild v h)).drop Z).countP q +
            ((postProcessPool Z tree (rightChild v h)).drop Z).countP q := by
          simp [pl, List.countP_append, add_assoc]
        have hL' := hL.2.2 q; have hR' := hR.2.2 q; rw [hpl_eq]; omega
    · have hvL : v.1.val = L := by have := Nat.lt_succ_iff.mp v.1.isLt; omega
      refine ⟨fun p hp => ⟨v, isAncestor_refl v, hp⟩, fun u p hvu hpu =>
        Or.inr (by rwa [isAncestor_leaf_eq hvL hvu] at hpu), fun q => ?_⟩
      have hbase : postProcessPool Z tree v = tree v := by rw [postProcessPool]; split_ifs; rfl
      rw [sum_isAncestor_leaf hvL, sum_isAncestor_leaf hvL, hbase, add_comm,
        ← countP_take_add_drop]
private lemma postProcess_coupled {L N : ℕ} {Val : Type*} (Z : ℕ) {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hstash : st.stash = []) :
    CoupledStates Z mem (postProcess Z st) st := by
  have hpp := fun v : PathNode L => postProcessPool_props Z st.tree (L - v.1.val) v rfl
  have hzInv : ORAMInvariant (some Z) mem (postProcess Z st) := by
    refine ⟨fun _ hZ v => by cases hZ; exact List.length_take_le _ _,
      fun a => ?_, fun p hp => ?_, fun v p hp => ?_⟩
    · have h4 := (hpp (rootNode L)).2.2 (·.1 == a)
      simp only [isAncestor_rootNode, ↓reduceIte] at h4
      have h1 := hinv.2.1 a; rw [hstash, List.countP_nil, zero_add] at h1
      dsimp [postProcess]; rw [hstash, List.nil_append]; omega
    · dsimp [postProcess] at hp; rw [hstash, List.nil_append] at hp
      exact (hinv.2.2.2 _ p ((hpp (rootNode L)).1 p (List.mem_of_mem_drop hp)).choose_spec.2).2
    · obtain ⟨u, hvu, hpu⟩ := (hpp v).1 p (List.mem_of_mem_take hp)
      have htr := hinv.2.2.2 u p hpu; exact ⟨onPath_of_isAncestor hvu htr.1, htr.2⟩
  refine ⟨hzInv, hinv, hstash, rfl, ?_, ?_⟩
  · rintro a uInf uZ ⟨pI, hpI, rfl⟩ ⟨pZ, hpZ, hpZa⟩
    obtain ⟨u', _, hpu'⟩ := (hpp uZ).1 pZ (List.mem_of_mem_take hpZ)
    rwa [← oramInv_bucket_eq hinv ⟨pZ, hpu', hpZa⟩ ⟨pI, hpI, rfl⟩]
  · rintro a uInf v ⟨p, hp, rfl⟩ hvu hby
    rcases (hpp v).2.1 uInf p hvu hp with ⟨w, hvw, _, hne, hpw⟩ | hpv
    · have hwb : inBucket (postProcess Z st) p.1 w := ⟨p, hpw, rfl⟩
      rcases hby with hst | ⟨uZ, huZ, _, huv⟩
      · exact False.elim (oramInv_not_stash_and_bucket hzInv hst hwb)
      · have heq := oramInv_bucket_eq hzInv huZ hwb; subst heq
        exact False.elim (hne (isAncestor_antisymm huv hvw))
    · have hnt : p ∉ (postProcessPool Z st.tree v).take Z := fun hmem => by
        have hvb : inBucket (postProcess Z st) p.1 v := ⟨p, hmem, rfl⟩
        rcases hby with hst | ⟨uZ, huZ, hne', _⟩
        · exact oramInv_not_stash_and_bucket hzInv hst hvb
        · exact hne' (oramInv_bucket_eq hzInv huZ hvb)
      have hd := List.take_append_drop Z (postProcessPool Z st.tree v); rw [← hd] at hpv
      have hdp := (List.mem_append.mp hpv).resolve_left hnt
      by_contra hlt; dsimp [postProcess] at hlt; rw [List.length_take] at hlt
      rw [List.drop_eq_nil_of_le (by omega)] at hdp; simp at hdp
/-- Blocks remaining on path or stash after `oramStep` came from stash or accessed path. -/
theorem oramStep_src {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L))
    {p : Fin N × Val} (hp : p ∈ (oramStep cap st addr op newLeaf).2.stash ∨
      ∃ u, onPath (st.posMap addr) u = true ∧ p ∈ (oramStep cap st addr op newLeaf).2.tree u) :
    inStash st p.1 ∨ ∃ u0, onPath (st.posMap addr) u0 = true ∧ inBucket st p.1 u0 := by
  set oldLeaf := st.posMap addr
  set raw := st.stash ++ ((List.finRange (L + 1)).map fun ℓ => st.tree (pNode oldLeaf ℓ)).flatten
  let hev := evictPath_spec (Val := Val) cap oldLeaf (Function.update st.posMap addr newLeaf)
    (raw.map fun q => if q.1 == addr then
      (addr, op.getD (((raw.find? (·.1 == addr)).map Prod.snd).getD default)) else q)
    (fun u => if onPath oldLeaf u then [] else st.tree u) (fun ℓ => by simp [onPath])
  have hmap : ∃ q ∈ raw, (if q.1 == addr then (addr, op.getD
      (((raw.find? (·.1 == addr)).map Prod.snd).getD default)) else q) = p := by
    dsimp only [oramStep] at hp
    exact hp.elim (fun h => List.mem_map.mp (hev.src1 p h)) fun ⟨u, hon, h⟩ =>
      List.mem_map.mp (hev.src2 u.1 (List.mem_finRange _) p
        (by rwa [eq_leafAncestor_of_onPath hon] at h))
  obtain ⟨q, hq, hqp⟩ := hmap
  have hqa : q.1 = p.1 := by
    by_cases h : q.1 = addr <;> simp only [beq_iff_eq, h, ↓reduceIte] at hqp <;> rw [← hqp]
    simp [h]
  rcases List.mem_append.mp hq with hqs | hqf; · exact Or.inl ⟨q, hqs, hqa⟩
  rw [List.mem_flatten] at hqf; obtain ⟨b, hb, hqb⟩ := hqf; rw [List.mem_map] at hb
  obtain ⟨ℓ, _, rfl⟩ := hb; exact Or.inr ⟨pNode oldLeaf ℓ, by simp [onPath], q, hqb, hqa⟩
private lemma oramStep_coupled_preserved {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) :
    let zRes := oramStep (some Z) zSt addr op newLeaf
    let infRes := oramStep none infSt addr op newLeaf
    zSt.posMap addr = infSt.posMap addr ∧ zRes.1 = infRes.1 ∧
      CoupledStates Z (Function.update mem addr (op.getD (mem addr))) zRes.2 infRes.2 := by
  rcases hc with ⟨hzInv, hinfInv, hinfStash, hpos, hanc, hfull⟩
  have hzS := oramStep_invariant_preserved hzInv addr op newLeaf
  have hiS := oramStep_invariant_preserved hinfInv addr op newLeaf
  set oldLeaf := infSt.posMap addr; set pm' := Function.update infSt.posMap addr newLeaf
  set zRes := oramStep (some Z) zSt addr op newLeaf
  set infRes := oramStep none infSt addr op newLeaf
  have hzInv' := hzS.2.1; have hiInv' := hiS.2.1; have hiSt' : infRes.2.stash = [] := hiS.2.2 rfl
  have hpos' : zRes.2.posMap = infRes.2.posMap := by simp only [zRes, infRes, oramStep, hpos]
  have houtZ : ∀ v, onPath oldLeaf v = false → zRes.2.tree v = zSt.tree v :=
    fun v hv => oramStep_out (some Z) zSt addr op newLeaf (by rwa [hpos])
  have houtI : ∀ v, onPath oldLeaf v = false → infRes.2.tree v = infSt.tree v :=
    fun v hv => oramStep_out none infSt addr op newLeaf hv
  refine ⟨by rw [hpos], by rw [hzS.1, hiS.1], hzInv', hiInv', hiSt', hpos', ?_, ?_⟩
  · rintro a uI' uZ' ⟨pI, hpI, rfl⟩ ⟨pZ, hpZ, hpZa⟩; by_cases huZ : onPath oldLeaf uZ' = true
    · by_cases huI : onPath oldLeaf uI' = true
      · dsimp only [infRes, oramStep] at hpI; rw [eq_leafAncestor_of_onPath huI] at hpI
        have hle := (evictPath_spec (Val := Val) none oldLeaf pm' _ _ fun _ => by
          simp [onPath, oldLeaf]).deep rfl pI uI'.1 (List.mem_finRange _) hpI uZ'.1
          (List.mem_finRange _)
          (by have htr := (hzInv'.2.2.2 uZ' pZ hpZ).1; rw [hpZa, hpos'] at htr
              rwa [← eq_leafAncestor_of_onPath huZ])
        exact isAncestor_total_of_ancestor (by rwa [isAncestor_leafNode_iff])
          (by rwa [isAncestor_leafNode_iff]) hle
      · have huIf := Bool.eq_false_iff.mpr huI; rw [houtI uI' huIf] at hpI
        have htrZ := (hzInv'.2.2.2 uZ' pZ hpZ).1
        have htrI := (hiInv'.2.2.2 uI' pI (by rwa [houtI uI' huIf])).1
        rw [hpZa, hpos'] at htrZ; refine isAncestor_of_onPath_of_le htrZ htrI ?_; by_contra hgt
        exact huI (onPath_of_isAncestor (isAncestor_of_onPath_of_le htrI htrZ (by omega)) huZ)
    · rw [houtZ uZ' (Bool.eq_false_iff.mpr huZ)] at hpZ
      have huIf : onPath oldLeaf uI' = false := Bool.eq_false_iff.mpr fun huI => by
        obtain ⟨_, hqs, _⟩ | ⟨u0, hu0, hu0b⟩ :=
          oramStep_src none infSt addr op newLeaf (Or.inr ⟨uI', huI, hpI⟩)
        · rw [hinfStash] at hqs; cases hqs
        · exact huZ (onPath_of_isAncestor (hanc _ u0 uZ' hu0b ⟨pZ, hpZ, hpZa⟩) hu0)
      rw [houtI uI' huIf] at hpI; exact hanc _ uI' uZ' ⟨pI, hpI, rfl⟩ ⟨pZ, hpZ, hpZa⟩
  · rintro a uI' v ⟨pI, hpI, rfl⟩ hvu hby; by_cases hv : onPath oldLeaf v = true
    · have hvpos : ∀ q : Fin N × Val, q.1 = pI.1 →
          onPath (pm' q.1) (pNode oldLeaf v.1) = true := fun q hq => by
        rw [hq, ← eq_leafAncestor_of_onPath hv]
        exact onPath_of_isAncestor hvu (hiInv'.2.2.2 uI' pI hpI).1
      dsimp only [zRes, oramStep]; rw [hpos, eq_leafAncestor_of_onPath hv]
      rcases hby with ⟨pZ, hpZ, hpZa⟩ | ⟨uZ', ⟨pZ, hpZ, hpZa⟩, hne, huv⟩
      · exact (evictPath_spec (Val := Val) (some Z) oldLeaf pm' _ _ fun _ => by
          simp [onPath, oldLeaf]).bypass Z rfl pZ v.1 (List.mem_finRange _) (hvpos pZ hpZa)
          (Or.inl (by dsimp only [zRes, oramStep] at hpZ; rwa [hpos] at hpZ))
      · have huv' := huv; rw [isAncestor, decide_eq_true_eq] at huv'
        exact (evictPath_spec (Val := Val) (some Z) oldLeaf pm' _ _ fun _ => by
          simp [onPath, oldLeaf]).bypass Z rfl pZ v.1 (List.mem_finRange _) (hvpos pZ hpZa)
          (Or.inr ⟨uZ'.1, List.mem_finRange _,
            lt_of_le_of_ne huv'.1 fun he => hne (isAncestor_eq_of_fst_eq huv he), by
              dsimp only [zRes, oramStep] at hpZ
              rwa [hpos, eq_leafAncestor_of_onPath (onPath_of_isAncestor huv hv)] at hpZ⟩)
    · have huIf := Bool.eq_false_iff.mpr fun hc => hv (onPath_of_isAncestor hvu hc)
      rw [houtI uI' huIf] at hpI; rw [houtZ v (Bool.eq_false_iff.mpr hv)]
      have hdone : (inStash zSt pI.1 ∨ ∃ u0, onPath (zSt.posMap addr) u0 = true ∧
          inBucket zSt pI.1 u0) → (zSt.tree v).length = Z := by
        rintro (h | ⟨u0, hu0, hb0⟩); · exact hfull _ uI' v ⟨pI, hpI, rfl⟩ hvu (Or.inl h)
        rw [hpos] at hu0; have hu0I := hanc _ uI' u0 ⟨pI, hpI, rfl⟩ hb0
        have hlt : u0.1.val < v.1.val := by
          by_contra hge
          exact hv (onPath_of_isAncestor (isAncestor_total_of_ancestor hvu hu0I (by omega)) hu0)
        exact hfull _ uI' v ⟨pI, hpI, rfl⟩ hvu (Or.inr ⟨u0, hb0, fun heq => by subst heq; omega,
          isAncestor_total_of_ancestor hu0I hvu (Nat.le_of_lt hlt)⟩)
      rcases hby with ⟨pZ, hpZ, hpZa⟩ | ⟨uZ', ⟨pZ, hpZ, hpZa⟩, hne, huv⟩
      · have hp := oramStep_src (some Z) zSt addr op newLeaf (Or.inl hpZ)
        rw [hpZa] at hp; exact hdone hp
      · by_cases huZ : onPath oldLeaf uZ' = true
        · have hp := oramStep_src (some Z) zSt addr op newLeaf (Or.inr ⟨uZ', by rwa [hpos], hpZ⟩)
          rw [hpZa] at hp; exact hdone hp
        · rw [houtZ uZ' (Bool.eq_false_iff.mpr huZ)] at hpZ
          exact hfull _ uI' v ⟨pI, hpI, rfl⟩ hvu (Or.inr ⟨uZ', ⟨pZ, hpZ, hpZa⟩, hne, huv⟩)
private lemma inSub_le_one {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (v : PathNode L) (a : Fin N) :
    (∑ u : PathNode L, if isAncestor v u then (st.tree u).countP (·.1 == a) else 0) ≤ 1 := by
  have := hinv.2.1 a
  have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    (by split_ifs <;> omega : (if isAncestor v u then (st.tree u).countP (·.1 == a) else 0) ≤
      (st.tree u).countP (·.1 == a))
  omega
private lemma inSub_eq_one_iff {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (v : PathNode L) (a : Fin N) :
    (∑ u : PathNode L, if isAncestor v u then (st.tree u).countP (·.1 == a) else 0) = 1 ↔
      ∃ u, isAncestor v u = true ∧ inBucket st a u := by
  have := inSub_le_one hinv v a; constructor
  · intro heq; obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun u : PathNode L =>
        if isAncestor v u then (st.tree u).countP (·.1 == a) else 0) (by rw [heq]; omega)
    split_ifs at hu with hvu
    · obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp (Nat.pos_of_ne_zero hu)
      exact ⟨u, hvu, p, hp, by simpa using hpa⟩
    · exact absurd rfl hu
  · rintro ⟨u, hvu, p, hp, hpa⟩
    have hpos := (countP_pos_iff_exists (fun q : Fin N × Val => q.1 == a) (st.tree u)).mpr
      ⟨p, hp, by simp [hpa]⟩
    have hs := Finset.single_le_sum (f := fun w : PathNode L =>
        if isAncestor v w then (st.tree w).countP (·.1 == a) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    simp only [hvu, ↓reduceIte] at hs; omega
private lemma coupled_counts_eq {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) :
    (∀ v : PathNode L, (zSt.tree v).length = ((postProcess Z infSt).tree v).length) ∧
      zSt.stash.length = (postProcess Z infSt).stash.length := by
  rcases hc with ⟨hzInv, hiInv, hinfStash, _, hanc, hfull⟩
  let sc := fun (st : PathORAMState L N Val) (v : PathNode L) =>
    ∑ u : PathNode L, if isAncestor v u then (st.tree u).length else 0
  have hsum : ∀ (st : PathORAMState L N Val) v, sc st v = ∑ a : Fin N, ∑ u : PathNode L,
      if isAncestor v u then (st.tree u).countP (·.1 == a) else 0 := fun st v => by
    dsimp [sc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [length_eq_sum_countP]
  have hsub_le : ∀ v, sc zSt v ≤ sc infSt v := fun v => by
    rw [hsum, hsum]; refine Finset.sum_le_sum fun a _ => ?_
    have := inSub_le_one hzInv v a; have := inSub_le_one hiInv v a
    by_cases hz : (∑ u : PathNode L, if isAncestor v u then
        (zSt.tree u).countP (·.1 == a) else 0) = 0; · omega
    obtain ⟨uZ, hvuZ, hbuZ⟩ := (inSub_eq_one_iff hzInv v a).mp (by omega)
    obtain ⟨_, hp, _⟩ | ⟨uI, hbuI⟩ := oramInv_exists_loc hiInv a
    · rw [hinfStash] at hp; cases hp
    · have := (inSub_eq_one_iff hiInv v a).mpr ⟨uI, isAncestor_trans hvuZ
        (hanc a uI uZ hbuI hbuZ), hbuI⟩; omega
  have hexc : ∀ v, sc zSt v < sc infSt v → (zSt.tree v).length = Z := fun v hlt => by
    rw [hsum, hsum] at hlt; obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hlt
    have := inSub_le_one hzInv v a; have := inSub_le_one hiInv v a
    obtain ⟨uI, hvuI, hbuI⟩ := (inSub_eq_one_iff hiInv v a).mp (by omega)
    obtain hst | ⟨uZ, hbuZ⟩ := oramInv_exists_loc hzInv a
    · exact hfull a uI v hbuI hvuI (Or.inl hst)
    · have hnot : isAncestor v uZ = false := Bool.eq_false_iff.mpr fun hc => by
        have := (inSub_eq_one_iff hzInv v a).mpr ⟨uZ, hc, hbuZ⟩; omega
      have huZI := hanc a uI uZ hbuI hbuZ
      have hlt' : uZ.1.val < v.1.val := by
        by_contra hge; have := isAncestor_total_of_ancestor hvuI huZI (by omega)
        simp [this] at hnot
      exact hfull a uI v hbuI hvuI (Or.inr ⟨uZ, hbuZ, fun heq => by subst heq; omega,
        isAncestor_total_of_ancestor huZI hvuI (Nat.le_of_lt hlt')⟩)
  have hind : ∀ d (v : PathNode L), L - v.1.val = d →
      (zSt.tree v).length = ((postProcess Z infSt).tree v).length ∧
        sc infSt v - sc zSt v = ((postProcessPool Z infSt.tree v).drop Z).length := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro v _; rw [postProcess]; dsimp only
      have hs : (zSt.tree v).length + (sc infSt v - sc zSt v) =
          (postProcessPool Z infSt.tree v).length := by
        by_cases hvL : v.1.val < L
        · have hL := ih _ (by simp [leftChild]; omega) (leftChild v hvL) rfl
          have hR := ih _ (by simp [rightChild]; omega) (rightChild v hvL) rfl
          have hsz := sum_isAncestor_split v hvL (fun u => (zSt.tree u).length)
          have hsi := sum_isAncestor_split v hvL (fun u => (infSt.tree u).length)
          change sc zSt v = _ + sc zSt _ + sc zSt _ at hsz
          change sc infSt v = _ + sc infSt _ + sc infSt _ at hsi
          have := hsub_le (leftChild v hvL); have := hsub_le (rightChild v hvL); have := hsub_le v
          rw [postProcessPool]; split_ifs
          rw [List.length_append, List.length_append, ← hL.2, ← hR.2, hsz, hsi]; omega
        · have hv_eq : v.1.val = L := by have := Nat.lt_succ_iff.mp v.1.isLt; omega
          rw [postProcessPool]; split_ifs; have hle := hsub_le v
          rw [show sc zSt v = (zSt.tree v).length from sum_isAncestor_leaf hv_eq _,
            show sc infSt v = (infSt.tree v).length from sum_isAncestor_leaf hv_eq _] at hle ⊢
          omega
      have := hsub_le v; have hzle := hzInv.1 Z rfl v
      by_cases hpos : 0 < sc infSt v - sc zSt v
      · have heq := hexc v (by omega); simp only [List.length_take, List.length_drop]; omega
      · have hz0 : sc infSt v - sc zSt v = 0 := by omega
        simp only [List.length_take, List.length_drop, hz0]; omega
  refine ⟨fun v => (hind _ v rfl).1, ?_⟩
  have hre := (hind (L - (rootNode L).1.val) (rootNode L) rfl).2
  have htot : ∀ {cap} {st : PathORAMState L N Val}, ORAMInvariant cap mem st →
      st.stash.length + sc st (rootNode L) = N := @fun _ st hi => by
    rw [length_eq_sum_countP, hsum, ← Finset.sum_add_distrib]
    have hs1 : ∀ a : Fin N, st.stash.countP (·.1 == a) + (∑ u : PathNode L,
        if isAncestor (rootNode L) u then (st.tree u).countP (·.1 == a) else 0) = 1 :=
      fun a => by simpa [isAncestor_rootNode] using hi.2.1 a
    simp [hs1]
  have := htot hzInv; have := htot hiInv; have hinf0 : infSt.stash.length = 0 := by simp [hinfStash]
  have hpost : (postProcess Z infSt).stash.length =
      ((postProcessPool Z infSt.tree (rootNode L)).drop Z).length := by
    dsimp [postProcess]; rw [hinfStash, List.nil_append]
  omega

/-- **Stefanov+ Lemma 1**: deterministic step-by-step equivalence between `Z`-Path ORAM
(initialized via `initPathORAMState Z pm₀ mem₀`) and bottom-up post-processing of infinite-bucket
ORAM (initialized via `initInfState pm₀ mem₀`): access patterns, read outputs, position maps,
bucket lengths, and stash length agree identically at every step. -/
theorem pathORAM_eq_postProcess_infORAM {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val)
    (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)) :
    let zRes := oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh
    let infRes := oramRun none (initInfState pm₀ mem₀) ops fresh
    zRes.1 = infRes.1 ∧ zRes.2.1 = infRes.2.1 ∧ zRes.2.2.posMap = infRes.2.2.posMap ∧
      (∀ v : PathNode L, (zRes.2.2.tree v).length = ((postProcess Z infRes.2.2).tree v).length) ∧
      zRes.2.2.stash.length = overflow Z (fun v => (infRes.2.2.tree v).length) := by
  have hc0 : CoupledStates Z mem₀ (initPathORAMState Z pm₀ mem₀) (initInfState pm₀ mem₀) :=
    postProcess_coupled Z (initInfState_invariant pm₀ mem₀) rfl
  suffices hrun : ∀ (q' : ℕ) (mem : Fin N → Val) (zSt infSt : PathORAMState L N Val),
      CoupledStates Z mem zSt infSt → ∀ (ops' : Fin q' → Fin N × Option Val)
      (fresh' : Fin q' → Fin (2 ^ L)), let zR := oramRun (some Z) zSt ops' fresh'
      let infR := oramRun none infSt ops' fresh'
      zR.1 = infR.1 ∧ zR.2.1 = infR.2.1 ∧ CoupledStates Z (evalMem mem ops').2 zR.2.2 infR.2.2 by
    obtain ⟨hp, hv, hc⟩ := hrun q mem₀ _ _ hc0 ops fresh; have hcnt := coupled_counts_eq hc
    exact ⟨hp, hv, hc.2.2.2.1, hcnt.1,
      hcnt.2.trans (postProcess_stash_length_eq_overflow Z _ hc.2.2.1)⟩
  intro q'; induction q' with
  | zero => intro _ _ _ hc _ _; exact ⟨rfl, rfl, hc⟩
  | succ q' ih =>
    intro mem zSt infSt hc ops' fresh'; dsimp only [oramRun, evalMem]
    have hs := oramStep_coupled_preserved hc (ops' 0).1 (ops' 0).2 (fresh' 0)
    obtain ⟨hp, hv, hc'⟩ := ih _ _ _ hs.2.2 (fun i => ops' i.succ) (fun i => fresh' i.succ)
    exact ⟨funext (Fin.cases hs.1 (fun j => congrFun hp j)),
      funext (Fin.cases hs.2.1 (fun j => congrFun hv j)), hc'⟩


end PaperLib.InformationTheory.Cryptography.ObliviousRAM
