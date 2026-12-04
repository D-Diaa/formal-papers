module

public import PaperLib.ModelTheory.GuardedFragment.Interpolation

/-!
# Tree-Like Guarded Bisimulation Amalgamation

This module constructs the tree-like guarded bisimulation amalgamation of two first-order
structures `M₁` and `M₂` over a language `L` relative to an abstract guarded bisimulation
invariant `P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop`, proved completely under standard Lean
axioms.

## Main definitions

- `PaperLib.ModelTheory.GuardedFragment.RawTreeNode`: inductive syntax of tree nodes recording
  back-and-forth guarded extensions from a root assignment pair.
- `PaperLib.ModelTheory.GuardedFragment.AmalgamTreeCarrier`: carrier
  `Option (RawTreeNode M₁ M₂ × ℕ)` of the tree-like amalgam.
- `PaperLib.ModelTheory.GuardedFragment.nodeSlots`, `PaperLib.ModelTheory.GuardedFragment.nodeBase`,
  `PaperLib.ModelTheory.GuardedFragment.nodeLeft`, `PaperLib.ModelTheory.GuardedFragment.nodeRight`,
  `PaperLib.ModelTheory.GuardedFragment.IsAdmissibleTreeNode`,
  `PaperLib.ModelTheory.GuardedFragment.ValidNode`, `PaperLib.ModelTheory.GuardedFragment.rootNode`:
  active natural-number variable slots, fresh-variable base indices, local assignments, node
  admissibility, and the root node.
- `PaperLib.ModelTheory.GuardedFragment.embedSlot`, `PaperLib.ModelTheory.GuardedFragment.projLeft`,
  `PaperLib.ModelTheory.GuardedFragment.projRight`: slot embedding into the amalgam carrier and left
  and right projections back into `M₁` and `M₂`.
- `PaperLib.ModelTheory.GuardedFragment.amalgamStructure`: `L`-structure on `AmalgamTreeCarrier`
  routing relation symbols in `Sigma₀ ∪ Δ₁` to `M₁` and symbols outside `Sigma₀ ∪ Δ₁` to `M₂`.
- `PaperLib.ModelTheory.GuardedFragment.ValidNode.stepLeft`,
  `PaperLib.ModelTheory.GuardedFragment.ValidNode.stepRight`: single-step Zig and Zag extensions of
  a valid tree node.

## Main results

- `PaperLib.ModelTheory.GuardedFragment.projLeft_embedSlot` and
  `PaperLib.ModelTheory.GuardedFragment.projRight_embedSlot`: projections invert admissible slot
  embeddings onto the corresponding local assignments.
- `PaperLib.ModelTheory.GuardedFragment.amalgam_realize_left_iff` and
  `PaperLib.ModelTheory.GuardedFragment.amalgam_realize_right_iff`: satisfaction of well-guarded
  $\mathrm{GF}$ formulas over `Sigma₀ ∪ Δ₁` (respectively `Sigma₀ ∪ Δ₂` for disjoint `Δ₁`, `Δ₂`)
  in the amalgam agrees with satisfaction in `M₁` (respectively `M₂`) under projection.
- `PaperLib.ModelTheory.GuardedFragment.exists_amalgam_of_bisim`: existential tree-like guarded
  bisimulation amalgamation theorem.

## References

- Eva Hoogland and Maarten Marx (2002), *Interpolation and Definability in Guarded Fragments*,
  Studia Logica 70(3), pp. 373–409.
- Hajnal Andréka, István Németi, and Johan van Benthem (1998), *Modal languages and bounded
  fragments of predicate logic*, Journal of Philosophical Logic 27(3).
-/

public section

namespace PaperLib.ModelTheory.GuardedFragment

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

section TreeStructure

variable {M₁ : Type w₁} {M₂ : Type w₂}

/-- A node in the back-and-forth unfolding tree witnessing a guarded bisimulation between `M₁`
and `M₂`. -/
inductive RawTreeNode (M₁ : Type w₁) (M₂ : Type w₂) : Type (max w₁ w₂)
  | root : RawTreeNode M₁ M₂
  | step (parent : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ)
      (α : ℕ → M₁) (β : ℕ → M₂) : RawTreeNode M₁ M₂

/-- Carrier of the tree-like guarded bisimulation amalgam of `M₁` and `M₂`, with `none` providing
a canonical inhabitant. -/
abbrev AmalgamTreeCarrier (M₁ : Type w₁) (M₂ : Type w₂) : Type (max w₁ w₂) :=
  Option (RawTreeNode M₁ M₂ × ℕ)

/-- The finite set of active natural-number variable slots at a tree node `u`, starting from `S₀`
at the root and adding `m` fresh shifted slots at each step. -/
def nodeSlots (S₀ : Finset ℕ) : RawTreeNode M₁ M₂ → Finset ℕ
  | .root => S₀
  | .step u K m _ _ =>
      K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ ((nodeSlots S₀ u).sup id + 1) + j.1)

/-- Strict upper bound on all active slots of `u`, used as the base index for fresh variables in
any child step of `u`. -/
def nodeBase (S₀ : Finset ℕ) (u : RawTreeNode M₁ M₂) : ℕ :=
  (nodeSlots S₀ u).sup id + 1

@[simp]
theorem nodeSlots_root (S₀ : Finset ℕ) :
    nodeSlots S₀ (.root : RawTreeNode M₁ M₂) = S₀ := by
  unfold nodeSlots
  rfl

@[simp]
theorem nodeSlots_step (S₀ : Finset ℕ) (u : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ)
    (α : ℕ → M₁) (β : ℕ → M₂) :
    nodeSlots S₀ (.step u K m α β) =
      K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ u + j.1) := by
  unfold nodeSlots nodeBase
  rfl

/-- Every active slot of `u` is strictly below `nodeBase S₀ u`. -/
theorem lt_nodeBase {S₀ : Finset ℕ} {u : RawTreeNode M₁ M₂} {k : ℕ}
    (hk : k ∈ nodeSlots S₀ u) : k < nodeBase S₀ u := by
  unfold nodeBase
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)

/-- The local left assignment into `M₁` attached to a tree node. -/
def nodeLeft (α₀ : ℕ → M₁) : RawTreeNode M₁ M₂ → (ℕ → M₁)
  | .root => α₀
  | .step _ _ _ α _ => α

/-- The local right assignment into `M₂` attached to a tree node. -/
def nodeRight (β₀ : ℕ → M₂) : RawTreeNode M₁ M₂ → (ℕ → M₂)
  | .root => β₀
  | .step _ _ _ _ β => β

@[simp]
theorem nodeLeft_root (α₀ : ℕ → M₁) :
    nodeLeft α₀ (.root : RawTreeNode M₁ M₂) = α₀ := by
  unfold nodeLeft
  rfl

@[simp]
theorem nodeLeft_step (α₀ : ℕ → M₁) (u : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ)
    (α : ℕ → M₁) (β : ℕ → M₂) :
    nodeLeft α₀ (.step u K m α β) = α := by
  unfold nodeLeft
  rfl

@[simp]
theorem nodeRight_root (β₀ : ℕ → M₂) :
    nodeRight β₀ (.root : RawTreeNode M₁ M₂) = β₀ := by
  unfold nodeRight
  rfl

@[simp]
theorem nodeRight_step (β₀ : ℕ → M₂) (u : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ)
    (α : ℕ → M₁) (β : ℕ → M₂) :
    nodeRight β₀ (.step u K m α β) = β := by
  unfold nodeRight
  rfl

/-- Admissibility of a tree node with respect to initial data `(S₀, α₀, β₀)` and a bisimulation
invariant `P`: every node realizes `P` on its active slots and agrees with its parent on the shared
slots `K`. -/
def IsAdmissibleTreeNode (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop) : RawTreeNode M₁ M₂ → Prop
  | .root => P S₀ α₀ β₀
  | .step u K m α β =>
      IsAdmissibleTreeNode S₀ α₀ β₀ P u ∧ K ⊆ nodeSlots S₀ u ∧
        (∀ k ∈ K, α k = nodeLeft α₀ u k ∧ β k = nodeRight β₀ u k) ∧
        P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ u + j.1)) α β

@[simp]
theorem isAdmissibleTreeNode_root (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop) :
    IsAdmissibleTreeNode S₀ α₀ β₀ P .root ↔ P S₀ α₀ β₀ := by
  unfold IsAdmissibleTreeNode
  rfl

/-- Characterization of admissibility for a step node `.step u K m α β`. -/
theorem isAdmissibleTreeNode_step (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop) (u : RawTreeNode M₁ M₂) (K : Finset ℕ)
    (m : ℕ) (α : ℕ → M₁) (β : ℕ → M₂) :
    IsAdmissibleTreeNode S₀ α₀ β₀ P (.step u K m α β) ↔
      IsAdmissibleTreeNode S₀ α₀ β₀ P u ∧ K ⊆ nodeSlots S₀ u ∧
        (∀ k ∈ K, α k = nodeLeft α₀ u k ∧ β k = nodeRight β₀ u k) ∧
        P (nodeSlots S₀ (.step u K m α β)) α β := by
  conv_lhs => unfold IsAdmissibleTreeNode
  rw [nodeSlots_step]

/-- Every admissible tree node realizes `P` on its active slots and local assignments. -/
theorem IsAdmissibleTreeNode.realizeP {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} {w : RawTreeNode M₁ M₂}
    (hw : IsAdmissibleTreeNode S₀ α₀ β₀ P w) :
    P (nodeSlots S₀ w) (nodeLeft α₀ w) (nodeRight β₀ w) := by
  cases w with
  | root =>
    rw [isAdmissibleTreeNode_root] at hw
    simpa [nodeSlots_root, nodeLeft_root, nodeRight_root] using hw
  | step u K m α β =>
    rw [isAdmissibleTreeNode_step] at hw
    simpa [nodeLeft_step, nodeRight_step] using hw.2.2.2

/-- Subtype of admissible tree nodes with respect to `(S₀, α₀, β₀, P)`. -/
abbrev ValidNode (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop) : Type (max w₁ w₂) :=
  { w : RawTreeNode M₁ M₂ // IsAdmissibleTreeNode S₀ α₀ β₀ P w }

/-- The canonical root node of a tree-like amalgam, given `P S₀ α₀ β₀`. -/
def rootNode {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) :
    ValidNode S₀ α₀ β₀ P :=
  ⟨.root, (isAdmissibleTreeNode_root S₀ α₀ β₀ P).mpr hP₀⟩

@[simp]
theorem rootNode_val {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) :
    (rootNode hP₀).1 = .root := by
  unfold rootNode
  rfl

/-- Active slots of `rootNode` equal `S₀`. -/
theorem nodeSlots_rootNode {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) :
    nodeSlots S₀ (rootNode hP₀).1 = S₀ := by
  rw [rootNode_val, nodeSlots_root]

/-- Left assignment attached to `rootNode` equals `α₀`. -/
theorem nodeLeft_rootNode {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) :
    nodeLeft α₀ (rootNode hP₀).1 = α₀ := by
  rw [rootNode_val, nodeLeft_root]

/-- Right assignment attached to `rootNode` equals `β₀`. -/
theorem nodeRight_rootNode {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) :
    nodeRight β₀ (rootNode hP₀).1 = β₀ := by
  rw [rootNode_val, nodeRight_root]

/-- Embeds a variable slot `i` at tree node `w` into `AmalgamTreeCarrier M₁ M₂`, sharing retained
slots `K` directly with the parent node. -/
def embedSlot (S₀ : Finset ℕ) : RawTreeNode M₁ M₂ → ℕ → AmalgamTreeCarrier M₁ M₂
  | .root, i => if i ∈ S₀ then some (.root, i) else none
  | w@(.step u K m _ _), i =>
      if i ∈ K then embedSlot S₀ u i
      else if nodeBase S₀ u ≤ i ∧ i < nodeBase S₀ u + m then some (w, i - nodeBase S₀ u)
      else none

@[simp]
theorem embedSlot_root_of_mem (S₀ : Finset ℕ) {i : ℕ} (hi : i ∈ S₀) :
    embedSlot S₀ (.root : RawTreeNode M₁ M₂) i = some (.root, i) := by
  unfold embedSlot
  simp [hi]

@[simp]
theorem embedSlot_root_of_notMem (S₀ : Finset ℕ) {i : ℕ} (hi : i ∉ S₀) :
    embedSlot S₀ (.root : RawTreeNode M₁ M₂) i = none := by
  unfold embedSlot
  simp [hi]

@[simp]
theorem embedSlot_step_of_mem (S₀ : Finset ℕ) (u : RawTreeNode M₁ M₂) {K : Finset ℕ} (m : ℕ)
    (α : ℕ → M₁) (β : ℕ → M₂) {i : ℕ} (hi : i ∈ K) :
    embedSlot S₀ (.step u K m α β) i = embedSlot S₀ u i := by
  conv_lhs => unfold embedSlot
  simp [hi]

/-- Embedding of a fresh shifted slot `nodeBase S₀ u + j.1` at a step node `.step u K m α β`
whenever `K ⊆ nodeSlots S₀ u`. -/
theorem embedSlot_step_shift (S₀ : Finset ℕ) {u : RawTreeNode M₁ M₂} {K : Finset ℕ}
    (hK : K ⊆ nodeSlots S₀ u) (m : ℕ) (α : ℕ → M₁) (β : ℕ → M₂) (j : Fin m) :
    embedSlot S₀ (.step u K m α β) (nodeBase S₀ u + j.1) =
      some (.step u K m α β, j.1) := by
  have hnot : nodeBase S₀ u + j.1 ∉ K := by
    intro hmem
    have hlt := lt_nodeBase (hK hmem)
    omega
  have hrange : nodeBase S₀ u ≤ nodeBase S₀ u + j.1 ∧
      nodeBase S₀ u + j.1 < nodeBase S₀ u + m := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  unfold embedSlot
  simp [hnot, hrange]

/-- Left projection from the amalgam carrier into `M₁`. -/
noncomputable def projLeft [Nonempty M₁] (S₀ : Finset ℕ) (α₀ : ℕ → M₁) :
    AmalgamTreeCarrier M₁ M₂ → M₁
  | none => Classical.arbitrary M₁
  | some (.root, i) => α₀ i
  | some (.step u _ _ α _, j) => α (nodeBase S₀ u + j)

/-- Right projection from the amalgam carrier into `M₂`. -/
noncomputable def projRight [Nonempty M₂] (S₀ : Finset ℕ) (β₀ : ℕ → M₂) :
    AmalgamTreeCarrier M₁ M₂ → M₂
  | none => Classical.arbitrary M₂
  | some (.root, i) => β₀ i
  | some (.step u _ _ _ β, j) => β (nodeBase S₀ u + j)

@[simp]
theorem projLeft_some_root [Nonempty M₁] (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (i : ℕ) :
    projLeft S₀ α₀ (some ((.root : RawTreeNode M₁ M₂), i)) = α₀ i := by
  unfold projLeft
  rfl

@[simp]
theorem projLeft_some_step [Nonempty M₁] (S₀ : Finset ℕ) (α₀ : ℕ → M₁)
    (u : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ) (α : ℕ → M₁) (β : ℕ → M₂) (j : ℕ) :
    projLeft S₀ α₀ (some (.step u K m α β, j)) = α (nodeBase S₀ u + j) := by
  unfold projLeft
  rfl

@[simp]
theorem projRight_some_root [Nonempty M₂] (S₀ : Finset ℕ) (β₀ : ℕ → M₂) (i : ℕ) :
    projRight S₀ β₀ (some ((.root : RawTreeNode M₁ M₂), i)) = β₀ i := by
  unfold projRight
  rfl

@[simp]
theorem projRight_some_step [Nonempty M₂] (S₀ : Finset ℕ) (β₀ : ℕ → M₂)
    (u : RawTreeNode M₁ M₂) (K : Finset ℕ) (m : ℕ) (α : ℕ → M₁) (β : ℕ → M₂) (j : ℕ) :
    projRight S₀ β₀ (some (.step u K m α β, j)) = β (nodeBase S₀ u + j) := by
  unfold projRight
  rfl

/-- On any admissible tree node and any active slot `i ∈ nodeSlots S₀ w`, `projLeft` inverts
`embedSlot` back to `nodeLeft α₀ w i`. -/
theorem projLeft_embedSlot [Nonempty M₁] {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} {w : RawTreeNode M₁ M₂}
    (hw : IsAdmissibleTreeNode S₀ α₀ β₀ P w) {i : ℕ} (hi : i ∈ nodeSlots S₀ w) :
    projLeft S₀ α₀ (embedSlot S₀ w i) = nodeLeft α₀ w i := by
  induction w generalizing i with
  | root =>
    rw [nodeSlots_root] at hi
    rw [embedSlot_root_of_mem S₀ hi, projLeft_some_root, nodeLeft_root]
  | step u K m α β ih =>
    rw [isAdmissibleTreeNode_step] at hw
    rcases hw with ⟨hwu, hK, hAgree, _⟩
    rw [nodeSlots_step, Finset.mem_union] at hi
    by_cases hiK : i ∈ K
    · rw [embedSlot_step_of_mem S₀ u m α β hiK, ih hwu (hK hiK), nodeLeft_step, (hAgree i hiK).1]
    · rcases hi with hiK' | hiShift
      · exact (hiK hiK').elim
      · rw [Finset.mem_image] at hiShift
        rcases hiShift with ⟨j, _, rfl⟩
        rw [embedSlot_step_shift S₀ hK m α β j, projLeft_some_step, nodeLeft_step]

/-- On any admissible tree node and any active slot `i ∈ nodeSlots S₀ w`, `projRight` inverts
`embedSlot` back to `nodeRight β₀ w i`. -/
theorem projRight_embedSlot [Nonempty M₂] {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} {w : RawTreeNode M₁ M₂}
    (hw : IsAdmissibleTreeNode S₀ α₀ β₀ P w) {i : ℕ} (hi : i ∈ nodeSlots S₀ w) :
    projRight S₀ β₀ (embedSlot S₀ w i) = nodeRight β₀ w i := by
  induction w generalizing i with
  | root =>
    rw [nodeSlots_root] at hi
    rw [embedSlot_root_of_mem S₀ hi, projRight_some_root, nodeRight_root]
  | step u K m α β ih =>
    rw [isAdmissibleTreeNode_step] at hw
    rcases hw with ⟨hwu, hK, hAgree, _⟩
    rw [nodeSlots_step, Finset.mem_union] at hi
    by_cases hiK : i ∈ K
    · rw [embedSlot_step_of_mem S₀ u m α β hiK, ih hwu (hK hiK), nodeRight_step, (hAgree i hiK).2]
    · rcases hi with hiK' | hiShift
      · exact (hiK hiK').elim
      · rw [Finset.mem_image] at hiShift
        rcases hiShift with ⟨j, _, rfl⟩
        rw [embedSlot_step_shift S₀ hK m α β j, projRight_some_step, nodeRight_step]

/-- `projLeft` inverts `embedSlot` on `rootNode` back to `α₀` for all `k ∈ S₀`. -/
theorem projLeft_embedSlot_rootNode [Nonempty M₁] {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) {k : ℕ} (hk : k ∈ S₀) :
    projLeft S₀ α₀ (embedSlot S₀ (rootNode hP₀).1 k) = α₀ k := by
  rw [rootNode_val, embedSlot_root_of_mem S₀ hk, projLeft_some_root]

/-- `projRight` inverts `embedSlot` on `rootNode` back to `β₀` for all `k ∈ S₀`. -/
theorem projRight_embedSlot_rootNode [Nonempty M₂] {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop} (hP₀ : P S₀ α₀ β₀) {k : ℕ} (hk : k ∈ S₀) :
    projRight S₀ β₀ (embedSlot S₀ (rootNode hP₀).1 k) = β₀ k := by
  rw [rootNode_val, embedSlot_root_of_mem S₀ hk, projRight_some_root]

end TreeStructure

section Amalgamation

/-- The amalgamated `L`-structure on `AmalgamTreeCarrier M₁ M₂` induced by
`(Sigma₀, Δ₁, P, S₀, α₀, β₀)`: relation tuples must be covered by some admissible tree node, with
`Sigma₀ ∪ Δ₁` evaluated via `projLeft` in `M₁` and all other relations evaluated via `projRight`
in `M₂`. -/
@[instance_reducible]
noncomputable def amalgamStructure (L : Language.{u, v}) {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂) :
    L.Structure (AmalgamTreeCarrier M₁ M₂) where
  funMap _ _ := none
  RelMap {n} R d :=
    (∃ w : RawTreeNode M₁ M₂, IsAdmissibleTreeNode S₀ α₀ β₀ P w ∧
      ∀ i : Fin n, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = d i) ∧
    ((⟨n, R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ → Structure.RelMap R (projLeft S₀ α₀ ∘ d)) ∧
    ((⟨n, R⟩ : Σ k, L.Relations k) ∉ Sigma₀ ∪ Δ₁ → Structure.RelMap R (projRight S₀ β₀ ∘ d))

@[simp]
theorem amalgamStructure_funMap (L : Language.{u, v}) {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    {n : ℕ} (f : L.Functions n) (d : Fin n → AmalgamTreeCarrier M₁ M₂) :
    @Structure.funMap L (AmalgamTreeCarrier M₁ M₂)
      (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) n f d = none := by
  unfold amalgamStructure
  rfl

/-- Relational interpretation of `amalgamStructure`. -/
theorem amalgamStructure_relMap_iff (L : Language.{u, v}) {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    {n : ℕ} (R : L.Relations n) (d : Fin n → AmalgamTreeCarrier M₁ M₂) :
    @Structure.RelMap L (AmalgamTreeCarrier M₁ M₂)
      (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) n R d ↔
      (∃ w : RawTreeNode M₁ M₂, IsAdmissibleTreeNode S₀ α₀ β₀ P w ∧
        ∀ i : Fin n, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = d i) ∧
      ((⟨n, R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ → Structure.RelMap R (projLeft S₀ α₀ ∘ d)) ∧
      ((⟨n, R⟩ : Σ k, L.Relations k) ∉ Sigma₀ ∪ Δ₁ →
        Structure.RelMap R (projRight S₀ β₀ ∘ d)) := by
  unfold amalgamStructure
  rfl

/-- Simplified relational interpretation of `amalgamStructure` for symbols in `Sigma₀ ∪ Δ₁`. -/
theorem amalgamStructure_relMap_of_mem (L : Language.{u, v}) {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    {n : ℕ} {R : L.Relations n} (hR : (⟨n, R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁)
    (d : Fin n → AmalgamTreeCarrier M₁ M₂) :
    @Structure.RelMap L (AmalgamTreeCarrier M₁ M₂)
      (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) n R d ↔
      (∃ w : RawTreeNode M₁ M₂, IsAdmissibleTreeNode S₀ α₀ β₀ P w ∧
        ∀ i : Fin n, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = d i) ∧
      Structure.RelMap R (projLeft S₀ α₀ ∘ d) := by
  rw [amalgamStructure_relMap_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2 hR⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2, fun hnot ↦ (hnot hR).elim⟩⟩

/-- Simplified relational interpretation of `amalgamStructure` for symbols outside `Sigma₀ ∪ Δ₁`. -/
theorem amalgamStructure_relMap_of_notMem (L : Language.{u, v}) {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (S₀ : Finset ℕ) (α₀ : ℕ → M₁) (β₀ : ℕ → M₂)
    {n : ℕ} {R : L.Relations n} (hR : (⟨n, R⟩ : Σ k, L.Relations k) ∉ Sigma₀ ∪ Δ₁)
    (d : Fin n → AmalgamTreeCarrier M₁ M₂) :
    @Structure.RelMap L (AmalgamTreeCarrier M₁ M₂)
      (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) n R d ↔
      (∃ w : RawTreeNode M₁ M₂, IsAdmissibleTreeNode S₀ α₀ β₀ P w ∧
        ∀ i : Fin n, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = d i) ∧
      Structure.RelMap R (projRight S₀ β₀ ∘ d) := by
  rw [amalgamStructure_relMap_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3 hR⟩,
    fun ⟨h1, h3⟩ ↦ ⟨h1, fun hmem ↦ (hR hmem).elim, fun _ ↦ h3⟩⟩

section StepLeft

variable {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁]

/-- Extends an admissible tree node by one forward (Zig) guarded step. -/
noncomputable def ValidNode.stepLeft
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂) :
    ValidNode S₀ α₀ β₀ P :=
  let hbase : ∀ k ∈ K, k < nodeBase S₀ w.1 := fun _ hk ↦ lt_nodeBase (hK hk)
  let hex := hZig w.2.realizeP hK hbase hGR hGvars hAgree hG
  let β₂ := Classical.choose hex
  have hβ₂ : (∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) ∧
      P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1)) α₂ β₂ :=
    Classical.choose_spec hex
  ⟨.step w.1 K m α₂ β₂, (isAdmissibleTreeNode_step S₀ α₀ β₀ P w.1 K m α₂ β₂).mpr
    ⟨w.2, hK, fun k hk ↦ ⟨hAgree k hk, hβ₂.1 k hk⟩, by simpa [nodeSlots_step] using hβ₂.2⟩⟩

/-- Active slots of a `ValidNode.stepLeft` extension. -/
theorem ValidNode.nodeSlots_stepLeft
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂) :
    nodeSlots S₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1 =
      K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1) := by
  unfold ValidNode.stepLeft
  rw [nodeSlots_step]

/-- Retained slots `K` map identically under `embedSlot` across `ValidNode.stepLeft`. -/
theorem ValidNode.embedSlot_stepLeft_of_mem
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂)
    {k : ℕ} (hk : k ∈ K) :
    embedSlot S₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1 k = embedSlot S₀ w.1 k := by
  unfold ValidNode.stepLeft
  exact embedSlot_step_of_mem S₀ w.1 m α₂ _ hk

/-- Fresh shifted slots map to the step node under `embedSlot` across `ValidNode.stepLeft`. -/
theorem ValidNode.embedSlot_stepLeft_shift
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂)
    (j : Fin m) :
    embedSlot S₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1
      (nodeBase S₀ w.1 + j.1) =
        some ((w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1, j.1) := by
  unfold ValidNode.stepLeft
  exact embedSlot_step_shift S₀ hK m α₂ _ j

/-- Left local assignment of a `ValidNode.stepLeft` extension equals `α₂`. -/
theorem ValidNode.nodeLeft_stepLeft
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂) :
    nodeLeft α₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1 = α₂ := by
  unfold ValidNode.stepLeft
  rw [nodeLeft_step]

/-- `projLeft` inverts `embedSlot` onto `α₂` on all active slots of `ValidNode.stepLeft`. -/
theorem ValidNode.projLeft_embedSlot_stepLeft [Nonempty M₁]
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) (hG : G.Realize α₂)
    {k : ℕ} (hk : k ∈ nodeSlots S₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1) :
    projLeft S₀ α₀ (embedSlot S₀ (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).1 k) =
      α₂ k := by
  rw [projLeft_embedSlot (w.stepLeft Sigma₀ hZig hK hGR hGvars hAgree hG).2 hk,
    ValidNode.nodeLeft_stepLeft]

end StepLeft

section StepRight

variable {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₂]

/-- Extends an admissible tree node by one backward (Zag) guarded step. -/
noncomputable def ValidNode.stepRight
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂) :
    ValidNode S₀ α₀ β₀ P :=
  let hbase : ∀ k ∈ K, k < nodeBase S₀ w.1 := fun _ hk ↦ lt_nodeBase (hK hk)
  let hex := hZag w.2.realizeP hK hbase hGR hGvars hAgree hG
  let α₂ := Classical.choose hex
  have hα₂ : (∀ k ∈ K, α₂ k = nodeLeft α₀ w.1 k) ∧
      P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1)) α₂ β₂ :=
    Classical.choose_spec hex
  ⟨.step w.1 K m α₂ β₂, (isAdmissibleTreeNode_step S₀ α₀ β₀ P w.1 K m α₂ β₂).mpr
    ⟨w.2, hK, fun k hk ↦ ⟨hα₂.1 k hk, hAgree k hk⟩, by simpa [nodeSlots_step] using hα₂.2⟩⟩

/-- Active slots of a `ValidNode.stepRight` extension. -/
theorem ValidNode.nodeSlots_stepRight
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂) :
    nodeSlots S₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1 =
      K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1) := by
  unfold ValidNode.stepRight
  rw [nodeSlots_step]

/-- Retained slots `K` map identically under `embedSlot` across `ValidNode.stepRight`. -/
theorem ValidNode.embedSlot_stepRight_of_mem
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂)
    {k : ℕ} (hk : k ∈ K) :
    embedSlot S₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1 k = embedSlot S₀ w.1 k := by
  unfold ValidNode.stepRight
  exact embedSlot_step_of_mem S₀ w.1 m _ β₂ hk

/-- Fresh shifted slots map to the step node under `embedSlot` across `ValidNode.stepRight`. -/
theorem ValidNode.embedSlot_stepRight_shift
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂)
    (j : Fin m) :
    embedSlot S₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1
      (nodeBase S₀ w.1 + j.1) =
        some ((w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1, j.1) := by
  unfold ValidNode.stepRight
  exact embedSlot_step_shift S₀ hK m _ β₂ j

/-- Right local assignment of a `ValidNode.stepRight` extension equals `β₂`. -/
theorem ValidNode.nodeRight_stepRight
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂) :
    nodeRight β₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1 = β₂ := by
  unfold ValidNode.stepRight
  rw [nodeRight_step]

/-- `projRight` inverts `embedSlot` onto `β₂` on all active slots of `ValidNode.stepRight`. -/
theorem ValidNode.projRight_embedSlot_stepRight [Nonempty M₂]
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    (w : ValidNode S₀ α₀ β₀ P)
    {K : Finset ℕ} (hK : K ⊆ nodeSlots S₀ w.1) {m : ℕ} {G : GFGuard L ℕ}
    (hGR : ⟨G.n, G.R⟩ ∈ Sigma₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ nodeBase S₀ w.1 + j.1))
    {β₂ : ℕ → M₂} (hAgree : ∀ k ∈ K, β₂ k = nodeRight β₀ w.1 k) (hG : G.Realize β₂)
    {k : ℕ} (hk : k ∈ nodeSlots S₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1) :
    projRight S₀ β₀ (embedSlot S₀ (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).1 k) =
      β₂ k := by
  rw [projRight_embedSlot (w.stepRight Sigma₀ hZag hK hGR hGvars hAgree hG).2 hk,
    ValidNode.nodeRight_stepRight]

end StepRight

section Realization

variable {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
  [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]

private lemma relMap_projLeft_iff_projRight
    (Sigma₀ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hAtom : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {n : ℕ} (R : L.Relations n) (ts : Fin n → ℕ),
        ⟨n, R⟩ ∈ Sigma₀ → (∀ i : Fin n, ts i ∈ S) →
        (Structure.RelMap R (α₁ ∘ ts) ↔ Structure.RelMap R (β₁ ∘ ts)))
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {w : RawTreeNode M₁ M₂} (hw : IsAdmissibleTreeNode S₀ α₀ β₀ P w)
    {n : ℕ} (R : L.Relations n) (hR : ⟨n, R⟩ ∈ Sigma₀)
    {d : Fin n → AmalgamTreeCarrier M₁ M₂}
    (hCov : ∀ i : Fin n, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = d i) :
    Structure.RelMap R (projLeft S₀ α₀ ∘ d) ↔ Structure.RelMap R (projRight S₀ β₀ ∘ d) := by
  classical
  let ts : Fin n → ℕ := fun i ↦ Classical.choose (hCov i)
  have htsMem : ∀ i : Fin n, ts i ∈ nodeSlots S₀ w := fun i ↦ (Classical.choose_spec (hCov i)).1
  have htsEq : ∀ i : Fin n, embedSlot S₀ w (ts i) = d i :=
    fun i ↦ (Classical.choose_spec (hCov i)).2
  have hL : projLeft S₀ α₀ ∘ d = nodeLeft α₀ w ∘ ts := funext fun i ↦ by
    simp only [Function.comp_apply, ← htsEq i]
    exact projLeft_embedSlot hw (htsMem i)
  have hR' : projRight S₀ β₀ ∘ d = nodeRight β₀ w ∘ ts := funext fun i ↦ by
    simp only [Function.comp_apply, ← htsEq i]
    exact projRight_embedSlot hw (htsMem i)
  rw [hL, hR']
  exact hAtom hw.realizeP R ts hR htsMem

private lemma step_guard_vars_eq {Var : Type w} [DecidableEq Var]
    {Y : Finset Var} {G : GFGuard L Var} (hY : Y ⊆ G.vars)
    (eY : ↥Y ≃ Fin Y.card) (f : Var → ℕ) (base : ℕ) :
    let p : Var → ℕ := fun z ↦ if hz : z ∈ Y then base + (eY ⟨z, hz⟩).1 else f z
    (GFGuard.mk G.n G.R (p ∘ G.ts)).vars =
      (G.vars \ Y).image f ∪
        (Finset.univ : Finset (Fin Y.card)).image (fun j ↦ base + j.1) := by
  intro p
  ext k
  simp only [GFGuard.mem_vars, Function.comp_apply, Finset.mem_union, Finset.mem_image,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hzi : G.ts i ∈ Y
    · right
      refine ⟨eY ⟨G.ts i, hzi⟩, ?_⟩
      simpa [p, hzi] using hi
    · left
      refine ⟨G.ts i, ⟨⟨i, rfl⟩, hzi⟩, ?_⟩
      simpa [p, hzi] using hi
  · rintro (⟨z, ⟨hzG, hzY⟩, rfl⟩ | ⟨j, rfl⟩)
    · rcases hzG with ⟨i, rfl⟩
      exact ⟨i, by simp [p, hzY]⟩
    · have hzY : (eY.symm j).1 ∈ Y := (eY.symm j).2
      have hzG : (eY.symm j).1 ∈ G.vars := hY hzY
      rcases GFGuard.mem_vars.mp hzG with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hzi : G.ts i ∈ Y := hi ▸ hzY
      have hsub : (⟨G.ts i, hzi⟩ : ↥Y) = eY.symm j := Subtype.ext hi
      simp only [p, hzi, ↓reduceDIte, hsub]
      simp

private structure GuardSlotSetup {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {M₁ : Type w₁} {M₂ : Type w₂} (S₀ : Finset ℕ) (w : RawTreeNode M₁ M₂)
    (Y : Finset Var) (G : GFGuard L Var) (g : Var → AmalgamTreeCarrier M₁ M₂) where
  f : Var → ℕ
  hfMem : ∀ z ∈ G.vars \ Y, f z ∈ nodeSlots S₀ w
  hfEq : ∀ z ∈ G.vars \ Y, embedSlot S₀ w (f z) = g z
  K : Finset ℕ
  hK_eq : K = (G.vars \ Y).image f
  hK : K ⊆ nodeSlots S₀ w
  eY : ↥Y ≃ Fin Y.card
  p : Var → ℕ
  hp_eq : ∀ z, p z = if hz : z ∈ Y then nodeBase S₀ w + (eY ⟨z, hz⟩).1 else f z
  Gnat : GFGuard L ℕ
  hGnat_eq : Gnat = ⟨G.n, G.R, p ∘ G.ts⟩
  hGvars : Gnat.vars =
    K ∪ (Finset.univ : Finset (Fin Y.card)).image (fun j ↦ nodeBase S₀ w + j.1)

private noncomputable def mkGuardSlotSetup {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {γ : GFFormula L Var}
    (hYSub : Y ⊆ G.vars) {g : Var → AmalgamTreeCarrier M₁ M₂}
    (hCov : ∀ z ∈ (GFFormula.existsGuarded Y G γ).freeVars,
      ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = g z) :
    GuardSlotSetup S₀ w Y G g := by
  classical
  have hCovSdiff : ∀ z ∈ G.vars \ Y, ∃ k ∈ nodeSlots S₀ w, embedSlot S₀ w k = g z := by
    intro z hz
    apply hCov z
    rw [GFFormula.freeVars_existsGuarded, Finset.mem_sdiff]
    rw [Finset.mem_sdiff] at hz
    exact ⟨Finset.mem_union_left _ hz.1, hz.2⟩
  let f : Var → ℕ := fun z ↦
    if hz : z ∈ G.vars \ Y then Classical.choose (hCovSdiff z hz) else 0
  have hfMem : ∀ z ∈ G.vars \ Y, f z ∈ nodeSlots S₀ w := fun z hz ↦ by
    simp only [f, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hCovSdiff z hz)).1
  have hfEq : ∀ z ∈ G.vars \ Y, embedSlot S₀ w (f z) = g z := fun z hz ↦ by
    simp only [f, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hCovSdiff z hz)).2
  let eY : ↥Y ≃ Fin Y.card := Y.equivFin
  let p : Var → ℕ := fun z ↦ if hz : z ∈ Y then nodeBase S₀ w + (eY ⟨z, hz⟩).1 else f z
  exact
    { f := f
      hfMem := hfMem
      hfEq := hfEq
      K := (G.vars \ Y).image f
      hK_eq := rfl
      hK := Finset.image_subset_iff.mpr hfMem
      eY := eY
      p := p
      hp_eq := fun _ ↦ rfl
      Gnat := ⟨G.n, G.R, p ∘ G.ts⟩
      hGnat_eq := rfl
      hGvars := step_guard_vars_eq hYSub eY f (nodeBase S₀ w) }

private noncomputable def GuardSlotSetup.extendAssign {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {M : Type*} [Nonempty M]
    (base : ℕ → M) (h : Var → M) : ℕ → M :=
  fun k ↦
    if hk₁ : k < nodeBase S₀ w then base k
    else if hk₂ : k < nodeBase S₀ w + Y.card then
      h (st.eY.symm ⟨k - nodeBase S₀ w, by omega⟩).1
    else Classical.arbitrary M

private lemma GuardSlotSetup.extendAssign_agreeK {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {M : Type*} [Nonempty M]
    (base : ℕ → M) (h : Var → M) {k : ℕ} (hk : k ∈ st.K) :
    st.extendAssign base h k = base k := by
  have hlt : k < nodeBase S₀ w := lt_nodeBase (st.hK hk)
  simp [GuardSlotSetup.extendAssign, hlt]

private lemma GuardSlotSetup.extendAssign_comp_p {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {M : Type*} [Nonempty M]
    (base : ℕ → M) (h : Var → M)
    (hBase : ∀ z, (hz : z ∈ G.vars \ Y) → base (st.f z) = h z)
    {z : Var} (hzG : z ∈ G.vars) :
    st.extendAssign base h (st.p z) = h z := by
  rw [st.hp_eq z]
  by_cases hzY : z ∈ Y
  · simp only [hzY, ↓reduceDIte, GuardSlotSetup.extendAssign]
    split_ifs with h1 h2
    · exfalso; omega
    · have hfin : (⟨nodeBase S₀ w + (st.eY ⟨z, hzY⟩).1 - nodeBase S₀ w,
          by omega⟩ : Fin Y.card) = st.eY ⟨z, hzY⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hfin, st.eY.symm_apply_apply]
    · exfalso
      have := (st.eY ⟨z, hzY⟩).2
      omega
  · have hzSdiff : z ∈ G.vars \ Y := Finset.mem_sdiff.mpr ⟨hzG, hzY⟩
    have hlt : st.f z < nodeBase S₀ w := lt_nodeBase (st.hfMem z hzSdiff)
    simp only [hzY, ↓reduceDIte, GuardSlotSetup.extendAssign, hlt]
    exact hBase z hzSdiff

private lemma GuardSlotSetup.realize_Gnat {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {M : Type*} [L.Structure M] [Nonempty M]
    (base : ℕ → M) (h : Var → M)
    (hBase : ∀ z, (hz : z ∈ G.vars \ Y) → base (st.f z) = h z)
    (hG : G.Realize h) :
    st.Gnat.Realize (st.extendAssign base h) := by
  have hcomp : st.extendAssign base h ∘ (st.p ∘ G.ts) = h ∘ G.ts :=
    funext fun i ↦ st.extendAssign_comp_p base h hBase (G.ts_mem_vars i)
  rw [st.hGnat_eq, GFGuard.realize_def]
  rw [GFGuard.realize_def] at hG
  simpa only [hcomp] using hG

private noncomputable def GuardSlotSetup.stepAssign {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) (w' : RawTreeNode M₁ M₂) :
    Var → AmalgamTreeCarrier M₁ M₂ :=
  fun z ↦ if hz : z ∈ Y then embedSlot S₀ w' (nodeBase S₀ w + (st.eY ⟨z, hz⟩).1) else g z

private lemma GuardSlotSetup.stepAssign_notMem {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) (w' : RawTreeNode M₁ M₂) {z : Var} (hz : z ∉ Y) :
    st.stepAssign w' z = g z := by
  simp [GuardSlotSetup.stepAssign, hz]

private lemma GuardSlotSetup.embedSlot_stepAssign {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {w' : RawTreeNode M₁ M₂}
    (hwEmbed : ∀ k ∈ st.K, embedSlot S₀ w' k = embedSlot S₀ w k)
    {z : Var} (hzG : z ∈ G.vars) :
    embedSlot S₀ w' (st.p z) = st.stepAssign w' z := by
  rw [st.hp_eq z]
  by_cases hzY : z ∈ Y
  · simp [GuardSlotSetup.stepAssign, hzY]
  · have hzSdiff : z ∈ G.vars \ Y := Finset.mem_sdiff.mpr ⟨hzG, hzY⟩
    have hfK : st.f z ∈ st.K := by
      rw [st.hK_eq]; exact Finset.mem_image_of_mem st.f hzSdiff
    simp only [GuardSlotSetup.stepAssign, hzY, ↓reduceDIte]
    rw [hwEmbed (st.f z) hfK, st.hfEq z hzSdiff]

private lemma GuardSlotSetup.p_mem_stepSlots {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] {M₁ : Type w₁} {M₂ : Type w₂} {S₀ : Finset ℕ} {w : RawTreeNode M₁ M₂}
    {Y : Finset Var} {G : GFGuard L Var} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (st : GuardSlotSetup S₀ w Y G g) {w' : RawTreeNode M₁ M₂}
    (hwSlots : nodeSlots S₀ w' =
      st.K ∪ (Finset.univ : Finset (Fin Y.card)).image (fun j ↦ nodeBase S₀ w + j.1))
    {z : Var} (hzG : z ∈ G.vars) :
    st.p z ∈ nodeSlots S₀ w' := by
  rw [hwSlots, Finset.mem_union, st.hp_eq z]
  by_cases hzY : z ∈ Y
  · right
    exact Finset.mem_image.mpr ⟨st.eY ⟨z, hzY⟩, Finset.mem_univ _, by simp [hzY]⟩
  · left
    rw [st.hK_eq]
    simp only [hzY, ↓reduceDIte]
    exact Finset.mem_image_of_mem st.f (Finset.mem_sdiff.mpr ⟨hzG, hzY⟩)

/-- **Left Satisfaction Equivalence on the Amalgam**: for any well-guarded $\mathrm{GF}$ formula
`δ` whose guard symbols lie in `Sigma₀` and whose relational symbols lie in `Sigma₀ ∪ Δ₁`, and any
assignment `g` whose values on `δ.freeVars` lie in the image of an admissible tree node `w`,
`δ` holds in `amalgamStructure` at `g` if and only if `δ` holds in `M₁` at `projLeft ∘ g`. -/
theorem amalgam_realize_left_iff
    (Sigma₀ Δ₁ : Set (Σ n, L.Relations n))
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {Var : Type w} [DecidableEq Var] {δ : GFFormula L Var}
    (hWG : δ.WellGuarded) (hGuard : δ.guardVocab ⊆ Sigma₀)
    (hRel : δ.relVocab ⊆ Sigma₀ ∪ Δ₁)
    {w : ValidNode S₀ α₀ β₀ P} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (hCov : ∀ z ∈ δ.freeVars, ∃ k ∈ nodeSlots S₀ w.1, embedSlot S₀ w.1 k = g z) :
    @GFFormula.Realize L Var _ (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) g δ ↔
      δ.Realize (projLeft S₀ α₀ ∘ g) := by
  let _ : L.Structure (AmalgamTreeCarrier M₁ M₂) := amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀
  induction δ generalizing w g with
  | top => rfl
  | rel R ts =>
    simp only [GFFormula.relVocab_rel, Set.singleton_subset_iff] at hRel
    have hCov' : ∀ i : Fin _, ∃ k ∈ nodeSlots S₀ w.1, embedSlot S₀ w.1 k = (g ∘ ts) i :=
      fun i ↦ hCov (ts i) (Finset.mem_image_of_mem ts (Finset.mem_univ i))
    rw [GFFormula.realize_rel, GFFormula.realize_rel,
      amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hRel]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨w.1, w.2, hCov'⟩, h⟩⟩
  | not φ ih =>
    exact not_congr (ih hWG hGuard hRel hCov)
  | and φ ψ ihφ ihψ =>
    simp only [GFFormula.wellGuarded_and] at hWG
    simp only [GFFormula.guardVocab_and, Set.union_subset_iff] at hGuard
    simp only [GFFormula.relVocab_and, Set.union_subset_iff] at hRel
    simp only [GFFormula.freeVars_and, Finset.mem_union] at hCov
    exact and_congr
      (ihφ hWG.1 hGuard.1 hRel.1 (fun z hz ↦ hCov z (Or.inl hz)))
      (ihψ hWG.2 hGuard.2 hRel.2 (fun z hz ↦ hCov z (Or.inr hz)))
  | existsGuarded Y G γ ih =>
    simp only [GFFormula.wellGuarded_existsGuarded] at hWG
    rcases hWG with ⟨hγSub, hYSub, hγWG⟩
    simp only [GFFormula.guardVocab_existsGuarded, Set.union_subset_iff,
      Set.singleton_subset_iff] at hGuard
    simp only [GFFormula.relVocab_existsGuarded, Set.union_subset_iff,
      Set.singleton_subset_iff] at hRel
    constructor
    · rintro ⟨g', hg', hG, hγ⟩
      have hmem : (⟨G.n, G.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ :=
        Set.mem_union_left _ hGuard.1
      rw [GFGuard.realize_def,
        amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hmem] at hG
      rcases hG with ⟨⟨w', hw', hCovG⟩, hRelG⟩
      have hCovγ : ∀ z ∈ γ.freeVars, ∃ k ∈ nodeSlots S₀ w', embedSlot S₀ w' k = g' z := by
        intro z hz
        rcases GFGuard.mem_vars.mp (hγSub hz) with ⟨i, hi⟩
        simpa only [Function.comp_apply, hi] using hCovG i
      have hγ1 : γ.Realize (projLeft S₀ α₀ ∘ g') :=
        (ih hγWG hGuard.2 hRel.2 (w := ⟨w', hw'⟩) hCovγ).mp hγ
      have hG1 : G.Realize (projLeft S₀ α₀ ∘ g') := (GFGuard.realize_def _ _).mpr hRelG
      exact ⟨projLeft S₀ α₀ ∘ g', fun z hz ↦ congrArg (projLeft S₀ α₀) (hg' z hz), hG1, hγ1⟩
    · rintro ⟨h₁, hh₁, hG1, hγ1⟩
      let st := mkGuardSlotSetup hYSub hCov (γ := γ)
      let α₂ := st.extendAssign (nodeLeft α₀ w.1) h₁
      have hBase : ∀ z, (hz : z ∈ G.vars \ Y) → nodeLeft α₀ w.1 (st.f z) = h₁ z := fun z hz ↦ by
        rw [← projLeft_embedSlot w.2 (st.hfMem z hz), st.hfEq z hz,
          hh₁ z (Finset.mem_sdiff.mp hz).2]
        rfl
      have hAgreeK : ∀ k ∈ st.K, α₂ k = nodeLeft α₀ w.1 k :=
        fun _ hk ↦ st.extendAssign_agreeK _ _ hk
      have hGRNat : (⟨st.Gnat.n, st.Gnat.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ := by
        rw [st.hGnat_eq]; exact hGuard.1
      have hGnat : st.Gnat.Realize α₂ := st.realize_Gnat _ h₁ hBase hG1
      let w' := w.stepLeft Sigma₀ hZig st.hK hGRNat st.hGvars hAgreeK hGnat
      let g' := st.stepAssign w'.1
      have hg'NotMem : ∀ z ∉ Y, g' z = g z := fun _ hz ↦ st.stepAssign_notMem w'.1 hz
      have hg'Embed : ∀ z ∈ G.vars, embedSlot S₀ w'.1 (st.p z) = g' z := fun _ hzG ↦
        st.embedSlot_stepAssign
          (fun _ hk ↦ w.embedSlot_stepLeft_of_mem Sigma₀ hZig st.hK hGRNat st.hGvars hAgreeK
            hGnat hk)
          hzG
      have hpSlot : ∀ z ∈ G.vars, st.p z ∈ nodeSlots S₀ w'.1 := fun _ hzG ↦
        st.p_mem_stepSlots
          (w.nodeSlots_stepLeft Sigma₀ hZig st.hK hGRNat st.hGvars hAgreeK hGnat) hzG
      have hProjG : ∀ z ∈ G.vars, projLeft S₀ α₀ (g' z) = h₁ z := by
        intro z hzG
        rw [← hg'Embed z hzG]
        rw [w.projLeft_embedSlot_stepLeft Sigma₀ hZig st.hK hGRNat st.hGvars hAgreeK hGnat
          (hpSlot z hzG)]
        exact st.extendAssign_comp_p _ h₁ hBase hzG
      have hG' : G.Realize g' := by
        have hmem : (⟨G.n, G.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ :=
          Set.mem_union_left _ hGuard.1
        rw [GFGuard.realize_def, amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hmem]
        refine ⟨⟨w'.1, w'.2, fun i ↦ ?_⟩, ?_⟩
        · exact ⟨st.p (G.ts i), hpSlot (G.ts i) (G.ts_mem_vars i),
            hg'Embed (G.ts i) (G.ts_mem_vars i)⟩
        · have hcomp : projLeft S₀ α₀ ∘ (g' ∘ G.ts) = h₁ ∘ G.ts :=
            funext fun i ↦ hProjG (G.ts i) (G.ts_mem_vars i)
          rw [GFGuard.realize_def] at hG1
          simpa only [hcomp] using hG1
      have hCovγ : ∀ z ∈ γ.freeVars, ∃ k ∈ nodeSlots S₀ w'.1, embedSlot S₀ w'.1 k = g' z :=
        fun z hz ↦ ⟨st.p z, hpSlot z (hγSub hz), hg'Embed z (hγSub hz)⟩
      have hγ'1 : γ.Realize (projLeft S₀ α₀ ∘ g') :=
        (GFFormula.realize_congr (fun z hz ↦ hProjG z (hγSub hz))).mpr hγ1
      have hγ' : γ.Realize g' := (ih hγWG hGuard.2 hRel.2 (w := w') hCovγ).mpr hγ'1
      exact ⟨g', hg'NotMem, hG', hγ'⟩

/-- **Right Satisfaction Equivalence on the Amalgam**: for disjoint `Δ₁` and `Δ₂`, any
well-guarded $\mathrm{GF}$ formula `δ` with guard vocabulary in `Sigma₀` and relational vocabulary
in `Sigma₀ ∪ Δ₂` agrees in truth value between `amalgamStructure` and `M₂` under `projRight` at
every assignment covered by an admissible tree node. -/
theorem amalgam_realize_right_iff
    (Sigma₀ Δ₁ Δ₂ : Set (Σ n, L.Relations n)) (hDisj : Disjoint Δ₁ Δ₂)
    {P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop}
    (hAtom : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {n : ℕ} (R : L.Relations n) (ts : Fin n → ℕ),
        ⟨n, R⟩ ∈ Sigma₀ → (∀ i : Fin n, ts i ∈ S) →
        (Structure.RelMap R (α₁ ∘ ts) ↔ Structure.RelMap R (β₁ ∘ ts)))
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂}
    {Var : Type w} [DecidableEq Var] {δ : GFFormula L Var}
    (hWG : δ.WellGuarded) (hGuard : δ.guardVocab ⊆ Sigma₀)
    (hRel : δ.relVocab ⊆ Sigma₀ ∪ Δ₂)
    {w : ValidNode S₀ α₀ β₀ P} {g : Var → AmalgamTreeCarrier M₁ M₂}
    (hCov : ∀ z ∈ δ.freeVars, ∃ k ∈ nodeSlots S₀ w.1, embedSlot S₀ w.1 k = g z) :
    @GFFormula.Realize L Var _ (amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀) g δ ↔
      δ.Realize (projRight S₀ β₀ ∘ g) := by
  let _ : L.Structure (AmalgamTreeCarrier M₁ M₂) := amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀
  induction δ generalizing w g with
  | top => rfl
  | rel R ts =>
    simp only [GFFormula.relVocab_rel, Set.singleton_subset_iff] at hRel
    have hCov' : ∀ i : Fin _, ∃ k ∈ nodeSlots S₀ w.1, embedSlot S₀ w.1 k = (g ∘ ts) i :=
      fun i ↦ hCov (ts i) (Finset.mem_image_of_mem ts (Finset.mem_univ i))
    rw [GFFormula.realize_rel, GFFormula.realize_rel]
    by_cases hSigma : (⟨_, R⟩ : Σ k, L.Relations k) ∈ Sigma₀
    · have hmem : (⟨_, R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ := Set.mem_union_left _ hSigma
      have hAtom' := relMap_projLeft_iff_projRight Sigma₀ hAtom w.2 R hSigma hCov'
      rw [amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hmem, hAtom']
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨w.1, w.2, hCov'⟩, h⟩⟩
    · have hΔ₂ : (⟨_, R⟩ : Σ k, L.Relations k) ∈ Δ₂ := by
        rcases hRel with h1 | h2
        · exact (hSigma h1).elim
        · exact h2
      have hnotΔ₁ : (⟨_, R⟩ : Σ k, L.Relations k) ∉ Δ₁ :=
        Set.disjoint_right.mp hDisj hΔ₂
      have hnotMem : (⟨_, R⟩ : Σ k, L.Relations k) ∉ Sigma₀ ∪ Δ₁ := by
        simp [hSigma, hnotΔ₁]
      rw [amalgamStructure_relMap_of_notMem L Sigma₀ Δ₁ P S₀ α₀ β₀ hnotMem]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨w.1, w.2, hCov'⟩, h⟩⟩
  | not φ ih =>
    exact not_congr (ih hWG hGuard hRel hCov)
  | and φ ψ ihφ ihψ =>
    simp only [GFFormula.wellGuarded_and] at hWG
    simp only [GFFormula.guardVocab_and, Set.union_subset_iff] at hGuard
    simp only [GFFormula.relVocab_and, Set.union_subset_iff] at hRel
    simp only [GFFormula.freeVars_and, Finset.mem_union] at hCov
    exact and_congr
      (ihφ hWG.1 hGuard.1 hRel.1 (fun z hz ↦ hCov z (Or.inl hz)))
      (ihψ hWG.2 hGuard.2 hRel.2 (fun z hz ↦ hCov z (Or.inr hz)))
  | existsGuarded Y G γ ih =>
    simp only [GFFormula.wellGuarded_existsGuarded] at hWG
    rcases hWG with ⟨hγSub, hYSub, hγWG⟩
    simp only [GFFormula.guardVocab_existsGuarded, Set.union_subset_iff,
      Set.singleton_subset_iff] at hGuard
    simp only [GFFormula.relVocab_existsGuarded, Set.union_subset_iff,
      Set.singleton_subset_iff] at hRel
    constructor
    · rintro ⟨g', hg', hG, hγ⟩
      have hmem : (⟨G.n, G.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ :=
        Set.mem_union_left _ hGuard.1
      rw [GFGuard.realize_def,
        amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hmem] at hG
      rcases hG with ⟨⟨w', hw', hCovG⟩, hRelG⟩
      have hCovγ : ∀ z ∈ γ.freeVars, ∃ k ∈ nodeSlots S₀ w', embedSlot S₀ w' k = g' z := by
        intro z hz
        rcases GFGuard.mem_vars.mp (hγSub hz) with ⟨i, hi⟩
        simpa only [Function.comp_apply, hi] using hCovG i
      have hγ2 : γ.Realize (projRight S₀ β₀ ∘ g') :=
        (ih hγWG hGuard.2 hRel.2 (w := ⟨w', hw'⟩) hCovγ).mp hγ
      have hG2 : G.Realize (projRight S₀ β₀ ∘ g') := by
        rw [GFGuard.realize_def]
        exact (relMap_projLeft_iff_projRight Sigma₀ hAtom hw' G.R hGuard.1 hCovG).mp hRelG
      exact ⟨projRight S₀ β₀ ∘ g', fun z hz ↦ congrArg (projRight S₀ β₀) (hg' z hz), hG2, hγ2⟩
    · rintro ⟨h₂, hh₂, hG2, hγ2⟩
      let st := mkGuardSlotSetup hYSub hCov (γ := γ)
      let β₂ := st.extendAssign (nodeRight β₀ w.1) h₂
      have hBase : ∀ z, (hz : z ∈ G.vars \ Y) → nodeRight β₀ w.1 (st.f z) = h₂ z := fun z hz ↦ by
        rw [← projRight_embedSlot w.2 (st.hfMem z hz), st.hfEq z hz,
          hh₂ z (Finset.mem_sdiff.mp hz).2]
        rfl
      have hAgreeK : ∀ k ∈ st.K, β₂ k = nodeRight β₀ w.1 k :=
        fun _ hk ↦ st.extendAssign_agreeK _ _ hk
      have hGRNat : (⟨st.Gnat.n, st.Gnat.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ := by
        rw [st.hGnat_eq]; exact hGuard.1
      have hGnat : st.Gnat.Realize β₂ := st.realize_Gnat _ h₂ hBase hG2
      let w' := w.stepRight Sigma₀ hZag st.hK hGRNat st.hGvars hAgreeK hGnat
      let g' := st.stepAssign w'.1
      have hg'NotMem : ∀ z ∉ Y, g' z = g z := fun _ hz ↦ st.stepAssign_notMem w'.1 hz
      have hg'Embed : ∀ z ∈ G.vars, embedSlot S₀ w'.1 (st.p z) = g' z := fun _ hzG ↦
        st.embedSlot_stepAssign
          (fun _ hk ↦ w.embedSlot_stepRight_of_mem Sigma₀ hZag st.hK hGRNat st.hGvars hAgreeK
            hGnat hk)
          hzG
      have hpSlot : ∀ z ∈ G.vars, st.p z ∈ nodeSlots S₀ w'.1 := fun _ hzG ↦
        st.p_mem_stepSlots
          (w.nodeSlots_stepRight Sigma₀ hZag st.hK hGRNat st.hGvars hAgreeK hGnat) hzG
      have hProjG : ∀ z ∈ G.vars, projRight S₀ β₀ (g' z) = h₂ z := by
        intro z hzG
        rw [← hg'Embed z hzG]
        rw [w.projRight_embedSlot_stepRight Sigma₀ hZag st.hK hGRNat st.hGvars hAgreeK hGnat
          (hpSlot z hzG)]
        exact st.extendAssign_comp_p _ h₂ hBase hzG
      have hG' : G.Realize g' := by
        have hmem : (⟨G.n, G.R⟩ : Σ k, L.Relations k) ∈ Sigma₀ ∪ Δ₁ :=
          Set.mem_union_left _ hGuard.1
        rw [GFGuard.realize_def, amalgamStructure_relMap_of_mem L Sigma₀ Δ₁ P S₀ α₀ β₀ hmem]
        have hCovG' : ∀ i : Fin G.n,
            ∃ k ∈ nodeSlots S₀ w'.1, embedSlot S₀ w'.1 k = (g' ∘ G.ts) i :=
          fun i ↦ ⟨st.p (G.ts i), hpSlot (G.ts i) (G.ts_mem_vars i),
            hg'Embed (G.ts i) (G.ts_mem_vars i)⟩
        refine ⟨⟨w'.1, w'.2, hCovG'⟩, ?_⟩
        have hcomp : projRight S₀ β₀ ∘ (g' ∘ G.ts) = h₂ ∘ G.ts :=
          funext fun i ↦ hProjG (G.ts i) (G.ts_mem_vars i)
        rw [GFGuard.realize_def] at hG2
        have hG'R : Structure.RelMap G.R (projRight S₀ β₀ ∘ (g' ∘ G.ts)) := by
          simpa only [hcomp] using hG2
        exact (relMap_projLeft_iff_projRight Sigma₀ hAtom w'.2 G.R hGuard.1 hCovG').mpr hG'R
      have hCovγ : ∀ z ∈ γ.freeVars, ∃ k ∈ nodeSlots S₀ w'.1, embedSlot S₀ w'.1 k = g' z :=
        fun z hz ↦ ⟨st.p z, hpSlot z (hγSub hz), hg'Embed z (hγSub hz)⟩
      have hγ'2 : γ.Realize (projRight S₀ β₀ ∘ g') :=
        (GFFormula.realize_congr (fun z hz ↦ hProjG z (hγSub hz))).mpr hγ2
      have hγ' : γ.Realize g' := (ih hγWG hGuard.2 hRel.2 (w := w') hCovγ).mpr hγ'2
      exact ⟨g', hg'NotMem, hG', hγ'⟩

/-- **Tree-Like Guarded Bisimulation Amalgamation**: given an abstract guarded bisimulation
relation `P` over guard vocabulary `Sigma₀` between nonempty `L`-structures `M₁` and `M₂`,
disjoint extensions `Δ₁` and `Δ₂`, and initial data `P S₀ α₀ β₀`, there exists a nonempty
`L`-structure `N` with projections `π₁ : N → M₁`, `π₂ : N → M₂` and a root embedding `ι : ℕ → N`
agreeing with `α₀`, `β₀` on `S₀` and preserving satisfaction of well-guarded $\mathrm{GF}$ formulas
over `Sigma₀ ∪ Δ₁` (via `π₁`) and `Sigma₀ ∪ Δ₂` (via `π₂`). -/
theorem exists_amalgam_of_bisim
    (Sigma₀ Δ₁ Δ₂ : Set (Σ n, L.Relations n)) (hDisj : Disjoint Δ₁ Δ₂)
    (P : Finset ℕ → (ℕ → M₁) → (ℕ → M₂) → Prop)
    (hAtom : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {n : ℕ} (R : L.Relations n) (ts : Fin n → ℕ),
        ⟨n, R⟩ ∈ Sigma₀ → (∀ i : Fin n, ts i ∈ S) →
        (Structure.RelMap R (α₁ ∘ ts) ↔ Structure.RelMap R (β₁ ∘ ts)))
    (hZig : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {α₂ : ℕ → M₁}, (∀ k ∈ K, α₂ k = α₁ k) → G.Realize α₂ →
        ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    (hZag : ∀ {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}, P S α₁ β₁ →
      ∀ {K : Finset ℕ}, K ⊆ S → ∀ {m base : ℕ}, (∀ k ∈ K, k < base) →
      ∀ {G : GFGuard L ℕ}, ⟨G.n, G.R⟩ ∈ Sigma₀ →
        G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1) →
        ∀ {β₂ : ℕ → M₂}, (∀ k ∈ K, β₂ k = β₁ k) → G.Realize β₂ →
        ∃ α₂ : ℕ → M₁, (∀ k ∈ K, α₂ k = α₁ k) ∧
          P (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)) α₂ β₂)
    {S₀ : Finset ℕ} {α₀ : ℕ → M₁} {β₀ : ℕ → M₂} (hP₀ : P S₀ α₀ β₀) :
    ∃ (N : Type (max w₁ w₂)) (_ : L.Structure N) (_ : Nonempty N)
      (π₁ : N → M₁) (π₂ : N → M₂) (ι : ℕ → N),
      (∀ k ∈ S₀, π₁ (ι k) = α₀ k ∧ π₂ (ι k) = β₀ k) ∧
      (∀ {Var : Type w} [DecidableEq Var] {δ : GFFormula L Var},
        δ.WellGuarded → δ.guardVocab ⊆ Sigma₀ → δ.relVocab ⊆ Sigma₀ ∪ Δ₁ →
        ∀ {g : Var → N}, (∀ z ∈ δ.freeVars, ∃ k ∈ S₀, ι k = g z) →
          (@GFFormula.Realize L Var N _ g δ ↔ δ.Realize (π₁ ∘ g))) ∧
      (∀ {Var : Type w} [DecidableEq Var] {δ : GFFormula L Var},
        δ.WellGuarded → δ.guardVocab ⊆ Sigma₀ → δ.relVocab ⊆ Sigma₀ ∪ Δ₂ →
        ∀ {g : Var → N}, (∀ z ∈ δ.freeVars, ∃ k ∈ S₀, ι k = g z) →
          (@GFFormula.Realize L Var N _ g δ ↔ δ.Realize (π₂ ∘ g))) := by
  refine ⟨AmalgamTreeCarrier M₁ M₂, amalgamStructure L Sigma₀ Δ₁ P S₀ α₀ β₀, inferInstance,
    projLeft S₀ α₀, projRight S₀ β₀, embedSlot S₀ .root, ?_, ?_, ?_⟩
  · intro k hk
    have hroot := (isAdmissibleTreeNode_root S₀ α₀ β₀ P).mpr hP₀
    exact ⟨projLeft_embedSlot hroot hk, projRight_embedSlot hroot hk⟩
  · intro Var _ δ hWG hGuard hRel g hCov
    exact amalgam_realize_left_iff Sigma₀ Δ₁ hZig hWG hGuard hRel (w := rootNode hP₀) hCov
  · intro Var _ δ hWG hGuard hRel g hCov
    exact amalgam_realize_right_iff Sigma₀ Δ₁ Δ₂ hDisj hAtom hZag hWG hGuard hRel
      (w := rootNode hP₀) hCov

end Realization

end Amalgamation

end PaperLib.ModelTheory.GuardedFragment
