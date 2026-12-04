module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Order.WellQuasiOrder.Basic
public import PaperLib.Order.WellQuasiOrder.Kruskal
public import Mathlib.Logic.Relation

/-!
# Rooted Tree Forests, Edge Contraction, and the Geelen–Gerards–Whittle Tree Lemma

This module develops rooted tree forests over arbitrary element types together with an
unconditional proof of the Geelen–Gerards–Whittle tree well-quasi-ordering lemma:

1. **Rooted tree forests (`Order.RootedTreeForest`)**: a partial parent map `parent : E → Option E`
   (where `none` designates a root) that is well-founded both upward toward roots (`wf_up`, ruling
   out cycles and infinite upward paths) and downward toward leaves (`wf_down`, ruling out infinite
   descending branches). Includes automatic finite construction (`RootedTreeForest.ofFinite`),
   disjoint union (`RootedTreeForest.sigma`), equivalence transport (`RootedTreeForest.congrEquiv`),
   child/root/ancestor relations (`IsChild`, `children`, `IsRoot`, `IsAncestor`,
   `IsStrictAncestor`), and well-foundedness of strict descendant chains
   (`wellFounded_flip_isStrictAncestor`).
2. **Edge-set deletion / contraction (`Order.RootedTreeForest.delete`)**: removing a subset
   `K : Set E` by walking each surviving element upward via `wf_up` (`nearestKeep`) to its nearest
   ancestor outside `K`, preserving both `wf_up` and `wf_down` and containing all surviving
   children (`children_sdiff_subset`).
3. **Constructors from finite rose trees and simple-graph trees**: path-indexed node and edge
   forests (`ofRoseTreeForest`, `ofRoseTreeForestEdges`) over arbitrary index types `ι → RoseTree α`
   with `TreeEmbed` ancestry monotonicity (`treeEmbed_of_isAncestor_ofRoseTreeForest`), together
   with finite simple-graph tree constructors rooted at a vertex (`ofSimpleGraphTree`,
   `ofSimpleGraphTreeEdges`) or at a chosen root edge (`ofSimpleGraphTreeRootEdge`).
4. **Antichain extraction and the Geelen–Gerards–Whittle tree lemma (`Order.IsAntichain`,
   `Order.exists_antichain_children_wqo`, `Order.lem_lem_trees`)**: every `r`-bad sequence without
   infinite strictly descending `r`-chains admits a pairwise incomparable `r`-antichain subsequence
   (`exists_strictMono_isAntichain_of_isBadSeq`); consequently, any rooted tree forest equipped with
   an ancestry-monotone transitive relation `r` having no infinite strictly descending sequence
   either is well-quasi-ordered or admits an `r`-antichain `f : ℕ → E` whose union of children
   `⋃ n, F.children (f n)` is well-quasi-ordered (and constant under any finite-range weight
   `w : E → ℕ`).
5. **Concrete examples**: an infinite well-quasi-ordered monotone rose-tree forest
   (`exists_wqo_roseTree_forest`) and a non-well-quasi-ordered two-level forest on `Fin 2 × ℕ`
   (`twoLevelForest`, `exists_nonWqo_rootedTreeForest_lem_lem_trees_witness`) realizing an
   antichain of roots with an infinite well-quasi-ordered family of children.

## Main declarations

- `Order.RootedTreeForest`, `Order.RootedTreeForest.ofFinite`, `Order.RootedTreeForest.sigma`,
  `Order.RootedTreeForest.congrEquiv`, `Order.RootedTreeForest.IsChild`,
  `Order.RootedTreeForest.children`, `Order.RootedTreeForest.IsRoot`,
  `Order.RootedTreeForest.IsAncestor`, `Order.RootedTreeForest.IsStrictAncestor`,
  `Order.RootedTreeForest.wellFounded_isStrictAncestor`,
  `Order.RootedTreeForest.wellFounded_flip_isStrictAncestor`.
- `Order.RootedTreeForest.nearestKeep`, `Order.RootedTreeForest.delete`,
  `Order.RootedTreeForest.mem_children_delete_of_mem_children`,
  `Order.RootedTreeForest.children_sdiff_subset`.
- `Order.RoseTree.subtreeAt?`, `Order.RoseTreeForestPos`,
  `Order.RootedTreeForest.ofRoseTreeForest`,
  `Order.RootedTreeForest.treeEmbed_of_isAncestor_ofRoseTreeForest`,
  `Order.RoseTreeForestEdge`, `Order.RootedTreeForest.ofRoseTreeForestEdges`,
  `Order.RootedTreeForest.ofSimpleGraphTree`, `Order.RootedTreeForest.ofSimpleGraphTreeEdges`,
  `Order.RootedTreeForest.ofSimpleGraphTreeRootEdge`.
- `Order.IsAntichain`, `Order.exists_strictMono_isAntichain_of_isBadSeq`,
  `Order.exists_strictMono_isAntichain_of_wellFounded`, `Order.exists_antichain_children_wqo`,
  `Order.lem_lem_trees`, `Order.lem_lem_trees_of_bdd`, `Order.lem_lem_trees_of_finite_image`.
- `Order.monotoneRoseTreeFamily`, `Order.monotoneRoseTreeForest_wellQuasiOrdered`,
  `Order.exists_wqo_roseTree_forest`, `Order.twoLevelForest`, `Order.twoLevelRel`,
  `Order.twoLevelWeight`, `Order.exists_nonWqo_rootedTreeForest_lem_lem_trees_witness`.
-/

public section

namespace Order

universe u v w

/-! ### 1. Rooted Tree Forests -/

section RootedTreeForest

/-- A rooted tree forest on an element type `E`, specified by a partial parent map `parent`
(`none` at roots) that is well-founded both upward toward roots (acyclicity and finite depth) and
downward toward leaves (no infinite descending path). -/
@[ext]
structure RootedTreeForest (E : Type u) where
  /-- Parent map sending each non-root element to `some p` and each root to `none`. -/
  parent : E → Option E
  /-- Upward well-foundedness: walking `parent` upward reaches a root in finitely many steps. -/
  wf_up : WellFounded fun p c : E ↦ parent c = some p
  /-- Downward well-foundedness: there is no infinite descending chain from parent to child. -/
  wf_down : WellFounded fun c p : E ↦ parent c = some p

namespace RootedTreeForest

variable {E : Type u}

/-- On a finite carrier `E`, upward well-foundedness of `parent` automatically implies downward
well-foundedness, yielding a `RootedTreeForest E`. -/
def ofFinite [Finite E] (parent : E → Option E)
    (wf_up : WellFounded fun p c : E ↦ parent c = some p) : RootedTreeForest E where
  parent := parent
  wf_up := wf_up
  wf_down := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hloop_of_lt : ∀ {a b : ℕ}, a < b → g a = g b → False := by
      intro a b hab heq'
      have htrans : ∀ d k : ℕ,
          Relation.TransGen (fun p c : E ↦ parent c = some p) (g k) (g (k + d + 1)) := by
        intro d
        induction d with
        | zero => intro k; exact Relation.TransGen.single (hg k)
        | succ d ih => intro k; exact (ih k).tail (hg (k + d + 1))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hloop : Relation.TransGen (fun p c : E ↦ parent c = some p) (g a) (g a) := by
        simpa only [Nat.add_assoc, heq'] using htrans d a
      exact wf_up.transGen.irrefl.irrefl (g a) hloop
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hloop_of_lt hlt heq
    · exact hloop_of_lt hgt heq.symm

theorem parent_ofFinite [Finite E] (parent : E → Option E)
    (wf_up : WellFounded fun p c : E ↦ parent c = some p) (e : E) :
    (ofFinite parent wf_up).parent e = parent e := by
  rw [ofFinite]

/-- `F.IsChild c p` holds when `p` is the immediate parent of `c` in `F`. -/
def IsChild (F : RootedTreeForest E) (c p : E) : Prop :=
  F.parent c = some p

/-- Definitional characterization of `RootedTreeForest.IsChild`. -/
theorem isChild_iff (F : RootedTreeForest E) {c p : E} :
    F.IsChild c p ↔ F.parent c = some p := by
  rw [IsChild]

theorem IsChild.parent_eq {F : RootedTreeForest E} {c p : E} (h : F.IsChild c p) :
    F.parent c = some p :=
  (isChild_iff F).mp h

/-- Every element in a rooted tree forest has at most one parent. -/
theorem IsChild.unique_parent {F : RootedTreeForest E} {c p₁ p₂ : E}
    (h₁ : F.IsChild c p₁) (h₂ : F.IsChild c p₂) : p₁ = p₂ :=
  Option.some.inj (h₁.parent_eq.symm.trans h₂.parent_eq)

/-- No element is its own parent. -/
theorem IsChild.ne {F : RootedTreeForest E} {c p : E} (h : F.IsChild c p) : c ≠ p :=
  fun hcp ↦ F.wf_up.irrefl.irrefl c (hcp ▸ h.parent_eq)

/-- The set of immediate children of `p` in the rooted tree forest `F`. -/
def children (F : RootedTreeForest E) (p : E) : Set E :=
  {c : E | F.parent c = some p}

/-- Definitional expansion of `RootedTreeForest.children`. -/
theorem children_def (F : RootedTreeForest E) (p : E) :
    F.children p = {c : E | F.parent c = some p} := by
  rw [children]

/-- Membership in `F.children p` is `F.parent c = some p`. -/
@[simp, grind =]
theorem mem_children_iff (F : RootedTreeForest E) {c p : E} :
    c ∈ F.children p ↔ F.parent c = some p := by
  rw [children_def, Set.mem_ofPred_eq]

theorem mem_children_iff_isChild (F : RootedTreeForest E) {c p : E} :
    c ∈ F.children p ↔ F.IsChild c p := by
  rw [mem_children_iff, isChild_iff]

/-- `F.IsRoot e` holds when `e` has no parent (`F.parent e = none`). -/
def IsRoot (F : RootedTreeForest E) (e : E) : Prop :=
  F.parent e = none

/-- Definitional characterization of `RootedTreeForest.IsRoot`. -/
theorem isRoot_iff (F : RootedTreeForest E) {e : E} :
    F.IsRoot e ↔ F.parent e = none := by
  rw [IsRoot]

/-- `F.IsAncestor a b` holds when `a` reaches `b` in zero or more child steps (`a` is an ancestor
of `b`, equivalently `b` is a descendant of `a`). -/
def IsAncestor (F : RootedTreeForest E) (a b : E) : Prop :=
  Relation.ReflTransGen (fun p c : E ↦ F.parent c = some p) a b

/-- Definitional characterization of `RootedTreeForest.IsAncestor`. -/
theorem isAncestor_def (F : RootedTreeForest E) (a b : E) :
    F.IsAncestor a b ↔ Relation.ReflTransGen (fun p c : E ↦ F.parent c = some p) a b := by
  rw [IsAncestor]

@[refl]
theorem isAncestor_refl (F : RootedTreeForest E) (a : E) : F.IsAncestor a a :=
  (isAncestor_def F a a).mpr Relation.ReflTransGen.refl

theorem IsAncestor.trans {F : RootedTreeForest E} {a b c : E}
    (hab : F.IsAncestor a b) (hbc : F.IsAncestor b c) : F.IsAncestor a c :=
  (isAncestor_def F a c).mpr
    (Relation.ReflTransGen.trans ((isAncestor_def F a b).mp hab) ((isAncestor_def F b c).mp hbc))

theorem IsChild.isAncestor {F : RootedTreeForest E} {c p : E} (h : F.IsChild c p) :
    F.IsAncestor p c :=
  (isAncestor_def F p c).mpr (Relation.ReflTransGen.single h.parent_eq)

theorem isAncestor_iff_eq_or_parent (F : RootedTreeForest E) {a b : E} :
    F.IsAncestor a b ↔ a = b ∨ ∃ p : E, F.parent b = some p ∧ F.IsAncestor a p := by
  simp only [isAncestor_def]
  rw [Relation.ReflTransGen.cases_tail_iff, eq_comm]
  constructor
  · rintro (rfl | ⟨c, hac, hcb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hcb, hac⟩
  · rintro (rfl | ⟨p, hpb, hap⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hap, hpb⟩

/-- `F.IsStrictAncestor a b` holds when `a` reaches `b` in one or more child steps. -/
def IsStrictAncestor (F : RootedTreeForest E) (a b : E) : Prop :=
  Relation.TransGen (fun p c : E ↦ F.parent c = some p) a b

/-- Definitional characterization of `RootedTreeForest.IsStrictAncestor`. -/
theorem isStrictAncestor_def (F : RootedTreeForest E) (a b : E) :
    F.IsStrictAncestor a b ↔ Relation.TransGen (fun p c : E ↦ F.parent c = some p) a b := by
  rw [IsStrictAncestor]

theorem IsChild.isStrictAncestor {F : RootedTreeForest E} {c p : E} (h : F.IsChild c p) :
    F.IsStrictAncestor p c :=
  (isStrictAncestor_def F p c).mpr (Relation.TransGen.single h.parent_eq)

theorem IsStrictAncestor.isAncestor {F : RootedTreeForest E} {a b : E}
    (h : F.IsStrictAncestor a b) : F.IsAncestor a b :=
  (isAncestor_def F a b).mpr (Relation.TransGen.to_reflTransGen ((isStrictAncestor_def F a b).mp h))

theorem isAncestor_iff_eq_or_isStrictAncestor (F : RootedTreeForest E) {a b : E} :
    F.IsAncestor a b ↔ a = b ∨ F.IsStrictAncestor a b := by
  rw [isAncestor_def, isStrictAncestor_def, Relation.reflTransGen_iff_eq_or_transGen, eq_comm]

theorem IsStrictAncestor.trans {F : RootedTreeForest E} {a b c : E}
    (hab : F.IsStrictAncestor a b) (hbc : F.IsStrictAncestor b c) : F.IsStrictAncestor a c :=
  (isStrictAncestor_def F a c).mpr
    (Relation.TransGen.trans ((isStrictAncestor_def F a b).mp hab)
      ((isStrictAncestor_def F b c).mp hbc))

/-- Strict ancestry in a rooted tree forest is irreflexive. -/
theorem IsStrictAncestor.irrefl (F : RootedTreeForest E) (a : E) : ¬ F.IsStrictAncestor a a := by
  rw [isStrictAncestor_def]
  exact F.wf_up.transGen.irrefl.irrefl a

/-- Strict ancestors are distinct from their descendants. -/
theorem IsStrictAncestor.ne {F : RootedTreeForest E} {a b : E} (h : F.IsStrictAncestor a b) :
    a ≠ b := by
  rintro rfl
  exact IsStrictAncestor.irrefl F a h

/-- Ancestry in a rooted tree forest is antisymmetric. -/
theorem IsAncestor.antisymm {F : RootedTreeForest E} {a b : E}
    (hab : F.IsAncestor a b) (hba : F.IsAncestor b a) : a = b := by
  rw [isAncestor_iff_eq_or_isStrictAncestor] at hab hba
  rcases hab with rfl | hab
  · rfl
  · rcases hba with rfl | hba
    · rfl
    · exact absurd (hab.trans hba) (IsStrictAncestor.irrefl F a)

/-- `F.IsStrictAncestor` is well-founded by upward well-foundedness `F.wf_up`. -/
theorem wellFounded_isStrictAncestor (F : RootedTreeForest E) :
    WellFounded F.IsStrictAncestor := by
  refine Subrelation.wf (r := Relation.TransGen fun p c : E ↦ F.parent c = some p) ?_
    F.wf_up.transGen
  intro a b h
  exact (isStrictAncestor_def F a b).mp h

/-- `flip F.IsStrictAncestor` (`fun b a ↦ F.IsStrictAncestor a b`) is well-founded by downward
well-foundedness `F.wf_down`, enabling downward-minimal Nash–Williams bad sequences. -/
theorem wellFounded_flip_isStrictAncestor (F : RootedTreeForest E) :
    WellFounded (fun b a : E ↦ F.IsStrictAncestor a b) := by
  have hwf : WellFounded (Relation.TransGen fun c p : E ↦ F.parent c = some p) :=
    F.wf_down.transGen
  refine Subrelation.wf ?_ hwf
  intro b a hab
  rw [isStrictAncestor_def] at hab
  exact Relation.transGen_swap.mpr hab

/-- Disjoint union of an indexed family of rooted tree forests `F i` on `Σ i, X i`. -/
def sigma {ι : Type v} {X : ι → Type u} (F : ∀ i, RootedTreeForest (X i)) :
    RootedTreeForest (Σ i, X i) where
  parent x := ((F x.1).parent x.2).map (Sigma.mk x.1)
  wf_up := ⟨fun ⟨i, x⟩ ↦ (F i).wf_up.induction x fun z ih ↦
    Acc.intro (⟨i, z⟩ : Σ k, X k) fun ⟨j, y⟩ hj ↦ by
      simp only [Option.map_eq_some_iff] at hj
      rcases hj with ⟨p, hp, hpe⟩
      obtain rfl : i = j := congrArg Sigma.fst hpe
      obtain rfl : p = y := eq_of_heq (Sigma.ext_iff.mp hpe).2
      exact ih p hp⟩
  wf_down := ⟨fun ⟨i, x⟩ ↦ (F i).wf_down.induction x fun z ih ↦
    Acc.intro (⟨i, z⟩ : Σ k, X k) fun ⟨j, y⟩ hj ↦ by
      simp only [Option.map_eq_some_iff] at hj
      rcases hj with ⟨p, hp, hpe⟩
      obtain rfl : j = i := congrArg Sigma.fst hpe
      obtain rfl : p = z := eq_of_heq (Sigma.ext_iff.mp hpe).2
      exact ih y hp⟩

@[simp, grind =]
theorem parent_sigma {ι : Type v} {X : ι → Type u} (F : ∀ i, RootedTreeForest (X i))
    (x : Σ i, X i) : (sigma F).parent x = ((F x.1).parent x.2).map (Sigma.mk x.1) := by
  rw [sigma]

/-- Transport a rooted tree forest along an equivalence `e : E' ≃ E`. -/
def congrEquiv {E' : Type v} (e : E' ≃ E) (F : RootedTreeForest E) : RootedTreeForest E' where
  parent x := (F.parent (e x)).map e.symm
  wf_up := by
    refine Subrelation.wf (r := InvImage (fun p c : E ↦ F.parent c = some p) e) ?_
      (InvImage.wf e F.wf_up)
    intro p c hpc
    simp only [Option.map_eq_some_iff] at hpc
    rcases hpc with ⟨q, hq, hqp⟩
    have hqe : q = e p := by rw [← hqp, e.apply_symm_apply]
    change F.parent (e c) = some (e p)
    exact hqe ▸ hq
  wf_down := by
    refine Subrelation.wf (r := InvImage (fun c p : E ↦ F.parent c = some p) e) ?_
      (InvImage.wf e F.wf_down)
    intro c p hcp
    simp only [Option.map_eq_some_iff] at hcp
    rcases hcp with ⟨q, hq, hqp⟩
    have hqe : q = e p := by rw [← hqp, e.apply_symm_apply]
    change F.parent (e c) = some (e p)
    exact hqe ▸ hq

@[simp, grind =]
theorem parent_congrEquiv {E' : Type v} (e : E' ≃ E) (F : RootedTreeForest E) (x : E') :
    (F.congrEquiv e).parent x = (F.parent (e x)).map e.symm := by
  rw [congrEquiv]

end RootedTreeForest

end RootedTreeForest

/-! ### 2. Edge-Set Contraction and Deletion -/

section Deletion

namespace RootedTreeForest

variable {E : Type u}

/-- Walk upward from `x : E` via `F.parent` (using `F.wf_up`) until reaching an element outside
`K` or hitting a root `none`. -/
noncomputable def nearestKeep (F : RootedTreeForest E) (K : Set E) (x : E) :
    Option {e : E // e ∉ K} :=
  F.wf_up.fix (C := fun _ ↦ Option {e : E // e ∉ K})
    (fun z ih ↦
      @dite _ (z ∈ K) (Classical.propDecidable _)
        (fun _ ↦ match hp : F.parent z with | none => none | some p => ih p hp)
        (fun hz ↦ some ⟨z, hz⟩)) x

/-- If `x ∉ K`, then `F.nearestKeep K x` returns `some ⟨x, hx⟩`. -/
theorem nearestKeep_of_notMem (F : RootedTreeForest E) (K : Set E) {x : E} (hx : x ∉ K) :
    F.nearestKeep K x = some ⟨x, hx⟩ := by
  rw [nearestKeep, WellFounded.fix_eq]
  exact dite_eq_right hx

/-- If `x ∈ K` and `F.parent x = none`, then `F.nearestKeep K x = none`. -/
theorem nearestKeep_of_mem_none (F : RootedTreeForest E) (K : Set E) {x : E}
    (hx : x ∈ K) (hp : F.parent x = none) : F.nearestKeep K x = none := by
  rw [nearestKeep, WellFounded.fix_eq, dite_eq_left hx]
  split <;> rename_i h
  · rfl
  · rw [hp] at h; cases h

/-- If `x ∈ K` and `F.parent x = some p`, then `F.nearestKeep K x = F.nearestKeep K p`. -/
theorem nearestKeep_of_mem_some (F : RootedTreeForest E) (K : Set E) {x p : E}
    (hx : x ∈ K) (hp : F.parent x = some p) : F.nearestKeep K x = F.nearestKeep K p := by
  conv_lhs => rw [nearestKeep, WellFounded.fix_eq, dite_eq_left hx]
  split <;> rename_i h
  · rw [hp] at h; cases h
  · rw [hp, Option.some.injEq] at h
    subst h
    conv_rhs => rw [nearestKeep]

/-- Any element returned by `F.nearestKeep K x` is an ancestor of `x` in `F`. -/
theorem isAncestor_of_nearestKeep (F : RootedTreeForest E) (K : Set E) {x : E}
    {y : {e : E // e ∉ K}} (hy : F.nearestKeep K x = some y) : F.IsAncestor y.1 x := by
  induction x using F.wf_up.induction with
  | h x ih =>
    by_cases hx : x ∈ K
    · cases hp : F.parent x with
      | none =>
        rw [nearestKeep_of_mem_none F K hx hp] at hy
        cases hy
      | some p =>
        rw [nearestKeep_of_mem_some F K hx hp] at hy
        exact (ih p hp hy).trans (IsChild.isAncestor ((isChild_iff F).mpr hp))
    · rw [nearestKeep_of_notMem F K hx, Option.some.injEq] at hy
      subst hy
      exact F.isAncestor_refl x

/-- Edge-set contraction / deletion: removing `K : Set E` from `F` yields a rooted tree forest
on `{e : E // e ∉ K}` where the parent of `e` is the nearest ancestor of `F.parent e.1` outside
`K` (or `none` if none exists). -/
noncomputable def delete (F : RootedTreeForest E) (K : Set E) :
    RootedTreeForest {e : E // e ∉ K} where
  parent e := match F.parent e.1 with
    | none => none
    | some p => F.nearestKeep K p
  wf_up := by
    refine Subrelation.wf (r := InvImage F.IsStrictAncestor Subtype.val) ?_
      (InvImage.wf Subtype.val F.wellFounded_isStrictAncestor)
    intro q e hqe
    cases hp : F.parent e.1 with
    | none => simp only [hp] at hqe; cases hqe
    | some p =>
      simp only [hp] at hqe
      have hanc : F.IsAncestor q.1 p := F.isAncestor_of_nearestKeep K hqe
      exact (isStrictAncestor_def F q.1 e.1).mpr
        (Relation.TransGen.tail' ((isAncestor_def F q.1 p).mp hanc) hp)
  wf_down := by
    refine Subrelation.wf (r := InvImage (fun b a ↦ F.IsStrictAncestor a b) Subtype.val) ?_
      (InvImage.wf Subtype.val F.wellFounded_flip_isStrictAncestor)
    intro e q heq
    cases hp : F.parent e.1 with
    | none => simp only [hp] at heq; cases heq
    | some p =>
      simp only [hp] at heq
      have hanc : F.IsAncestor q.1 p := F.isAncestor_of_nearestKeep K heq
      exact (isStrictAncestor_def F q.1 e.1).mpr
        (Relation.TransGen.tail' ((isAncestor_def F q.1 p).mp hanc) hp)

theorem parent_delete (F : RootedTreeForest E) (K : Set E) (e : {e : E // e ∉ K}) :
    (F.delete K).parent e =
      match F.parent e.1 with
      | none => none
      | some p => F.nearestKeep K p := by
  rw [delete]
  rfl

theorem parent_delete_of_notMem (F : RootedTreeForest E) (K : Set E)
    {e : {x : E // x ∉ K}} {p : E} (hp : F.parent e.1 = some p) (hpK : p ∉ K) :
    (F.delete K).parent e = some ⟨p, hpK⟩ := by
  rw [parent_delete, hp]
  exact nearestKeep_of_notMem F K hpK

/-- Strict ancestry in `F.delete K` implies strict ancestry in `F`. -/
theorem isStrictAncestor_of_delete (F : RootedTreeForest E) (K : Set E)
    {a b : {e : E // e ∉ K}} (h : (F.delete K).IsStrictAncestor a b) :
    F.IsStrictAncestor a.1 b.1 := by
  rw [isStrictAncestor_def] at h
  induction h with
  | @single d hcd =>
    rw [parent_delete] at hcd
    split at hcd <;> rename_i p hp
    · cases hcd
    · exact (isStrictAncestor_def F a.1 d.1).mpr
        (Relation.TransGen.tail' ((isAncestor_def F a.1 p).mp (F.isAncestor_of_nearestKeep K hcd))
          hp)
  | @tail d e _ hde ih =>
    rw [parent_delete] at hde
    split at hde <;> rename_i p hp
    · cases hde
    · exact ih.trans ((isStrictAncestor_def F d.1 e.1).mpr
        (Relation.TransGen.tail' ((isAncestor_def F d.1 p).mp (F.isAncestor_of_nearestKeep K hde))
          hp))

/-- Ancestry in `F.delete K` implies ancestry in `F`. -/
theorem isAncestor_of_delete (F : RootedTreeForest E) (K : Set E)
    {a b : {e : E // e ∉ K}} (h : (F.delete K).IsAncestor a b) :
    F.IsAncestor a.1 b.1 := by
  rw [isAncestor_iff_eq_or_isStrictAncestor] at h
  rcases h with rfl | h
  · exact F.isAncestor_refl a.1
  · exact (F.isStrictAncestor_of_delete K h).isAncestor

/-- Any child `c ∉ K` of a surviving element `e` remains a child of `e` in `F.delete K`. -/
theorem mem_children_delete_of_mem_children (F : RootedTreeForest E) (K : Set E)
    (e : {x : E // x ∉ K}) {c : E} (hc : c ∈ F.children e.1) (hcK : c ∉ K) :
    (⟨c, hcK⟩ : {x : E // x ∉ K}) ∈ (F.delete K).children e := by
  rw [mem_children_iff] at hc ⊢
  exact parent_delete_of_notMem F K hc e.2

/-- Every surviving child `c ∈ F.children e.1 \ K` appears as a child of `e` in `F.delete K`. -/
theorem children_sdiff_subset (F : RootedTreeForest E) (K : Set E) (e : {x : E // x ∉ K}) :
    F.children e.1 \ K ⊆ Subtype.val '' (F.delete K).children e := by
  rintro c ⟨hc, hcK⟩
  exact ⟨⟨c, hcK⟩, F.mem_children_delete_of_mem_children K e hc hcK, rfl⟩

end RootedTreeForest

end Deletion

/-! ### 3. Constructors from `Order.RoseTree` Forests and Finite `SimpleGraph` Trees -/

section Constructors

namespace RoseTree

variable {α : Type w}

/-- Subtree at a child-index path `path : List ℕ` starting from the root of a finite rose tree. -/
def subtreeAt? : RoseTree α → List ℕ → Option (RoseTree α)
  | t, [] => some t
  | t, k :: ks => (t.children[k]?).bind fun c ↦ subtreeAt? c ks

@[simp]
theorem subtreeAt?_nil (t : RoseTree α) : subtreeAt? t [] = some t := by
  rw [subtreeAt?]

@[simp]
theorem subtreeAt?_cons (t : RoseTree α) (k : ℕ) (ks : List ℕ) :
    subtreeAt? t (k :: ks) = (t.children[k]?).bind fun c ↦ subtreeAt? c ks := by
  rw [subtreeAt?]

theorem subtreeAt?_append_singleton (t : RoseTree α) (ks : List ℕ) (k : ℕ) :
    subtreeAt? t (ks ++ [k]) = (subtreeAt? t ks).bind fun u ↦ u.children[k]? := by
  induction ks generalizing t with
  | nil =>
    simp only [List.nil_append, subtreeAt?_cons, subtreeAt?_nil, Option.bind_some]
    cases t.children[k]? <;> rfl
  | cons j js ih =>
    simp only [List.cons_append, subtreeAt?_cons, Option.bind_assoc]
    congr 1; funext c
    exact ih c

end RoseTree

/-- Valid node positions `(root, path)` in an indexed family `T : ι → Order.RoseTree α` of finite
rose trees. -/
@[ext]
structure RoseTreeForestPos {ι : Type v} {α : Type w} (T : ι → RoseTree α) : Type v where
  /-- Index of the tree in the family `T`. -/
  root : ι
  /-- Child-index path from the root of `T root` to this node. -/
  path : List ℕ
  /-- Validity witness ensuring `path` addresses an existing node in `T root`. -/
  valid : (RoseTree.subtreeAt? (T root) path).isSome

namespace RoseTreeForestPos

variable {ι : Type v} {α : Type w} {T : ι → RoseTree α}

/-- The finite rose subtree rooted at node position `p : RoseTreeForestPos T`. -/
@[expose]
def subtree (p : RoseTreeForestPos T) : RoseTree α :=
  (RoseTree.subtreeAt? (T p.root) p.path).get p.valid

/-- Definitional expansion of `Order.RoseTreeForestPos.subtree`. -/
theorem subtree_def (p : RoseTreeForestPos T) :
    p.subtree = (RoseTree.subtreeAt? (T p.root) p.path).get p.valid := by
  rw [subtree]

theorem subtreeAt?_eq_some_subtree (p : RoseTreeForestPos T) :
    RoseTree.subtreeAt? (T p.root) p.path = some p.subtree := by
  rw [subtree, Option.some_get]

/-- Dropping the last index of a nonempty valid path preserves validity in `Order.RoseTree`. -/
theorem subtreeAt?_dropLast_isSome {t : RoseTree α} {path : List ℕ} (hp : path ≠ [])
    (hv : (RoseTree.subtreeAt? t path).isSome) :
    (RoseTree.subtreeAt? t path.dropLast).isSome := by
  have hcat : path.dropLast ++ [path.getLast hp] = path := List.dropLast_concat_getLast hp
  rw [← hcat, RoseTree.subtreeAt?_append_singleton] at hv
  cases h : RoseTree.subtreeAt? t path.dropLast with
  | none =>
    simp only [h, Option.bind_none, Option.isSome_none, Bool.false_eq_true] at hv
  | some _ => simp only [Option.isSome_some]

/-- The subtree at a nonempty valid path `path` is an immediate child of the subtree at
`path.dropLast`. -/
theorem subtree_mem_children_dropLast {t : RoseTree α} {path : List ℕ} (hp : path ≠ [])
    (hv : (RoseTree.subtreeAt? t path).isSome)
    (hv' : (RoseTree.subtreeAt? t path.dropLast).isSome) :
    (RoseTree.subtreeAt? t path).get hv ∈
      ((RoseTree.subtreeAt? t path.dropLast).get hv').children := by
  have hcat : path.dropLast ++ [path.getLast hp] = path := List.dropLast_concat_getLast hp
  have hget : RoseTree.subtreeAt? t (path.dropLast ++ [path.getLast hp]) =
      some ((RoseTree.subtreeAt? t path).get hv) := by
    rw [hcat, Option.some_get]
  rw [RoseTree.subtreeAt?_append_singleton, Option.bind_eq_some_iff] at hget
  rcases hget with ⟨u, hu, hchild⟩
  have hu' : u = (RoseTree.subtreeAt? t path.dropLast).get hv' :=
    Option.some.inj (hu.symm.trans (Option.some_get hv').symm)
  subst hu'
  exact List.mem_of_getElem? hchild

end RoseTreeForestPos

namespace RootedTreeForest

/-- Construct a `RootedTreeForest` on all node positions `Order.RoseTreeForestPos T` of an
arbitrary indexed family `T : ι → Order.RoseTree α`. -/
def ofRoseTreeForest {ι : Type v} {α : Type w} (T : ι → RoseTree α) :
    RootedTreeForest (RoseTreeForestPos T) where
  parent p :=
    if hp : p.path = [] then none
    else some ⟨p.root, p.path.dropLast, RoseTreeForestPos.subtreeAt?_dropLast_isSome hp p.valid⟩
  wf_up := by
    refine Subrelation.wf (r := InvImage (· < ·) fun p : RoseTreeForestPos T ↦ p.path.length) ?_
      (measure _).wf
    intro p c hpc
    by_cases hc : c.path = []
    · simp only [hc, ↓reduceDIte] at hpc; cases hpc
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at hpc
      subst hpc
      simp only [InvImage, List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil hc) Nat.zero_lt_one
  wf_down := by
    refine Subrelation.wf (r := InvImage (· < ·) fun p : RoseTreeForestPos T ↦ p.subtree.size) ?_
      (measure _).wf
    intro c p hcp
    by_cases hc : c.path = []
    · simp only [hc, ↓reduceDIte] at hcp; cases hcp
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at hcp
      subst hcp
      simpa only [InvImage, RoseTreeForestPos.subtree] using
        RoseTree.size_lt_of_mem_children
          (RoseTreeForestPos.subtree_mem_children_dropLast hc c.valid
            (RoseTreeForestPos.subtreeAt?_dropLast_isSome hc c.valid))

/-- Definitional characterization of the parent map of `RootedTreeForest.ofRoseTreeForest`. -/
theorem ofRoseTreeForest_def {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    (p : RoseTreeForestPos T) :
    (ofRoseTreeForest T).parent p =
      if hp : p.path = [] then none
      else some ⟨p.root, p.path.dropLast,
        RoseTreeForestPos.subtreeAt?_dropLast_isSome hp p.valid⟩ := by
  rw [ofRoseTreeForest]

@[simp]
theorem parent_ofRoseTreeForest_nil {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    (p : RoseTreeForestPos T) (hp : p.path = []) :
    (ofRoseTreeForest T).parent p = none := by
  rw [ofRoseTreeForest]
  simp only [hp, ↓reduceDIte]

@[simp]
theorem parent_ofRoseTreeForest_ne_nil {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    (p : RoseTreeForestPos T) (hp : p.path ≠ []) :
    (ofRoseTreeForest T).parent p =
      some ⟨p.root, p.path.dropLast, RoseTreeForestPos.subtreeAt?_dropLast_isSome hp p.valid⟩ := by
  rw [ofRoseTreeForest]
  simp only [hp, ↓reduceDIte]

/-- Ancestry in `ofRoseTreeForest T` implies `Order.TreeEmbed r` from the descendant subtree to
the ancestor subtree for any reflexive relation `r`. -/
theorem treeEmbed_of_isAncestor_ofRoseTreeForest {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    {r : α → α → Prop} [Std.Refl r] {a b : RoseTreeForestPos T}
    (h : (ofRoseTreeForest T).IsAncestor a b) : TreeEmbed r b.subtree a.subtree := by
  rw [isAncestor_def] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact TreeEmbed.refl b.subtree
  | @head u w huw _ ih =>
    by_cases hw : w.path = []
    · rw [parent_ofRoseTreeForest_nil T w hw] at huw; cases huw
    · rw [parent_ofRoseTreeForest_ne_nil T w hw, Option.some.injEq] at huw
      subst huw
      have hmem : w.subtree ∈
          (⟨w.root, w.path.dropLast,
            RoseTreeForestPos.subtreeAt?_dropLast_isSome hw w.valid⟩ :
              RoseTreeForestPos T).subtree.children := by
        simpa only [RoseTreeForestPos.subtree] using
          RoseTreeForestPos.subtree_mem_children_dropLast hw w.valid _
      exact .subtree hmem ih

end RootedTreeForest

/-- Non-root path positions `(root, path)` representing the edges of an indexed family
`T : ι → Order.RoseTree α`. -/
@[ext]
structure RoseTreeForestEdge {ι : Type v} {α : Type w} (T : ι → RoseTree α) : Type v where
  /-- Index of the tree in the family `T`. -/
  root : ι
  /-- Nonempty child-index path from the root of `T root` to the lower endpoint of the edge. -/
  path : List ℕ
  /-- Nonemptiness witness ensuring the position corresponds to an edge rather than a root. -/
  nonempty : path ≠ []
  /-- Validity witness ensuring `path` addresses an existing node in `T root`. -/
  valid : (RoseTree.subtreeAt? (T root) path).isSome

namespace RootedTreeForest

/-- Construct a `RootedTreeForest` on all non-root edges `Order.RoseTreeForestEdge T` of an
indexed family `T : ι → Order.RoseTree α`. -/
def ofRoseTreeForestEdges {ι : Type v} {α : Type w} (T : ι → RoseTree α) :
    RootedTreeForest (RoseTreeForestEdge T) where
  parent e :=
    if hp : e.path.dropLast = [] then none
    else some ⟨e.root, e.path.dropLast, hp,
      RoseTreeForestPos.subtreeAt?_dropLast_isSome e.nonempty e.valid⟩
  wf_up := by
    refine Subrelation.wf (r := InvImage (· < ·) fun e : RoseTreeForestEdge T ↦ e.path.length) ?_
      (measure _).wf
    intro p c hpc
    by_cases hc : c.path.dropLast = []
    · simp only [hc, ↓reduceDIte] at hpc; cases hpc
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at hpc
      subst hpc
      simp only [InvImage, List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil c.nonempty) Nat.zero_lt_one
  wf_down := by
    let subtreeSize : RoseTreeForestEdge T → ℕ := fun e ↦
      ((RoseTree.subtreeAt? (T e.root) e.path).get e.valid).size
    refine Subrelation.wf (r := InvImage (· < ·) subtreeSize) ?_ (measure subtreeSize).wf
    intro c p hcp
    by_cases hc : c.path.dropLast = []
    · simp only [hc, ↓reduceDIte] at hcp; cases hcp
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at hcp
      subst hcp
      exact RoseTree.size_lt_of_mem_children
        (RoseTreeForestPos.subtree_mem_children_dropLast c.nonempty c.valid
          (RoseTreeForestPos.subtreeAt?_dropLast_isSome c.nonempty c.valid))

@[simp]
theorem parent_ofRoseTreeForestEdges_nil {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    (e : RoseTreeForestEdge T) (hp : e.path.dropLast = []) :
    (ofRoseTreeForestEdges T).parent e = none := by
  rw [ofRoseTreeForestEdges]
  simp only [hp, ↓reduceDIte]

@[simp]
theorem parent_ofRoseTreeForestEdges_ne_nil {ι : Type v} {α : Type w} (T : ι → RoseTree α)
    (e : RoseTreeForestEdge T) (hp : e.path.dropLast ≠ []) :
    (ofRoseTreeForestEdges T).parent e =
      some ⟨e.root, e.path.dropLast, hp,
        RoseTreeForestPos.subtreeAt?_dropLast_isSome e.nonempty e.valid⟩ := by
  rw [ofRoseTreeForestEdges]
  simp only [hp, ↓reduceDIte]

/-- Construct a `RootedTreeForest V` from a finite simple-graph tree `(G, hG)` rooted at vertex
`o : V`. -/
noncomputable def ofSimpleGraphTree {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [Finite V] : RootedTreeForest V := by
  classical
  refine ofFinite (fun v ↦ if v = o then none else some (hG.treeParent o v)) ?_
  refine Subrelation.wf (r := InvImage (· < ·) (G.vertexLength o)) ?_ (measure _).wf
  intro p c hpc
  by_cases hc : c = o
  · simp only [hc, ↓reduceIte] at hpc; cases hpc
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hpc
    subst hpc
    have hlen := hG.vertexLength_treeParent_add_one hc
    change G.vertexLength o (hG.treeParent o c) < G.vertexLength o c
    omega

@[simp]
theorem parent_ofSimpleGraphTree_root {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [Finite V] : (ofSimpleGraphTree hG o).parent o = none := by
  classical
  rw [ofSimpleGraphTree, parent_ofFinite]
  simp only [↓reduceIte]

@[simp]
theorem parent_ofSimpleGraphTree_ne {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) {o c : V}
    [Finite V] (hc : c ≠ o) : (ofSimpleGraphTree hG o).parent c = some (hG.treeParent o c) := by
  classical
  rw [ofSimpleGraphTree, parent_ofFinite]
  simp only [hc, ↓reduceIte]

private theorem existsUnique_lowerEndpoint {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (e : G.edgeSet) : ∃! v : V, v ≠ o ∧ e.1 = s(hG.treeParent o v, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := he
    rcases hG.adj_iff_isChild_or_isChild.mp hadj with hcw | hcu
    · refine ⟨w, ⟨hcw.ne_root, ?_⟩, fun v ⟨hv, hve⟩ ↦ ?_⟩
      · change s(u, w) = s(hG.treeParent o w, w)
        rw [hG.isAncestor_treeParent_of_isChild hcw]
      · simp only [Sym2.eq_iff] at hve
        rcases hve with ⟨_, rfl⟩ | ⟨hpv, hwu⟩
        · rfl
        · have h1 := hG.vertexLength_treeParent_add_one hv
          have h2 := hG.vertexLength_treeParent_add_one hcw.ne_root
          have hp_eq : hG.treeParent o w = u := hG.isAncestor_treeParent_of_isChild hcw
          rw [hp_eq, hpv] at h2
          rw [← hwu] at h1
          omega
    · refine ⟨u, ⟨hcu.ne_root, ?_⟩, fun v ⟨hv, hve⟩ ↦ ?_⟩
      · change s(u, w) = s(hG.treeParent o u, u)
        rw [hG.isAncestor_treeParent_of_isChild hcu, Sym2.eq_swap]
      · simp only [Sym2.eq_iff] at hve
        rcases hve with ⟨hpv, rfl⟩ | ⟨rfl, _⟩
        · have h1 := hG.vertexLength_treeParent_add_one hv
          have h2 := hG.vertexLength_treeParent_add_one hcu.ne_root
          have hp_eq : hG.treeParent o u = w := hG.isAncestor_treeParent_of_isChild hcu
          rw [hp_eq] at h2
          rw [← hpv] at h1
          omega
        · rfl

private noncomputable def edgeEquivNonRoot {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) : G.edgeSet ≃ {v : V // v ∉ ({o} : Set V)} where
  toFun e :=
    ⟨Classical.choose (existsUnique_lowerEndpoint hG o e),
      Set.mem_singleton_iff.not.mpr
        (Classical.choose_spec (existsUnique_lowerEndpoint hG o e)).1.1⟩
  invFun v :=
    ⟨s(hG.treeParent o v.1, v.1), hG.adj_treeParent (Set.mem_singleton_iff.not.mp v.2)⟩
  left_inv e := by
    ext1
    exact (Classical.choose_spec (existsUnique_lowerEndpoint hG o e)).1.2.symm
  right_inv v := by
    ext1
    exact ((Classical.choose_spec (existsUnique_lowerEndpoint hG o
      ⟨s(hG.treeParent o v.1, v.1),
        hG.adj_treeParent (Set.mem_singleton_iff.not.mp v.2)⟩)).2 v.1
      ⟨Set.mem_singleton_iff.not.mp v.2, rfl⟩).symm

/-- Construct a `RootedTreeForest G.edgeSet` on the edge set of a finite simple-graph tree
`(G, hG)` rooted at vertex `o : V`. -/
noncomputable def ofSimpleGraphTreeEdges {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [Finite V] : RootedTreeForest G.edgeSet :=
  ((ofSimpleGraphTree hG o).delete ({o} : Set V)).congrEquiv (edgeEquivNonRoot hG o)

private theorem vertexLength_pos_of_edgeEquivNonRoot {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    0 < G.vertexLength o (edgeEquivNonRoot hG o e).1 :=
  hG.vertexLength_pos_of_ne (Set.mem_singleton_iff.not.mp (edgeEquivNonRoot hG o e).2)

private theorem vertexLength_edgeEquivNonRoot_of_parent {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Finite V] {p c : G.edgeSet}
    (hpc : (ofSimpleGraphTreeEdges hG o).parent c = some p) :
    G.vertexLength o (edgeEquivNonRoot hG o p).1 <
      G.vertexLength o (edgeEquivNonRoot hG o c).1 := by
  rw [ofSimpleGraphTreeEdges, parent_congrEquiv, Option.map_eq_some_iff] at hpc
  rcases hpc with ⟨q, hq, hqp⟩
  have hqe : q = edgeEquivNonRoot hG o p := by
    rw [← hqp, Equiv.apply_symm_apply]
  subst hqe
  have hc_ne : (edgeEquivNonRoot hG o c).1 ≠ o :=
    Set.mem_singleton_iff.not.mp (edgeEquivNonRoot hG o c).2
  have hcp := parent_ofSimpleGraphTree_ne hG hc_ne
  rw [parent_delete, hcp] at hq
  dsimp only at hq
  by_cases hmem : hG.treeParent o (edgeEquivNonRoot hG o c).1 ∈ ({o} : Set V)
  · have ho : hG.treeParent o (edgeEquivNonRoot hG o c).1 = o := Set.mem_singleton_iff.mp hmem
    rw [ho, nearestKeep_of_mem_none _ _ (Set.mem_singleton o) (parent_ofSimpleGraphTree_root hG o)]
      at hq
    cases hq
  · rw [nearestKeep_of_notMem _ _ hmem, Option.some.injEq] at hq
    have hval : (edgeEquivNonRoot hG o p).1 = hG.treeParent o (edgeEquivNonRoot hG o c).1 := by
      simpa only [Subtype.ext_iff] using hq.symm
    have hlen := hG.vertexLength_treeParent_add_one hc_ne
    rw [hval]
    omega

@[simp]
theorem parent_ofSimpleGraphTreeEdges_eq_none_iff {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Finite V] (e : G.edgeSet) :
    (ofSimpleGraphTreeEdges hG o).parent e = none ↔ o ∈ e.1 := by
  rw [ofSimpleGraphTreeEdges, parent_congrEquiv, Option.map_eq_none_iff, parent_delete]
  have hne : (edgeEquivNonRoot hG o e).1 ≠ o :=
    Set.mem_singleton_iff.not.mp (edgeEquivNonRoot hG o e).2
  have he : e.1 = s(hG.treeParent o (edgeEquivNonRoot hG o e).1,
      (edgeEquivNonRoot hG o e).1) :=
    (Classical.choose_spec (existsUnique_lowerEndpoint hG o e)).1.2
  rw [parent_ofSimpleGraphTree_ne hG hne]
  dsimp only
  by_cases hp : hG.treeParent o (edgeEquivNonRoot hG o e).1 = o
  · rw [hp, nearestKeep_of_mem_none _ _ (Set.mem_singleton o) (parent_ofSimpleGraphTree_root hG o)]
    refine iff_of_true rfl ?_
    rw [he, hp]
    exact Sym2.mem_mk_left o _
  · have hp_not : hG.treeParent o (edgeEquivNonRoot hG o e).1 ∉ ({o} : Set V) :=
      Set.mem_singleton_iff.not.mpr hp
    rw [nearestKeep_of_notMem _ _ hp_not]
    refine iff_of_false (by simp) ?_
    rw [he, Sym2.mem_iff]
    rintro (h | h)
    · exact hp h.symm
    · exact hne h.symm

theorem isRoot_ofSimpleGraphTreeEdges_iff {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Finite V] (e : G.edgeSet) :
    (ofSimpleGraphTreeEdges hG o).IsRoot e ↔ o ∈ e.1 := by
  rw [isRoot_iff, parent_ofSimpleGraphTreeEdges_eq_none_iff]

theorem parent_ofSimpleGraphTreeEdges_eq_some_iff {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Finite V] (e p : G.edgeSet) :
    (ofSimpleGraphTreeEdges hG o).parent e = some p ↔
      ∃ u v w : V, hG.IsChild o u v ∧ hG.IsChild o v w ∧
        p.1 = s(u, v) ∧ e.1 = s(v, w) := by
  constructor
  · intro hpc
    let v : V := (edgeEquivNonRoot hG o p).1
    let w : V := (edgeEquivNonRoot hG o e).1
    have hv_ne : v ≠ o := Set.mem_singleton_iff.not.mp (edgeEquivNonRoot hG o p).2
    have hw_ne : w ≠ o := Set.mem_singleton_iff.not.mp (edgeEquivNonRoot hG o e).2
    have hp_eq : p.1 = s(hG.treeParent o v, v) :=
      (Classical.choose_spec (existsUnique_lowerEndpoint hG o p)).1.2
    have he_eq : e.1 = s(hG.treeParent o w, w) :=
      (Classical.choose_spec (existsUnique_lowerEndpoint hG o e)).1.2
    have hvp : v = hG.treeParent o w := by
      rw [ofSimpleGraphTreeEdges, parent_congrEquiv, Option.map_eq_some_iff] at hpc
      rcases hpc with ⟨q, hq, hqp⟩
      have hqe : q = edgeEquivNonRoot hG o p := by
        rw [← hqp, Equiv.apply_symm_apply]
      subst hqe
      rw [parent_delete, parent_ofSimpleGraphTree_ne hG hw_ne] at hq
      dsimp only at hq
      by_cases hmem : hG.treeParent o w ∈ ({o} : Set V)
      · rw [Set.mem_singleton_iff.mp hmem,
          nearestKeep_of_mem_none _ _ (Set.mem_singleton o)
            (parent_ofSimpleGraphTree_root hG o)] at hq
        cases hq
      · rw [nearestKeep_of_notMem _ _ hmem, Option.some.injEq] at hq
        exact congrArg Subtype.val hq.symm
    refine ⟨hG.treeParent o v, v, w, hG.isChild_treeParent hv_ne,
      hvp ▸ hG.isChild_treeParent hw_ne, hp_eq, hvp ▸ he_eq⟩
  · rintro ⟨u, v, w, huv, hvw, hp_eq, he_eq⟩
    have hv_ne : v ≠ o := huv.ne_root
    have hw_ne : w ≠ o := hvw.ne_root
    have htpv : hG.treeParent o v = u := hG.isAncestor_treeParent_of_isChild huv
    have htpw : hG.treeParent o w = v := hG.isAncestor_treeParent_of_isChild hvw
    have hv_edge : (edgeEquivNonRoot hG o p).1 = v := by
      refine ((Classical.choose_spec (existsUnique_lowerEndpoint hG o p)).2 v ⟨hv_ne, ?_⟩).symm
      rw [htpv, hp_eq]
    have hw_edge : (edgeEquivNonRoot hG o e).1 = w := by
      refine ((Classical.choose_spec (existsUnique_lowerEndpoint hG o e)).2 w ⟨hw_ne, ?_⟩).symm
      rw [htpw, he_eq]
    rw [ofSimpleGraphTreeEdges, parent_congrEquiv, Option.map_eq_some_iff]
    refine ⟨edgeEquivNonRoot hG o p, ?_, Equiv.symm_apply_apply _ _⟩
    rw [parent_delete, parent_ofSimpleGraphTree_ne hG (hw_edge.symm ▸ hw_ne)]
    dsimp only
    rw [hw_edge, htpw, nearestKeep_of_notMem _ _ (Set.mem_singleton_iff.not.mpr hv_ne)]
    congr 1
    exact Subtype.ext hv_edge.symm

theorem parent_ofSimpleGraphTreeEdges_mem_inter {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Finite V] {c p : G.edgeSet}
    (hpc : (ofSimpleGraphTreeEdges hG o).parent c = some p) :
    ∃ v : V, v ∈ p.1 ∧ v ∈ c.1 := by
  obtain ⟨u, v, w, _, _, hp, hc⟩ := (parent_ofSimpleGraphTreeEdges_eq_some_iff hG o c p).mp hpc
  exact ⟨v, hp ▸ Sym2.mem_mk_right u v, hc ▸ Sym2.mem_mk_left v w⟩

/-- Construct a `RootedTreeForest G.edgeSet` on the edge set of a finite simple-graph tree
`(G, hG)` with a chosen unique root edge `e₀ : G.edgeSet`. -/
noncomputable def ofSimpleGraphTreeRootEdge {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    [Finite V] (e₀ : G.edgeSet) : RootedTreeForest G.edgeSet := by
  classical
  let o : V := e₀.1.out.1
  let base : RootedTreeForest G.edgeSet := ofSimpleGraphTreeEdges hG o
  refine ofFinite (fun e ↦ if e = e₀ then none else
      match base.parent e with | none => some e₀ | some p => some p) ?_
  let μ : G.edgeSet → ℕ := fun e ↦
    2 * G.vertexLength o (edgeEquivNonRoot hG o e).1 + if e = e₀ then 0 else 1
  refine Subrelation.wf (r := InvImage (· < ·) μ) ?_ (measure μ).wf
  intro p c hpc
  by_cases hc : c = e₀
  · simp only [hc, ↓reduceIte] at hpc; cases hpc
  · simp only [hc, ↓reduceIte] at hpc
    split at hpc <;> rename_i q hbp
    · simp only [Option.some.injEq] at hpc
      subst hpc
      have he₀_len : G.vertexLength o (edgeEquivNonRoot hG o e₀).1 = 1 := by
        have hout : s(e₀.1.out.1, e₀.1.out.2) = e₀.1 := Quot.out_eq e₀.1
        have hadj_e₀ : G.Adj o e₀.1.out.2 := by
          have he := e₀.2
          rw [← hout] at he
          exact he
        have hchild : hG.IsChild o o e₀.1.out.2 :=
          ⟨hadj_e₀, hG.isAncestor_root o e₀.1.out.2⟩
        have hve₀ : (edgeEquivNonRoot hG o e₀).1 = e₀.1.out.2 := by
          have hex := (Classical.choose_spec (existsUnique_lowerEndpoint hG o e₀)).2
            e₀.1.out.2 ⟨hchild.ne_root, by
              rw [hG.isAncestor_treeParent_of_isChild hchild]
              exact hout.symm⟩
          exact hex.symm
        rw [hve₀, hchild.vertexLength_eq, G.vertexLength_self]
      have hpos : 0 < G.vertexLength o (edgeEquivNonRoot hG o c).1 :=
        vertexLength_pos_of_edgeEquivNonRoot hG o c
      simp only [InvImage, μ, ↓reduceIte, hc, he₀_len]
      omega
    · simp only [Option.some.injEq] at hpc
      subst hpc
      have hlt : G.vertexLength o (edgeEquivNonRoot hG o q).1 <
          G.vertexLength o (edgeEquivNonRoot hG o c).1 :=
        vertexLength_edgeEquivNonRoot_of_parent hG o hbp
      simp only [InvImage, μ, hc, ↓reduceIte]
      split_ifs <;> omega

@[simp]
theorem parent_ofSimpleGraphTreeRootEdge_root {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    [Finite V] (e₀ : G.edgeSet) : (ofSimpleGraphTreeRootEdge hG e₀).parent e₀ = none := by
  classical
  rw [ofSimpleGraphTreeRootEdge, parent_ofFinite]
  simp only [↓reduceIte]

theorem parent_ofSimpleGraphTreeRootEdge_ne {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    [Finite V] {e₀ e : G.edgeSet} (he : e ≠ e₀) :
    (ofSimpleGraphTreeRootEdge hG e₀).parent e =
      match (ofSimpleGraphTreeEdges hG e₀.1.out.1).parent e with
      | none => some e₀
      | some p => some p := by
  classical
  rw [ofSimpleGraphTreeRootEdge, parent_ofFinite]
  simp only [he, ↓reduceIte]
  rfl

theorem isRoot_ofSimpleGraphTreeRootEdge_iff {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    [Finite V] (e₀ e : G.edgeSet) :
    (ofSimpleGraphTreeRootEdge hG e₀).IsRoot e ↔ e = e₀ := by
  rw [isRoot_iff]
  by_cases he : e = e₀
  · subst he; simp only [parent_ofSimpleGraphTreeRootEdge_root]
  · rw [parent_ofSimpleGraphTreeRootEdge_ne hG he]
    split <;> exact iff_of_false (by simp) he

theorem parent_ofSimpleGraphTreeRootEdge_mem_inter {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) [Finite V] {e₀ c p : G.edgeSet}
    (hpc : (ofSimpleGraphTreeRootEdge hG e₀).parent c = some p) :
    ∃ v : V, v ∈ p.1 ∧ v ∈ c.1 := by
  by_cases hc : c = e₀
  · subst hc; simp only [parent_ofSimpleGraphTreeRootEdge_root] at hpc; cases hpc
  · rw [parent_ofSimpleGraphTreeRootEdge_ne hG hc] at hpc
    cases hbp : (ofSimpleGraphTreeEdges hG e₀.1.out.1).parent c with
    | none =>
      rw [hbp, Option.some.injEq] at hpc
      subst hpc
      have ho_c : e₀.1.out.1 ∈ c.1 :=
        (parent_ofSimpleGraphTreeEdges_eq_none_iff hG e₀.1.out.1 c).mp hbp
      let o : V := e₀.1.out.1
      have hout : s(o, e₀.1.out.2) = e₀.1 := Quot.out_eq e₀.1
      have ho_e₀ : o ∈ e₀.1 := by
        have hmem : o ∈ s(o, e₀.1.out.2) := Sym2.mem_mk_left _ _
        rwa [hout] at hmem
      exact ⟨o, ho_e₀, ho_c⟩
    | some q =>
      rw [hbp, Option.some.injEq] at hpc
      subst hpc
      exact parent_ofSimpleGraphTreeEdges_mem_inter hG e₀.1.out.1 hbp

theorem isAncestor_ofSimpleGraphTreeRootEdge_root {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) [Finite V] (e₀ e : G.edgeSet) :
    (ofSimpleGraphTreeRootEdge hG e₀).IsAncestor e₀ e := by
  induction e using (ofSimpleGraphTreeRootEdge hG e₀).wf_up.induction with
  | h x ih =>
    cases hx : (ofSimpleGraphTreeRootEdge hG e₀).parent x with
    | none =>
      have hroot : (ofSimpleGraphTreeRootEdge hG e₀).IsRoot x := (isRoot_iff _).mpr hx
      rw [(isRoot_ofSimpleGraphTreeRootEdge_iff hG e₀ x).mp hroot]
    | some p =>
      exact (ih p hx).trans (IsChild.isAncestor ((isChild_iff _).mpr hx))

end RootedTreeForest

end Constructors

/-! ### 4. Antichain Extraction and the Geelen–Gerards–Whittle Tree Lemma -/

section TreeLemma

variable {α : Type*} {E : Type*}

/-- A sequence `f : ℕ → α` is an `r`-antichain if its terms are pairwise `r`-incomparable:
`¬ r (f i) (f j)` whenever `i ≠ j`. -/
def IsAntichain (r : α → α → Prop) (f : ℕ → α) : Prop :=
  Pairwise fun i j ↦ ¬ r (f i) (f j)

/-- Definitional characterization of `Order.IsAntichain`. -/
theorem isAntichain_def (r : α → α → Prop) (f : ℕ → α) :
    IsAntichain r f ↔ Pairwise fun i j ↦ ¬ r (f i) (f j) := by
  rw [IsAntichain]

theorem isAntichain_iff {r : α → α → Prop} {f : ℕ → α} :
    IsAntichain r f ↔ ∀ ⦃i j : ℕ⦄, i ≠ j → ¬ r (f i) (f j) := by
  rw [isAntichain_def, Pairwise]

/-- Every `r`-antichain is an `r`-bad sequence. -/
theorem IsAntichain.isBadSeq {r : α → α → Prop} {f : ℕ → α} (h : IsAntichain r f) :
    IsBadSeq r f :=
  fun _ _ hmn ↦ (isAntichain_iff.mp h) hmn.ne

/-- Subsequences of an `r`-antichain along a strictly monotone map remain `r`-antichains. -/
theorem IsAntichain.comp_strictMono {r : α → α → Prop} {f : ℕ → α} {g : ℕ → ℕ}
    (hg : StrictMono g) (hf : IsAntichain r f) : IsAntichain r (f ∘ g) :=
  isAntichain_iff.mpr fun _ _ hij ↦ (isAntichain_iff.mp hf) (hg.injective.ne hij)

/-- Every `r`-bad sequence in a relation `r` admitting no infinite strictly descending chain has a
subsequence that is a pairwise-incomparable `r`-antichain. -/
theorem exists_strictMono_isAntichain_of_isBadSeq {r : α → α → Prop}
    (hno : ¬ ∃ g : ℕ → α, ∀ n, r (g (n + 1)) (g n) ∧ ¬ r (g n) (g (n + 1)))
    {f : ℕ → α} (hf : IsBadSeq r f) :
    ∃ φ : ℕ ↪o ℕ, IsAntichain r (f ∘ φ) := by
  let s : ℕ → ℕ → Prop := fun m n ↦ m = n ∨ ¬ r (f n) (f m)
  have hs : WellQuasiOrdered s := by
    intro σ
    obtain ⟨τ, hτ⟩ := (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq σ
    by_cases hrep : ∃ k : ℕ, σ (τ k) = σ (τ (k + 1))
    · rcases hrep with ⟨k, hk⟩
      exact ⟨τ k, τ (k + 1), τ.strictMono (Nat.lt_succ_self k), Or.inl hk⟩
    · push Not at hrep
      have hinc : ∀ k : ℕ, σ (τ k) < σ (τ (k + 1)) :=
        fun k ↦ lt_of_le_of_ne (hτ k (k + 1) (Nat.le_succ k)) (hrep k)
      have hnotall : ¬ ∀ k : ℕ, r (f (σ (τ (k + 1)))) (f (σ (τ k))) := by
        intro hall
        exact hno ⟨fun k ↦ f (σ (τ k)), fun k ↦ ⟨hall k, hf (hinc k)⟩⟩
      push Not at hnotall
      rcases hnotall with ⟨k, hk⟩
      exact ⟨τ k, τ (k + 1), τ.strictMono (Nat.lt_succ_self k), Or.inr hk⟩
  obtain ⟨φ, hφ⟩ := hs.exists_strictMono_subseq id
  refine ⟨φ, isAntichain_iff.mpr fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hf (φ.strictMono hlt)
  · rcases hφ hgt with heq | hnr
    · exact absurd heq (φ.strictMono hgt).ne
    · exact hnr

/-- Variant of `Order.exists_strictMono_isAntichain_of_isBadSeq` assuming well-foundedness of the
strict part `fun a b ↦ r a b ∧ ¬ r b a`. -/
theorem exists_strictMono_isAntichain_of_wellFounded {r : α → α → Prop}
    (hwf : WellFounded fun a b : α ↦ r a b ∧ ¬ r b a)
    {f : ℕ → α} (hf : IsBadSeq r f) :
    ∃ φ : ℕ ↪o ℕ, IsAntichain r (f ∘ φ) :=
  exists_strictMono_isAntichain_of_isBadSeq
    (fun ⟨g, hg⟩ ↦ (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨g, hg⟩) hf

private lemma wellQuasiOrdered_subset {s t : Set E} {r : E → E → Prop} (hst : s ⊆ t)
    (ht : WellQuasiOrdered fun x y : t ↦ r x.1 y.1) :
    WellQuasiOrdered fun x y : s ↦ r x.1 y.1 := by
  intro f
  obtain ⟨m, n, hmn, hrel⟩ := ht fun k ↦ ⟨(f k).1, hst (f k).2⟩
  exact ⟨m, n, hmn, hrel⟩

private lemma exists_strictMono_const_of_finite_range (w : E → ℕ) (hw : (Set.range w).Finite)
    (f : ℕ → E) : ∃ (k : ℕ) (φ : ℕ ↪o ℕ), ∀ n : ℕ, w (f (φ n)) = k := by
  have hfin : Finite (Set.range w) := hw.to_subtype
  have hrel : WellQuasiOrdered (· = · : Set.range w → Set.range w → Prop) :=
    Finite.wellQuasiOrdered (· = ·)
  obtain ⟨φ, hφ⟩ := hrel.exists_strictMono_subseq fun n ↦ ⟨w (f n), Set.mem_range_self _⟩
  refine ⟨w (f (φ 0)), φ, fun n ↦ ?_⟩
  cases n with
  | zero => rfl
  | succ m => exact (congrArg Subtype.val (hφ (Nat.zero_lt_succ m))).symm

/-- **Unconditional Tree Lemma (Weight-Free Form)**: Let `F : RootedTreeForest E` and let `r` be a
transitive relation on `E` with no infinite strictly descending chain and satisfying ancestry
monotonicity (`∀ a b, F.IsAncestor a b → r b a`). If `r` is not well-quasi-ordered on `E`, then
there exists an `r`-antichain (and `r`-bad sequence) `f : ℕ → E` whose union of immediate children
`⋃ n, F.children (f n)` is well-quasi-ordered under `r`. -/
theorem exists_antichain_children_wqo (F : RootedTreeForest E)
    (r : E → E → Prop) [IsTrans E r]
    (hno : ¬ ∃ g : ℕ → E, ∀ n, r (g (n + 1)) (g n) ∧ ¬ r (g n) (g (n + 1)))
    (hanc : ∀ a b : E, F.IsAncestor a b → r b a)
    (hnot : ¬ WellQuasiOrdered r) :
    ∃ f : ℕ → E, IsAntichain r f ∧ IsBadSeq r f ∧
      WellQuasiOrdered fun x y : ⋃ n : ℕ, F.children (f n) ↦ r x.1 y.1 := by
  have hbad : ∃ f : ℕ → E, IsBadSeq r f := by
    rwa [wellQuasiOrdered_iff_not_exists_isBadSeq, not_not] at hnot
  obtain ⟨f₀, hf₀_bad, hf₀_min⟩ :=
    exists_minimal_isBadSeq F.wellFounded_flip_isStrictAncestor hbad
  have hchild_wqo : WellQuasiOrdered fun x y : ⋃ n : ℕ, F.children (f₀ n) ↦ r x.1 y.1 := by
    rw [wellQuasiOrdered_iff_not_exists_isBadSeq]
    rintro ⟨g, hg_bad⟩
    have hmem : ∀ i : ℕ, ∃ ν : ℕ, (g i).1 ∈ F.children (f₀ ν) := fun i ↦ by
      simpa only [Set.mem_iUnion] using (g i).2
    choose ν hν using hmem
    obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq ν
    let n₀ : ℕ := ν (φ 0)
    let splice (k : ℕ) : E := if k < n₀ then f₀ k else (g (φ (k - n₀))).1
    have hnot_bad : ¬ IsBadSeq r splice := by
      refine hf₀_min n₀ splice (fun k hk ↦ ?_) ?_
      · simp only [splice, hk, ↓reduceIte]
      · have hch : (g (φ 0)).1 ∈ F.children (f₀ n₀) := hν (φ 0)
        rw [RootedTreeForest.mem_children_iff_isChild] at hch
        simpa only [splice, lt_irrefl, ↓reduceIte, Nat.sub_self] using
          RootedTreeForest.IsChild.isStrictAncestor hch
    rw [isBadSeq_iff] at hnot_bad
    push Not at hnot_bad
    rcases hnot_bad with ⟨i, j, hij, hrel⟩
    by_cases hj : j < n₀
    · have hi : i < n₀ := lt_trans hij hj
      simp only [splice, hi, hj, ↓reduceIte] at hrel
      exact hf₀_bad hij hrel
    · by_cases hi : i < n₀
      · simp only [splice, hi, hj, ↓reduceIte] at hrel
        let p : ℕ := ν (φ (j - n₀))
        have hle : n₀ ≤ p := hφ 0 (j - n₀) (Nat.zero_le _)
        have hip : i < p := lt_of_lt_of_le hi hle
        have hchp : (g (φ (j - n₀))).1 ∈ F.children (f₀ p) := hν (φ (j - n₀))
        rw [RootedTreeForest.mem_children_iff_isChild] at hchp
        have hj_anc : F.IsAncestor (f₀ p) (g (φ (j - n₀))).1 :=
          RootedTreeForest.IsChild.isAncestor hchp
        exact hf₀_bad hip (IsTrans.trans _ _ _ hrel (hanc _ _ hj_anc))
      · simp only [splice, hi, hj, ↓reduceIte] at hrel
        have hm : i - n₀ < j - n₀ := by omega
        exact hg_bad (φ.strictMono hm) hrel
  obtain ⟨ψ, hψ⟩ := exists_strictMono_isAntichain_of_isBadSeq hno hf₀_bad
  refine ⟨f₀ ∘ ψ, hψ, hψ.isBadSeq, wellQuasiOrdered_subset ?_ hchild_wqo⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨ψ n, hn⟩

/-- **Geelen–Gerards–Whittle (2002) Lemma (3.1)**: Let `F : RootedTreeForest E`, `r` a transitive
relation on `E` with no infinite strictly descending sequence and satisfying ancestry monotonicity
(`∀ a b, F.IsAncestor a b → r b a`), and `w : E → ℕ` a weight function with finite range. If `r` is
not well-quasi-ordered on `E`, then there exist a constant weight `k : ℕ` and an `r`-antichain (and
`r`-bad sequence) `f : ℕ → E` taking constant weight `w (f n) = k` whose union of immediate
children `⋃ n, F.children (f n)` is well-quasi-ordered under `r`. -/
theorem lem_lem_trees (F : RootedTreeForest E) (r : E → E → Prop) [IsTrans E r]
    (hno : ¬ ∃ g : ℕ → E, ∀ n, r (g (n + 1)) (g n) ∧ ¬ r (g n) (g (n + 1)))
    (w : E → ℕ) (hw : (Set.range w).Finite)
    (hanc : ∀ a b : E, F.IsAncestor a b → r b a)
    (hnot : ¬ WellQuasiOrdered r) :
    ∃ (k : ℕ) (f : ℕ → E), (∀ n : ℕ, w (f n) = k) ∧ IsAntichain r f ∧ IsBadSeq r f ∧
      WellQuasiOrdered fun x y : ⋃ n : ℕ, F.children (f n) ↦ r x.1 y.1 := by
  obtain ⟨f, hf_anti, _, hf_wqo⟩ := exists_antichain_children_wqo F r hno hanc hnot
  obtain ⟨k, φ, hk⟩ := exists_strictMono_const_of_finite_range w hw f
  refine ⟨k, f ∘ φ, hk, hf_anti.comp_strictMono φ.strictMono,
    (hf_anti.comp_strictMono φ.strictMono).isBadSeq, wellQuasiOrdered_subset ?_ hf_wqo⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨φ n, hn⟩

/-- Bounded-weight specialization of `Order.lem_lem_trees`. -/
theorem lem_lem_trees_of_bdd (F : RootedTreeForest E) (r : E → E → Prop) [IsTrans E r]
    (hno : ¬ ∃ g : ℕ → E, ∀ n, r (g (n + 1)) (g n) ∧ ¬ r (g n) (g (n + 1)))
    (w : E → ℕ) (B : ℕ) (hB : ∀ e : E, w e ≤ B)
    (hanc : ∀ a b : E, F.IsAncestor a b → r b a)
    (hnot : ¬ WellQuasiOrdered r) :
    ∃ (k : ℕ) (f : ℕ → E), (∀ n : ℕ, w (f n) = k) ∧ IsAntichain r f ∧ IsBadSeq r f ∧
      WellQuasiOrdered fun x y : ⋃ n : ℕ, F.children (f n) ↦ r x.1 y.1 := by
  have hw : (Set.range w).Finite :=
    (Set.finite_Iic B).subset fun _ ⟨e, he⟩ ↦ he ▸ hB e
  exact lem_lem_trees F r hno w hw hanc hnot

/-- Image-finiteness specialization of `Order.lem_lem_trees` (`Set.Finite (w '' Set.univ)`). -/
theorem lem_lem_trees_of_finite_image (F : RootedTreeForest E) (r : E → E → Prop) [IsTrans E r]
    (hno : ¬ ∃ g : ℕ → E, ∀ n, r (g (n + 1)) (g n) ∧ ¬ r (g n) (g (n + 1)))
    (w : E → ℕ) (hw : (w '' Set.univ).Finite)
    (hanc : ∀ a b : E, F.IsAncestor a b → r b a)
    (hnot : ¬ WellQuasiOrdered r) :
    ∃ (k : ℕ) (f : ℕ → E), (∀ n : ℕ, w (f n) = k) ∧ IsAntichain r f ∧ IsBadSeq r f ∧
      WellQuasiOrdered fun x y : ⋃ n : ℕ, F.children (f n) ↦ r x.1 y.1 := by
  rw [Set.image_univ] at hw
  exact lem_lem_trees F r hno w hw hanc hnot

end TreeLemma

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- A concrete infinite family of finite rose trees `.node (n + 1) [.node n []]` over `ℕ`. -/
def monotoneRoseTreeFamily (n : ℕ) : RoseTree ℕ :=
  .node (n + 1) [.node n []]

@[simp]
theorem monotoneRoseTreeFamily_def (n : ℕ) :
    monotoneRoseTreeFamily n = .node (n + 1) [.node n []] := (rfl)

/-- Over `monotoneRoseTreeFamily : ℕ → RoseTree ℕ`, the homeomorphic tree-embedding relation on
subtrees at node positions is well-quasi-ordered and monotone along forest ancestry. -/
theorem monotoneRoseTreeForest_wellQuasiOrdered :
    let T : ℕ → RoseTree ℕ := monotoneRoseTreeFamily
    let F := RootedTreeForest.ofRoseTreeForest T
    let r : RoseTreeForestPos T → RoseTreeForestPos T → Prop :=
      fun a b ↦ TreeEmbed (· ≤ · : ℕ → ℕ → Prop) a.subtree b.subtree
    WellQuasiOrdered r ∧ ∀ a b : RoseTreeForestPos T, F.IsAncestor a b → r b a := by
  refine ⟨?_, fun a b h ↦ RootedTreeForest.treeEmbed_of_isAncestor_ofRoseTreeForest _ h⟩
  exact wellQuasiOrdered_treeEmbed_le.onFun RoseTreeForestPos.subtree fun _ _ h ↦ h

/-- Non-vacuity witness (a): there exists an infinite nontrivial rooted tree forest of finite
`Order.RoseTree`s equipped with an ancestry-monotone well-quasi-ordered preorder. -/
theorem exists_wqo_roseTree_forest :
    ∃ (E : Type) (F : RootedTreeForest E) (r : E → E → Prop),
      Infinite E ∧ IsPreorder E r ∧ (∀ a b, F.IsAncestor a b → r b a) ∧ WellQuasiOrdered r := by
  let T : ℕ → RoseTree ℕ := monotoneRoseTreeFamily
  let F := RootedTreeForest.ofRoseTreeForest T
  let r : RoseTreeForestPos T → RoseTreeForestPos T → Prop :=
    fun a b ↦ TreeEmbed (· ≤ · : ℕ → ℕ → Prop) a.subtree b.subtree
  have hinf : Infinite (RoseTreeForestPos T) := by
    refine Infinite.of_injective (fun n ↦ ⟨n, [], by simp only [RoseTree.subtreeAt?_nil,
      Option.isSome_some]⟩) fun m n h ↦ ?_
    exact congrArg RoseTreeForestPos.root h
  have hpre : IsPreorder (RoseTreeForestPos T) r :=
    { refl := fun x ↦ TreeEmbed.refl x.subtree
      trans := fun _ _ _ h₁ h₂ ↦ TreeEmbed.trans h₁ h₂ }
  exact ⟨RoseTreeForestPos T, F, r, hinf, hpre,
    monotoneRoseTreeForest_wellQuasiOrdered.2, monotoneRoseTreeForest_wellQuasiOrdered.1⟩

/-- A two-level rooted tree forest on `Fin 2 × ℕ` with roots `(0, n)` and children `(1, n)` whose
parent is `(0, n)`. -/
def twoLevelForest : RootedTreeForest (Fin 2 × ℕ) where
  parent x := if x.1 = 0 then none else some (0, x.2)
  wf_up := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x : Fin 2 × ℕ ↦ x.1.1) ?_ (measure _).wf
    intro p c hpc
    by_cases hc : c.1 = 0
    · simp only [hc, ↓reduceIte] at hpc; cases hpc
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hpc
      subst hpc
      have hc1 : c.1 = 1 := by omega
      simp only [InvImage, hc1]; decide
  wf_down := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x : Fin 2 × ℕ ↦ 1 - x.1.1) ?_
      (measure _).wf
    intro c p hcp
    by_cases hc : c.1 = 0
    · simp only [hc, ↓reduceIte] at hcp; cases hcp
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hcp
      subst hcp
      have hc1 : c.1 = 1 := by omega
      simp only [InvImage, hc1]; decide

@[simp]
theorem parent_twoLevelForest (x : Fin 2 × ℕ) :
    twoLevelForest.parent x = if x.1 = 0 then none else some (0, x.2) := by
  rw [twoLevelForest]

/-- Relation on `Fin 2 × ℕ` making the root level `(0, n)` an infinite antichain and the child
level `(1, n)` isomorphic to `(ℕ, ≤)`, while respecting ancestry monotonicity `(1, n) ≤ (0, n)`. -/
def twoLevelRel (x y : Fin 2 × ℕ) : Prop :=
  (x.1 = 0 ∧ y.1 = 0 ∧ x.2 = y.2) ∨ (x.1 = 1 ∧ x.2 ≤ y.2)

@[simp]
theorem twoLevelRel_iff {x y : Fin 2 × ℕ} :
    twoLevelRel x y ↔ (x.1 = 0 ∧ y.1 = 0 ∧ x.2 = y.2) ∨ (x.1 = 1 ∧ x.2 ≤ y.2) := by
  rw [twoLevelRel]

/-- Constant-bound weight function `x ↦ x.1.1` on `Fin 2 × ℕ`. -/
def twoLevelWeight (x : Fin 2 × ℕ) : ℕ := x.1.1

@[simp]
theorem twoLevelWeight_apply (x : Fin 2 × ℕ) : twoLevelWeight x = x.1.1 := by
  rw [twoLevelWeight]

/-- Non-vacuity witness (b): `twoLevelForest`, `twoLevelRel`, and `twoLevelWeight` jointly satisfy
all hypotheses of `Order.lem_lem_trees` (and `Order.exists_antichain_children_wqo`) while
`¬ WellQuasiOrdered twoLevelRel`, and the root antichain `n ↦ (0, n)` realizes the exact conclusion
with an infinite well-quasi-ordered family of children `{(1, n) | n : ℕ}`. -/
theorem exists_nonWqo_rootedTreeForest_lem_lem_trees_witness :
    IsPreorder (Fin 2 × ℕ) twoLevelRel ∧
      (¬ ∃ g : ℕ → Fin 2 × ℕ,
        ∀ n, twoLevelRel (g (n + 1)) (g n) ∧ ¬ twoLevelRel (g n) (g (n + 1))) ∧
      (∀ e : Fin 2 × ℕ, twoLevelWeight e ≤ 1) ∧
      (∀ a b : Fin 2 × ℕ, twoLevelForest.IsAncestor a b → twoLevelRel b a) ∧
      ¬ WellQuasiOrdered twoLevelRel ∧
      let f : ℕ → Fin 2 × ℕ := fun n ↦ (0, n)
      (∀ n : ℕ, twoLevelWeight (f n) = 0) ∧
      IsAntichain twoLevelRel f ∧ IsBadSeq twoLevelRel f ∧
      (⋃ n : ℕ, twoLevelForest.children (f n)).Infinite ∧
      WellQuasiOrdered fun x y : ⋃ n : ℕ, twoLevelForest.children (f n) ↦
        twoLevelRel x.1 y.1 := by
  have hpre : IsPreorder (Fin 2 × ℕ) twoLevelRel :=
    { refl := fun x ↦ by
        rw [twoLevelRel_iff]
        by_cases hx0 : x.1 = 0
        · exact Or.inl ⟨hx0, hx0, rfl⟩
        · exact Or.inr ⟨by omega, le_rfl⟩
      trans := fun x y z hxy hyz ↦ by
        rw [twoLevelRel_iff] at hxy hyz ⊢
        rcases hxy with ⟨hx0, hy0, hxy2⟩ | ⟨hx1, hxy2⟩
        · rcases hyz with ⟨_, hz0, hyz2⟩ | ⟨hy1, _⟩
          · exact Or.inl ⟨hx0, hz0, hxy2.trans hyz2⟩
          · exfalso; omega
        · rcases hyz with ⟨_, _, hyz2⟩ | ⟨_, hyz2⟩
          · exact Or.inr ⟨hx1, hyz2 ▸ hxy2⟩
          · exact Or.inr ⟨hx1, hxy2.trans hyz2⟩ }
  have hno : ¬ ∃ g : ℕ → Fin 2 × ℕ,
      ∀ n, twoLevelRel (g (n + 1)) (g n) ∧ ¬ twoLevelRel (g n) (g (n + 1)) := by
    rintro ⟨g, hg⟩
    have hone : ∀ n : ℕ, (g (n + 1)).1 = 1 := fun n ↦ by
      have hg1 := (hg n).1
      rw [twoLevelRel_iff] at hg1
      rcases hg1 with ⟨h1, h0, h2⟩ | ⟨h1, _⟩
      · exfalso
        exact (hg n).2 (twoLevelRel_iff.mpr (Or.inl ⟨h0, h1, h2.symm⟩))
      · exact h1
    have hdec : ∀ n : ℕ, (g (n + 2)).2 < (g (n + 1)).2 := fun n ↦ by
      have hg1 := (hg (n + 1)).1
      rw [twoLevelRel_iff] at hg1
      rcases hg1 with ⟨h1, _, _⟩ | ⟨_, hle⟩
      · exfalso
        have h1' : (g (n + 1 + 1)).1 = 1 := hone (n + 1)
        omega
      · have hnot : ¬ (g (n + 1)).2 ≤ (g (n + 2)).2 := fun hge ↦
          (hg (n + 1)).2 (twoLevelRel_iff.mpr (Or.inr ⟨hone n, hge⟩))
        exact lt_of_not_ge hnot
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := ℕ))).false
      ⟨fun n ↦ (g (n + 1)).2, hdec⟩
  have hanc : ∀ a b : Fin 2 × ℕ, twoLevelForest.IsAncestor a b → twoLevelRel b a := by
    intro a b hab
    rw [RootedTreeForest.isAncestor_iff_eq_or_isStrictAncestor] at hab
    rcases hab with rfl | hst
    · exact hpre.refl a
    · have hcase : a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2 := by
        rw [RootedTreeForest.isStrictAncestor_def] at hst
        induction hst with
        | @single d hcd =>
          rw [parent_twoLevelForest] at hcd
          by_cases hd : d.1 = 0
          · simp only [hd, ↓reduceIte] at hcd; cases hcd
          · simp only [hd, ↓reduceIte, Option.some.injEq] at hcd
            subst hcd
            exact ⟨rfl, by omega, rfl⟩
        | @tail d e _ hde ih =>
          rw [parent_twoLevelForest] at hde
          by_cases he : e.1 = 0
          · simp only [he, ↓reduceIte] at hde; cases hde
          · simp only [he, ↓reduceIte, Option.some.injEq] at hde
            have hd0 : d.1 = 0 := by rw [← hde]
            exfalso
            have hd1 : d.1 = 1 := ih.2.1
            omega
      exact twoLevelRel_iff.mpr (Or.inr ⟨hcase.2.1, le_of_eq hcase.2.2.symm⟩)
  have hnotwqo : ¬ WellQuasiOrdered twoLevelRel := by
    rw [wellQuasiOrdered_iff_not_exists_isBadSeq]
    refine not_not.mpr ⟨fun n ↦ (0, n), fun m n hmn hrel ↦ ?_⟩
    rw [twoLevelRel_iff] at hrel
    rcases hrel with ⟨_, _, heq⟩ | ⟨h1, _⟩
    · exact hmn.ne heq
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      exact h01 h1
  have hanti : IsAntichain twoLevelRel (fun n : ℕ ↦ (0, n)) := by
    rw [isAntichain_iff]
    intro m n hmn hrel
    rw [twoLevelRel_iff] at hrel
    rcases hrel with ⟨_, _, heq⟩ | ⟨h1, _⟩
    · exact hmn heq
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      exact h01 h1
  have hinf : (⋃ n : ℕ, twoLevelForest.children (0, n)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((1 : Fin 2), n))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2) fun n ↦ Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [RootedTreeForest.mem_children_iff, parent_twoLevelForest]
    have hne : ((1 : Fin 2), n).1 ≠ 0 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact h10
    simp only [hne, ↓reduceIte]
  have hcwqo : WellQuasiOrdered
      fun x y : ⋃ n : ℕ, twoLevelForest.children (0, n) ↦ twoLevelRel x.1 y.1 := by
    refine (wellQuasiOrdered_le (α := ℕ)).onFun (fun x ↦ x.1.2) fun x y hle ↦ ?_
    rcases Set.mem_iUnion.mp x.2 with ⟨nx, hnx⟩
    rw [RootedTreeForest.mem_children_iff, parent_twoLevelForest] at hnx
    have hx1 : x.1.1 = 1 := by
      by_cases hx0 : x.1.1 = 0
      · simp only [hx0, ↓reduceIte] at hnx; cases hnx
      · omega
    exact twoLevelRel_iff.mpr (Or.inr ⟨hx1, hle⟩)
  exact ⟨hpre, hno, fun e ↦ Nat.le_of_lt_succ e.1.2, hanc, hnotwqo, fun _ ↦ rfl,
    hanti, hanti.isBadSeq, hinf, hcwqo⟩

end Witnesses

end Order
