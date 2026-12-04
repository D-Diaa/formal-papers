/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Attach

/-!
# Pointed Vertex-Identification Coalescence and Iterated Coalescence

Formalizes pointed vertex-identification coalescence $G_1(v_1) \diamond G_2(v_2)$ on
$V_1 \oplus \{w \in V_2 \mid w \ne v_2\}$ and iterated coalescence of finite collections of simple
graphs on canonical `Mathlib` `SimpleGraph` and `PaperLib.Combinatorics.CactusGraph` carriers.

## Main definitions

- `PaperLib.SimpleGraph.coalesce`: pointed vertex-identification coalescence
  $G_1(v_1) \diamond G_2(v_2)$.
- `PaperLib.SimpleGraph.coalesceAttachIso`, `PaperLib.SimpleGraph.coalesceLeftIso`,
  `PaperLib.SimpleGraph.coalesceRightEmb`, `PaperLib.SimpleGraph.coalesceRightIso`,
  `PaperLib.SimpleGraph.coalesceSymmIso`, `PaperLib.SimpleGraph.coalesceCongr`: canonical
  embeddings, induced-subgraph identifications, symmetry, and congruence isomorphisms.
- `PaperLib.SimpleGraph.IsOrderedCoalescence`, `PaperLib.SimpleGraph.IsCoalescence`: inductive
  ordered coalescence and permutation-invariant iterated coalescence of a finite list of simple
  graphs.

## Main results

- `PaperLib.SimpleGraph.connected_coalesce_iff`: connectedness of pointed coalescence.
- `PaperLib.SimpleGraph.card_coalesce_add_one`, `PaperLib.SimpleGraph.card_edgeFinset_coalesce`:
  vertex and edge counts of pointed coalescence.
- `PaperLib.SimpleGraph.isBlock_coalesce_iff`, `PaperLib.SimpleGraph.blockCount_coalesce`,
  `PaperLib.SimpleGraph.isCutVertex_coalesce_iff`: block and cut-vertex characterizations under
  pointed coalescence.
- `PaperLib.SimpleGraph.IsOrderedCoalescence.connected`,
  `PaperLib.SimpleGraph.IsOrderedCoalescence.card_verts_add`,
  `PaperLib.SimpleGraph.IsOrderedCoalescence.card_edgeSet_eq`,
  `PaperLib.SimpleGraph.IsCoalescence.connected`,
  `PaperLib.SimpleGraph.IsCoalescence.card_verts_add`,
  `PaperLib.SimpleGraph.IsCoalescence.card_edgeSet_eq`,
  `PaperLib.SimpleGraph.IsCoalescence.card_edgeFinset`,
  `PaperLib.SimpleGraph.IsCoalescence.congr`,
  `PaperLib.SimpleGraph.IsCoalescence.coalesce_append`: connectedness, cardinality formulas, and
  coalescence closure for iterated coalescences.

## References

- H. Whitney, *Non-separable and planar graphs*, Trans. Amer. Math. Soc. **34** (1932), 339–362,
  `doi:10.1090/s0002-9947-1932-1501641-2`.
- F. Harary and G. E. Uhlenbeck, *On the number of Husimi trees*, Proc. Natl. Acad. Sci. U.S.A.
  **39** (1953), 315–322, `doi:10.1073/pnas.39.4.315`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.

## Tags

simple graph, coalescence, pointed attachment, block, cut-vertex
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section PointedCoalescence

section BasicDef

variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂)

/-- Pointed vertex-identification coalescence $G_1(v_1) \diamond G_2(v_2)$ on
`V₁ ⊕ {w : V₂ // w ≠ v₂}`, keeping internal edges of `G₁` and `G₂ - {v₂}` and joining `Sum.inl v₁`
to `Sum.inr w` whenever `G₂.Adj v₂ w`. -/
@[expose]
def coalesce : SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ v₂}) where
  Adj
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr u, Sum.inr w => G₂.Adj u.1 w.1
    | Sum.inl x, Sum.inr w => x = v₁ ∧ G₂.Adj v₂ w.1
    | Sum.inr u, Sum.inl y => y = v₁ ∧ G₂.Adj v₂ u.1
  symm := ⟨by
    rintro (x | u) (y | w) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases a with x | u
    · exact G₁.irrefl h
    · exact G₂.irrefl h⟩

/-- Definitional characterization of adjacency in `PaperLib.SimpleGraph.coalesce`. -/
theorem coalesce_def {a b : V₁ ⊕ {w : V₂ // w ≠ v₂}} :
    (coalesce G₁ v₁ G₂ v₂).Adj a b ↔ match a, b with
      | Sum.inl x, Sum.inl y => G₁.Adj x y
      | Sum.inr u, Sum.inr w => G₂.Adj u.1 w.1
      | Sum.inl x, Sum.inr w => x = v₁ ∧ G₂.Adj v₂ w.1
      | Sum.inr u, Sum.inl y => y = v₁ ∧ G₂.Adj v₂ u.1 := by
  cases a <;> cases b <;> rfl

@[simp]
theorem coalesce_adj_inl_inl (x y : V₁) :
    (coalesce G₁ v₁ G₂ v₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.Adj x y :=
  Iff.rfl

@[simp]
theorem coalesce_adj_inr_inr (u w : {w : V₂ // w ≠ v₂}) :
    (coalesce G₁ v₁ G₂ v₂).Adj (Sum.inr u) (Sum.inr w) ↔ G₂.Adj u.1 w.1 :=
  Iff.rfl

@[simp]
theorem coalesce_adj_inl_inr (x : V₁) (w : {w : V₂ // w ≠ v₂}) :
    (coalesce G₁ v₁ G₂ v₂).Adj (Sum.inl x) (Sum.inr w) ↔ x = v₁ ∧ G₂.Adj v₂ w.1 :=
  Iff.rfl

@[simp]
theorem coalesce_adj_inr_inl (u : {w : V₂ // w ≠ v₂}) (y : V₁) :
    (coalesce G₁ v₁ G₂ v₂).Adj (Sum.inr u) (Sum.inl y) ↔ y = v₁ ∧ G₂.Adj v₂ u.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.coalesce`. -/
instance instDecidableRelCoalesceAdj [DecidableEq V₁] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : DecidableRel (coalesce G₁ v₁ G₂ v₂).Adj
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (G₁.Adj x y))
  | Sum.inr u, Sum.inr w => inferInstanceAs (Decidable (G₂.Adj u.1 w.1))
  | Sum.inl x, Sum.inr w => inferInstanceAs (Decidable (x = v₁ ∧ G₂.Adj v₂ w.1))
  | Sum.inr u, Sum.inl y => inferInstanceAs (Decidable (y = v₁ ∧ G₂.Adj v₂ u.1))

/-- `coalesce G₁ v₁ G₂ v₂` is isomorphic to `attachGraph` applied to `G₂.induce {v₂}ᶜ` with
attachment set `{w : ↑({v₂}ᶜ : Set V₂) | G₂.Adj v₂ w.1}`. -/
@[expose]
def coalesceAttachIso :
    coalesce G₁ v₁ G₂ v₂ ≃g
      attachGraph G₁ v₁ {w : ↑({v₂}ᶜ : Set V₂) | G₂.Adj v₂ w.1} (G₂.induce {v₂}ᶜ) where
  toEquiv := Equiv.sumCongr (Equiv.refl V₁)
    { toFun w := ⟨w.1, w.2⟩
      invFun w := ⟨w.1, w.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w <;> simp

@[simp]
theorem coalesceAttachIso_apply_inl (x : V₁) :
    coalesceAttachIso G₁ v₁ G₂ v₂ (Sum.inl x) = Sum.inl x :=
  rfl

@[simp]
theorem coalesceAttachIso_apply_inr (w : {w : V₂ // w ≠ v₂}) :
    coalesceAttachIso G₁ v₁ G₂ v₂ (Sum.inr w) = Sum.inr ⟨w.1, w.2⟩ :=
  rfl

@[simp]
theorem coalesceAttachIso_symm_apply_inl (x : V₁) :
    (coalesceAttachIso G₁ v₁ G₂ v₂).symm (Sum.inl x) = Sum.inl x :=
  rfl

@[simp]
theorem coalesceAttachIso_symm_apply_inr (w : ↑({v₂}ᶜ : Set V₂)) :
    (coalesceAttachIso G₁ v₁ G₂ v₂).symm (Sum.inr w) = Sum.inr ⟨w.1, w.2⟩ :=
  rfl

/-- Canonical embedding of `V₂` into `V₁ ⊕ {w : V₂ // w ≠ v₂}` sending `v₂ ↦ Sum.inl v₁` and
`w ↦ Sum.inr ⟨w, hw⟩` for `w ≠ v₂`. -/
@[expose]
noncomputable def coalesceRightEmb [DecidableEq V₂] :
    G₂ ↪g coalesce G₁ v₁ G₂ v₂ where
  toFun w := if hw : w = v₂ then Sum.inl v₁ else Sum.inr ⟨w, hw⟩
  inj' a b hab := by
    by_cases ha : a = v₂ <;> by_cases hb : b = v₂
    · exact ha.trans hb.symm
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simpa [ha, hb] using hab
  map_rel_iff' {a b} := by
    by_cases ha : a = v₂ <;> by_cases hb : b = v₂
    · subst ha hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha, G₂.adj_comm]
    · simp [ha, hb]

@[simp]
theorem coalesceRightEmb_self [DecidableEq V₂] :
    coalesceRightEmb G₁ v₁ G₂ v₂ v₂ = Sum.inl v₁ := by
  simp [coalesceRightEmb]

@[simp]
theorem coalesceRightEmb_of_ne [DecidableEq V₂] {w : V₂} (hw : w ≠ v₂) :
    coalesceRightEmb G₁ v₁ G₂ v₂ w = Sum.inr ⟨w, hw⟩ := by
  simp [coalesceRightEmb, hw]

/-- Canonical graph isomorphism between `G₁` and the induced left subgraph of
`coalesce G₁ v₁ G₂ v₂`. -/
@[expose]
def coalesceLeftIso :
    G₁ ≃g (coalesce G₁ v₁ G₂ v₂).induce (attachLeftSet V₁ {w : V₂ // w ≠ v₂}) where
  toFun x := ⟨Sum.inl x, mem_attachLeftSet_inl x⟩
  invFun y := match hy : y.1 with
    | Sum.inl x => x
    | Sum.inr w => False.elim (mem_attachLeftSet_inr w (hy ▸ y.2))
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨x | w, hy⟩
    · rfl
    · simp at hy
  map_rel_iff' := Iff.rfl

@[simp]
theorem coalesceLeftIso_apply (x : V₁) :
    coalesceLeftIso G₁ v₁ G₂ v₂ x = ⟨Sum.inl x, mem_attachLeftSet_inl x⟩ :=
  rfl

/-- Canonical graph isomorphism between `G₂` and the induced subgraph on
`attachRightSet v₁ {w : V₂ // w ≠ v₂}` inside `coalesce G₁ v₁ G₂ v₂`. -/
@[expose]
noncomputable def coalesceRightIso [DecidableEq V₂] :
    G₂ ≃g (coalesce G₁ v₁ G₂ v₂).induce (attachRightSet v₁ {w : V₂ // w ≠ v₂}) where
  toFun w := ⟨coalesceRightEmb G₁ v₁ G₂ v₂ w, by
    by_cases hw : w = v₂ <;> simp [hw]⟩
  invFun y := match y.1 with
    | Sum.inl _ => v₂
    | Sum.inr w => w.1
  left_inv w := by
    by_cases hw : w = v₂ <;> simp [hw]
  right_inv y := by
    rcases y with ⟨x | w, hy⟩
    · obtain rfl := ((mem_attachRightSet_inl v₁ x).mp hy).symm
      simp
    · simp [w.2]
  map_rel_iff' {a b} := by
    rw [induce_adj]
    exact (coalesceRightEmb G₁ v₁ G₂ v₂).map_rel_iff

@[simp]
theorem coalesceRightIso_apply_coe [DecidableEq V₂] (w : V₂) :
    ((coalesceRightIso G₁ v₁ G₂ v₂ w : attachRightSet v₁ {w : V₂ // w ≠ v₂}) :
      V₁ ⊕ {w : V₂ // w ≠ v₂}) = coalesceRightEmb G₁ v₁ G₂ v₂ w :=
  rfl

@[simp]
theorem coalesceRightIso_symm_inl [DecidableEq V₂]
    (hx : Sum.inl v₁ ∈ attachRightSet v₁ {w : V₂ // w ≠ v₂}) :
    (coalesceRightIso G₁ v₁ G₂ v₂).symm ⟨Sum.inl v₁, hx⟩ = v₂ :=
  rfl

@[simp]
theorem coalesceRightIso_symm_inr [DecidableEq V₂] (w : {w : V₂ // w ≠ v₂})
    (hw : Sum.inr w ∈ attachRightSet v₁ {w : V₂ // w ≠ v₂}) :
    (coalesceRightIso G₁ v₁ G₂ v₂).symm ⟨Sum.inr w, hw⟩ = w.1 :=
  rfl

end BasicDef

section BasicProps

variable {V₁ V₂ V₁' V₂' : Type*}

/-- Canonical symmetry isomorphism `coalesce G₁ v₁ G₂ v₂ ≃g coalesce G₂ v₂ G₁ v₁`. -/
@[expose]
def coalesceSymmIso [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    coalesce G₁ v₁ G₂ v₂ ≃g coalesce G₂ v₂ G₁ v₁ where
  toFun
    | Sum.inl x => if hx : x = v₁ then Sum.inl v₂ else Sum.inr ⟨x, hx⟩
    | Sum.inr w => Sum.inl w.1
  invFun
    | Sum.inl y => if hy : y = v₂ then Sum.inl v₁ else Sum.inr ⟨y, hy⟩
    | Sum.inr x => Sum.inl x.1
  left_inv a := by
    rcases a with x | w
    · by_cases hx : x = v₁ <;> simp [hx]
    · simp [w.2]
  right_inv b := by
    rcases b with y | x
    · by_cases hy : y = v₂ <;> simp [hy]
    · simp [x.2]
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w
    · by_cases hx : x = v₁ <;> by_cases hy : y = v₁
      · subst hx hy; simp
      · subst hx; simp [hy]
      · subst hy; simp [hx, G₁.adj_comm]
      · simp [hx, hy]
    · by_cases hx : x = v₁
      · subst hx; simp
      · simp [hx, w.2]
    · by_cases hy : y = v₁
      · subst hy; simp [G₂.adj_comm]
      · simp [hy, u.2]
    · simp

/-- Isomorphism invariance of pointed coalescence. -/
@[expose]
def coalesceCongr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') (v₁ : V₁) (v₂ : V₂) :
    coalesce G₁ v₁ G₂ v₂ ≃g coalesce G₁' (e₁ v₁) G₂' (e₂ v₂) where
  toFun
    | Sum.inl x => Sum.inl (e₁ x)
    | Sum.inr w => Sum.inr ⟨e₂ w.1, e₂.injective.ne w.2⟩
  invFun
    | Sum.inl x' => Sum.inl (e₁.symm x')
    | Sum.inr w' => Sum.inr ⟨e₂.symm w'.1, fun h ↦ w'.2 (e₂.symm_apply_eq.mp h)⟩
  left_inv a := by rcases a with x | w <;> simp
  right_inv b := by rcases b with x' | w' <;> simp
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w
    · exact e₁.map_adj_iff
    · simp [e₁.injective.eq_iff, e₂.map_adj_iff]
    · simp [e₁.injective.eq_iff, e₂.map_adj_iff]
    · exact e₂.map_adj_iff

private noncomputable def attachRightComplIso [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    G₂ ≃g
      (attachGraph G₁ v₁ {w : ↑({v₂}ᶜ : Set V₂) | G₂.Adj v₂ w.1}
        (G₂.induce {v₂}ᶜ)).induce (attachRightSet v₁ ↑({v₂}ᶜ : Set V₂)) :=
  (coalesceRightIso G₁ v₁ G₂ v₂).trans
    { toFun x := ⟨coalesceAttachIso G₁ v₁ G₂ v₂ x.1, by
        rcases x with ⟨y | u, hx⟩
        · obtain rfl := ((mem_attachRightSet_inl v₁ y).mp hx).symm
          exact (mem_attachRightSet_inl v₁ v₁).mpr rfl
        · exact mem_attachRightSet_inr v₁ (⟨u.1, u.2⟩ : ↑({v₂}ᶜ : Set V₂))⟩
      invFun y := ⟨(coalesceAttachIso G₁ v₁ G₂ v₂).symm y.1, by
        rcases y with ⟨x | u, hy⟩
        · obtain rfl := ((mem_attachRightSet_inl v₁ x).mp hy).symm
          exact (mem_attachRightSet_inl v₁ v₁).mpr rfl
        · exact mem_attachRightSet_inr v₁ (⟨u.1, u.2⟩ : {w : V₂ // w ≠ v₂})⟩
      left_inv x := by rcases x with ⟨y | u, hx⟩ <;> rfl
      right_inv y := by rcases y with ⟨x | u, hy⟩ <;> rfl
      map_rel_iff' {a b} := by
        simpa [induce_adj] using
          (coalesceAttachIso G₁ v₁ G₂ v₂).map_adj_iff (v := a.1) (w := b.1) }

/-- Pointed coalescence `coalesce G₁ v₁ G₂ v₂` is connected iff both `G₁` and `G₂` are connected. -/
theorem connected_coalesce_iff (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    (coalesce G₁ v₁ G₂ v₂).Connected ↔ G₁.Connected ∧ G₂.Connected := by
  classical
  let φ := coalesceAttachIso G₁ v₁ G₂ v₂
  rw [φ.connected_iff, connected_attachGraph_iff]
  exact and_congr_right fun _ ↦ (attachRightComplIso G₁ v₁ G₂ v₂).connected_iff.symm

/-- Pointed coalescence satisfies `|V(G₁(v₁) ⋄ G₂(v₂))| + 1 = |V₁| + |V₂|`. -/
theorem card_coalesce_add_one [Fintype V₁] [Fintype V₂] [DecidableEq V₂] (v₂ : V₂) :
    Fintype.card (V₁ ⊕ {w : V₂ // w ≠ v₂}) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  have heq : Fintype.card {w : V₂ // w ≠ v₂} + 1 = Fintype.card V₂ := by
    have := Fintype.card_subtype_compl (fun w : V₂ ↦ w = v₂)
    simp only [Fintype.card_subtype_eq] at this
    have hpos : 0 < Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨v₂⟩
    rw [this, Nat.sub_add_cancel hpos]
  rw [Fintype.card_sum, add_assoc, heq]

/-- Pointed coalescence sums the edge counts: `|E(G₁(v₁) ⋄ G₂(v₂))| = |E(G₁)| + |E(G₂)|`. -/
theorem card_edgeFinset_coalesce [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (coalesce G₁ v₁ G₂ v₂).Adj] :
    (coalesce G₁ v₁ G₂ v₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  let Γ := coalesce G₁ v₁ G₂ v₂
  let φ : G₁.edgeSet ⊕ G₂.edgeSet → Γ.edgeSet :=
    Sum.elim
      (fun e ↦ ⟨Sym2.map Sum.inl e.1, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ x y =>
        simpa [Γ] using hs⟩)
      (fun e ↦ ⟨Sym2.map (coalesceRightEmb G₁ v₁ G₂ v₂) e.1, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u w =>
        simpa [Γ, (coalesceRightEmb G₁ v₁ G₂ v₂).map_adj_iff] using hs⟩)
  have hbij : Function.Bijective φ := by
    constructor
    · rintro (⟨e₁, he₁⟩ | ⟨e₂, he₂⟩) (⟨e₁', he₁'⟩ | ⟨e₂', he₂'⟩) h
      · induction e₁ using Sym2.ind with | _ x y =>
        induction e₁' using Sym2.ind with | _ x' y' =>
        have hval := congrArg Subtype.val h
        simp only [φ, Sum.elim_inl, Sym2.map_mk] at hval
        exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective hval))
      · induction e₁ using Sym2.ind with | _ x y =>
        induction e₂' using Sym2.ind with | _ u w =>
        have hval := congrArg Subtype.val h
        simp only [φ, Sum.elim_inl, Sum.elim_inr, Sym2.map_mk] at hval
        have hne : u ≠ w := G₂.ne_of_adj he₂'
        by_cases hu : u = v₂
        · have hw : w ≠ v₂ := fun h' ↦ hne (hu.trans h'.symm)
          have hmem : (Sum.inr ⟨w, hw⟩ : V₁ ⊕ {w : V₂ // w ≠ v₂}) ∈
              s(Sum.inl x, Sum.inl y) := by
            rw [hval]
            simp [hw]
          simp at hmem
        · have hmem : (Sum.inr ⟨u, hu⟩ : V₁ ⊕ {w : V₂ // w ≠ v₂}) ∈
              s(Sum.inl x, Sum.inl y) := by
            rw [hval]
            simp [hu]
          simp at hmem
      · induction e₂ using Sym2.ind with | _ u w =>
        induction e₁' using Sym2.ind with | _ x y =>
        have hval := congrArg Subtype.val h
        simp only [φ, Sum.elim_inl, Sum.elim_inr, Sym2.map_mk] at hval
        have hne : u ≠ w := G₂.ne_of_adj he₂
        by_cases hu : u = v₂
        · have hw : w ≠ v₂ := fun h' ↦ hne (hu.trans h'.symm)
          have hmem : (Sum.inr ⟨w, hw⟩ : V₁ ⊕ {w : V₂ // w ≠ v₂}) ∈
              s(Sum.inl x, Sum.inl y) := by
            rw [← hval]
            simp [hw]
          simp at hmem
        · have hmem : (Sum.inr ⟨u, hu⟩ : V₁ ⊕ {w : V₂ // w ≠ v₂}) ∈
              s(Sum.inl x, Sum.inl y) := by
            rw [← hval]
            simp [hu]
          simp at hmem
      · induction e₂ using Sym2.ind with | _ u w =>
        induction e₂' using Sym2.ind with | _ u' w' =>
        have hval := congrArg Subtype.val h
        simp only [φ, Sum.elim_inr, Sym2.map_mk] at hval
        exact congrArg Sum.inr (Subtype.ext
          (Sym2.map.injective (coalesceRightEmb G₁ v₁ G₂ v₂).injective hval))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      rcases a with x | u <;> rcases b with y | w
      · exact ⟨Sum.inl ⟨s(x, y), he⟩, rfl⟩
      · have hx : x = v₁ := ((coalesce_adj_inl_inr G₁ v₁ G₂ v₂ x w).mp he).1
        have hadj : G₂.Adj v₂ w.1 := ((coalesce_adj_inl_inr G₁ v₁ G₂ v₂ x w).mp he).2
        refine ⟨Sum.inr ⟨s(v₂, w.1), hadj⟩, Subtype.ext ?_⟩
        simp [φ, hx, w.2]
      · have hy : y = v₁ := ((coalesce_adj_inr_inl G₁ v₁ G₂ v₂ u y).mp he).1
        have hadj : G₂.Adj v₂ u.1 := ((coalesce_adj_inr_inl G₁ v₁ G₂ v₂ u y).mp he).2
        refine ⟨Sum.inr ⟨s(u.1, v₂), hadj.symm⟩, Subtype.ext ?_⟩
        simp [φ, hy, u.2]
      · refine ⟨Sum.inr ⟨s(u.1, w.1), he⟩, Subtype.ext ?_⟩
        simp [φ, u.2, w.2]
  have h1 : Γ.edgeFinset.card = Nat.card Γ.edgeSet := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Nat.card_coe_set_eq]
  have h2 : G₁.edgeFinset.card = Nat.card G₁.edgeSet := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Nat.card_coe_set_eq]
  have h3 : G₂.edgeFinset.card = Nat.card G₂.edgeSet := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Nat.card_coe_set_eq]
  rw [h1, h2, h3, ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

/-- Block characterization of pointed coalescence for nontrivial connected graphs `G₁` and `G₂`. -/
theorem isBlock_coalesce_iff [Nontrivial V₁] [Nontrivial V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) (v₁ : V₁)
    {G₂ : SimpleGraph V₂} (hG₂ : G₂.Connected) (v₂ : V₂)
    {C : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})} :
    (coalesce G₁ v₁ G₂ v₂).IsBlock C ↔
      (∃ B, G₁.IsBlock B ∧ C = Sum.inl '' B) ∨
        (∃ B', G₂.IsBlock B' ∧ C = coalesceRightEmb G₁ v₁ G₂ v₂ '' B') := by
  have hA : ({w : ↑({v₂}ᶜ : Set V₂) | G₂.Adj v₂ w.1} : Set ↑({v₂}ᶜ : Set V₂)).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne v₂
    obtain ⟨u, hvu⟩ := (hG₂.preconnected w v₂).symm.nonempty_neighborSet_left hw.symm
    exact ⟨⟨u, hvu.ne'⟩, hvu⟩
  let φ := coalesceAttachIso G₁ v₁ G₂ v₂
  rw [← φ.isBlock_image_iff (B := C), isBlock_attachGraph_iff_or hG₁ hA, or_comm]
  let ψ := attachRightComplIso G₁ v₁ G₂ v₂
  have hψ_val : ∀ b : V₂,
      (ψ b : attachRightSet v₁ ↑({v₂}ᶜ : Set V₂)).1 =
        φ (coalesceRightEmb G₁ v₁ G₂ v₂ b) := by
    intro b
    by_cases hb : b = v₂
    · subst hb; rfl
    · simp [ψ, attachRightComplIso, hb, φ]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨B, hB, hImg⟩
    refine ⟨B, hB, ?_⟩
    ext a
    constructor
    · intro haC
      have ha_mem : φ a ∈ φ '' C := Set.mem_image_of_mem _ haC
      rw [hImg] at ha_mem
      rcases ha_mem with ⟨b, hbB, hba⟩
      rcases a with x | w
      · exact ⟨b, hbB, congrArg Sum.inl (Sum.inl.inj hba)⟩
      · cases hba
    · rintro ⟨b, hbB, rfl⟩
      have hb_mem : Sum.inl b ∈ φ '' C := hImg ▸ ⟨b, hbB, rfl⟩
      obtain ⟨a, haC, ha_eq⟩ := hb_mem
      rcases a with x | w
      · exact (Sum.inl.inj ha_eq) ▸ haC
      · cases ha_eq
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B, hB, ?_⟩
    ext a
    simp [φ, Set.mem_image]
  · rintro ⟨D, hD, hImg⟩
    refine ⟨ψ.symm '' D, (ψ.symm.isBlock_image_iff (B := D)).mpr hD, ?_⟩
    ext a
    constructor
    · intro haC
      have ha_mem : φ a ∈ φ '' C := Set.mem_image_of_mem _ haC
      rw [hImg] at ha_mem
      obtain ⟨d, hdD, hda⟩ := ha_mem
      refine ⟨ψ.symm d, ⟨d, hdD, rfl⟩, ?_⟩
      have hψd : (ψ (ψ.symm d) :
          attachRightSet v₁ ↑({v₂}ᶜ : Set V₂)).1 = d.1 :=
        congrArg Subtype.val (ψ.apply_symm_apply d)
      exact φ.injective ((hψ_val (ψ.symm d)).symm.trans (hψd.trans hda))
    · rintro ⟨b, ⟨d, hdD, hdb⟩, rfl⟩
      have hd_mem : d.1 ∈ φ '' C := hImg ▸ ⟨d, hdD, rfl⟩
      obtain ⟨a, haC, ha_eq⟩ := hd_mem
      have hψb : (ψ b : attachRightSet v₁ ↑({v₂}ᶜ : Set V₂)).1 = d.1 := by
        rw [← hdb, ψ.apply_symm_apply d]
      have ha_emb : a = coalesceRightEmb G₁ v₁ G₂ v₂ b :=
        φ.injective (ha_eq.trans (hψb.symm.trans (hψ_val b)))
      exact ha_emb ▸ haC
  · rintro ⟨B', hB', rfl⟩
    refine ⟨ψ '' B', (ψ.isBlock_image_iff (B := B')).mpr hB', ?_⟩
    ext z
    constructor
    · rintro ⟨a, ⟨b, hbB', rfl⟩, rfl⟩
      exact ⟨ψ b, ⟨b, hbB', rfl⟩, hψ_val b⟩
    · rintro ⟨d, ⟨b, hbB', rfl⟩, rfl⟩
      exact ⟨coalesceRightEmb G₁ v₁ G₂ v₂ b, ⟨b, hbB', rfl⟩, (hψ_val b).symm⟩

/-- When `G₁` and `G₂` are finite nontrivial connected graphs, `blockCount` is additive under
pointed coalescence: `b(G₁(v₁) ⋄ G₂(v₂)) = b(G₁) + b(G₂)`. -/
theorem blockCount_coalesce [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂]
    {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) (v₁ : V₁)
    {G₂ : SimpleGraph V₂} (hG₂ : G₂.Connected) (v₂ : V₂) :
    (coalesce G₁ v₁ G₂ v₂).blockCount = G₁.blockCount + G₂.blockCount := by
  classical
  let Γ := coalesce G₁ v₁ G₂ v₂
  rw [blockCount_def, blockCount_def, blockCount_def]
  have hS : {C : Set (V₁ ⊕ {w : V₂ // w ≠ v₂}) | Γ.IsBlock C} =
      ((fun B ↦ Sum.inl '' B) '' {B : Set V₁ | G₁.IsBlock B}) ∪
      ((fun B' ↦ coalesceRightEmb G₁ v₁ G₂ v₂ '' B') '' {B' : Set V₂ | G₂.IsBlock B'}) := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    rw [isBlock_coalesce_iff hG₁ v₁ hG₂ v₂]
    exact or_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
  have hdisj : Disjoint
      ((fun B ↦ Sum.inl '' B) '' {B : Set V₁ | G₁.IsBlock B})
      ((fun B' ↦ coalesceRightEmb G₁ v₁ G₂ v₂ '' B') '' {B' : Set V₂ | G₂.IsBlock B'}) := by
    rw [Set.disjoint_left]
    rintro C ⟨B, _, hB⟩ ⟨B', hB', hEq⟩
    have hnt : B'.Nontrivial := hB'.nontrivial_of_connected hG₂
    obtain ⟨w, hwB', hwv₂⟩ := hnt.exists_ne v₂
    have hmem : coalesceRightEmb G₁ v₁ G₂ v₂ w ∈ Sum.inl '' B := by
      rw [show Sum.inl '' B = C from hB, ← hEq]
      exact Set.mem_image_of_mem _ hwB'
    simp only [coalesceRightEmb_of_ne (G₁ := G₁) (v₁ := v₁) (G₂ := G₂) (v₂ := v₂) hwv₂,
      Set.mem_image] at hmem
    obtain ⟨_, _, hcon⟩ := hmem
    cases hcon
  rw [hS, Set.ncard_union_eq hdisj ((Set.toFinite _).image _) ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inl_injective),
    Set.ncard_image_of_injective _
      (Set.image_injective.mpr (coalesceRightEmb G₁ v₁ G₂ v₂).injective)]

/-- Cut-vertex characterization of `coalesce G₁ v₁ G₂ v₂` for nontrivial connected graphs `G₁`
and `G₂`. -/
theorem isCutVertex_coalesce_iff [Nontrivial V₁] [Nontrivial V₂]
    {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) (v₁ : V₁)
    {G₂ : SimpleGraph V₂} (hG₂ : G₂.Connected) (v₂ : V₂)
    (a : V₁ ⊕ {w : V₂ // w ≠ v₂}) :
    (coalesce G₁ v₁ G₂ v₂).IsCutVertex a ↔ match a with
      | Sum.inl x => G₁.IsCutVertex x ∨ x = v₁
      | Sum.inr w => G₂.IsCutVertex w.1 := by
  classical
  have hA : ({w : ↑({v₂}ᶜ : Set V₂) | G₂.Adj v₂ w.1} : Set ↑({v₂}ᶜ : Set V₂)).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne v₂
    obtain ⟨u, hvu⟩ := (hG₂.preconnected w v₂).symm.nonempty_neighborSet_left hw.symm
    exact ⟨⟨u, hvu.ne'⟩, hvu⟩
  let φ := coalesceAttachIso G₁ v₁ G₂ v₂
  rw [← φ.isCutVertex_iff]
  rcases a with x | w
  · rw [coalesceAttachIso_apply_inl, isCutVertex_attachGraph_inl_iff hG₁ hA x]
  · let w' : ↑({v₂}ᶜ : Set V₂) := ⟨w.1, w.2⟩
    have hw_eq : φ (Sum.inr w) = Sum.inr w' := rfl
    rw [hw_eq, isCutVertex_attachGraph_inr_iff w']
    let ψ := attachRightComplIso G₁ v₁ G₂ v₂
    have hψ : ψ w.1 = ⟨Sum.inr w', mem_attachRightSet_inr v₁ w'⟩ := by
      ext
      simp [ψ, attachRightComplIso, w.2, w']
    rw [← hψ, ψ.isCutVertex_iff]

end BasicProps

end PointedCoalescence

section IteratedCoalescence

universe u

private lemma Iso.ncard_edgeSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext s
    induction s using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, mem_edgeSet]
    constructor
    · rintro ⟨t, ht, hteq⟩
      induction t using Sym2.ind with | _ x y =>
      have hxy : H.Adj (e x) (e y) := e.map_adj_iff.mpr ht
      have hpair : s(e x, e y) = s(a, b) := hteq
      have hadj : s(a, b) ∈ H.edgeSet := hpair ▸ hxy
      exact hadj
    · intro hab
      refine ⟨s(e.symm a, e.symm b), e.symm.map_adj_iff.mpr hab, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Recursive predicate expressing that a simple graph `G` is isomorphic to an **ordered
coalescence** of a finite nonempty list of simple graphs
`gs : List (Σ V : Type u, SimpleGraph V)`.
If `gs = [⟨V₁, G₁⟩]`, `G ≃g G₁`; if `gs = init ++ [⟨Vₜ, Gₜ⟩]` with `init` nonempty, `G` is
isomorphic to `coalesce K u Gₜ vₜ` for some ordered coalescence `K` of `init`, `u : V(K)`, and
`vₜ : Vₜ`. -/
inductive IsOrderedCoalescence :
    List (Σ V : Type u, SimpleGraph V) → ∀ (W : Type u), SimpleGraph W → Prop
  | singleton {V₁ : Type u} (G₁ : SimpleGraph V₁) {W : Type u} {G : SimpleGraph W}
      (e : Nonempty (G ≃g G₁)) :
      IsOrderedCoalescence [⟨V₁, G₁⟩] W G
  | snoc {init : List (Σ V : Type u, SimpleGraph V)} (hne : init ≠ [])
      {Vₜ : Type u} (Gₜ : SimpleGraph Vₜ)
      {UK : Type u} {K : SimpleGraph UK} (hK : IsOrderedCoalescence init UK K)
      (u : UK) (vₜ : Vₜ)
      {W : Type u} {G : SimpleGraph W}
      (e : Nonempty (G ≃g coalesce K u Gₜ vₜ)) :
      IsOrderedCoalescence (init ++ [⟨Vₜ, Gₜ⟩]) W G

/-- Any graph isomorphic on the left to an ordered coalescence of `gs` is again an ordered
coalescence of `gs`. -/
theorem IsOrderedCoalescence.iso_left {gs : List (Σ V : Type u, SimpleGraph V)}
    {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₂ ≃g G₁) (h : IsOrderedCoalescence gs W₁ G₁) :
    IsOrderedCoalescence gs W₂ G₂ := by
  cases h with
  | singleton G' h' => exact .singleton G' ⟨e.trans h'.some⟩
  | snoc hne Gₜ hK u vₜ h' => exact .snoc hne Gₜ hK u vₜ ⟨e.trans h'.some⟩

/-- Characterization of `IsOrderedCoalescence` by list structure. -/
theorem isOrderedCoalescence_iff {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u}
    (G : SimpleGraph W) :
    IsOrderedCoalescence gs W G ↔
      (∃ V₁ G₁, gs = [⟨V₁, G₁⟩] ∧ Nonempty (G ≃g G₁)) ∨
        (∃ init Vₜ Gₜ UK K u vₜ, init ≠ [] ∧ gs = init ++ [⟨Vₜ, Gₜ⟩] ∧
          IsOrderedCoalescence init UK K ∧ Nonempty (G ≃g coalesce K u Gₜ vₜ)) := by
  constructor
  · intro h
    cases h with
    | singleton G₁ e => exact Or.inl ⟨_, G₁, rfl, e⟩
    | snoc hne Gₜ hK u vₜ e => exact Or.inr ⟨_, _, Gₜ, _, _, u, vₜ, hne, rfl, hK, e⟩
  · rintro (⟨V₁, G₁, rfl, e⟩ | ⟨init, Vₜ, Gₜ, UK, K, u, vₜ, hne, rfl, hK, e⟩)
    · exact .singleton G₁ e
    · exact .snoc hne Gₜ hK u vₜ e

/-- Appending a graph `Gₜ` to an ordered coalescence `K` via `PaperLib.SimpleGraph.coalesce`
yields an ordered coalescence of `gs ++ [⟨Vₜ, Gₜ⟩]`. -/
theorem IsOrderedCoalescence.coalesce {gs : List (Σ V : Type u, SimpleGraph V)} (hne : gs ≠ [])
    {UK : Type u} {K : SimpleGraph UK} (hK : IsOrderedCoalescence gs UK K)
    {Vₜ : Type u} (Gₜ : SimpleGraph Vₜ) (u : UK) (vₜ : Vₜ) :
    IsOrderedCoalescence (gs ++ [⟨Vₜ, Gₜ⟩]) (UK ⊕ {w : Vₜ // w ≠ vₜ})
      (coalesce K u Gₜ vₜ) :=
  .snoc hne Gₜ hK u vₜ ⟨Iso.refl⟩

private lemma forall₂_snoc_left {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {x : α} {ys : List α},
      List.Forall₂ R (l ++ [x]) ys →
      ∃ l' y, ys = l' ++ [y] ∧ List.Forall₂ R l l' ∧ R x y
  | [], _, _, h => by
      cases h with
      | cons h1 hnil =>
          cases hnil
          exact ⟨[], _, rfl, .nil, h1⟩
  | _ :: _, _, _, h => by
      cases h with
      | cons ha hrest =>
          obtain ⟨l', y, rfl, h1, h2⟩ := forall₂_snoc_left hrest
          exact ⟨_ :: l', y, rfl, .cons ha h1, h2⟩

/-- Congruence of `IsOrderedCoalescence` under componentwise graph isomorphisms. -/
theorem IsOrderedCoalescence.congr :
    ∀ {gs₁ gs₂ : List (Σ V : Type u, SimpleGraph V)}
      (_ : List.Forall₂ (fun a b ↦ Nonempty (a.2 ≃g b.2)) gs₁ gs₂)
      {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs₁ W G → IsOrderedCoalescence gs₂ W G := by
  intro gs₁ gs₂ hrel W G h
  induction h generalizing gs₂ with
  | singleton G₁ e =>
      cases hrel with
      | cons h1 hnil =>
          cases hnil
          exact .singleton _ ⟨e.some.trans h1.some⟩
  | @snoc init hne Vₜ Gₜ UK K hK u vₜ W' G' e ih =>
      obtain ⟨init', b, rfl, hrel_init, ht⟩ := forall₂_snoc_left hrel
      have hne' : init' ≠ [] := by
        intro hnil
        subst hnil
        cases hrel_init
        exact hne rfl
      have hiso : G' ≃g _root_.PaperLib.SimpleGraph.coalesce K u b.2 (ht.some vₜ) :=
        e.some.trans (coalesceCongr Iso.refl ht.some u vₜ)
      exact .snoc hne' b.2 (ih hrel_init) u (ht.some vₜ) ⟨hiso⟩

/-- An ordered coalescence of finite nonempty graphs has finite nonempty vertex type. -/
theorem IsOrderedCoalescence.finite_and_nonempty :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G →
      (∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) →
      Finite W ∧ Nonempty W
  | _, _, _, .singleton G₁ ⟨e⟩, hfin => by
      obtain ⟨_, hne₁⟩ := hfin ⟨_, G₁⟩ (by simp)
      exact ⟨Finite.of_equiv _ e.symm.toEquiv, ⟨e.symm hne₁.some⟩⟩
  | _, _, _, .snoc _ Gₜ (Vₜ := Vₜ) (UK := UK) hK u vₜ ⟨e⟩, hfin => by
      obtain ⟨hfinK, _⟩ := IsOrderedCoalescence.finite_and_nonempty hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinₜ, _⟩ := hfin ⟨Vₜ, Gₜ⟩ (by simp)
      classical
      let _ : Fintype UK := @Fintype.ofFinite UK hfinK
      let _ : Fintype Vₜ := @Fintype.ofFinite Vₜ hfinₜ
      have : Finite (UK ⊕ {w : Vₜ // w ≠ vₜ}) := Fintype.finite inferInstance
      exact ⟨Finite.of_equiv _ e.symm.toEquiv, ⟨e.symm (Sum.inl u)⟩⟩

/-- Connectedness is preserved by ordered coalescence. -/
theorem IsOrderedCoalescence.connected :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G →
      (∀ g ∈ gs, g.2.Connected) →
      G.Connected
  | _, _, _, .singleton G₁ ⟨e⟩, hconn =>
      e.symm.connected_iff.mp (hconn ⟨_, G₁⟩ (by simp))
  | _, _, _, .snoc _ Gₜ hK u vₜ ⟨e⟩, hconn => by
      have hKconn :=
        IsOrderedCoalescence.connected hK (fun g hg ↦ hconn g (List.mem_append_left _ hg))
      have hGₜconn := hconn ⟨_, Gₜ⟩ (by simp)
      exact e.symm.connected_iff.mp ((connected_coalesce_iff _ u Gₜ vₜ).mpr ⟨hKconn, hGₜconn⟩)

private theorem IsOrderedCoalescence.ne_nil :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G → gs ≠ [] := by
  intro gs W G h
  cases h <;> simp

/-- An ordered coalescence cannot occur on an empty list `[]`. -/
theorem not_isOrderedCoalescence_nil {W : Type u} (G : SimpleGraph W) :
    ¬IsOrderedCoalescence ([] : List (Σ V : Type u, SimpleGraph V)) W G :=
  fun h ↦ h.ne_nil rfl

/-- Length of `gs` in any `IsOrderedCoalescence gs W G` is positive. -/
theorem IsOrderedCoalescence.length_pos {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W} (h : IsOrderedCoalescence gs W G) : 0 < gs.length := by
  cases h <;> simp

/-- Vertex-count relation for an ordered coalescence of finite nonempty graphs:
`|V(G)| + (|gs| - 1) = ∑ g ∈ gs, |V(g)|`. -/
theorem IsOrderedCoalescence.card_verts_add :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G →
      (∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) →
      Nat.card W + (gs.length - 1) = (gs.map fun g ↦ Nat.card g.1).sum
  | _, _, _, .singleton G₁ ⟨e⟩, _ => by
      simp [Nat.card_congr e.toEquiv]
  | _, W, _, .snoc (init := init) hne Gₜ (Vₜ := Vₜ) (UK := UK) hK u vₜ ⟨e⟩, hfin => by
      have hlen : 1 ≤ init.length := List.length_pos_of_ne_nil hne
      have ih := IsOrderedCoalescence.card_verts_add hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinK, _⟩ := IsOrderedCoalescence.finite_and_nonempty hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinₜ, _⟩ := hfin ⟨Vₜ, Gₜ⟩ (by simp)
      have : Finite UK := hfinK
      have : Finite Vₜ := hfinₜ
      classical
      let _ : Fintype UK := Fintype.ofFinite UK
      let _ : Fintype Vₜ := Fintype.ofFinite Vₜ
      have hfinW : Finite W := Finite.of_equiv _ e.symm.toEquiv
      let _ : Fintype W := @Fintype.ofFinite W hfinW
      have hcard := card_coalesce_add_one (V₁ := UK) (V₂ := Vₜ) vₜ
      have hecard : Nat.card W = Nat.card (UK ⊕ {w : Vₜ // w ≠ vₜ}) :=
        Nat.card_congr e.toEquiv
      have heqₜ : Nat.card (⟨Vₜ, Gₜ⟩ : Σ V : Type u, SimpleGraph V).1 = Fintype.card Vₜ :=
        Nat.card_eq_fintype_card
      rw [Nat.card_eq_fintype_card] at ih
      rw [hecard, Nat.card_eq_fintype_card, List.length_append, List.length_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, heqₜ]
      omega

/-- Edge-count relation for an ordered coalescence of finite graphs:
`|E(G)| = ∑ g ∈ gs, |E(g)|`. -/
theorem IsOrderedCoalescence.card_edgeSet_eq :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G →
      (∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) →
      G.edgeSet.ncard = (gs.map fun g ↦ g.2.edgeSet.ncard).sum
  | _, _, _, .singleton G₁ ⟨e⟩, _ => by
      simp [Iso.ncard_edgeSet_eq e]
  | _, _, G, .snoc (init := init) _ Gₜ (Vₜ := Vₜ) (UK := UK) (K := K) hK u vₜ ⟨e⟩, hfin => by
      have ih := IsOrderedCoalescence.card_edgeSet_eq hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinK, _⟩ := IsOrderedCoalescence.finite_and_nonempty hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinₜ, _⟩ := hfin ⟨Vₜ, Gₜ⟩ (by simp)
      have : Finite UK := hfinK
      have : Finite Vₜ := hfinₜ
      classical
      let _ : Fintype UK := Fintype.ofFinite UK
      let _ : Fintype Vₜ := Fintype.ofFinite Vₜ
      have he_edge :
          G.edgeSet.ncard = (_root_.PaperLib.SimpleGraph.coalesce K u Gₜ vₜ).edgeSet.ncard :=
        Iso.ncard_edgeSet_eq e
      have hcoal := card_edgeFinset_coalesce K u Gₜ vₜ
      simp only [← Set.ncard_coe_finset, coe_edgeFinset] at hcoal
      rw [he_edge, hcoal, ih, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]

/-- A simple graph `G` is a **coalescence** of a finite list of simple graphs `gs` if there exists
a permutation `gs'` of `gs` such that `G` is an ordered coalescence of `gs'`. -/
@[expose]
def IsCoalescence (gs : List (Σ V : Type u, SimpleGraph V)) {W : Type u} (G : SimpleGraph W) :
    Prop :=
  ∃ gs' : List (Σ V : Type u, SimpleGraph V), gs'.Perm gs ∧ IsOrderedCoalescence gs' W G

theorem isCoalescence_def (gs : List (Σ V : Type u, SimpleGraph V)) {W : Type u}
    (G : SimpleGraph W) :
    IsCoalescence gs G ↔
      ∃ gs' : List (Σ V : Type u, SimpleGraph V), gs'.Perm gs ∧ IsOrderedCoalescence gs' W G :=
  Iff.rfl

theorem isCoalescence_iff (gs : List (Σ V : Type u, SimpleGraph V)) {W : Type u}
    (G : SimpleGraph W) :
    IsCoalescence gs G ↔
      ∃ gs' : List (Σ V : Type u, SimpleGraph V), gs'.Perm gs ∧ IsOrderedCoalescence gs' W G :=
  Iff.rfl

/-- Any graph isomorphic to `G₁` is a coalescence of `[⟨V₁, G₁⟩]`. -/
theorem isCoalescence_singleton {V₁ : Type u} (G₁ : SimpleGraph V₁) {W : Type u}
    {G : SimpleGraph W} (e : G ≃g G₁) :
    IsCoalescence [⟨V₁, G₁⟩] G :=
  ⟨[⟨V₁, G₁⟩], .refl _, .singleton G₁ ⟨e⟩⟩

/-- Isomorphism invariance on the left of `IsCoalescence`. -/
theorem IsCoalescence.iso_left {gs : List (Σ V : Type u, SimpleGraph V)}
    {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₂ ≃g G₁) (h : IsCoalescence gs G₁) : IsCoalescence gs G₂ := by
  obtain ⟨gs', hperm, hord⟩ := h
  exact ⟨gs', hperm, hord.iso_left e⟩

/-- Permutation invariance of `IsCoalescence`. -/
theorem IsCoalescence.perm {gs₁ gs₂ : List (Σ V : Type u, SimpleGraph V)}
    (hperm : gs₁.Perm gs₂) {W : Type u} {G : SimpleGraph W}
    (h : IsCoalescence gs₁ G) : IsCoalescence gs₂ G := by
  obtain ⟨gs', hperm', hord⟩ := h
  exact ⟨gs', hperm'.trans hperm, hord⟩

/-- Connectedness of any coalescence of connected graphs. -/
theorem IsCoalescence.connected {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W} (h : IsCoalescence gs G)
    (hconn : ∀ g ∈ gs, g.2.Connected) : G.Connected := by
  obtain ⟨gs', hperm, hord⟩ := h
  exact hord.connected fun g hg ↦ hconn g (hperm.mem_iff.mp hg)

/-- Vertex-count relation for a coalescence of finite nonempty graphs:
`|V(G)| + (|gs| - 1) = ∑ g ∈ gs, |V(g)|`. -/
theorem IsCoalescence.card_verts_add {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W} (h : IsCoalescence gs G)
    (hfin : ∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) :
    Nat.card W + (gs.length - 1) = (gs.map fun g ↦ Nat.card g.1).sum := by
  obtain ⟨gs', hperm, hord⟩ := h
  have h1 := hord.card_verts_add fun g hg ↦ hfin g (hperm.mem_iff.mp hg)
  rw [hperm.length_eq, (hperm.map _).sum_eq] at h1
  exact h1

/-- Edge-count relation for a coalescence of finite graphs:
`|E(G)| = ∑ g ∈ gs, |E(g)|`. -/
theorem IsCoalescence.card_edgeSet_eq {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W} (h : IsCoalescence gs G)
    (hfin : ∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) :
    G.edgeSet.ncard = (gs.map fun g ↦ g.2.edgeSet.ncard).sum := by
  obtain ⟨gs', hperm, hord⟩ := h
  have h1 := hord.card_edgeSet_eq fun g hg ↦ hfin g (hperm.mem_iff.mp hg)
  rw [(hperm.map _).sum_eq] at h1
  exact h1

/-- Edge-finset cardinality relation for a coalescence of finite graphs. -/
theorem IsCoalescence.card_edgeFinset {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W} [Fintype W] [DecidableRel G.Adj]
    (h : IsCoalescence gs G) (hfin : ∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) :
    G.edgeFinset.card = (gs.map fun g ↦ g.2.edgeSet.ncard).sum := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact h.card_edgeSet_eq hfin

private lemma exists_perm_forall₂_of_perm_left {α : Type*} {R : α → α → Prop}
    {a b c : List α} (hperm : a.Perm b) (hrel : List.Forall₂ R b c) :
    ∃ c' : List α, c'.Perm c ∧ List.Forall₂ R a c' := by
  induction hperm generalizing c with
  | nil =>
      cases hrel
      exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
      cases hrel with
      | cons hr hrest =>
          obtain ⟨c', hcperm, hcrel⟩ := ih hrest
          exact ⟨_ :: c', hcperm.cons _, .cons hr hcrel⟩
  | swap _ _ _ =>
      cases hrel with
      | cons h1 hrel' =>
          cases hrel' with
          | cons h2 hrest =>
              exact ⟨_ :: _ :: _, .swap _ _ _, .cons h2 (.cons h1 hrest)⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨c₂, hpc₂, hrc₂⟩ := ih₂ hrel
      obtain ⟨c₁, hpc₁, hrc₁⟩ := ih₁ hrc₂
      exact ⟨c₁, hpc₁.trans hpc₂, hrc₁⟩

/-- Congruence of `IsCoalescence` under componentwise graph isomorphisms. -/
theorem IsCoalescence.congr {gs₁ gs₂ : List (Σ V : Type u, SimpleGraph V)}
    (hrel : List.Forall₂ (fun a b ↦ Nonempty (a.2 ≃g b.2)) gs₁ gs₂)
    {W : Type u} {G : SimpleGraph W} (h : IsCoalescence gs₁ G) : IsCoalescence gs₂ G := by
  obtain ⟨gs₁', hperm, hord⟩ := h
  obtain ⟨gs₂', hperm', hrel'⟩ := exists_perm_forall₂_of_perm_left hperm hrel
  exact ⟨gs₂', hperm', hord.congr hrel'⟩

/-- Appending a single graph `Gₜ` to a coalescence `K` via `PaperLib.SimpleGraph.coalesce`
yields a coalescence of `gs ++ [⟨Vₜ, Gₜ⟩]`. -/
theorem IsCoalescence.coalesce {gs : List (Σ V : Type u, SimpleGraph V)}
    {UK : Type u} {K : SimpleGraph UK} (hK : IsCoalescence gs K)
    {Vₜ : Type u} (Gₜ : SimpleGraph Vₜ) (u : UK) (vₜ : Vₜ) :
    IsCoalescence (gs ++ [⟨Vₜ, Gₜ⟩]) (coalesce K u Gₜ vₜ) := by
  obtain ⟨gs', hperm, hord⟩ := hK
  exact ⟨gs' ++ [⟨Vₜ, Gₜ⟩], hperm.append_right _, hord.coalesce hord.ne_nil Gₜ u vₜ⟩

private noncomputable def coalesceAssocInlIso {V₁ V₂ V₃ : Type*} [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (u₂ w₂ : V₂)
    (G₃ : SimpleGraph V₃) (v₃ : V₃) :
    coalesce G₁ v₁ (coalesce G₂ u₂ G₃ v₃) (Sum.inl w₂) ≃g
      coalesce (coalesce G₁ v₁ G₂ w₂)
        (coalesceRightEmb G₁ v₁ G₂ w₂ u₂) G₃ v₃ where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr ⟨Sum.inl x₂, hx₂⟩ =>
        Sum.inl (Sum.inr ⟨x₂, fun h ↦ hx₂ (congrArg Sum.inl h)⟩)
    | Sum.inr ⟨Sum.inr x₃, _⟩ => Sum.inr x₃
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr x₂) =>
        Sum.inr ⟨Sum.inl x₂.1, fun h ↦ x₂.2 (Sum.inl.inj h)⟩
    | Sum.inr x₃ => Sum.inr ⟨Sum.inr x₃, by simp⟩
  left_inv a := by
    rcases a with x | ⟨x₂ | x₃, h⟩ <;> rfl
  right_inv b := by
    rcases b with (x | x₂) | x₃ <;> rfl
  map_rel_iff' {a b} := by
    rcases a with x | ⟨x₂ | x₃, hx⟩ <;> rcases b with y | ⟨y₂ | y₃, hy⟩
    · rfl
    · simp
    · by_cases huw : u₂ = w₂
      · subst huw
        simp [coalesceRightEmb_self]
      · simp [coalesceRightEmb_of_ne G₁ v₁ G₂ w₂ huw, Ne.symm huw]
    · simp
    · simp
    · by_cases huw : u₂ = w₂
      · subst huw
        have hx' : x₂ ≠ u₂ := fun h ↦ hx (congrArg Sum.inl h)
        simp [coalesceRightEmb_self, hx']
      · simp [coalesceRightEmb_of_ne G₁ v₁ G₂ w₂ huw, Subtype.ext_iff]
    · by_cases huw : u₂ = w₂
      · subst huw
        simp [coalesceRightEmb_self]
      · simp [coalesceRightEmb_of_ne G₁ v₁ G₂ w₂ huw, Ne.symm huw]
    · by_cases huw : u₂ = w₂
      · subst huw
        have hy' : y₂ ≠ u₂ := fun h ↦ hy (congrArg Sum.inl h)
        simp [coalesceRightEmb_self, hy']
      · simp [coalesceRightEmb_of_ne G₁ v₁ G₂ w₂ huw, Subtype.ext_iff]
    · simp

private noncomputable def coalesceAssocInrIso {V₁ V₂ V₃ : Type*} [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (u₂ : V₂)
    (G₃ : SimpleGraph V₃) (v₃ : V₃) (w₃ : {w : V₃ // w ≠ v₃}) :
    coalesce G₁ v₁ (coalesce G₂ u₂ G₃ v₃) (Sum.inr w₃) ≃g
      coalesce (coalesce G₁ v₁ G₃ w₃.1)
        (Sum.inr ⟨v₃, w₃.2.symm⟩) G₂ u₂ where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr ⟨Sum.inl x₂, _⟩ =>
        if hx₂ : x₂ = u₂ then Sum.inl (Sum.inr ⟨v₃, w₃.2.symm⟩) else Sum.inr ⟨x₂, hx₂⟩
    | Sum.inr ⟨Sum.inr x₃, hx₃⟩ =>
        Sum.inl (Sum.inr ⟨x₃.1, fun h ↦ hx₃ (congrArg Sum.inr (Subtype.ext h))⟩)
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr x₃) =>
        if hx₃ : x₃.1 = v₃ then Sum.inr ⟨Sum.inl u₂, by simp⟩
        else Sum.inr ⟨Sum.inr ⟨x₃.1, hx₃⟩, fun h ↦ x₃.2 (congrArg Subtype.val (Sum.inr.inj h))⟩
    | Sum.inr x₂ => Sum.inr ⟨Sum.inl x₂.1, by simp⟩
  left_inv a := by
    rcases a with x | ⟨x₂ | x₃, hx⟩
    · rfl
    · by_cases hx₂ : x₂ = u₂
      · subst hx₂; simp
      · simp [hx₂]
    · have hne : x₃.1 ≠ v₃ := x₃.2
      simp [hne]
  right_inv b := by
    rcases b with (x | x₃) | x₂
    · rfl
    · by_cases hx₃ : x₃.1 = v₃
      · simp [hx₃, Subtype.ext_iff]
      · simp [hx₃]
    · simp [x₂.2]
  map_rel_iff' {a b} := by
    rcases a with x | ⟨x₂ | x₃, hx⟩ <;> rcases b with y | ⟨y₂ | y₃, hy⟩
    · rfl
    · by_cases hy₂ : y₂ = u₂
      · subst hy₂; simp [G₃.adj_comm]
      · simp [hy₂]
    · simp
    · by_cases hx₂ : x₂ = u₂
      · subst hx₂; simp [G₃.adj_comm]
      · simp [hx₂]
    · by_cases hx₂ : x₂ = u₂ <;> by_cases hy₂ : y₂ = u₂
      · subst hx₂ hy₂; simp
      · subst hx₂; simp [hy₂]
      · subst hy₂; simp [hx₂, G₂.adj_comm]
      · simp [hx₂, hy₂]
    · by_cases hx₂ : x₂ = u₂
      · subst hx₂; simp
      · simp [hx₂, y₃.2]
    · simp
    · by_cases hy₂ : y₂ = u₂
      · subst hy₂; simp [G₃.adj_comm]
      · simp [hy₂, x₃.2]
    · simp

private theorem isCoalescence_coalesce_ordered_aux :
    ∀ {n : ℕ} {gs₂ : List (Σ V : Type u, SimpleGraph V)},
      gs₂.length = n →
      ∀ {gs₁ : List (Σ V : Type u, SimpleGraph V)}
        {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
        IsCoalescence gs₁ G₁ →
        IsOrderedCoalescence gs₂ W₂ G₂ →
        ∀ (v₁ : W₁) (v₂ : W₂),
          IsCoalescence (gs₁ ++ gs₂) (coalesce G₁ v₁ G₂ v₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro gs₂ hlen gs₁ W₁ W₂ G₁ G₂ h₁ hord₂ v₁ v₂
    classical
    cases hord₂ with
    | singleton G₂₁ e =>
        have hiso : coalesce G₁ v₁ G₂ v₂ ≃g coalesce G₁ v₁ G₂₁ (e.some v₂) :=
          coalesceCongr Iso.refl e.some v₁ v₂
        exact (h₁.coalesce G₂₁ v₁ (e.some v₂)).iso_left hiso
    | @snoc init hne Vₜ Gₜ UK K hK u vₜ _ _ e =>
        have hlt : init.length < n := by
          rw [← hlen, List.length_append, List.length_singleton]
          omega
        have hiso : coalesce G₁ v₁ G₂ v₂ ≃g
            coalesce G₁ v₁ (coalesce K u Gₜ vₜ) (e.some v₂) :=
          coalesceCongr Iso.refl e.some v₁ v₂
        rcases hcv : e.some v₂ with x₀ | w
        · rw [hcv] at hiso
          have hiso2 := hiso.trans (coalesceAssocInlIso G₁ v₁ K u x₀ Gₜ vₜ)
          have hleft := ih init.length hlt rfl h₁ hK v₁ x₀
          have hcoal := hleft.coalesce Gₜ (coalesceRightEmb G₁ v₁ K x₀ u) vₜ
          rw [List.append_assoc] at hcoal
          exact hcoal.iso_left hiso2
        · rw [hcv] at hiso
          have hiso2 := hiso.trans (coalesceAssocInrIso G₁ v₁ K u Gₜ vₜ w)
          have hGtK := h₁.coalesce Gₜ v₁ w.1
          have hright := ih init.length hlt rfl hGtK hK (Sum.inr ⟨vₜ, w.2.symm⟩) u
          refine hright.iso_left hiso2 |>.perm ?_
          rw [List.append_assoc]
          exact List.Perm.append_left gs₁ (List.perm_append_comm)

/-- Coalescing any two coalescences `G₁` of `gs₁` and `G₂` of `gs₂` yields a coalescence of
`gs₁ ++ gs₂`. -/
theorem IsCoalescence.coalesce_append
    {gs₁ gs₂ : List (Σ V : Type u, SimpleGraph V)}
    {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (h₁ : IsCoalescence gs₁ G₁) (h₂ : IsCoalescence gs₂ G₂) (v₁ : W₁) (v₂ : W₂) :
    IsCoalescence (gs₁ ++ gs₂) (_root_.PaperLib.SimpleGraph.coalesce G₁ v₁ G₂ v₂) := by
  obtain ⟨gs₂', hperm₂, hord₂⟩ := h₂
  have hcoal := isCoalescence_coalesce_ordered_aux rfl h₁ hord₂ v₁ v₂
  exact hcoal.perm (List.Perm.append_left gs₁ hperm₂)

end IteratedCoalescence

end PaperLib.SimpleGraph
