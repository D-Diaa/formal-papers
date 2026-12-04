module

public import PaperLib.Combinatorics.Digraph.LabeledDigraph.Contraction
public import PaperLib.Combinatorics.Digraph.LabeledDigraph.SynchronisedProduct

/-!
# Monochrome Digraphs, Isomorphism Functoriality, Source Reachability, and Partition Quotients

This module develops monochrome and uniform-label multigraphs, isomorphism functoriality for
induced subgraphs and graph products, an inductive source-reachability characterization of the
Boode–Broersma vertex-removing synchronised product (VRSP), and indexed partition quotients.
-/

public section

open Function Relation Set

namespace PaperLib.Digraph.LabeledDigraph

/-! ### Monochrome and uniform-label multigraphs -/

section Monochrome
variable {α β L : Type*}

/-- The monochrome edge-labelled digraph on vertex set `V` with underlying relation `R` and
constant arc label `l₀`. -/
@[expose] def monochrome (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) : LabeledDigraph α L where
  vertexSet := V
  arcSet := {e | R e.1 e.2.1 ∧ e.2.2 = l₀}
  tail_mem_of_hasArc _ _ _ h := h₁ h.1
  head_mem_of_hasArc _ _ _ h := h₂ h.1

theorem monochrome_def (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) :
    monochrome V l₀ R h₁ h₂ =
      ⟨V, {e | R e.1 e.2.1 ∧ e.2.2 = l₀}, fun _ _ _ h ↦ h₁ h.1, fun _ _ _ h ↦ h₂ h.1⟩ := rfl

@[simp, grind =] theorem vertexSet_monochrome (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) :
    (monochrome V l₀ R h₁ h₂).vertexSet = V := rfl

@[simp, grind =] theorem hasArc_monochrome (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) (u v : α) (l : L) :
    (monochrome V l₀ R h₁ h₂).HasArc u v l ↔ R u v ∧ l = l₀ := Iff.rfl

@[simp, grind =] theorem adj_monochrome (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) (u v : α) :
    (monochrome V l₀ R h₁ h₂).Adj u v ↔ R u v := by
  rw [adj_def]; exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨l₀, h, rfl⟩⟩

/-- Predicate stating that all arcs of `G` carry the same label. -/
def AllLabelsEqual (G : LabeledDigraph α L) : Prop :=
  ∀ ⦃e₁ e₂ : G.arcSet⦄, G.arcLabel e₁ = G.arcLabel e₂

theorem allLabelsEqual_def (G : LabeledDigraph α L) :
    G.AllLabelsEqual ↔ ∀ ⦃e₁ e₂ : G.arcSet⦄, G.arcLabel e₁ = G.arcLabel e₂ := Iff.rfl

theorem allLabelsEqual_iff (G : LabeledDigraph α L) :
    G.AllLabelsEqual ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : α⦄ ⦃l₁ l₂ : L⦄, G.HasArc u₁ v₁ l₁ → G.HasArc u₂ v₂ l₂ → l₁ = l₂ :=
  ⟨fun h _ _ _ _ _ _ ha₁ ha₂ ↦ @h ⟨(_, _, _), ha₁⟩ ⟨(_, _, _), ha₂⟩,
    fun h ⟨⟨_, _, _⟩, ha₁⟩ ⟨⟨_, _, _⟩, ha₂⟩ ↦ h ha₁ ha₂⟩

theorem allLabelsEqual_monochrome (V : Set α) (l₀ : L) (R : α → α → Prop)
    (h₁ : ∀ ⦃u v⦄, R u v → u ∈ V) (h₂ : ∀ ⦃u v⦄, R u v → v ∈ V) :
    (monochrome V l₀ R h₁ h₂).AllLabelsEqual :=
  fun e₁ e₂ ↦ e₁.2.2.trans e₂.2.2.symm

private lemma eq_of_allLabelsEqual_of_mem_labelSet {G : LabeledDigraph α L} {l₀ l : L} {u v : α}
    (hEq : G.AllLabelsEqual) (hl₀ : l₀ ∈ G.labelSet) (ha : G.HasArc u v l) : l = l₀ :=
  let ⟨_, _, ha₀⟩ := hl₀; (allLabelsEqual_iff G).mp hEq ha ha₀

/-- Any uniform-label multigraph containing an arc with label `l₀` equals the monochrome digraph
on `G.vertexSet` with underlying adjacency `G.Adj` and constant label `l₀`. -/
theorem eq_monochrome_of_allLabelsEqual {G : LabeledDigraph α L} {l₀ : L}
    (hEq : G.AllLabelsEqual) (hl₀ : l₀ ∈ G.labelSet) :
    G = monochrome G.vertexSet l₀ G.Adj (fun _ _ h ↦ h.left_mem) (fun _ _ h ↦ h.right_mem) := by
  refine ext_of_eq rfl fun u v l ↦ ?_
  rw [hasArc_monochrome]
  exact ⟨fun ha ↦ ⟨ha.adj, eq_of_allLabelsEqual_of_mem_labelSet hEq hl₀ ha⟩,
    fun ⟨hadj, hl⟩ ↦ by
      rcases (adj_def G _ _).mp hadj with ⟨l', ha'⟩
      exact hl ▸ (eq_of_allLabelsEqual_of_mem_labelSet hEq hl₀ ha' ▸ ha')⟩

theorem AllLabelsEqual.induce {G : LabeledDigraph α L} (hG : G.AllLabelsEqual) (S : Set α) :
    (G.induce S).AllLabelsEqual := fun e₁ e₂ ↦ @hG ⟨e₁.1, e₁.2.1⟩ ⟨e₂.1, e₂.2.1⟩

private lemma AllLabelsEqual.mapVertices {G : LabeledDigraph α L} (hG : G.AllLabelsEqual)
    (f : α → β) : (G.mapVertices f).AllLabelsEqual := by
  rw [allLabelsEqual_iff]
  rintro _ _ l₁ _ _ l₂ ⟨u₁, v₁, ha₁, _, _⟩ ⟨u₂, v₂, ha₂, _, _⟩
  exact (allLabelsEqual_iff G).mp hG ha₁ ha₂

theorem AllLabelsEqual.contractInto {G : LabeledDigraph α L} (hG : G.AllLabelsEqual)
    (X : Set α) (x₀ : α) : (G.contractInto X x₀).AllLabelsEqual := by
  rw [allLabelsEqual_iff]
  rintro _ _ l₁ _ _ l₂ ⟨u₁, v₁, ha₁, _, _, _⟩ ⟨u₂, v₂, ha₂, _, _, _⟩
  exact (allLabelsEqual_iff G).mp hG ha₁ ha₂

theorem AllLabelsEqual.contract {G : LabeledDigraph α L} (hG : G.AllLabelsEqual) (X : Set α) :
    (G.contract X).AllLabelsEqual :=
  (hG.mapVertices Sum.inl).contractInto (Sum.inl '' X) (Sum.inr ())

private lemma allLabelsEqual_contractSeqAux {G : LabeledDigraph α L} (hG : G.AllLabelsEqual)
    {m : ℕ} (X : Fin m → Set α) (k : ℕ) (hk : k ≤ m) :
    (contractSeqAux G X k hk).AllLabelsEqual := by
  induction k with
  | zero => exact hG.mapVertices Sum.inl
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).contractInto _ _

theorem AllLabelsEqual.contractSeq {G : LabeledDigraph α L} (hG : G.AllLabelsEqual)
    {m : ℕ} (X : Fin m → Set α) : (G.contractSeq X).AllLabelsEqual :=
  allLabelsEqual_contractSeqAux hG X m le_rfl

/-- On two uniform-label multigraphs sharing an active label `l₀`, `G₁.syncInterProd G₂` has an
`l`-labelled arc iff `l = l₀` and both coordinates are adjacent in `G₁` and `G₂`. -/
theorem hasArc_syncInterProd_of_allLabelsEqual {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} {l₀ : L} (hEq₁ : G₁.AllLabelsEqual) (hEq₂ : G₂.AllLabelsEqual)
    (hl₁ : l₀ ∈ G₁.labelSet) (hl₂ : l₀ ∈ G₂.labelSet) {p q : α × β} {l : L} :
    (G₁.syncInterProd G₂).HasArc p q l ↔ l = l₀ ∧ G₁.Adj p.1 q.1 ∧ G₂.Adj p.2 q.2 := by
  rw [hasArc_syncInterProd, adj_def, adj_def]
  refine ⟨fun h ↦ ?_, fun ⟨hl, ⟨l₁, ha₁⟩, ⟨l₂, ha₂⟩⟩ ↦ ?_⟩
  · rcases h with ⟨ha₁, ha₂⟩ | ⟨ha₁, hnot₂, _, _⟩ | ⟨_, _, ha₂, hnot₁⟩
    · exact ⟨eq_of_allLabelsEqual_of_mem_labelSet hEq₁ hl₁ ha₁, ⟨_, ha₁⟩, ⟨_, ha₂⟩⟩
    · exact absurd (eq_of_allLabelsEqual_of_mem_labelSet hEq₁ hl₁ ha₁ ▸ hl₂) hnot₂
    · exact absurd (eq_of_allLabelsEqual_of_mem_labelSet hEq₂ hl₂ ha₂ ▸ hl₁) hnot₁
  · subst hl
    exact Or.inl ⟨(eq_of_allLabelsEqual_of_mem_labelSet hEq₁ hl₁ ha₁) ▸ ha₁,
      (eq_of_allLabelsEqual_of_mem_labelSet hEq₂ hl₂ ha₂) ▸ ha₂⟩

/-- On two uniform-label multigraphs sharing an active label `l₀`, adjacency in
`G₁.syncInterProd G₂` is coordinatewise adjacency in `G₁` and `G₂`. -/
theorem adj_syncInterProd_of_allLabelsEqual {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {l₀ : L} (hEq₁ : G₁.AllLabelsEqual) (hEq₂ : G₂.AllLabelsEqual)
    (hl₁ : l₀ ∈ G₁.labelSet) (hl₂ : l₀ ∈ G₂.labelSet) {p q : α × β} :
    (G₁.syncInterProd G₂).Adj p q ↔ G₁.Adj p.1 q.1 ∧ G₂.Adj p.2 q.2 := by
  simp only [adj_def, hasArc_syncInterProd_of_allLabelsEqual hEq₁ hEq₂ hl₁ hl₂, exists_eq_left]

/-- The intermediate synchronised product of two nonempty-arc monochrome multigraphs with the same
label `l₀` equals the monochrome product multigraph with coordinatewise relation `R₁ ∧ R₂`. -/
theorem syncInterProd_monochrome {V₁ : Set α} {V₂ : Set β} {l₀ : L}
    {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₁₁ : ∀ ⦃u v⦄, R₁ u v → u ∈ V₁) (h₁₂ : ∀ ⦃u v⦄, R₁ u v → v ∈ V₁)
    (h₂₁ : ∀ ⦃u v⦄, R₂ u v → u ∈ V₂) (h₂₂ : ∀ ⦃u v⦄, R₂ u v → v ∈ V₂)
    (h₁ : ∃ u₁ v₁, R₁ u₁ v₁) (h₂ : ∃ u₂ v₂, R₂ u₂ v₂) :
    (monochrome V₁ l₀ R₁ h₁₁ h₁₂).syncInterProd (monochrome V₂ l₀ R₂ h₂₁ h₂₂) =
      monochrome (V₁ ×ˢ V₂) l₀ (fun p q ↦ R₁ p.1 q.1 ∧ R₂ p.2 q.2)
        (fun _ _ h ↦ mem_prod.mpr ⟨h₁₁ h.1, h₂₁ h.2⟩)
        (fun _ _ h ↦ mem_prod.mpr ⟨h₁₂ h.1, h₂₂ h.2⟩) := by
  rcases h₁ with ⟨u₁, v₁, hr₁⟩; rcases h₂ with ⟨u₂, v₂, hr₂⟩
  refine ext_of_eq rfl fun p q l ↦ ?_
  conv_lhs =>
    rw [hasArc_syncInterProd_of_allLabelsEqual (allLabelsEqual_monochrome V₁ l₀ R₁ h₁₁ h₁₂)
      (allLabelsEqual_monochrome V₂ l₀ R₂ h₂₁ h₂₂) ⟨u₁, v₁, hr₁, rfl⟩ ⟨u₂, v₂, hr₂, rfl⟩]
  rw [hasArc_monochrome, adj_monochrome, adj_monochrome]; tauto

end Monochrome

/-! ### Functoriality of induced subgraphs and products under isomorphism -/

section IsoFunctoriality
namespace Iso

/-- Restriction of an isomorphism `φ : G₁.Iso G₂` to induced subgraphs `G₁.induce S₁` and
`G₂.induce S₂` whenever `φ.vertexEquiv` maps `{u : G₁.vertexSet | u.1 ∈ S₁}` onto
`{v : G₂.vertexSet | v.1 ∈ S₂}`. -/
@[expose] def induce {α β L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (φ : G₁.Iso G₂) {S₁ : Set α} {S₂ : Set β}
    (hS : φ.vertexEquiv '' {u : G₁.vertexSet | u.1 ∈ S₁} = {v : G₂.vertexSet | v.1 ∈ S₂}) :
    (G₁.induce S₁).Iso (G₂.induce S₂) where
  vertexEquiv :=
    { toFun := fun u ↦
        have hv : φ.vertexEquiv ⟨u.1, u.2.1⟩ ∈ {v : G₂.vertexSet | v.1 ∈ S₂} :=
          hS ▸ ⟨⟨u.1, u.2.1⟩, u.2.2, rfl⟩
        ⟨(φ.vertexEquiv ⟨u.1, u.2.1⟩).1, (φ.vertexEquiv ⟨u.1, u.2.1⟩).2, hv⟩
      invFun := fun v ↦
        have hv' : φ.vertexEquiv (φ.vertexEquiv.symm ⟨v.1, v.2.1⟩) ∈
            φ.vertexEquiv '' {u : G₁.vertexSet | u.1 ∈ S₁} := by
          rw [φ.vertexEquiv.apply_symm_apply, hS]; exact v.2.2
        ⟨(φ.vertexEquiv.symm ⟨v.1, v.2.1⟩).1, (φ.vertexEquiv.symm ⟨v.1, v.2.1⟩).2,
          (φ.vertexEquiv.injective.mem_set_image).mp hv'⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨u.1, u.2.1⟩)
      right_inv := fun v ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨v.1, v.2.1⟩) }
  hasArc_iff {u₁ u₂ l} := by
    have h₁ : (φ.vertexEquiv ⟨u₁.1, u₁.2.1⟩).1 ∈ S₂ :=
      (hS ▸ ⟨⟨u₁.1, u₁.2.1⟩, u₁.2.2, rfl⟩ :
        φ.vertexEquiv ⟨u₁.1, u₁.2.1⟩ ∈ {v : G₂.vertexSet | v.1 ∈ S₂})
    have h₂ : (φ.vertexEquiv ⟨u₂.1, u₂.2.1⟩).1 ∈ S₂ :=
      (hS ▸ ⟨⟨u₂.1, u₂.2.1⟩, u₂.2.2, rfl⟩ :
        φ.vertexEquiv ⟨u₂.1, u₂.2.1⟩ ∈ {v : G₂.vertexSet | v.1 ∈ S₂})
    simp only [Equiv.coe_fn_mk, hasArc_induce, u₁.2.2, u₂.2.2, h₁, h₂, and_true]
    exact φ.hasArc_iff (u := ⟨u₁.1, u₁.2.1⟩) (v := ⟨u₂.1, u₂.2.1⟩)

@[grind =] theorem val_vertexEquiv_induce {α β L : Type*} {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} (φ : G₁.Iso G₂) {S₁ : Set α} {S₂ : Set β}
    (hS : φ.vertexEquiv '' {u : G₁.vertexSet | u.1 ∈ S₁} = {v : G₂.vertexSet | v.1 ∈ S₂})
    (u : (G₁.induce S₁).vertexSet) :
    ((φ.induce hS).vertexEquiv u : β) = (φ.vertexEquiv ⟨u.1, u.2.1⟩ : β) := rfl

private lemma val_vertexEquiv_eq_iff {α β L : Type*} {G : LabeledDigraph α L}
    {H : LabeledDigraph β L} (φ : G.Iso H) {u₁ u₂ : α}
    (hu₁ : u₁ ∈ G.vertexSet) (hu₂ : u₂ ∈ G.vertexSet) :
    u₁ = u₂ ↔ (φ.vertexEquiv ⟨u₁, hu₁⟩).1 = (φ.vertexEquiv ⟨u₂, hu₂⟩).1 :=
  ⟨fun h ↦ by subst h; rfl, fun h ↦ congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext h))⟩

/-- Functoriality of `boxProd` under multigraph isomorphisms. -/
@[expose] def boxProd {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) :
    (G₁.boxProd G₂).Iso (H₁.boxProd H₂) where
  vertexEquiv :=
    { toFun := fun p ↦ ⟨((φ₁.vertexEquiv ⟨p.1.1, p.2.1⟩).1, (φ₂.vertexEquiv ⟨p.1.2, p.2.2⟩).1),
        (φ₁.vertexEquiv ⟨p.1.1, p.2.1⟩).2, (φ₂.vertexEquiv ⟨p.1.2, p.2.2⟩).2⟩
      invFun := fun q ↦
        ⟨((φ₁.symm.vertexEquiv ⟨q.1.1, q.2.1⟩).1, (φ₂.symm.vertexEquiv ⟨q.1.2, q.2.2⟩).1),
          (φ₁.symm.vertexEquiv ⟨q.1.1, q.2.1⟩).2, (φ₂.symm.vertexEquiv ⟨q.1.2, q.2.2⟩).2⟩
      left_inv := fun ⟨⟨u, v⟩, hu, hv⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (φ₁.vertexEquiv.symm_apply_apply ⟨u, hu⟩))
        (congrArg Subtype.val (φ₂.vertexEquiv.symm_apply_apply ⟨v, hv⟩))
      right_inv := fun ⟨⟨u, v⟩, hu, hv⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (φ₁.vertexEquiv.apply_symm_apply ⟨u, hu⟩))
        (congrArg Subtype.val (φ₂.vertexEquiv.apply_symm_apply ⟨v, hv⟩)) }
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨u₁, v₁⟩, hu₁, hv₁⟩; rcases q with ⟨⟨u₂, v₂⟩, hu₂, hv₂⟩
    change u₁ ∈ G₁.vertexSet at hu₁; change v₁ ∈ G₂.vertexSet at hv₁
    change u₂ ∈ G₁.vertexSet at hu₂; change v₂ ∈ G₂.vertexSet at hv₂
    simp only [Equiv.coe_fn_mk, hasArc_boxProd_mk, hu₁, hv₁, true_and,
      (φ₁.vertexEquiv ⟨u₁, hu₁⟩).2, (φ₂.vertexEquiv ⟨v₁, hv₁⟩).2]
    rw [val_vertexEquiv_eq_iff φ₁ hu₁ hu₂, val_vertexEquiv_eq_iff φ₂ hv₁ hv₂,
      φ₁.hasArc_iff (u := ⟨u₁, hu₁⟩) (v := ⟨u₂, hu₂⟩),
      φ₂.hasArc_iff (u := ⟨v₁, hv₁⟩) (v := ⟨v₂, hv₂⟩)]

@[grind =] theorem val_vertexEquiv_boxProd {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) (p : (G₁.boxProd G₂).vertexSet) :
    ((φ₁.boxProd φ₂).vertexEquiv p : β₁ × β₂) =
      ((φ₁.vertexEquiv ⟨p.1.1, p.2.1⟩).1, (φ₂.vertexEquiv ⟨p.1.2, p.2.2⟩).1) := rfl

/-- Functoriality of `syncInterProd` under multigraph isomorphisms. -/
@[expose] def syncInterProd {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) :
    (G₁.syncInterProd G₂).Iso (H₁.syncInterProd H₂) where
  vertexEquiv := (φ₁.boxProd φ₂).vertexEquiv
  hasArc_iff {p q l} := by
    rcases p with ⟨⟨u₁, v₁⟩, hu₁, hv₁⟩; rcases q with ⟨⟨u₂, v₂⟩, hu₂, hv₂⟩
    change u₁ ∈ G₁.vertexSet at hu₁; change v₁ ∈ G₂.vertexSet at hv₁
    change u₂ ∈ G₁.vertexSet at hu₂; change v₂ ∈ G₂.vertexSet at hv₂
    change (G₁.syncInterProd G₂).HasArc (u₁, v₁) (u₂, v₂) l ↔
      (H₁.syncInterProd H₂).HasArc
        ((φ₁.vertexEquiv ⟨u₁, hu₁⟩).1, (φ₂.vertexEquiv ⟨v₁, hv₁⟩).1)
        ((φ₁.vertexEquiv ⟨u₂, hu₂⟩).1, (φ₂.vertexEquiv ⟨v₂, hv₂⟩).1) l
    simp only [hasArc_syncInterProd_mk, hu₁, hv₁, true_and,
      (φ₁.vertexEquiv ⟨u₁, hu₁⟩).2, (φ₂.vertexEquiv ⟨v₁, hv₁⟩).2]
    rw [val_vertexEquiv_eq_iff φ₁ hu₁ hu₂, val_vertexEquiv_eq_iff φ₂ hv₁ hv₂,
      φ₁.hasArc_iff (u := ⟨u₁, hu₁⟩) (v := ⟨u₂, hu₂⟩),
      φ₂.hasArc_iff (u := ⟨v₁, hv₁⟩) (v := ⟨v₂, hv₂⟩),
      φ₁.labelSet_eq, φ₂.labelSet_eq]

@[grind =] theorem val_vertexEquiv_syncInterProd {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) (p : (G₁.syncInterProd G₂).vertexSet) :
    ((φ₁.syncInterProd φ₂).vertexEquiv p : β₁ × β₂) =
      ((φ₁.vertexEquiv ⟨p.1.1, p.2.1⟩).1, (φ₂.vertexEquiv ⟨p.1.2, p.2.2⟩).1) := rfl

private lemma mem_vrspReachableSet_map {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) (p : (G₁.syncInterProd G₂).vertexSet)
    (hp : p.1 ∈ G₁.vrspReachableSet G₂) :
    ((φ₁.syncInterProd φ₂).vertexEquiv p).1 ∈ H₁.vrspReachableSet H₂ := by
  rcases hp with ⟨_, s, hs, ⟨w⟩⟩
  have hsB : (H₁.boxProd H₂).IsSource (((φ₁.boxProd φ₂).vertexEquiv ⟨s, hs.mem_vertexSet⟩).1) :=
    ((φ₁.boxProd φ₂).isSource_iff ⟨s, hs.mem_vertexSet⟩).mp hs
  let f : (G₁.syncInterProd G₂).Hom (H₁.syncInterProd H₂) :=
    ⟨(φ₁.syncInterProd φ₂).vertexEquiv, fun ha ↦ (φ₁.syncInterProd φ₂).hasArc_iff.mp ha⟩
  exact ⟨((φ₁.syncInterProd φ₂).vertexEquiv p).2,
    ((φ₁.syncInterProd φ₂).vertexEquiv ⟨s, hs.mem_vertexSet⟩).1, hsB,
    ⟨f.mapDirWalk hs.mem_vertexSet p.2 w⟩⟩

/-- Functoriality of the Boode–Broersma vertex-removing synchronised product `vrsp` under
multigraph isomorphisms. -/
@[expose] def vrsp {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) :
    (G₁.vrsp G₂).Iso (H₁.vrsp H₂) :=
  (φ₁.syncInterProd φ₂).induce <| by
    ext q; simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ mem_vrspReachableSet_map φ₁ φ₂ p hp, fun hq ↦ ?_⟩
    let p := (φ₁.symm.syncInterProd φ₂.symm).vertexEquiv q
    have hpq : (φ₁.syncInterProd φ₂).vertexEquiv p = q := Subtype.ext <| Prod.ext
      (congrArg Subtype.val (φ₁.vertexEquiv.apply_symm_apply ⟨q.1.1, q.2.1⟩))
      (congrArg Subtype.val (φ₂.vertexEquiv.apply_symm_apply ⟨q.1.2, q.2.2⟩))
    exact ⟨p, mem_vrspReachableSet_map φ₁.symm φ₂.symm q hq, hpq⟩

@[simp, grind =] theorem val_vertexEquiv_vrsp {α₁ β₁ α₂ β₂ L : Type*}
    {G₁ : LabeledDigraph α₁ L} {H₁ : LabeledDigraph β₁ L}
    {G₂ : LabeledDigraph α₂ L} {H₂ : LabeledDigraph β₂ L}
    (φ₁ : G₁.Iso H₁) (φ₂ : G₂.Iso H₂) (p : (G₁.vrsp G₂).vertexSet) :
    ((φ₁.vrsp φ₂).vertexEquiv p : β₁ × β₂) =
      ((φ₁.vertexEquiv ⟨p.1.1, p.2.1.1⟩).1, (φ₂.vertexEquiv ⟨p.1.2, p.2.1.2⟩).1) := rfl

end Iso

/-- Canonical isomorphism `((G₁.syncInterProd G₂).induce ζ).Iso (G₁.vrsp G₂)` whenever
`G₁.vrspReachableSet G₂ = ζ`. -/
@[expose] def vrspIsoInduceOfEq {α β L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {ζ : Set (α × β)} (h : G₁.vrspReachableSet G₂ = ζ) :
    ((G₁.syncInterProd G₂).induce ζ).Iso (G₁.vrsp G₂) :=
  Iso.ofEq (by rw [vrsp_def, h])

@[grind =] theorem val_vertexEquiv_vrspIsoInduceOfEq {α β L : Type*}
    {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L} {ζ : Set (α × β)}
    (h : G₁.vrspReachableSet G₂ = ζ) (p : ((G₁.syncInterProd G₂).induce ζ).vertexSet) :
    ((vrspIsoInduceOfEq h).vertexEquiv p : α × β) = p.1 := rfl

end IsoFunctoriality

/-! ### Source-reachability criterion for the VRSP -/

section SourceReachability
variable {α β L : Type*}

/-- One-step backward-justification operator on subsets `U : Set (α × β)`: retains those `p ∈ U`
that are either sources of `G₁.boxProd G₂` or have an incoming arc in `G₁.syncInterProd G₂` from
some `q ∈ U`. -/
@[expose] def vrspKeepOp (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) (U : Set (α × β)) :
    Set (α × β) :=
  {p ∈ U | (G₁.boxProd G₂).IsSource p ∨ ∃ q ∈ U, (G₁.syncInterProd G₂).Adj q p}

theorem vrspKeepOp_def (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) (U : Set (α × β)) :
    vrspKeepOp G₁ G₂ U =
      {p ∈ U | (G₁.boxProd G₂).IsSource p ∨ ∃ q ∈ U, (G₁.syncInterProd G₂).Adj q p} := rfl

@[grind =] theorem mem_vrspKeepOp_iff {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    {U : Set (α × β)} {p : α × β} :
    p ∈ vrspKeepOp G₁ G₂ U ↔
      p ∈ U ∧ ((G₁.boxProd G₂).IsSource p ∨ ∃ q ∈ U, (G₁.syncInterProd G₂).Adj q p) := Iff.rfl

/-- On finite-vertex DAGs `G₁` and `G₂`, any subset `U ⊆ (G₁.syncInterProd G₂).vertexSet` fixed by
`vrspKeepOp G₁ G₂` is contained in `G₁.vrspReachableSet G₂`. -/
theorem subset_vrspReachableSet_of_subset_vrspKeepOp {G₁ : LabeledDigraph α L}
    {G₂ : LabeledDigraph β L} (hfin₁ : G₁.vertexSet.Finite) (hfin₂ : G₂.vertexSet.Finite)
    (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic) {U : Set (α × β)}
    (hsub : U ⊆ (G₁.syncInterProd G₂).vertexSet) (hkeep : U ⊆ vrspKeepOp G₁ G₂ U) :
    U ⊆ G₁.vrspReachableSet G₂ := by
  let M := G₁.syncInterProd G₂; let K := M.induce U
  have hfinK : K.vertexSet.Finite := (hfin₁.prod hfin₂).subset inter_subset_left
  have hacycK : K.IsAcyclic := (hacyc₁.syncInterProd hacyc₂).mono (M.induce_le U)
  intro p hp
  have hpK : p ∈ K.vertexSet := ⟨hsub hp, hp⟩
  rcases hacycK.exists_isSource_dirWalk hfinK hpK with ⟨s, hsK, ⟨w⟩⟩
  have hsB : (G₁.boxProd G₂).IsSource s := (hkeep hsK.mem_vertexSet.2).2.resolve_right
    fun ⟨q, hqU, hadj⟩ ↦ by
      rcases (adj_def M _ _).mp hadj with ⟨l, ha⟩
      exact hsK.not_hasArc q l ⟨ha, hqU, hsK.mem_vertexSet.2⟩
  let f : K.Hom M := ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun ha ↦ ha.1⟩
  exact ⟨hsub hp, s, hsB, ⟨f.mapDirWalk hsK.mem_vertexSet hpK w⟩⟩

private lemma mem_of_dirWalk_of_closed {G : LabeledDigraph α L} {ζ : Set α}
    (hclosed : ∀ ⦃p q⦄, p ∈ ζ → G.Adj p q → q ∈ ζ) {s x : α}
    (w : G.DirWalk s x) (hs : s ∈ ζ) : x ∈ ζ := by
  induction w with | nil _ => exact hs | cons h _ ih => exact ih (hclosed hs h.adj)

/-- Exact source-reachability criterion: on finite-vertex DAGs `G₁` and `G₂`, a subset
`ζ ⊆ (G₁.syncInterProd G₂).vertexSet` equals `G₁.vrspReachableSet G₂` whenever it contains all
sources of `G₁.boxProd G₂`, is forward-closed under adjacency in `G₁.syncInterProd G₂`, and
satisfies `ζ ⊆ vrspKeepOp G₁ G₂ ζ`. -/
theorem vrspReachableSet_eq_of_source_closed {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (hfin₁ : G₁.vertexSet.Finite) (hfin₂ : G₂.vertexSet.Finite)
    (hacyc₁ : G₁.IsAcyclic) (hacyc₂ : G₂.IsAcyclic) {ζ : Set (α × β)}
    (hsub : ζ ⊆ (G₁.syncInterProd G₂).vertexSet)
    (hsrc : ∀ s, (G₁.boxProd G₂).IsSource s → s ∈ ζ)
    (hclosed : ∀ ⦃p q⦄, p ∈ ζ → (G₁.syncInterProd G₂).Adj p q → q ∈ ζ)
    (hkeep : ζ ⊆ vrspKeepOp G₁ G₂ ζ) :
    G₁.vrspReachableSet G₂ = ζ := by
  refine Subset.antisymm (fun x ⟨_, s, hs, ⟨w⟩⟩ ↦ mem_of_dirWalk_of_closed hclosed w (hsrc s hs))
    (subset_vrspReachableSet_of_subset_vrspKeepOp hfin₁ hfin₂ hacyc₁ hacyc₂ hsub hkeep)

end SourceReachability

/-! ### Indexed partition quotients and sequential contraction bridges -/

section PartitionQuotient
variable {α I I₁ I₂ L : Type*}

/-- Indexed partition quotient `G.quotientByPartition B` on index type `I`, with active blocks
`{i : I | (B i ∩ G.vertexSet).Nonempty}` and inter-block arcs between distinct indices `i ≠ j`. -/
@[expose] def quotientByPartition (G : LabeledDigraph α L) (B : I → Set α) :
    LabeledDigraph I L where
  vertexSet := {i : I | (B i ∩ G.vertexSet).Nonempty}
  arcSet := {e | e.1 ≠ e.2.1 ∧ ∃ u ∈ B e.1, ∃ v ∈ B e.2.1, G.HasArc u v e.2.2}
  tail_mem_of_hasArc _ _ _ h :=
    let ⟨_, u, hu, _, _, ha⟩ := h; ⟨u, hu, G.tail_mem_of_hasArc ha⟩
  head_mem_of_hasArc _ _ _ h :=
    let ⟨_, _, _, v, hv, ha⟩ := h; ⟨v, hv, G.head_mem_of_hasArc ha⟩

theorem quotientByPartition_def (G : LabeledDigraph α L) (B : I → Set α) :
    G.quotientByPartition B =
      ⟨{i : I | (B i ∩ G.vertexSet).Nonempty},
        {e | e.1 ≠ e.2.1 ∧ ∃ u ∈ B e.1, ∃ v ∈ B e.2.1, G.HasArc u v e.2.2},
        fun _ _ _ h ↦ let ⟨_, u, hu, _, _, ha⟩ := h; ⟨u, hu, G.tail_mem_of_hasArc ha⟩,
        fun _ _ _ h ↦ let ⟨_, _, _, v, hv, ha⟩ := h; ⟨v, hv, G.head_mem_of_hasArc ha⟩⟩ := rfl

@[simp, grind =] theorem vertexSet_quotientByPartition (G : LabeledDigraph α L) (B : I → Set α) :
    (G.quotientByPartition B).vertexSet = {i : I | (B i ∩ G.vertexSet).Nonempty} := rfl

@[simp, grind =] theorem hasArc_quotientByPartition (G : LabeledDigraph α L) (B : I → Set α)
    (i j : I) (l : L) :
    (G.quotientByPartition B).HasArc i j l ↔
      i ≠ j ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.HasArc u v l := Iff.rfl

@[simp, grind =] theorem adj_quotientByPartition (G : LabeledDigraph α L) (B : I → Set α)
    (i j : I) :
    (G.quotientByPartition B).Adj i j ↔ i ≠ j ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
  simp only [adj_def, hasArc_quotientByPartition]
  exact ⟨fun ⟨l, hne, u, hu, v, hv, ha⟩ ↦ ⟨hne, u, hu, v, hv, l, ha⟩,
    fun ⟨hne, u, hu, v, hv, l, ha⟩ ↦ ⟨l, hne, u, hu, v, hv, ha⟩⟩

/-- Every indexed partition quotient is unconditionally loopless. -/
theorem isLoopless_quotientByPartition (G : LabeledDigraph α L) (B : I → Set α) :
    (G.quotientByPartition B).IsLoopless := (isLoopless_def _).mpr fun _ _ h ↦ h.1 rfl

/-- Taking a partition quotient preserves `AllLabelsEqual`. -/
theorem AllLabelsEqual.quotientByPartition {G : LabeledDigraph α L} (hG : G.AllLabelsEqual)
    (B : I → Set α) : (G.quotientByPartition B).AllLabelsEqual := by
  rw [allLabelsEqual_iff]
  rintro _ _ l₁ _ _ l₂ ⟨_, _, _, _, _, ha₁⟩ ⟨_, _, _, _, _, ha₂⟩
  exact (allLabelsEqual_iff G).mp hG ha₁ ha₂

theorem labelSet_quotientByPartition_subset (G : LabeledDigraph α L) (B : I → Set α) :
    (G.quotientByPartition B).labelSet ⊆ G.labelSet :=
  fun _ ⟨_, _, _, u, _, v, _, ha⟩ ↦ ⟨u, v, ha⟩

/-- When `B` covers `G.vertexSet` and no arc of `G` has both endpoints in the same block `B i`,
`G.quotientByPartition B` has the exact same active label set as `G`. -/
theorem labelSet_quotientByPartition_eq {G : LabeledDigraph α L} {B : I → Set α}
    (hCov : G.vertexSet ⊆ ⋃ i, B i)
    (hNoIntra : ∀ i ⦃u v⦄, u ∈ B i → v ∈ B i → ∀ l, ¬ G.HasArc u v l) :
    (G.quotientByPartition B).labelSet = G.labelSet := by
  refine Subset.antisymm (labelSet_quotientByPartition_subset G B) fun l ⟨u, v, ha⟩ ↦ ?_
  rcases mem_iUnion.mp (hCov (G.tail_mem_of_hasArc ha)) with ⟨i, hu⟩
  rcases mem_iUnion.mp (hCov (G.head_mem_of_hasArc ha)) with ⟨j, hv⟩
  exact ⟨i, j, fun (h : i = j) ↦ hNoIntra i hu (h ▸ hv) l ha, u, hu, v, hv, ha⟩

/-- Canonical isomorphism `(G.contractSeq X).Iso (G.quotientByPartition X)` for a pairwise disjoint
covering family `X : Fin m → Set α` of nonempty blocks, sending `⟨Sum.inr k, _⟩` to
`⟨k, hne k⟩`. -/
@[expose] def contractSeqIsoPartition {G : LabeledDigraph α L} {m : ℕ} {X : Fin m → Set α}
    (hDisj : Pairwise (Disjoint on X)) (hne : ∀ k, (X k ∩ G.vertexSet).Nonempty)
    (hCov : G.vertexSet ⊆ ⋃ k, X k) :
    (G.contractSeq X).Iso (G.quotientByPartition X) where
  vertexEquiv :=
    { toFun := fun
        | ⟨Sum.inr k, _⟩ => ⟨k, hne k⟩
        | ⟨Sum.inl _, hz⟩ => False.elim <|
            let ⟨_, h⟩ := (vertexSet_contractSeq_of_subset_iUnion hCov ▸ hz : _ ∈ range Sum.inr)
            Sum.inr_ne_inl h
      invFun := fun k ↦ ⟨Sum.inr k.1, vertexSet_contractSeq_of_subset_iUnion hCov ▸ ⟨k.1, rfl⟩⟩
      left_inv := fun
        | ⟨Sum.inr _, _⟩ => rfl
        | ⟨Sum.inl _, hz⟩ => False.elim <|
            let ⟨_, h⟩ := (vertexSet_contractSeq_of_subset_iUnion hCov ▸ hz : _ ∈ range Sum.inr)
            Sum.inr_ne_inl h
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  hasArc_iff {z₁ z₂ l} := by
    rcases z₁ with ⟨_ | j₁, hz₁⟩
    · exact False.elim <|
        let ⟨_, h⟩ := (vertexSet_contractSeq_of_subset_iUnion hCov ▸ hz₁ : _ ∈ range Sum.inr)
        Sum.inr_ne_inl h
    · rcases z₂ with ⟨_ | j₂, hz₂⟩
      · exact False.elim <|
          let ⟨_, h⟩ := (vertexSet_contractSeq_of_subset_iUnion hCov ▸ hz₂ : _ ∈ range Sum.inr)
          Sum.inr_ne_inl h
      · exact (hasArc_contractSeq_inr_iff hDisj j₁ j₂ l).trans
          (hasArc_quotientByPartition G X j₁ j₂ l).symm

@[grind =] theorem val_vertexEquiv_contractSeqIsoPartition {G : LabeledDigraph α L}
    {m : ℕ} {X : Fin m → Set α} (hDisj : Pairwise (Disjoint on X))
    (hne : ∀ k, (X k ∩ G.vertexSet).Nonempty) (hCov : G.vertexSet ⊆ ⋃ k, X k)
    (k : Fin m) (hk : Sum.inr k ∈ (G.contractSeq X).vertexSet) :
    ((contractSeqIsoPartition hDisj hne hCov).vertexEquiv ⟨Sum.inr k, hk⟩ : Fin m) = k := rfl

/-- When `G` is loopless and `B : I → Set α` partitions `G.vertexSet` into subsingleton blocks,
`G.quotientByPartition B` is canonically isomorphic to `G`. -/
@[expose] noncomputable def quotientByPartitionIsoSelfOfSubsingleton {G : LabeledDigraph α L}
    {B : I → Set α} (hLoop : G.IsLoopless) (hDisj : Pairwise (Disjoint on B))
    (hCov : G.vertexSet ⊆ ⋃ i, B i) (hSub : ∀ i, (B i ∩ G.vertexSet).Subsingleton) :
    (G.quotientByPartition B).Iso G where
  vertexEquiv :=
    { toFun := fun i ↦ ⟨Classical.choose i.2, (Classical.choose_spec i.2).2⟩
      invFun := fun u ↦
        have hex : ∃ i, u.1 ∈ B i := mem_iUnion.mp (hCov u.2)
        ⟨Classical.choose hex, ⟨u.1, Classical.choose_spec hex, u.2⟩⟩
      left_inv := fun i ↦ Subtype.ext <| by
        have huB : Classical.choose i.2 ∈ B i.1 := (Classical.choose_spec i.2).1
        have hjB : Classical.choose i.2 ∈
            B (Classical.choose (mem_iUnion.mp (hCov (Classical.choose_spec i.2).2))) :=
          Classical.choose_spec (mem_iUnion.mp (hCov (Classical.choose_spec i.2).2))
        by_contra hne; exact (hDisj hne).notMem_of_mem_left hjB huB
      right_inv := fun u ↦ Subtype.ext <| by
        have hex : ∃ i, u.1 ∈ B i := mem_iUnion.mp (hCov u.2)
        have hne : (B (Classical.choose hex) ∩ G.vertexSet).Nonempty :=
          ⟨u.1, Classical.choose_spec hex, u.2⟩
        exact hSub (Classical.choose hex) (Classical.choose_spec hne) ⟨Classical.choose_spec hex,
          u.2⟩ }
  hasArc_iff {i j l} := by
    let u := Classical.choose i.2; let v := Classical.choose j.2
    have huB : u ∈ B i.1 := (Classical.choose_spec i.2).1
    have hvB : v ∈ B j.1 := (Classical.choose_spec j.2).1
    change (G.quotientByPartition B).HasArc i.1 j.1 l ↔ G.HasArc u v l
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨_, u', hu', v', hv', ha⟩
      have hu_eq : u' = u :=
        hSub i.1 ⟨hu', G.tail_mem_of_hasArc ha⟩ (Classical.choose_spec i.2)
      have hv_eq : v' = v :=
        hSub j.1 ⟨hv', G.head_mem_of_hasArc ha⟩ (Classical.choose_spec j.2)
      rw [hu_eq, hv_eq] at ha; exact ha
    · refine ⟨fun (hij : i.1 = j.1) ↦ ?_, u, huB, v, hvB, ha⟩
      have huv : u = v :=
        hSub i.1 (Classical.choose_spec i.2) ⟨hij ▸ hvB, (Classical.choose_spec j.2).2⟩
      rw [← huv] at ha; exact (isLoopless_def _).mp hLoop u l ha

/-- When `G` is loopless and `X : Fin m → Set α` partitions `G.vertexSet` into singleton blocks,
`G.contractSeq X` is canonically isomorphic to `G`. -/
@[expose] noncomputable def contractSeqIsoSelfOfSubsingleton {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hLoop : G.IsLoopless) (hDisj : Pairwise (Disjoint on X))
    (hne : ∀ k, (X k ∩ G.vertexSet).Nonempty) (hCov : G.vertexSet ⊆ ⋃ k, X k)
    (hSub : ∀ k, (X k ∩ G.vertexSet).Subsingleton) :
    (G.contractSeq X).Iso G :=
  (contractSeqIsoPartition hDisj hne hCov).trans
    (quotientByPartitionIsoSelfOfSubsingleton hLoop hDisj hCov hSub)

theorem val_vertexEquiv_contractSeqIsoSelfOfSubsingleton {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hLoop : G.IsLoopless) (hDisj : Pairwise (Disjoint on X))
    (hne : ∀ k, (X k ∩ G.vertexSet).Nonempty) (hCov : G.vertexSet ⊆ ⋃ k, X k)
    (hSub : ∀ k, (X k ∩ G.vertexSet).Subsingleton)
    {k : Fin m} (hk : Sum.inr k ∈ (G.contractSeq X).vertexSet) {u : α}
    (hu : u ∈ X k ∩ G.vertexSet) :
    ((contractSeqIsoSelfOfSubsingleton hLoop hDisj hne hCov hSub).vertexEquiv ⟨Sum.inr k, hk⟩ : α) =
      u :=
  hSub k (Classical.choose_spec (hne k)) hu

theorem val_vertexEquiv_symm_contractSeqIsoSelfOfSubsingleton {G : LabeledDigraph α L} {m : ℕ}
    {X : Fin m → Set α} (hLoop : G.IsLoopless) (hDisj : Pairwise (Disjoint on X))
    (hne : ∀ k, (X k ∩ G.vertexSet).Nonempty) (hCov : G.vertexSet ⊆ ⋃ k, X k)
    (hSub : ∀ k, (X k ∩ G.vertexSet).Subsingleton)
    {u : α} (hu : u ∈ G.vertexSet) {k : Fin m} (huk : u ∈ X k) :
    ((contractSeqIsoSelfOfSubsingleton hLoop hDisj hne hCov hSub).symm.vertexEquiv ⟨u, hu⟩ :
      α ⊕ Fin m) = Sum.inr k := by
  let φ := contractSeqIsoSelfOfSubsingleton hLoop hDisj hne hCov hSub
  have hinv := congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨u, hu⟩)
  rcases h : φ.symm.vertexEquiv ⟨u, hu⟩ with ⟨_ | j, hj⟩
  · exact False.elim <|
      let ⟨_, h'⟩ := (vertexSet_contractSeq_of_subset_iUnion hCov ▸ hj : _ ∈ range Sum.inr)
      Sum.inr_ne_inl h'
  · have hxj : (φ.vertexEquiv ⟨Sum.inr j, hj⟩).1 ∈ X j := (Classical.choose_spec (hne j)).1
    have hinv' : (φ.vertexEquiv ⟨Sum.inr j, hj⟩).1 = u := by
      simpa only [← Iso.vertexEquiv_symm, h] using hinv
    rw [hinv'] at hxj
    by_contra hne_jk
    exact (hDisj (fun h' ↦ hne_jk (congrArg Sum.inr h'))).notMem_of_mem_left hxj huk

private lemma finOneElim_injective (α : Type*) :
    Injective (Sum.elim Sum.inl fun _ : Fin 1 ↦ (Sum.inr () : α ⊕ Unit)) := by
  rintro (u | k) (v | k') h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Subsingleton.elim k k')

private lemma mapVertices_contractSeq_finOne (G : LabeledDigraph α L) (S : Set α) :
    (G.contractSeq (fun _ : Fin 1 ↦ S)).mapVertices
        (Sum.elim Sum.inl fun _ : Fin 1 ↦ (Sum.inr () : α ⊕ Unit)) =
      G.contract S := by
  rw [contractSeq_def, contractSeqAux_succ, contractSeqAux_zero,
    mapVertices_contractInto_of_injective (finOneElim_injective α),
    mapVertices_comp, image_image, contract_def]
  rfl

/-- Canonical isomorphism `(G.contractSeq (fun _ : Fin 1 ↦ S)).Iso (G.contract S)` between a
one-step sequential contraction and canonical single-subset contraction. -/
@[expose] def contractSeqIsoContract (G : LabeledDigraph α L) (S : Set α) :
    (G.contractSeq (fun _ : Fin 1 ↦ S)).Iso (G.contract S) where
  vertexEquiv :=
    { toFun := fun
        | ⟨Sum.inl u, hu⟩ => ⟨Sum.inl u, by
            rw [vertexSet_contractSeq, iUnion_const] at hu; rw [vertexSet_contract]
            rcases hu.resolve_right (fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h) with ⟨x, hx, hxu⟩
            exact Or.inl ⟨x, hx, congrArg Sum.inl (Sum.inl.inj hxu)⟩⟩
        | ⟨Sum.inr _, _⟩ => ⟨Sum.inr (), by rw [vertexSet_contract]; exact Or.inr rfl⟩
      invFun := fun
        | ⟨Sum.inl u, hu⟩ => ⟨Sum.inl u, by
            rw [vertexSet_contract] at hu; rw [vertexSet_contractSeq, iUnion_const]
            rcases hu.resolve_right (fun h ↦ Sum.inl_ne_inr (mem_singleton_iff.mp h)) with
              ⟨x, hx, hxu⟩
            exact Or.inl ⟨x, hx, congrArg Sum.inl (Sum.inl.inj hxu)⟩⟩
        | ⟨Sum.inr (), _⟩ => ⟨Sum.inr 0, by rw [vertexSet_contractSeq]; exact Or.inr ⟨0, rfl⟩⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr k, _⟩ => Subtype.ext (congrArg Sum.inr (Subsingleton.elim 0 k))
      right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr (), _⟩ => rfl }
  hasArc_iff {z₁ z₂ l} := by
    rcases z₁ with ⟨u₁ | k₁, hz₁⟩ <;> rcases z₂ with ⟨u₂ | k₂, hz₂⟩ <;>
      simp only [Equiv.coe_fn_mk, ← mapVertices_contractSeq_finOne G S] <;>
      exact (hasArc_mapVertices_of_injective (finOneElim_injective α)
        (G.contractSeq (fun _ : Fin 1 ↦ S)) _ _ l).symm

@[simp, grind =] theorem val_vertexEquiv_contractSeqIsoContract_inl (G : LabeledDigraph α L)
    (S : Set α) {u : α} (hu : Sum.inl u ∈ (G.contractSeq (fun _ : Fin 1 ↦ S)).vertexSet) :
    ((G.contractSeqIsoContract S).vertexEquiv ⟨Sum.inl u, hu⟩ : α ⊕ Unit) = Sum.inl u := rfl

@[simp, grind =] theorem val_vertexEquiv_contractSeqIsoContract_inr (G : LabeledDigraph α L)
    (S : Set α) (k : Fin 1) (hk : Sum.inr k ∈ (G.contractSeq (fun _ : Fin 1 ↦ S)).vertexSet) :
    ((G.contractSeqIsoContract S).vertexEquiv ⟨Sum.inr k, hk⟩ : α ⊕ Unit) = Sum.inr () := rfl

/-- Canonical isomorphism `(G.quotientByPartition (B ∘ e)).Iso (G.quotientByPartition B)` under an
equivalence `e : I₁ ≃ I₂` of block index types. -/
@[expose] def quotientByPartitionEquivIso (G : LabeledDigraph α L) (B : I₂ → Set α) (e : I₁ ≃ I₂) :
    (G.quotientByPartition (B ∘ e)).Iso (G.quotientByPartition B) where
  vertexEquiv :=
    { toFun := fun i ↦ ⟨e i.1, i.2⟩
      invFun := fun i ↦ ⟨e.symm i.1, by
        simp only [vertexSet_quotientByPartition, mem_ofPred_eq, comp_apply, e.apply_symm_apply]
        exact i.2⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1) }
  hasArc_iff {i j l} := by
    simp only [Equiv.coe_fn_mk, hasArc_quotientByPartition, comp_apply, e.injective.ne_iff]

@[grind =] theorem val_vertexEquiv_quotientByPartitionEquivIso (G : LabeledDigraph α L)
    (B : I₂ → Set α) (e : I₁ ≃ I₂) (i : (G.quotientByPartition (B ∘ e)).vertexSet) :
    ((G.quotientByPartitionEquivIso B e).vertexEquiv i : I₂) = e i.1 := rfl

private def finAppendInv (α : Type*) (m₁ m₂ : ℕ) : (α ⊕ Fin m₁) ⊕ Fin m₂ → α ⊕ Fin (m₁ + m₂)
  | Sum.inl (Sum.inl u) => Sum.inl u
  | Sum.inl (Sum.inr i) => Sum.inr (Fin.castAdd m₂ i)
  | Sum.inr j => Sum.inr (Fin.natAdd m₁ j)

private lemma finAppendInv_injective (α : Type*) (m₁ m₂ : ℕ) :
    Injective (finAppendInv α m₁ m₂) := by
  rintro ((u | i) | j) ((v | i') | j') h <;>
    simp only [finAppendInv, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact congrArg (Sum.inl ∘ Sum.inl) h
  · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (@congrArg (Fin (m₁ + m₂)) ℕ _ _ Fin.val h))
  · have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  · have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

private lemma contractSeqAux_mapVertices_castAdd (G : LabeledDigraph α L) {m₁ m₂ : ℕ}
    (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α) (k : ℕ) (hk : k ≤ m₁) :
    (contractSeqAux G X₁ k hk).mapVertices (fun z ↦ finAppendInv α m₁ m₂ (Sum.inl z)) =
      contractSeqAux G (Fin.append X₁ X₂) k (hk.trans (Nat.le_add_right m₁ m₂)) := by
  let ι : α ⊕ Fin m₁ → α ⊕ Fin (m₁ + m₂) := fun z ↦ finAppendInv α m₁ m₂ (Sum.inl z)
  have hinj : Injective ι := (finAppendInv_injective α m₁ m₂).comp Sum.inl_injective
  induction k with
  | zero => rw [contractSeqAux_zero, contractSeqAux_zero, mapVertices_comp]; rfl
  | succ k ih =>
    have hk' : k ≤ m₁ := Nat.le_of_succ_le hk
    rw [contractSeqAux_succ, contractSeqAux_succ,
      mapVertices_contractInto_of_injective hinj, ih hk', image_image]
    have hidx : (⟨k, hk.trans (Nat.le_add_right m₁ m₂)⟩ : Fin (m₁ + m₂)) =
        Fin.castAdd m₂ ⟨k, hk⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left]; rfl

private lemma contractSeqAux_mapVertices_natAdd (G : LabeledDigraph α L) {m₁ m₂ : ℕ}
    (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α) (r : ℕ) (hr : r ≤ m₂) :
    (contractSeqAux (G.contractSeq X₁) (fun j ↦ Sum.inl '' X₂ j) r hr).mapVertices
        (finAppendInv α m₁ m₂) =
      contractSeqAux G (Fin.append X₁ X₂) (m₁ + r) (Nat.add_le_add_left hr m₁) := by
  induction r with
  | zero =>
    rw [contractSeqAux_zero, mapVertices_comp]
    exact contractSeqAux_mapVertices_castAdd G X₁ X₂ m₁ le_rfl
  | succ r ih =>
    have hr' : r ≤ m₂ := Nat.le_of_succ_le hr
    simp only [← Nat.add_assoc, contractSeqAux_succ,
      mapVertices_contractInto_of_injective (finAppendInv_injective α m₁ m₂), ih hr',
      image_image]
    have hidx : (⟨m₁ + r, Nat.add_le_add_left hr m₁⟩ : Fin (m₁ + m₂)) =
        Fin.natAdd m₁ ⟨r, hr⟩ := Fin.ext rfl
    rw [hidx, Fin.append_right]; rfl

/-- Canonical isomorphism `(G.contractSeq (Fin.append X₁ X₂)).Iso ((G.contractSeq X₁).contractSeq
(fun j ↦ Sum.inl '' X₂ j))` decomposing concatenated sequential contractions into two stages. -/
@[expose] def contractSeqFinAppendIso (G : LabeledDigraph α L) {m₁ m₂ : ℕ}
    (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α) :
    (G.contractSeq (Fin.append X₁ X₂)).Iso
      ((G.contractSeq X₁).contractSeq (fun j ↦ Sum.inl '' X₂ j)) where
  vertexEquiv :=
    { toFun := fun
        | ⟨Sum.inl u, hu⟩ => ⟨Sum.inl (Sum.inl u), by
            have hu' : Sum.inl u ∈ Sum.inl '' (G.vertexSet \ ⋃ k, Fin.append X₁ X₂ k) ∪
                range (Sum.inr : Fin (m₁ + m₂) → α ⊕ Fin (m₁ + m₂)) :=
              vertexSet_contractSeq G (Fin.append X₁ X₂) ▸ hu
            rcases hu'.resolve_right (fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h) with ⟨x, ⟨hxG, hxU⟩, hxu⟩
            obtain rfl := Sum.inl.inj hxu
            rw [vertexSet_contractSeq]
            refine Or.inl ⟨Sum.inl x, ⟨?_, fun hx₂ ↦ hxU ?_⟩, rfl⟩
            · rw [vertexSet_contractSeq]
              refine Or.inl ⟨x, ⟨hxG, fun hx₁ ↦ hxU ?_⟩, rfl⟩
              rcases mem_iUnion.mp hx₁ with ⟨i, hxi⟩
              exact mem_iUnion.mpr ⟨Fin.castAdd m₂ i, by simpa only [Fin.append_left] using hxi⟩
            · rcases mem_iUnion.mp hx₂ with ⟨j, y, hyj, hyx⟩
              obtain rfl := Sum.inl.inj hyx
              exact mem_iUnion.mpr ⟨Fin.natAdd m₁ j, by simpa only [Fin.append_right] using hyj⟩⟩
        | ⟨Sum.inr k, _⟩ =>
            ⟨Fin.addCases (motive := fun _ ↦ (α ⊕ Fin m₁) ⊕ Fin m₂)
                (fun i ↦ Sum.inl (Sum.inr i)) Sum.inr k, by
              refine Fin.addCases (motive := fun k ↦
                Fin.addCases (motive := fun _ ↦ (α ⊕ Fin m₁) ⊕ Fin m₂)
                  (fun i ↦ Sum.inl (Sum.inr i)) Sum.inr k ∈
                  ((G.contractSeq X₁).contractSeq (fun j ↦ Sum.inl '' X₂ j)).vertexSet)
                (fun i ↦ ?_) (fun j ↦ ?_) k
              · simp only [Fin.addCases_left, vertexSet_contractSeq]
                exact Or.inl ⟨Sum.inr i, ⟨Or.inr ⟨i, rfl⟩,
                  fun hx ↦ by rcases mem_iUnion.mp hx with ⟨_, _, _, h⟩; exact Sum.inl_ne_inr h⟩,
                    rfl⟩
              · simp only [Fin.addCases_right, vertexSet_contractSeq]
                exact Or.inr ⟨j, rfl⟩⟩
      invFun := fun
        | ⟨Sum.inl (Sum.inl u), hw⟩ => ⟨Sum.inl u, by
            have hw' : Sum.inl (Sum.inl u) ∈
                Sum.inl '' ((G.contractSeq X₁).vertexSet \ ⋃ j, Sum.inl '' X₂ j) ∪
                  range (Sum.inr : Fin m₂ → (α ⊕ Fin m₁) ⊕ Fin m₂) :=
              vertexSet_contractSeq (G.contractSeq X₁) (fun j ↦ Sum.inl '' X₂ j) ▸ hw
            rcases hw'.resolve_right (fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h) with ⟨z, ⟨hz₁, hz₂⟩, hzu⟩
            obtain rfl := Sum.inl.inj hzu
            have hz₁' : Sum.inl u ∈ Sum.inl '' (G.vertexSet \ ⋃ i, X₁ i) ∪
                range (Sum.inr : Fin m₁ → α ⊕ Fin m₁) :=
              vertexSet_contractSeq G X₁ ▸ hz₁
            rcases hz₁'.resolve_right (fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h) with ⟨x, ⟨hxG, hx₁⟩, hxu⟩
            obtain rfl := Sum.inl.inj hxu
            rw [vertexSet_contractSeq]
            refine Or.inl ⟨x, ⟨hxG, fun hxU ↦ ?_⟩, rfl⟩
            rcases mem_iUnion.mp hxU with ⟨k, hxk⟩
            refine Fin.addCases (motive := fun k ↦ x ∈ Fin.append X₁ X₂ k → False)
              (fun i hxi ↦ hx₁ (mem_iUnion.mpr ⟨i, by simpa only [Fin.append_left] using hxi⟩))
              (fun j hxj ↦ hz₂ (mem_iUnion.mpr ⟨j, x, by simpa only [Fin.append_right] using hxj,
                rfl⟩))
              k hxk⟩
        | ⟨Sum.inl (Sum.inr i), _⟩ =>
            ⟨Sum.inr (Fin.castAdd m₂ i), by rw [vertexSet_contractSeq]; exact Or.inr ⟨_, rfl⟩⟩
        | ⟨Sum.inr j, _⟩ =>
            ⟨Sum.inr (Fin.natAdd m₁ j), by rw [vertexSet_contractSeq]; exact Or.inr ⟨_, rfl⟩⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr k, hk⟩ => by
            dsimp only; revert hk
            refine Fin.addCases (fun i _ ↦ ?_) (fun j _ ↦ ?_) k
            · simp only [Fin.addCases_left]
            · simp only [Fin.addCases_right]
      right_inv := fun
        | ⟨Sum.inl (Sum.inl _), _⟩ => rfl
        | ⟨Sum.inl (Sum.inr i),
          _⟩ => by dsimp only; exact Subtype.ext (by simp only [Fin.addCases_left])
        | ⟨Sum.inr j, _⟩ => by dsimp only; exact Subtype.ext (by simp only [Fin.addCases_right]) }
  hasArc_iff {z₁ z₂ l} := by
    let f : α ⊕ Fin (m₁ + m₂) → (α ⊕ Fin m₁) ⊕ Fin m₂ :=
      Sum.elim (fun u ↦ Sum.inl (Sum.inl u))
        (Fin.addCases (fun i ↦ Sum.inl (Sum.inr i)) Sum.inr)
    have hinv : ∀ z, finAppendInv α m₁ m₂ (f z) = z
      | Sum.inl _ => rfl
      | Sum.inr k => Fin.addCases (fun i ↦ by simp [f, finAppendInv])
          (fun j ↦ by simp [f, finAppendInv]) k
    rcases z₁ with ⟨u₁ | k₁, _⟩ <;> rcases z₂ with ⟨u₂ | k₂, _⟩ <;>
    · simp only [Equiv.coe_fn_mk]
      conv_lhs => rw [contractSeq_def, ← contractSeqAux_mapVertices_natAdd G X₁ X₂ m₂ le_rfl]
      first
      | (rw [← hinv (Sum.inl u₁), ← hinv (Sum.inl u₂),
          hasArc_mapVertices_of_injective (finAppendInv_injective α m₁ m₂)]; rfl)
      | (rw [← hinv (Sum.inl u₁), ← hinv (Sum.inr k₂),
          hasArc_mapVertices_of_injective (finAppendInv_injective α m₁ m₂)]; rfl)
      | (rw [← hinv (Sum.inr k₁), ← hinv (Sum.inl u₂),
          hasArc_mapVertices_of_injective (finAppendInv_injective α m₁ m₂)]; rfl)
      | (rw [← hinv (Sum.inr k₁), ← hinv (Sum.inr k₂),
          hasArc_mapVertices_of_injective (finAppendInv_injective α m₁ m₂)]; rfl)

@[simp, grind =] theorem val_vertexEquiv_contractSeqFinAppendIso_inl (G : LabeledDigraph α L)
    {m₁ m₂ : ℕ} (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α) {u : α}
    (hu : Sum.inl u ∈ (G.contractSeq (Fin.append X₁ X₂)).vertexSet) :
    ((G.contractSeqFinAppendIso X₁ X₂).vertexEquiv ⟨Sum.inl u, hu⟩ : (α ⊕ Fin m₁) ⊕ Fin m₂) =
      Sum.inl (Sum.inl u) := rfl

@[simp, grind =] theorem val_vertexEquiv_contractSeqFinAppendIso_inr_castAdd
    (G : LabeledDigraph α L) {m₁ m₂ : ℕ} (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α)
    (i : Fin m₁) (hi : Sum.inr (Fin.castAdd m₂ i) ∈ (G.contractSeq (Fin.append X₁ X₂)).vertexSet) :
    ((G.contractSeqFinAppendIso X₁ X₂).vertexEquiv ⟨Sum.inr (Fin.castAdd m₂ i), hi⟩ :
      (α ⊕ Fin m₁) ⊕ Fin m₂) = Sum.inl (Sum.inr i) := by
  simp only [contractSeqFinAppendIso, Equiv.coe_fn_mk, Fin.addCases_left]

@[simp, grind =] theorem val_vertexEquiv_contractSeqFinAppendIso_inr_natAdd
    (G : LabeledDigraph α L) {m₁ m₂ : ℕ} (X₁ : Fin m₁ → Set α) (X₂ : Fin m₂ → Set α)
    (j : Fin m₂) (hj : Sum.inr (Fin.natAdd m₁ j) ∈ (G.contractSeq (Fin.append X₁ X₂)).vertexSet) :
    ((G.contractSeqFinAppendIso X₁ X₂).vertexEquiv ⟨Sum.inr (Fin.natAdd m₁ j), hj⟩ :
      (α ⊕ Fin m₁) ⊕ Fin m₂) = Sum.inr j := by
  simp only [contractSeqFinAppendIso, Equiv.coe_fn_mk, Fin.addCases_right]

end PartitionQuotient

end PaperLib.Digraph.LabeledDigraph
