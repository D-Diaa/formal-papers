module

public import PaperLib.Combinatorics.SimpleGraph.ConfigurationSpace.Basic
public import PaperLib.Combinatorics.SimpleGraph.IndependentSetRegularity
public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bipartite Configuration Space

Formalizes the bipartite configuration space `SimpleGraph.bipartiteConfigSpace` of degree
sequences `d : V → ℕ` and `d' : V' → ℕ` as the line graph of
`completeBipartiteGraph (Stub d) (Stub d')`, together with bridges to
`SimpleGraph.HasRegularIndepSets`, `SimpleGraph.indepSetNeighborCount`, and
`SimpleGraph.IsTwoUniform`:

1. **Product geometry and matchings**: canonical vertex equivalence `Stub d × Stub d'`,
   adjacency characterization, vertex count `degreeSequenceSum d * degreeSequenceSum d'`,
   non-edgelessness criterion, and matching equivalences.
2. **Independence number and regularity**: independence number
   `min (degreeSequenceSum d) (degreeSequenceSum d')`, maximal-equals-maximum property,
   independent-set neighborhood cardinalities, `HasRegularIndepSets` and
   `indepSetNeighborCount`, degree-`2` incidence into maximum independent sets and
   `IsTwoUniform` criterion for balanced degree sums, and `2` common neighbors for distinct
   non-adjacent pairs.
-/

public section

namespace SimpleGraph

open ProbabilityTheory.ConfigurationModel

section BipartiteConfigSpace

variable {V V' : Type*}

/-- Bipartite configuration space `G_{d, d'}`: line graph of `completeBipartiteGraph`. -/
def bipartiteConfigSpace (d : V → ℕ) (d' : V' → ℕ) :
    SimpleGraph ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) :=
  (completeBipartiteGraph (Stub d) (Stub d')).lineGraph

theorem bipartiteConfigSpace_def (d : V → ℕ) (d' : V' → ℕ) :
    bipartiteConfigSpace d d' =
      (completeBipartiteGraph (Stub d) (Stub d')).lineGraph := by
  rw [bipartiteConfigSpace]

private lemma mk_cb_edgeSet {d : V → ℕ} {d' : V' → ℕ} (x : Stub d) (y : Stub d') :
    s(.inl x, .inr y) ∈ (completeBipartiteGraph (Stub d) (Stub d')).edgeSet :=
  (completeBipartiteGraph _ _).mem_edgeSet.mpr
    ((completeBipartiteGraph_adj _ _ _ _).mpr (Or.inl ⟨Sum.isLeft_inl, Sum.isRight_inr⟩))

/-- Canonical equivalence between vertices of `bipartiteConfigSpace d d'` and `Stub d × Stub d'`. -/
def bipartiteConfigSpaceVertexEquiv (d : V → ℕ) (d' : V' → ℕ) :
    ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) ≃ Stub d × Stub d' where
  toFun e := e.1.fromRelNdrec e.2 (sym := (completeBipartiteGraph (Stub d) (Stub d')).symm)
    (fun u v h ↦ match u, v, h with
      | .inl x, .inr y, _ => (x, y)
      | .inr y, .inl x, _ => (x, y)
      | .inl _, .inl _, h => False.elim (by simp at h)
      | .inr _, .inr _, h => False.elim (by simp at h))
    (fun u v h ↦ by cases u <;> cases v <;> simp_all)
  invFun p := ⟨s(.inl p.1, .inr p.2), mk_cb_edgeSet p.1 p.2⟩
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    cases u <;> cases v <;> [simp at he; rfl; exact Subtype.ext Sym2.eq_swap; simp at he]
  right_inv _ := rfl

theorem bipartiteConfigSpaceVertexEquiv_def (d : V → ℕ) (d' : V' → ℕ) (p : Stub d × Stub d') :
    ((bipartiteConfigSpaceVertexEquiv d d').symm p).1 = s(.inl p.1, .inr p.2) := by
  rw [bipartiteConfigSpaceVertexEquiv]
  rfl

@[simp, grind =]
theorem bipartiteConfigSpaceVertexEquiv_symm_apply_coe (d : V → ℕ) (d' : V' → ℕ)
    (p : Stub d × Stub d') :
    ((bipartiteConfigSpaceVertexEquiv d d').symm p).1 = s(.inl p.1, .inr p.2) :=
  bipartiteConfigSpaceVertexEquiv_def d d' p

@[simp, grind =]
theorem bipartiteConfigSpaceVertexEquiv_apply_mk (d : V → ℕ) (d' : V' → ℕ)
    (x : Stub d) (y : Stub d')
    (h : s(.inl x, .inr y) ∈ (completeBipartiteGraph (Stub d) (Stub d')).edgeSet) :
    bipartiteConfigSpaceVertexEquiv d d' ⟨s(.inl x, .inr y), h⟩ = (x, y) := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, bipartiteConfigSpaceVertexEquiv_symm_apply_coe]

theorem bipartiteConfigSpaceVertexEquiv_eq_iff (d : V → ℕ) (d' : V' → ℕ)
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) (p : Stub d × Stub d') :
    bipartiteConfigSpaceVertexEquiv d d' u = p ↔ u.1 = s(.inl p.1, .inr p.2) := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, bipartiteConfigSpaceVertexEquiv_symm_apply_coe]

theorem coe_bipartiteConfigSpaceVertexEquiv (d : V → ℕ) (d' : V' → ℕ)
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    u.1 = s(.inl (bipartiteConfigSpaceVertexEquiv d d' u).1,
      .inr (bipartiteConfigSpaceVertexEquiv d d' u).2) :=
  (bipartiteConfigSpaceVertexEquiv_eq_iff d d' u _).mp rfl

theorem bipartiteConfigSpace_adj_iff_exists (d : V → ℕ) (d' : V' → ℕ)
    (u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').Adj u v ↔
      u ≠ v ∧ ∃ x : Stub d ⊕ Stub d', x ∈ (u : Sym2 _) ∧ x ∈ (v : Sym2 _) := by
  rw [bipartiteConfigSpace_def, lineGraph_adj_iff_exists]

@[simp, grind =]
theorem bipartiteConfigSpace_adj_iff (d : V → ℕ) (d' : V' → ℕ)
    (u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').Adj u v ↔
      u ≠ v ∧ ((bipartiteConfigSpaceVertexEquiv d d' u).1 =
        (bipartiteConfigSpaceVertexEquiv d d' v).1 ∨
        (bipartiteConfigSpaceVertexEquiv d d' u).2 =
        (bipartiteConfigSpaceVertexEquiv d d' v).2) := by
  rw [bipartiteConfigSpace_adj_iff_exists]
  refine and_congr_right fun _ ↦ ?_
  rw [coe_bipartiteConfigSpaceVertexEquiv d d' u, coe_bipartiteConfigSpaceVertexEquiv d d' v]
  constructor
  · rintro ⟨w, hwu, hwv⟩
    rcases Sym2.mem_iff.mp hwu with rfl | rfl <;> rcases Sym2.mem_iff.mp hwv with h | h
    · exact Or.inl (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact ⟨.inl _, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨.inr _, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩

/-- Decidable adjacency instance for `SimpleGraph.bipartiteConfigSpace`. -/
instance instDecidableRelBipartiteConfigSpaceAdj [DecidableEq V] [DecidableEq V']
    (d : V → ℕ) (d' : V' → ℕ) : DecidableRel (bipartiteConfigSpace d d').Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ((bipartiteConfigSpaceVertexEquiv d d' u).1 =
    (bipartiteConfigSpaceVertexEquiv d d' v).1 ∨
    (bipartiteConfigSpaceVertexEquiv d d' u).2 = (bipartiteConfigSpaceVertexEquiv d d' v).2))
    (bipartiteConfigSpace_adj_iff d d' u v).symm

/-- Number of vertices of `bipartiteConfigSpace d d'`. -/
theorem card_bipartiteConfigSpace_vertex [Fintype V] [Fintype V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] :
    Fintype.card ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) =
      degreeSequenceSum d * degreeSequenceSum d' := by
  rw [Fintype.card_congr (bipartiteConfigSpaceVertexEquiv d d'), Fintype.card_prod,
    card_stub, card_stub]

/-- `bipartiteConfigSpace d d'` is non-edgeless iff both sides have stubs and total `≥ 3`. -/
theorem bipartiteConfigSpace_ne_bot_iff [Fintype V] [Fintype V'] (d : V → ℕ) (d' : V' → ℕ) :
    bipartiteConfigSpace d d' ≠ ⊥ ↔
      1 ≤ degreeSequenceSum d ∧ 1 ≤ degreeSequenceSum d' ∧
        3 ≤ degreeSequenceSum d + degreeSequenceSum d' := by
  classical
  rw [ne_bot_iff_exists_adj]
  set e := bipartiteConfigSpaceVertexEquiv d d'
  constructor
  · rintro ⟨u, v, huv⟩
    obtain ⟨hne, hsh⟩ := (bipartiteConfigSpace_adj_iff d d' u v).mp huv
    have h1 : 1 ≤ degreeSequenceSum d := by
      rw [← card_stub]
      exact Fintype.card_pos_iff.mpr ⟨(e u).1⟩
    have h2 : 1 ≤ degreeSequenceSum d' := by
      rw [← card_stub]
      exact Fintype.card_pos_iff.mpr ⟨(e u).2⟩
    rcases hsh with h1eq | h2eq
    · have h2' : 2 ≤ degreeSequenceSum d' := by
        rw [← card_stub]
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, fun h ↦ hne (e.injective (Prod.ext h1eq h))⟩
      omega
    · have h1' : 2 ≤ degreeSequenceSum d := by
        rw [← card_stub]
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, fun h ↦ hne (e.injective (Prod.ext h h2eq))⟩
      omega
  · rintro ⟨h1, h2, h3⟩
    simp only [← card_stub] at h1 h2 h3
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp h1
    obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp h2
    rcases Nat.lt_or_ge 1 (Fintype.card (Stub d)) with hlt | hge
    · obtain ⟨x₁, x₂, hx⟩ := Fintype.one_lt_card_iff.mp hlt
      exact ⟨e.symm (x₁, y₀), e.symm (x₂, y₀), (bipartiteConfigSpace_adj_iff d d' _ _).mpr
        ⟨fun h ↦ hx (congrArg Prod.fst (e.symm.injective h)), by simp [e]⟩⟩
    · obtain ⟨y₁, y₂, hy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (Stub d'))
      exact ⟨e.symm (x₀, y₁), e.symm (x₀, y₂), (bipartiteConfigSpace_adj_iff d d' _ _).mpr
        ⟨fun h ↦ hy (congrArg Prod.snd (e.symm.injective h)), by simp [e]⟩⟩

theorem bipartiteConfigSpace_ne_bot_iff_of_eq [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d') :
    bipartiteConfigSpace d d' ≠ ⊥ ↔ 2 ≤ degreeSequenceSum d := by
  rw [bipartiteConfigSpace_ne_bot_iff]
  omega

theorem isIndepSet_bipartiteConfigSpace_iff_isMatchingSet (d : V → ℕ) (d' : V' → ℕ)
    (S : Set ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').IsIndepSet S ↔
      (completeBipartiteGraph (Stub d) (Stub d')).IsMatchingSet (Subtype.val '' S) :=
  bipartiteConfigSpace_def d d' ▸ isIndepSet_lineGraph_iff_isMatchingSet _ S

theorem isIndepSet_bipartiteConfigSpace_iff_isEdgeMatching (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').IsIndepSet (S : Set _) ↔
      (completeBipartiteGraph (Stub d) (Stub d')).IsEdgeMatching S.card
        (S.map (Function.Embedding.subtype _)) :=
  bipartiteConfigSpace_def d d' ▸ isIndepSet_lineGraph_iff_isEdgeMatching _ S

theorem isIndepSet_bipartiteConfigSpace_iff_pairwise (d : V → ℕ) (d' : V' → ℕ)
    (S : Set ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').IsIndepSet S ↔
      S.Pairwise fun u v ↦
        (bipartiteConfigSpaceVertexEquiv d d' u).1 ≠ (bipartiteConfigSpaceVertexEquiv d d' v).1 ∧
        (bipartiteConfigSpaceVertexEquiv d d' u).2 ≠
          (bipartiteConfigSpaceVertexEquiv d d' v).2 := by
  rw [isIndepSet_iff]
  refine forall₅_congr fun u _ v _ hne ↦ ?_
  dsimp only
  rw [bipartiteConfigSpace_adj_iff]
  tauto

/-- Equivalence between independent finsets of `bipartiteConfigSpace d d'` and edge matchings. -/
noncomputable def bipartiteConfigSpaceIndepEquivEdgeMatching (d : V → ℕ) (d' : V' → ℕ) :
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) //
      (bipartiteConfigSpace d d').IsIndepSet (S : Set _)} ≃
      {M : Finset (Sym2 (Stub d ⊕ Stub d')) //
        (completeBipartiteGraph (Stub d) (Stub d')).IsEdgeMatching M.card M} :=
  lineGraphIndepEquivEdgeMatching (completeBipartiteGraph (Stub d) (Stub d'))
    (bipartiteConfigSpace d d') (bipartiteConfigSpace_def d d')

theorem bipartiteConfigSpaceIndepEquivEdgeMatching_def (d : V → ℕ) (d' : V' → ℕ)
    (S : {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) //
      (bipartiteConfigSpace d d').IsIndepSet (S : Set _)}) :
    ((bipartiteConfigSpaceIndepEquivEdgeMatching d d' S).1 : Finset (Sym2 (Stub d ⊕ Stub d'))) =
      S.1.map (Function.Embedding.subtype _) := by
  rw [bipartiteConfigSpaceIndepEquivEdgeMatching]
  exact lineGraphIndepEquivEdgeMatching_apply_coe _ _ _ S

@[simp, grind =]
theorem bipartiteConfigSpaceIndepEquivEdgeMatching_apply_coe (d : V → ℕ) (d' : V' → ℕ)
    (S : {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) //
      (bipartiteConfigSpace d d').IsIndepSet (S : Set _)}) :
    ((bipartiteConfigSpaceIndepEquivEdgeMatching d d' S).1 : Finset (Sym2 (Stub d ⊕ Stub d'))) =
      S.1.map (Function.Embedding.subtype _) :=
  bipartiteConfigSpaceIndepEquivEdgeMatching_def d d' S

@[simp, grind =]
theorem mem_bipartiteConfigSpaceIndepEquivEdgeMatching_symm_iff (d : V → ℕ) (d' : V' → ℕ)
    (M : {M : Finset (Sym2 (Stub d ⊕ Stub d')) //
      (completeBipartiteGraph (Stub d) (Stub d')).IsEdgeMatching M.card M})
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    u ∈ ((bipartiteConfigSpaceIndepEquivEdgeMatching d d').symm M).1 ↔ u.1 ∈ M.1 := by
  rw [bipartiteConfigSpaceIndepEquivEdgeMatching]
  exact mem_lineGraphIndepEquivEdgeMatching_symm_iff _ _ _ M u

/-- Equivalence between `(bipartiteConfigSpace d d').indepFinsets` and matching finsets. -/
noncomputable def bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] :
    (bipartiteConfigSpace d d').indepFinsets ≃
      (completeBipartiteGraph (Stub d) (Stub d')).matchingFinsets :=
  lineGraphIndepFinsetsEquivMatchingFinsets (completeBipartiteGraph (Stub d) (Stub d'))
    (bipartiteConfigSpace d d') (bipartiteConfigSpace_def d d')

theorem bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets_def [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    (S : (bipartiteConfigSpace d d').indepFinsets) :
    ((bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets d d' S).1 :
        Finset (Sym2 (Stub d ⊕ Stub d'))) = S.1.map (Function.Embedding.subtype _) := by
  rw [bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets]
  exact lineGraphIndepFinsetsEquivMatchingFinsets_apply_coe _ _ _ S

@[simp, grind =]
theorem bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets_apply_coe [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    (S : (bipartiteConfigSpace d d').indepFinsets) :
    ((bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets d d' S).1 :
        Finset (Sym2 (Stub d ⊕ Stub d'))) = S.1.map (Function.Embedding.subtype _) :=
  bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets_def d d' S

@[simp, grind =]
theorem mem_bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets_symm_iff [Fintype V]
    [Fintype V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    (M : (completeBipartiteGraph (Stub d) (Stub d')).matchingFinsets)
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    u ∈ ((bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets d d').symm M).1 ↔ u.1 ∈ M.1 := by
  rw [bipartiteConfigSpaceIndepFinsetsEquivMatchingFinsets]
  exact mem_lineGraphIndepFinsetsEquivMatchingFinsets_symm_iff _ _ _ M u

/-- Equivalence between `(bipartiteConfigSpace d d').indepSetFinset r` and `r`-edge matchings. -/
noncomputable def bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] (r : ℕ) :
    (bipartiteConfigSpace d d').indepSetFinset r ≃
      (completeBipartiteGraph (Stub d) (Stub d')).edgeMatchings r :=
  lineGraphIndepSetFinsetEquivEdgeMatchings (completeBipartiteGraph (Stub d) (Stub d'))
    (bipartiteConfigSpace d d') (bipartiteConfigSpace_def d d') r

theorem bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings_def [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] (r : ℕ)
    (S : (bipartiteConfigSpace d d').indepSetFinset r) :
    ((bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings d d' r S).1 :
        Finset (Sym2 (Stub d ⊕ Stub d'))) = S.1.map (Function.Embedding.subtype _) := by
  rw [bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings]
  exact lineGraphIndepSetFinsetEquivEdgeMatchings_apply_coe _ _ _ r S

@[simp, grind =]
theorem bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings_apply_coe [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] (r : ℕ)
    (S : (bipartiteConfigSpace d d').indepSetFinset r) :
    ((bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings d d' r S).1 :
        Finset (Sym2 (Stub d ⊕ Stub d'))) = S.1.map (Function.Embedding.subtype _) :=
  bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings_def d d' r S

@[simp, grind =]
theorem mem_bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings_symm_iff [Fintype V]
    [Fintype V'] [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)] (r : ℕ)
    (M : (completeBipartiteGraph (Stub d) (Stub d')).edgeMatchings r)
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    u ∈ ((bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings d d' r).symm M).1 ↔
      u.1 ∈ M.1 := by
  rw [bipartiteConfigSpaceIndepSetFinsetEquivEdgeMatchings]
  exact mem_lineGraphIndepSetFinsetEquivEdgeMatchings_symm_iff _ _ _ r M u

private def coveredLeft [DecidableEq V] {d : V → ℕ} {d' : V' → ℕ}
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) : Finset (Stub d) :=
  S.image fun u ↦ (bipartiteConfigSpaceVertexEquiv d d' u).1

private def coveredRight [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) : Finset (Stub d') :=
  S.image fun u ↦ (bipartiteConfigSpaceVertexEquiv d d' u).2

private lemma card_coveredLeft_of_isIndepSet [DecidableEq V] {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) : (coveredLeft S).card = S.card :=
  Finset.card_image_of_injOn fun _ hu _ hv heq ↦ by_contra fun hne ↦
    ((isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS hu hv hne).1 heq

private lemma card_coveredRight_of_isIndepSet [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) : (coveredRight S).card = S.card :=
  Finset.card_image_of_injOn fun _ hu _ hv heq ↦ by_contra fun hne ↦
    ((isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS hu hv hne).2 heq

theorem card_le_min_degreeSequenceSum_of_isIndepSet_bipartiteConfigSpace [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    S.card ≤ min (degreeSequenceSum d) (degreeSequenceSum d') := by
  classical
  exact le_min
    (by rw [← card_stub, ← card_coveredLeft_of_isIndepSet hS]; exact Finset.card_le_univ _)
    (by rw [← card_stub, ← card_coveredRight_of_isIndepSet hS]; exact Finset.card_le_univ _)

private lemma exists_extend_isIndepSet_bipartiteConfigSpace [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    ∃ T, S ⊆ T ∧ (bipartiteConfigSpace d d').IsIndepSet (T : Set _) ∧
      T.card = min (degreeSequenceSum d) (degreeSequenceSum d') := by
  classical
  have hle := card_le_min_degreeSequenceSum_of_isIndepSet_bipartiteConfigSpace hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hle
  clear hle
  induction k generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hS, by omega⟩
  | succ k ih =>
    have hL : 0 < (Finset.univ \ coveredLeft S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
        card_coveredLeft_of_isIndepSet hS]
      omega
    have hR : 0 < (Finset.univ \ coveredRight S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
        card_coveredRight_of_isIndepSet hS]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hL
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hR
    have hx' : x ∉ coveredLeft S := (Finset.mem_sdiff.mp hx).2
    have hy' : y ∉ coveredRight S := (Finset.mem_sdiff.mp hy).2
    let u := (bipartiteConfigSpaceVertexEquiv d d').symm (x, y)
    have huS : u ∉ S := fun hu ↦ hx' (Finset.mem_image.mpr ⟨u, hu, by simp [u]⟩)
    have hins : (bipartiteConfigSpace d d').IsIndepSet ((insert u S : Finset _) : Set _) := by
      rw [isIndepSet_bipartiteConfigSpace_iff_pairwise]
      rintro a ha b hb hne
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hne
      · exact ⟨fun h ↦ hx' (Finset.mem_image.mpr ⟨b, hb, by simpa [u] using h.symm⟩),
          fun h ↦ hy' (Finset.mem_image.mpr ⟨b, hb, by simpa [u] using h.symm⟩)⟩
      · exact ⟨fun h ↦ hx' (Finset.mem_image.mpr ⟨a, ha, by simpa [u] using h⟩),
          fun h ↦ hy' (Finset.mem_image.mpr ⟨a, ha, by simpa [u] using h⟩)⟩
      · exact (isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS ha hb hne
    obtain ⟨T, hST, hT, hTc⟩ := ih hins (by rw [Finset.card_insert_of_notMem huS]; omega)
    exact ⟨T, (Finset.subset_insert u S).trans hST, hT, hTc⟩

/-- Independence number of `bipartiteConfigSpace d d'`. -/
theorem bipartiteConfigSpace_indepNum_eq_min [Fintype V] [Fintype V'] (d : V → ℕ) (d' : V' → ℕ) :
    (bipartiteConfigSpace d d').indepNum = min (degreeSequenceSum d) (degreeSequenceSum d') := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (bipartiteConfigSpace d d').exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact card_le_min_degreeSequenceSum_of_isIndepSet_bipartiteConfigSpace hS.1
  · obtain ⟨T, -, hT, hTc⟩ :=
      exists_extend_isIndepSet_bipartiteConfigSpace (d := d) (d' := d') (S := ∅) (by simp)
    exact hTc ▸ hT.card_le_indepNum

theorem bipartiteConfigSpace_indepNum_eq [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    {m : ℕ} (hd : degreeSequenceSum d = m) (hd' : degreeSequenceSum d' = m) :
    (bipartiteConfigSpace d d').indepNum = m := by
  rw [bipartiteConfigSpace_indepNum_eq_min, hd, hd', min_self]

theorem bipartiteConfigSpace_isMaximumIndepSet_iff_card [Fintype V] [Fintype V'] {d : V → ℕ}
    {d' : V' → ℕ} {m : ℕ} (hd : degreeSequenceSum d = m) (hd' : degreeSequenceSum d' = m)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpace d d').IsMaximumIndepSet S ↔
      (bipartiteConfigSpace d d').IsIndepSet (S : Set _) ∧ S.card = m := by
  rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, isNIndepSet_iff,
    bipartiteConfigSpace_indepNum_eq hd hd']

/-- Every inclusion-maximal independent set of `bipartiteConfigSpace d d'` is maximum. -/
theorem bipartiteConfigSpace_maximal_isIndepSet_iff_isMaximumIndepSet [Finite V] [Finite V']
    (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    Maximal (bipartiteConfigSpace d d').IsIndepSet (S : Set _) ↔
      (bipartiteConfigSpace d d').IsMaximumIndepSet S := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  refine ⟨fun hmax ↦ ?_, fun hmis ↦ hmis.isMaximalIndepSet S⟩
  obtain ⟨T, hST, hT, hTc⟩ := exists_extend_isIndepSet_bipartiteConfigSpace hmax.prop
  have hTS : T ⊆ S := fun x hx ↦ hmax.2 hT (Finset.coe_subset.mpr hST) hx
  rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, bipartiteConfigSpace_indepNum_eq_min, ← hTc]
  exact ⟨hmax.prop, le_antisymm (Finset.card_le_card hST) (Finset.card_le_card hTS)⟩

private lemma notMem_finsetClosedNeighborFinset_bipartiteConfigSpace_iff [DecidableEq V]
    [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    {v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)} :
    v ∉ (bipartiteConfigSpace d d').finsetClosedNeighborFinset S ↔
      (bipartiteConfigSpaceVertexEquiv d d' v).1 ∉ coveredLeft S ∧
        (bipartiteConfigSpaceVertexEquiv d d' v).2 ∉ coveredRight S := by
  rw [mem_finsetClosedNeighborFinset, not_or, not_exists]
  simp only [coveredLeft, coveredRight, Finset.mem_image, not_and, not_exists]
  refine ⟨fun ⟨hvS, hnadj⟩ ↦ ⟨fun u hu h1 ↦ ?_, fun u hu h2 ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun hvS ↦ hL v hvS rfl, fun u hu hadj ↦ ?_⟩⟩
  · by_cases huv : u = v
    · exact hvS (huv ▸ hu)
    · exact hnadj u hu ((bipartiteConfigSpace_adj_iff d d' u v).mpr ⟨huv, Or.inl h1⟩)
  · by_cases huv : u = v
    · exact hvS (huv ▸ hu)
    · exact hnadj u hu ((bipartiteConfigSpace_adj_iff d d' u v).mpr ⟨huv, Or.inr h2⟩)
  · rcases ((bipartiteConfigSpace_adj_iff d d' u v).mp hadj).2 with h1 | h2
    · exact hL u hu h1
    · exact hR u hu h2

/-- Complement of closed neighborhood cardinality for independent sets in `bipartiteConfigSpace`. -/
theorem card_compl_closedNeighborFinset_bipartiteConfigSpace_general [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    (Finset.univ \ (bipartiteConfigSpace d d').finsetClosedNeighborFinset S).card =
      (degreeSequenceSum d - S.card) * (degreeSequenceSum d' - S.card) := by
  have hL : (Finset.univ \ coveredLeft S).card = degreeSequenceSum d - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
      card_coveredLeft_of_isIndepSet hS]
  have hR : (Finset.univ \ coveredRight S).card = degreeSequenceSum d' - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
      card_coveredRight_of_isIndepSet hS]
  rw [← hL, ← hR, ← Finset.card_product]
  refine Finset.card_bij (fun v _ ↦ bipartiteConfigSpaceVertexEquiv d d' v)
    (fun v hv ↦ by
      have h := notMem_finsetClosedNeighborFinset_bipartiteConfigSpace_iff.mp
        (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
    (fun _ _ _ _ h ↦ (bipartiteConfigSpaceVertexEquiv d d').injective h)
    (fun p hp ↦ by
      obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
      refine ⟨(bipartiteConfigSpaceVertexEquiv d d').symm p, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, notMem_finsetClosedNeighborFinset_bipartiteConfigSpace_iff.mpr ?_⟩,
        by simp⟩
      simpa using ⟨(Finset.mem_sdiff.mp hl).2, (Finset.mem_sdiff.mp hr).2⟩)

theorem card_compl_closedNeighborFinset_bipartiteConfigSpace [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ} {m : ℕ}
    (hd : degreeSequenceSum d = m) (hd' : degreeSequenceSum d' = m)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    (Finset.univ \ (bipartiteConfigSpace d d').finsetClosedNeighborFinset S).card =
      (m - S.card) ^ 2 := by
  rw [card_compl_closedNeighborFinset_bipartiteConfigSpace_general d d' hS, hd, hd', sq]

theorem card_finsetNeighborFinset_bipartiteConfigSpace [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (d : V → ℕ) (d' : V' → ℕ)
    [Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)]
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    ((bipartiteConfigSpace d d').finsetNeighborFinset S).card =
      degreeSequenceSum d * degreeSequenceSum d' -
        (degreeSequenceSum d - S.card) * (degreeSequenceSum d' - S.card) - S.card := by
  classical
  rw [card_finsetNeighborFinset_of_compl (bipartiteConfigSpace d d') hS,
    card_bipartiteConfigSpace_vertex d d',
    card_compl_closedNeighborFinset_bipartiteConfigSpace_general d d' hS]

theorem ncard_setNeighborSet_bipartiteConfigSpace [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ)
    {S : Set ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet S) :
    ((bipartiteConfigSpace d d').setNeighborSet S).ncard =
      degreeSequenceSum d * degreeSequenceSum d' -
        (degreeSequenceSum d - S.ncard) * (degreeSequenceSum d' - S.ncard) - S.ncard := by
  classical
  have := Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d').symm
  exact ncard_setNeighborSet_of_finset (bipartiteConfigSpace d d')
    (f := fun k ↦ degreeSequenceSum d * degreeSequenceSum d' -
      (degreeSequenceSum d - k) * (degreeSequenceSum d' - k) - k)
    (fun T h ↦ card_finsetNeighborFinset_bipartiteConfigSpace d d' h) hS

/-- Regularity of independent sets in `bipartiteConfigSpace d d'`. -/
theorem ncard_setNeighborSet_eq_of_ncard_eq_bipartiteConfigSpace [Finite V] [Finite V']
    (d : V → ℕ) (d' : V' → ℕ)
    {S T : Set ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet S)
    (hT : (bipartiteConfigSpace d d').IsIndepSet T) (hcard : S.ncard = T.ncard) :
    ((bipartiteConfigSpace d d').setNeighborSet S).ncard =
      ((bipartiteConfigSpace d d').setNeighborSet T).ncard := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  rw [ncard_setNeighborSet_bipartiteConfigSpace d d' hS,
    ncard_setNeighborSet_bipartiteConfigSpace d d' hT, hcard]

/-- `bipartiteConfigSpace d d'` has regular independent sets for finite degree sequences `d, d'`.
-/
theorem bipartiteConfigSpace_hasRegularIndepSets [Finite V] [Finite V']
    (d : V → ℕ) (d' : V' → ℕ) : (bipartiteConfigSpace d d').HasRegularIndepSets := by
  rw [hasRegularIndepSets_iff]
  intro S T hS hT hcard
  exact ncard_setNeighborSet_eq_of_ncard_eq_bipartiteConfigSpace d d' hS hT
    (by simpa [Set.ncard_coe_finset] using hcard)

/-- Exact independent-set neighborhood count in `bipartiteConfigSpace d d'` for `k ≤ indepNum`. -/
theorem bipartiteConfigSpace_indepSetNeighborCount_eq [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ) {k : ℕ} (hk : k ≤ (bipartiteConfigSpace d d').indepNum) :
    (bipartiteConfigSpace d d').indepSetNeighborCount k =
      degreeSequenceSum d * degreeSequenceSum d' -
        (degreeSequenceSum d - k) * (degreeSequenceSum d' - k) - k := by
  classical
  obtain ⟨T, hT⟩ := (bipartiteConfigSpace d d').exists_isNIndepSet_indepNum
  rw [← hT.card_eq] at hk
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hk
  have hSind : (bipartiteConfigSpace d d').IsIndepSet (S : Set _) :=
    hT.isIndepSet.mono (Finset.coe_subset.mpr hST)
  rw [← hScard,
    (bipartiteConfigSpace_hasRegularIndepSets d d').indepSetNeighborCount_eq_ncard hSind,
    ncard_setNeighborSet_bipartiteConfigSpace d d' hSind, Set.ncard_coe_finset]

/-- Balanced `bipartiteConfigSpace d d'`: vertices outside a maximum independent set `S` have `2`
neighbors in `S`. -/
theorem card_neighborFinset_inter_isMaximumIndepSet_bipartiteConfigSpace [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    {v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    [Fintype ↥((bipartiteConfigSpace d d').neighborSet v)] (hv : v ∉ S) :
    ((bipartiteConfigSpace d d').neighborFinset v ∩ S).card = 2 := by
  classical
  set e := bipartiteConfigSpaceVertexEquiv d d'
  obtain ⟨hSind, hScard⟩ := (bipartiteConfigSpace_isMaximumIndepSet_iff_card rfl hd.symm S).mp hS
  have hcovL : coveredLeft S = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_coveredLeft_of_isIndepSet hSind, hScard, card_stub])
  have hcovR : coveredRight S = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_coveredRight_of_isIndepSet hSind, hScard, card_stub, hd])
  obtain ⟨u₁, hu₁S, hu₁⟩ := Finset.mem_image.mp (hcovL.symm ▸ Finset.mem_univ (e v).1)
  obtain ⟨u₂, hu₂S, hu₂⟩ := Finset.mem_image.mp (hcovR.symm ▸ Finset.mem_univ (e v).2)
  have hu₁₂ : u₁ ≠ u₂ := by
    rintro rfl
    exact hv ((e.injective (Prod.ext hu₁ hu₂) : u₁ = v) ▸ hu₁S)
  have hpw := (isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hSind
  have hinter : (bipartiteConfigSpace d d').neighborFinset v ∩ S = {u₁, u₂} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hwS⟩ ↦ ?_, ?_⟩
    · rcases ((bipartiteConfigSpace_adj_iff d d' v w).mp hadj).2 with h1 | h2
      · exact Or.inl (by_contra fun hne ↦ (hpw hwS hu₁S hne).1 (h1.symm.trans hu₁.symm))
      · exact Or.inr (by_contra fun hne ↦ (hpw hwS hu₂S hne).2 (h2.symm.trans hu₂.symm))
    · rintro (hw | hw) <;> subst hw
      · exact ⟨(bipartiteConfigSpace_adj_iff d d' v _).mpr ⟨fun h ↦ hv (h ▸ hu₁S), Or.inl hu₁.symm⟩,
          hu₁S⟩
      · exact ⟨(bipartiteConfigSpace_adj_iff d d' v _).mpr ⟨fun h ↦ hv (h ▸ hu₂S), Or.inr hu₂.symm⟩,
          hu₂S⟩
  rw [hinter, Finset.card_pair hu₁₂]

theorem ncard_neighborSet_inter_isMaximumIndepSet_bipartiteConfigSpace [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    {v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)} (hv : v ∉ S) :
    ((bipartiteConfigSpace d d').neighborSet v ∩ (S : Set _)).ncard = 2 := by
  classical
  have := Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d').symm
  rw [← coe_neighborFinset, ← Finset.coe_inter, Set.ncard_coe_finset]
  exact card_neighborFinset_inter_isMaximumIndepSet_bipartiteConfigSpace hd hS hv

/-- When `degreeSequenceSum d = degreeSequenceSum d'`, `bipartiteConfigSpace d d'` is two-uniform
iff `2 ≤ degreeSequenceSum d`. -/
theorem bipartiteConfigSpace_isTwoUniform_iff [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} (hd : degreeSequenceSum d = degreeSequenceSum d') :
    (bipartiteConfigSpace d d').IsTwoUniform ↔ 2 ≤ degreeSequenceSum d := by
  rw [isTwoUniform_iff]
  refine ⟨fun ⟨hne, _⟩ ↦ (bipartiteConfigSpace_ne_bot_iff_of_eq hd).mp hne, fun h2 ↦ ?_⟩
  exact ⟨(bipartiteConfigSpace_ne_bot_iff_of_eq hd).mpr h2,
    bipartiteConfigSpace_hasRegularIndepSets d d',
    fun _ hS _ hv ↦ ncard_neighborSet_inter_isMaximumIndepSet_bipartiteConfigSpace hd hS hv⟩

/-- A balanced bipartite configuration space with `2 ≤ degreeSequenceSum d` is two-uniform. -/
theorem bipartiteConfigSpace_isTwoUniform_of_eq [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} (hd : degreeSequenceSum d = degreeSequenceSum d')
    (h2 : 2 ≤ degreeSequenceSum d) : (bipartiteConfigSpace d d').IsTwoUniform :=
  (bipartiteConfigSpace_isTwoUniform_iff hd).mpr h2

/-- Any two distinct non-adjacent vertices in `bipartiteConfigSpace d d'` have `2` common
neighbors. -/
theorem card_neighborFinset_inter_of_nonadj_bipartiteConfigSpace [DecidableEq V] [DecidableEq V']
    (d : V → ℕ) (d' : V' → ℕ)
    {v w : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    [Fintype ↥((bipartiteConfigSpace d d').neighborSet v)]
    [Fintype ↥((bipartiteConfigSpace d d').neighborSet w)]
    (hne : v ≠ w) (hnadj : ¬ (bipartiteConfigSpace d d').Adj v w) :
    ((bipartiteConfigSpace d d').neighborFinset v ∩
      (bipartiteConfigSpace d d').neighborFinset w).card = 2 := by
  set e := bipartiteConfigSpaceVertexEquiv d d'
  have h1 : (e v).1 ≠ (e w).1 := fun h ↦ hnadj ((bipartiteConfigSpace_adj_iff d d' v w).mpr
    ⟨hne, Or.inl h⟩)
  have h2 : (e v).2 ≠ (e w).2 := fun h ↦ hnadj ((bipartiteConfigSpace_adj_iff d d' v w).mpr
    ⟨hne, Or.inr h⟩)
  let c₁ := e.symm ((e v).1, (e w).2)
  let c₂ := e.symm ((e w).1, (e v).2)
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ h1 <| by
    have := congrArg (Prod.fst ∘ e) h
    simpa only [Function.comp_apply, e, c₁, c₂, Equiv.apply_symm_apply] using this
  have hinter : (bipartiteConfigSpace d d').neighborFinset v ∩
      (bipartiteConfigSpace d d').neighborFinset w = {c₁, c₂} := by
    ext u
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      bipartiteConfigSpace_adj_iff]
    refine ⟨fun ⟨⟨_, huv⟩, ⟨_, huw⟩⟩ ↦ ?_, ?_⟩
    · rcases huv with h1v | h2v <;> rcases huw with h1w | h2w
      · exact absurd (h1v.trans h1w.symm) h1
      · exact Or.inl (e.injective (Prod.ext h1v.symm h2w.symm))
      · exact Or.inr (e.injective (Prod.ext h1w.symm h2v.symm))
      · exact absurd (h2v.trans h2w.symm) h2
    · rintro (hu | hu) <;> subst hu
      · exact ⟨⟨fun h ↦ h2 (by have := congrArg (Prod.snd ∘ e) h; simpa [e, c₁] using this),
          Or.inl (by simp [e, c₁])⟩,
          ⟨fun h ↦ h1 (by have := congrArg (Prod.fst ∘ e) h; simpa [e, c₁] using this.symm),
          Or.inr (by simp [e, c₁])⟩⟩
      · exact ⟨⟨fun h ↦ h1 (by have := congrArg (Prod.fst ∘ e) h; simpa [e, c₂] using this),
          Or.inr (by simp [e, c₂])⟩,
          ⟨fun h ↦ h2 (by have := congrArg (Prod.snd ∘ e) h; simpa [e, c₂] using this.symm),
          Or.inl (by simp [e, c₂])⟩⟩
  rw [hinter, Finset.card_pair hc₁₂]

theorem ncard_neighborSet_inter_of_nonadj_bipartiteConfigSpace [Finite V] [Finite V']
    (d : V → ℕ) (d' : V' → ℕ)
    {v w : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hne : v ≠ w) (hnadj : ¬ (bipartiteConfigSpace d d').Adj v w) :
    ((bipartiteConfigSpace d d').neighborSet v ∩ (bipartiteConfigSpace d d').neighborSet w).ncard =
      2 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  have := Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d').symm
  simp_rw [← coe_neighborFinset]
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  exact card_neighborFinset_inter_of_nonadj_bipartiteConfigSpace d d' hne hnadj

end BipartiteConfigSpace

end SimpleGraph
