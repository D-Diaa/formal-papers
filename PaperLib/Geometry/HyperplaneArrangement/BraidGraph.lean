module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Braid Graphs, Right-Closed Orderings, and Shi-Free Graphs

Pure graph-theoretic combinatorics underlying Athanasiadis's characterization of free deleted Shi
arrangements, formulated for simple graphs `G : SimpleGraph (Fin ℓ)` oriented along the natural
linear order on `Fin ℓ`.

Every `G : SimpleGraph (Fin ℓ)` inherits an acyclic orientation directing each edge `s(i, j)` from
the smaller vertex `i` to the larger vertex `j`. The lower neighborhood `G.lowerNeighborFinset j`
collects all `i < j` adjacent to `j`, and `G.directedEdges` collects all pairs `(i, j)` with
`i < j` and `G.Adj i j`. A graph is *right-closed* (`G.IsRightClosed`) if `i < j < k` and
`G.Adj i j` imply `G.Adj i k`, equivalently if `G.lowerNeighborFinset` is monotone. It admits a
*Shi-free ordering* (`G.HasShiFreeOrdering`) if some permutation `w : Equiv.Perm (Fin ℓ)` preserves
edge orientations and renders `G.comap w.toEmbedding` right-closed.

## Main declarations

- **Lower neighborhoods and directed edges**:
  `SimpleGraph.lowerNeighborFinset`, `SimpleGraph.lowerNeighborFinset_def`,
  `SimpleGraph.mem_lowerNeighborFinset_iff`, `SimpleGraph.lowerNeighborFinset_zero`,
  `SimpleGraph.lowerNeighborFinset_bot`, `SimpleGraph.lowerNeighborFinset_top`,
  `SimpleGraph.not_mem_lowerNeighborFinset_self`, `SimpleGraph.lowerNeighborFinset_subset_Iio`,
  `SimpleGraph.lowerNeighborFinset_mono`, `SimpleGraph.card_lowerNeighborFinset_le`,
  `SimpleGraph.directedEdges`, `SimpleGraph.directedEdges_def`,
  `SimpleGraph.mem_directedEdges_iff`, `SimpleGraph.directedEdges_bot`,
  `SimpleGraph.directedEdges_mono`, `SimpleGraph.card_directedEdges_eq_sum_lowerNeighborFinset`,
  `SimpleGraph.sum_card_lowerNeighborFinset`, `SimpleGraph.directedEdges_deleteEdges_singleton`,
  `SimpleGraph.card_directedEdges_deleteEdges_add_one`.
- **Right-closed directed graphs**:
  `SimpleGraph.IsRightClosed`, `SimpleGraph.isRightClosed_iff`,
  `SimpleGraph.isRightClosed_iff_monotone_lowerNeighborFinset`, `SimpleGraph.isRightClosed_bot`,
  `SimpleGraph.isRightClosed_top`, `SimpleGraph.IsRightClosed.deleteEdges_of_min_right`,
  `SimpleGraph.IsRightClosed.exists_min_right_edge`.
- **Shi-free orderings**:
  `SimpleGraph.HasShiFreeOrdering`, `SimpleGraph.hasShiFreeOrdering_def`,
  `SimpleGraph.shiFreeOrdering_perm_iff_comap_isRightClosed`,
  `SimpleGraph.hasShiFreeOrdering_iff_exists_comap_isRightClosed`,
  `SimpleGraph.IsRightClosed.hasShiFreeOrdering`, `SimpleGraph.hasShiFreeOrdering_bot`,
  `SimpleGraph.hasShiFreeOrdering_top`, `SimpleGraph.shiFreeSortPerm`,
  `SimpleGraph.shiFreeSortPerm_def`, `SimpleGraph.shiFreeSortPerm_zero`,
  `SimpleGraph.hasShiFreeOrdering_iff_forall_lower`,
  `SimpleGraph.HasShiFreeOrdering.exists_perm_fix_zero`,
  `SimpleGraph.HasShiFreeOrdering.comap_strictMono`.
- **Forbidden induced directed subgraphs and pullback embeddings**:
  `SimpleGraph.shiPathThreeGraph`, `SimpleGraph.shiPathThreeGraph_adj`,
  `SimpleGraph.shiMatchingFourGraph`, `SimpleGraph.shiMatchingFourGraph_adj`,
  `SimpleGraph.shiSingleEdgeThreeGraph`, `SimpleGraph.shiSingleEdgeThreeGraph_adj`,
  `SimpleGraph.HasDirectedP3`, `SimpleGraph.hasDirectedP3_iff`,
  `SimpleGraph.HasDirectedTwoK2`, `SimpleGraph.hasDirectedTwoK2_iff`,
  `SimpleGraph.not_hasShiFreeOrdering_iff_p3_or_twoK2`,
  `SimpleGraph.hasDirectedP3_iff_exists_comap`, `SimpleGraph.hasDirectedP3_iff_exists_embedding`,
  `SimpleGraph.hasDirectedTwoK2_iff_exists_comap`,
  `SimpleGraph.hasDirectedTwoK2_iff_nonempty_embedding`.
- **Concrete witnesses**:
  `SimpleGraph.hasDirectedP3_shiPathThreeGraph`,
  `SimpleGraph.not_hasDirectedTwoK2_shiPathThreeGraph`,
  `SimpleGraph.not_hasShiFreeOrdering_shiPathThreeGraph`,
  `SimpleGraph.not_isRightClosed_shiPathThreeGraph`,
  `SimpleGraph.hasDirectedTwoK2_shiMatchingFourGraph`,
  `SimpleGraph.not_hasDirectedP3_shiMatchingFourGraph`,
  `SimpleGraph.not_hasShiFreeOrdering_shiMatchingFourGraph`,
  `SimpleGraph.not_isRightClosed_shiMatchingFourGraph`,
  `SimpleGraph.not_isRightClosed_shiSingleEdgeThreeGraph`,
  `SimpleGraph.hasShiFreeOrdering_shiSingleEdgeThreeGraph`,
  `SimpleGraph.isRightClosed_top_fin_three`, `SimpleGraph.hasShiFreeOrdering_top_fin_three`,
  `SimpleGraph.isRightClosed_bot_fin_three`, `SimpleGraph.hasShiFreeOrdering_bot_fin_three`.
-/

public section

open scoped Finset

namespace SimpleGraph

section LowerNeighborhood

variable {ℓ : ℕ}

/-- The finite set of lower neighbors of `j` in a simple graph `G` on `Fin ℓ`, namely all
vertices `i < j` adjacent to `j`. -/
noncomputable def lowerNeighborFinset (G : SimpleGraph (Fin ℓ)) (j : Fin ℓ) : Finset (Fin ℓ) := by
  classical
  exact Finset.univ.filter fun i ↦ i < j ∧ G.Adj i j

theorem lowerNeighborFinset_def (G : SimpleGraph (Fin ℓ)) (j : Fin ℓ) :
    (G.lowerNeighborFinset j : Set (Fin ℓ)) = {i : Fin ℓ | i < j ∧ G.Adj i j} := by
  classical
  ext i
  simp [lowerNeighborFinset]

@[simp, grind =]
theorem mem_lowerNeighborFinset_iff {G : SimpleGraph (Fin ℓ)} {i j : Fin ℓ} :
    i ∈ G.lowerNeighborFinset j ↔ i < j ∧ G.Adj i j := by
  classical
  simp [lowerNeighborFinset]

@[simp, grind =]
theorem lowerNeighborFinset_zero [NeZero ℓ] (G : SimpleGraph (Fin ℓ)) :
    G.lowerNeighborFinset 0 = ∅ := by
  ext i
  simp

@[simp, grind =]
theorem lowerNeighborFinset_bot (j : Fin ℓ) :
    (⊥ : SimpleGraph (Fin ℓ)).lowerNeighborFinset j = ∅ := by
  ext i; simp

@[simp, grind =]
theorem lowerNeighborFinset_top (j : Fin ℓ) :
    (⊤ : SimpleGraph (Fin ℓ)).lowerNeighborFinset j = Finset.Iio j := by
  ext i
  simp only [mem_lowerNeighborFinset_iff, top_adj, Finset.mem_Iio, and_iff_left_iff_imp]
  exact ne_of_lt

/-- A vertex never belongs to its own lower neighborhood. -/
theorem not_mem_lowerNeighborFinset_self (G : SimpleGraph (Fin ℓ)) (j : Fin ℓ) :
    j ∉ G.lowerNeighborFinset j := by
  simp

/-- The lower neighborhood of `j` is contained in `Finset.Iio j`. -/
theorem lowerNeighborFinset_subset_Iio (G : SimpleGraph (Fin ℓ)) (j : Fin ℓ) :
    G.lowerNeighborFinset j ⊆ Finset.Iio j :=
  fun _ hi ↦ Finset.mem_Iio.mpr (mem_lowerNeighborFinset_iff.mp hi).1

/-- Lower neighborhoods are monotone with respect to subgraph inclusion. -/
theorem lowerNeighborFinset_mono {G H : SimpleGraph (Fin ℓ)} (h : G ≤ H) (j : Fin ℓ) :
    G.lowerNeighborFinset j ⊆ H.lowerNeighborFinset j := fun _ hi ↦
  let ⟨hij, hadj⟩ := mem_lowerNeighborFinset_iff.mp hi
  mem_lowerNeighborFinset_iff.mpr ⟨hij, h hadj⟩

/-- A vertex `j : Fin ℓ` has at most `j.val` lower neighbors. -/
theorem card_lowerNeighborFinset_le (G : SimpleGraph (Fin ℓ)) (j : Fin ℓ) :
    (G.lowerNeighborFinset j).card ≤ j.val :=
  (Finset.card_le_card (G.lowerNeighborFinset_subset_Iio j)).trans_eq (Fin.card_Iio j)

end LowerNeighborhood

section DirectedEdges

variable {ℓ : ℕ}

/-- The finite set of canonically directed edges `(i, j)` of a simple graph `G` on `Fin ℓ`,
consisting of all ordered pairs with `i < j` and `G.Adj i j`. -/
noncomputable def directedEdges (G : SimpleGraph (Fin ℓ)) : Finset (Fin ℓ × Fin ℓ) := by
  classical
  exact Finset.univ.filter fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2

theorem directedEdges_def (G : SimpleGraph (Fin ℓ)) :
    (G.directedEdges : Set (Fin ℓ × Fin ℓ)) = {p : Fin ℓ × Fin ℓ | p.1 < p.2 ∧ G.Adj p.1 p.2} := by
  classical
  ext p
  simp [directedEdges]

@[simp, grind =]
theorem mem_directedEdges_iff {G : SimpleGraph (Fin ℓ)} {p : Fin ℓ × Fin ℓ} :
    p ∈ G.directedEdges ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [directedEdges]

@[simp, grind =]
theorem directedEdges_bot : (⊥ : SimpleGraph (Fin ℓ)).directedEdges = ∅ := by
  ext p; simp

/-- The set of directed edges is monotone with respect to subgraph inclusion. -/
theorem directedEdges_mono {G H : SimpleGraph (Fin ℓ)} (h : G ≤ H) :
    G.directedEdges ⊆ H.directedEdges := fun _ hp ↦
  let ⟨hlt, hadj⟩ := mem_directedEdges_iff.mp hp
  mem_directedEdges_iff.mpr ⟨hlt, h hadj⟩

/-- The number of canonically directed edges equals the sum of lower-neighborhood sizes. -/
theorem card_directedEdges_eq_sum_lowerNeighborFinset (G : SimpleGraph (Fin ℓ)) :
    G.directedEdges.card = ∑ j : Fin ℓ, (G.lowerNeighborFinset j).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, mem_directedEdges_iff] at hp
    exact mem_lowerNeighborFinset_iff.mpr ⟨hp.2 ▸ hp.1.1, hp.2 ▸ hp.1.2⟩
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · rcases mem_lowerNeighborFinset_iff.mp hi with ⟨hij, hadj⟩
    exact ⟨(i, j), by simp [hij, hadj], rfl⟩

/-- Sum of lower-neighborhood sizes expressed as the number of canonically directed edges. -/
theorem sum_card_lowerNeighborFinset (G : SimpleGraph (Fin ℓ)) :
    ∑ j : Fin ℓ, (G.lowerNeighborFinset j).card = G.directedEdges.card :=
  G.card_directedEdges_eq_sum_lowerNeighborFinset.symm

private lemma sym2_eq_iff_prod_eq_of_lt {a b i j : Fin ℓ} (hab : a < b) (hij : i < j) :
    s(a, b) = s(i, j) ↔ (a, b) = (i, j) := by
  rw [Sym2.eq_iff, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ Or.inl ⟨h₁, h₂⟩⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm hab hij).elim

/-- Deleting the single edge `s(i, j)` with `i < j` erases `(i, j)` from `G.directedEdges`. -/
theorem directedEdges_deleteEdges_singleton (G : SimpleGraph (Fin ℓ)) {i j : Fin ℓ}
    (hij : i < j) :
    (G.deleteEdges {s(i, j)}).directedEdges = G.directedEdges.erase (i, j) := by
  ext ⟨a, b⟩
  simp only [mem_directedEdges_iff, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase,
    ne_eq]
  exact ⟨fun ⟨hab, hadj, hne⟩ ↦ ⟨fun heq ↦ hne ((sym2_eq_iff_prod_eq_of_lt hab hij).mpr heq),
    hab, hadj⟩, fun ⟨hne, hab, hadj⟩ ↦ ⟨hab, hadj,
      fun heq ↦ hne ((sym2_eq_iff_prod_eq_of_lt hab hij).mp heq)⟩⟩

/-- Deleting an edge `s(i, j)` with `i < j` and `G.Adj i j` decreases the number of directed edges
by exactly one. -/
theorem card_directedEdges_deleteEdges_add_one (G : SimpleGraph (Fin ℓ)) {i j : Fin ℓ}
    (hij : i < j) (hadj : G.Adj i j) :
    (G.deleteEdges {s(i, j)}).directedEdges.card + 1 = G.directedEdges.card := by
  rw [G.directedEdges_deleteEdges_singleton hij]
  exact Finset.card_erase_add_one (mem_directedEdges_iff.mpr ⟨hij, hadj⟩)

end DirectedEdges

section RightClosed

variable {ℓ : ℕ}

/-- A simple graph `G` on `Fin ℓ` is *right-closed* if every directed edge `(i, j)` extends to all
vertices strictly to the right of `j`: whenever `i < j < k` and `G.Adj i j`, we have
`G.Adj i k`. -/
def IsRightClosed (G : SimpleGraph (Fin ℓ)) : Prop :=
  ∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → G.Adj i j → G.Adj i k

theorem isRightClosed_iff {G : SimpleGraph (Fin ℓ)} :
    G.IsRightClosed ↔ ∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → G.Adj i j → G.Adj i k :=
  Iff.rfl

/-- A graph `G` on `Fin ℓ` is right-closed if and only if its lower-neighborhood map
`j ↦ G.lowerNeighborFinset j` is monotone. -/
theorem isRightClosed_iff_monotone_lowerNeighborFinset (G : SimpleGraph (Fin ℓ)) :
    G.IsRightClosed ↔ Monotone G.lowerNeighborFinset := by
  refine ⟨fun hG j k hjk i hi ↦ ?_, fun hmono i j k hij hjk hadj ↦ ?_⟩
  · rcases mem_lowerNeighborFinset_iff.mp hi with ⟨hij, hadj⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact mem_lowerNeighborFinset_iff.mpr ⟨hij, hadj⟩
    · exact mem_lowerNeighborFinset_iff.mpr ⟨lt_trans hij hlt, hG hij hlt hadj⟩
  · exact (mem_lowerNeighborFinset_iff.mp
      (hmono hjk.le (mem_lowerNeighborFinset_iff.mpr ⟨hij, hadj⟩))).2

@[simp]
theorem isRightClosed_bot : (⊥ : SimpleGraph (Fin ℓ)).IsRightClosed :=
  fun _ _ _ _ _ h ↦ h.elim

@[simp]
theorem isRightClosed_top : (⊤ : SimpleGraph (Fin ℓ)).IsRightClosed :=
  fun _ _ _ hij hjk _ ↦ ne_of_lt (lt_trans hij hjk)

/-- Deleting an edge `s(i, j)` whose right endpoint `j` is minimal among all directed edges of a
right-closed graph preserves right-closedness. -/
theorem IsRightClosed.deleteEdges_of_min_right {G : SimpleGraph (Fin ℓ)} (hG : G.IsRightClosed)
    {i j : Fin ℓ} (hij : i < j)
    (hmin : ∀ a b : Fin ℓ, a < b → G.Adj a b → j ≤ b) :
    (G.deleteEdges {s(i, j)}).IsRightClosed := by
  intro a b c hab hbc hadj
  have hGab : G.Adj a b := (deleteEdges_adj.mp hadj).1
  refine deleteEdges_adj.mpr ⟨hG hab hbc hGab, ?_⟩
  rw [Set.mem_singleton_iff]
  intro heq
  have hcj : c = j :=
    (Prod.mk.inj ((sym2_eq_iff_prod_eq_of_lt (lt_trans hab hbc) hij).mp heq)).2
  exact not_lt_of_ge (hmin a b hab hGab) (hcj ▸ hbc)

/-- Every nonempty right-closed graph admits a directed edge `(i, j)` with minimal right endpoint
`j` whose removal leaves a right-closed graph. -/
theorem IsRightClosed.exists_min_right_edge {G : SimpleGraph (Fin ℓ)} (hG : G.IsRightClosed)
    (hne : G.directedEdges.Nonempty) :
    ∃ i j : Fin ℓ, i < j ∧ G.Adj i j ∧
      (∀ a b : Fin ℓ, a < b → G.Adj a b → j ≤ b) ∧
      (G.deleteEdges {s(i, j)}).IsRightClosed := by
  classical
  let rights : Finset (Fin ℓ) := G.directedEdges.image Prod.snd
  have hrights : rights.Nonempty := hne.image Prod.snd
  rcases Finset.mem_image.mp (Finset.min'_mem rights hrights) with ⟨⟨i, j⟩, hij_mem, hj_eq⟩
  rcases mem_directedEdges_iff.mp hij_mem with ⟨hij, hadj⟩
  have hmin : ∀ a b : Fin ℓ, a < b → G.Adj a b → j ≤ b := fun a b hab hGab ↦ by
    have hb : b ∈ rights :=
      Finset.mem_image.mpr ⟨(a, b), mem_directedEdges_iff.mpr ⟨hab, hGab⟩, rfl⟩
    exact (show j = rights.min' hrights from hj_eq).symm ▸ Finset.min'_le rights b hb
  exact ⟨i, j, hij, hadj, hmin, hG.deleteEdges_of_min_right hij hmin⟩

end RightClosed

section ShiFreeOrdering

variable {ℓ : ℕ}

/-- A simple graph `G` on `Fin ℓ` admits a *Shi-free ordering* if there is a vertex permutation
`w : Equiv.Perm (Fin ℓ)` that respects the orientation of every edge of `G` and makes the
reordered graph right-closed. -/
def HasShiFreeOrdering (G : SimpleGraph (Fin ℓ)) : Prop :=
  ∃ w : Equiv.Perm (Fin ℓ),
    (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
    (∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → w i < w j ∧ G.Adj (w i) (w j) →
      w i < w k ∧ G.Adj (w i) (w k))

theorem hasShiFreeOrdering_def (G : SimpleGraph (Fin ℓ)) :
    G.HasShiFreeOrdering ↔
      ∃ w : Equiv.Perm (Fin ℓ),
        (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
        (∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → w i < w j ∧ G.Adj (w i) (w j) →
          w i < w k ∧ G.Adj (w i) (w k)) :=
  Iff.rfl

private lemma lt_of_perm_adj {G : SimpleGraph (Fin ℓ)} {w : Equiv.Perm (Fin ℓ)}
    (hord : ∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j)
    {i j : Fin ℓ} (hij : i < j) (hadj : G.Adj (w i) (w j)) :
    w i < w j := by
  rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
  · exact hlt
  · exact (G.ne_of_adj hadj heq).elim
  · exact (lt_asymm hij (hord hgt hadj.symm)).elim

/-- For a fixed permutation `w : Equiv.Perm (Fin ℓ)`, the two Shi-free ordering conditions hold
if and only if `w` respects edge orientations and the pullback `G.comap w.toEmbedding` is
right-closed. -/
theorem shiFreeOrdering_perm_iff_comap_isRightClosed (G : SimpleGraph (Fin ℓ))
    (w : Equiv.Perm (Fin ℓ)) :
    ((∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
      (∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → w i < w j ∧ G.Adj (w i) (w j) →
        w i < w k ∧ G.Adj (w i) (w k))) ↔
      (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
        (G.comap w.toEmbedding).IsRightClosed := by
  constructor
  · rintro ⟨hord, hrc⟩
    refine ⟨hord, fun i j k hij hjk hadj ↦ ?_⟩
    exact (hrc hij hjk ⟨lt_of_perm_adj hord hij hadj, hadj⟩).2
  · rintro ⟨hord, hrc⟩
    refine ⟨hord, fun i j k hij hjk ⟨_, hadj⟩ ↦ ?_⟩
    have hwik : G.Adj (w i) (w k) := hrc hij hjk hadj
    exact ⟨lt_of_perm_adj hord (lt_trans hij hjk) hwik, hwik⟩

/-- `HasShiFreeOrdering` expressed in terms of `IsRightClosed` on the pullback
`G.comap w.toEmbedding`. -/
theorem hasShiFreeOrdering_iff_exists_comap_isRightClosed (G : SimpleGraph (Fin ℓ)) :
    G.HasShiFreeOrdering ↔
      ∃ w : Equiv.Perm (Fin ℓ),
        (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
        (G.comap w.toEmbedding).IsRightClosed := by
  simp only [hasShiFreeOrdering_def, shiFreeOrdering_perm_iff_comap_isRightClosed]

/-- Every right-closed graph admits a Shi-free ordering (witnessed by the identity permutation). -/
theorem IsRightClosed.hasShiFreeOrdering {G : SimpleGraph (Fin ℓ)} (hG : G.IsRightClosed) :
    G.HasShiFreeOrdering := by
  rw [hasShiFreeOrdering_iff_exists_comap_isRightClosed]
  exact ⟨1, fun _ _ h _ ↦ h, fun _ _ _ hij hjk hadj ↦ hG hij hjk hadj⟩

@[simp]
theorem hasShiFreeOrdering_bot : (⊥ : SimpleGraph (Fin ℓ)).HasShiFreeOrdering :=
  isRightClosed_bot.hasShiFreeOrdering

@[simp]
theorem hasShiFreeOrdering_top : (⊤ : SimpleGraph (Fin ℓ)).HasShiFreeOrdering :=
  isRightClosed_top.hasShiFreeOrdering

/-- The canonical vertex permutation sorting `Fin ℓ` stably by increasing lower-neighborhood
cardinality `j ↦ (G.lowerNeighborFinset j).card`. -/
noncomputable def shiFreeSortPerm (G : SimpleGraph (Fin ℓ)) : Equiv.Perm (Fin ℓ) :=
  Tuple.sort fun j : Fin ℓ ↦ (G.lowerNeighborFinset j).card

theorem shiFreeSortPerm_def (G : SimpleGraph (Fin ℓ)) :
    G.shiFreeSortPerm = Tuple.sort fun j : Fin ℓ ↦ (G.lowerNeighborFinset j).card := by
  rfl

/-- Because `0` has empty lower neighborhood and `Tuple.sort` is stable, `G.shiFreeSortPerm`
always fixes `0`. -/
theorem shiFreeSortPerm_zero [NeZero ℓ] (G : SimpleGraph (Fin ℓ)) :
    G.shiFreeSortPerm 0 = 0 := by
  let f : Fin ℓ → ℕ := fun j ↦ (G.lowerNeighborFinset j).card
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hstab := Tuple.isStable_sort f
  let k : Fin ℓ := (Tuple.sort f).symm 0
  have hk0 : Tuple.sort f k = 0 := (Tuple.sort f).apply_symm_apply 0
  have hf0 : f 0 = 0 := by simp [f]
  have hfw0 : f (Tuple.sort f 0) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [Function.comp_apply, hk0, hf0] using hmono (Fin.zero_le k))
  have heq : f (Tuple.sort f 0) = f (Tuple.sort f k) := by rw [hfw0, hk0, hf0]
  have h0le : Tuple.sort f 0 ≤ Tuple.sort f k := hstab (Fin.zero_le k) heq
  rw [shiFreeSortPerm_def]
  exact le_antisymm (hk0 ▸ h0le) (Fin.zero_le _)

private lemma lowerNeighborFinset_subset_of_card_le {G : SimpleGraph (Fin ℓ)}
    (htot : ∀ j k : Fin ℓ,
      G.lowerNeighborFinset j ⊆ G.lowerNeighborFinset k ∨
        G.lowerNeighborFinset k ⊆ G.lowerNeighborFinset j)
    {j k : Fin ℓ} (hcard : (G.lowerNeighborFinset j).card ≤ (G.lowerNeighborFinset k).card) :
    G.lowerNeighborFinset j ⊆ G.lowerNeighborFinset k := by
  rcases htot j k with hjk | hkj
  · exact hjk
  · exact (Finset.eq_of_subset_of_card_le hkj hcard).symm.subset

private lemma shiFreeSortPerm_satisfies {G : SimpleGraph (Fin ℓ)}
    (htot : ∀ j k : Fin ℓ,
      G.lowerNeighborFinset j ⊆ G.lowerNeighborFinset k ∨
        G.lowerNeighborFinset k ⊆ G.lowerNeighborFinset j) :
    let w := G.shiFreeSortPerm
    (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
    (∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → w i < w j ∧ G.Adj (w i) (w j) →
      w i < w k ∧ G.Adj (w i) (w k)) := by
  intro w
  have hmono : Monotone fun i : Fin ℓ ↦ (G.lowerNeighborFinset (w i)).card :=
    Tuple.monotone_sort fun j : Fin ℓ ↦ (G.lowerNeighborFinset j).card
  have hsub : ∀ ⦃i j : Fin ℓ⦄, i ≤ j →
      G.lowerNeighborFinset (w i) ⊆ G.lowerNeighborFinset (w j) :=
    fun _ _ hij ↦ lowerNeighborFinset_subset_of_card_le htot (hmono hij)
  refine ⟨fun i j hwlt hadj ↦ ?_, fun i j k _ hjk hw ↦ ?_⟩
  · by_contra hnot
    exact G.not_mem_lowerNeighborFinset_self (w i)
      (hsub (le_of_not_gt hnot) (mem_lowerNeighborFinset_iff.mpr ⟨hwlt, hadj⟩))
  · exact mem_lowerNeighborFinset_iff.mp (hsub hjk.le (mem_lowerNeighborFinset_iff.mpr hw))

/-- Athanasiadis's chain criterion: a simple graph `G` on `Fin ℓ` has a Shi-free ordering if and
only if its lower neighborhoods `G.lowerNeighborFinset j` are totally ordered by inclusion. -/
theorem hasShiFreeOrdering_iff_forall_lower (G : SimpleGraph (Fin ℓ)) :
    G.HasShiFreeOrdering ↔
      ∀ j k : Fin ℓ,
        G.lowerNeighborFinset j ⊆ G.lowerNeighborFinset k ∨
          G.lowerNeighborFinset k ⊆ G.lowerNeighborFinset j := by
  refine ⟨?_, fun htot ↦ ⟨G.shiFreeSortPerm, shiFreeSortPerm_satisfies htot⟩⟩
  rintro ⟨w, hord, hrc⟩ j k
  have hstep : ∀ u v : Fin ℓ, w.symm u ≤ w.symm v →
      G.lowerNeighborFinset u ⊆ G.lowerNeighborFinset v := fun u v huv a ha ↦ by
    rcases eq_or_lt_of_le huv with heq | hlt
    · exact w.symm.injective heq ▸ ha
    · rcases mem_lowerNeighborFinset_iff.mp ha with ⟨hau, hadj⟩
      have ha' : w (w.symm a) = a := w.apply_symm_apply a
      have hu' : w (w.symm u) = u := w.apply_symm_apply u
      have hv' : w (w.symm v) = v := w.apply_symm_apply v
      have hlt_a : w.symm a < w.symm u :=
        hord (by simpa [ha', hu'] using hau) (by simpa [ha', hu'] using hadj)
      have hres := hrc hlt_a hlt ⟨by simpa [ha', hu'] using hau, by simpa [ha', hu'] using hadj⟩
      exact mem_lowerNeighborFinset_iff.mpr (by simpa [ha', hv'] using hres)
  rcases le_total (w.symm j) (w.symm k) with hjk | hkj
  · exact Or.inl (hstep j k hjk)
  · exact Or.inr (hstep k j hkj)

/-- Whenever `0 < ℓ` (recorded via `[NeZero ℓ]`), any Shi-free graph admits a Shi-free ordering
permutation `w` fixing `0`. -/
theorem HasShiFreeOrdering.exists_perm_fix_zero [NeZero ℓ] {G : SimpleGraph (Fin ℓ)}
    (hG : G.HasShiFreeOrdering) :
    ∃ w : Equiv.Perm (Fin ℓ), w 0 = 0 ∧
      (∀ ⦃i j : Fin ℓ⦄, w i < w j → G.Adj (w i) (w j) → i < j) ∧
      (∀ ⦃i j k : Fin ℓ⦄, i < j → j < k → w i < w j ∧ G.Adj (w i) (w j) →
        w i < w k ∧ G.Adj (w i) (w k)) :=
  ⟨G.shiFreeSortPerm, G.shiFreeSortPerm_zero,
    shiFreeSortPerm_satisfies ((G.hasShiFreeOrdering_iff_forall_lower).mp hG)⟩

/-- `HasShiFreeOrdering` is hereditary under strictly monotone induced pullbacks. -/
theorem HasShiFreeOrdering.comap_strictMono {m : ℕ} {G : SimpleGraph (Fin ℓ)}
    (hG : G.HasShiFreeOrdering) {f : Fin m → Fin ℓ} (hf : StrictMono f) :
    (G.comap f).HasShiFreeOrdering := by
  rw [hasShiFreeOrdering_iff_forall_lower] at hG ⊢
  intro j k
  have hpull : ∀ u v : Fin m,
      G.lowerNeighborFinset (f u) ⊆ G.lowerNeighborFinset (f v) →
        (G.comap f).lowerNeighborFinset u ⊆ (G.comap f).lowerNeighborFinset v := by
    intro u v hsub i hi
    rcases mem_lowerNeighborFinset_iff.mp hi with ⟨hiu, hadj⟩
    rcases mem_lowerNeighborFinset_iff.mp
        (hsub (mem_lowerNeighborFinset_iff.mpr ⟨hf hiu, hadj⟩)) with ⟨hlt, hadjv⟩
    exact mem_lowerNeighborFinset_iff.mpr ⟨hf.lt_iff_lt.mp hlt, hadjv⟩
  rcases hG (f j) (f k) with hjk | hkj
  · exact Or.inl (hpull j k hjk)
  · exact Or.inr (hpull k j hkj)

end ShiFreeOrdering

section ForbiddenSubgraphs

variable {ℓ : ℕ}

/-- The canonical directed $3$-vertex path $P_3$ on `Fin 3`, with edges `0-1` and `1-2`. -/
def shiPathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

@[simp, grind =]
theorem shiPathThreeGraph_adj {u v : Fin 3} :
    shiPathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rfl

/-- The canonical $4$-vertex matching $2K_2$ on `Fin 4`, with edges `0-1` and `2-3`. -/
def shiMatchingFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

@[simp, grind =]
theorem shiMatchingFourGraph_adj {u v : Fin 4} :
    shiMatchingFourGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rfl

/-- The single-edge graph on `Fin 3` with unique edge `0-1`, separating `HasShiFreeOrdering`
from `IsRightClosed`. -/
def shiSingleEdgeThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

@[simp, grind =]
theorem shiSingleEdgeThreeGraph_adj {u v : Fin 3} :
    shiSingleEdgeThreeGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rfl

/-- `G` contains an induced monotone path $P_3$: vertices `a < b < c` with edges `a-b` and `b-c`
and non-edge `a-c`. -/
def HasDirectedP3 (G : SimpleGraph (Fin ℓ)) : Prop :=
  ∃ a b c : Fin ℓ, a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c

theorem hasDirectedP3_iff {G : SimpleGraph (Fin ℓ)} :
    G.HasDirectedP3 ↔
      ∃ a b c : Fin ℓ, a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c :=
  Iff.rfl

/-- `G` contains an induced matching $2K_2$: pairwise distinct vertices `a, b, c, d` with `a < b`
and `c < d`, edges `a-b` and `c-d`, and no cross edges between `{a, b}` and `{c, d}`. -/
def HasDirectedTwoK2 (G : SimpleGraph (Fin ℓ)) : Prop :=
  ∃ a b c d : Fin ℓ,
    a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d

theorem hasDirectedTwoK2_iff {G : SimpleGraph (Fin ℓ)} :
    G.HasDirectedTwoK2 ↔
      ∃ a b c d : Fin ℓ,
        a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d :=
  Iff.rfl

private lemma directed_p3_or_twoK2_of_incomparable {G : SimpleGraph (Fin ℓ)} {j k : Fin ℓ}
    (hjk : j < k)
    (hnot_jk : ¬ G.lowerNeighborFinset j ⊆ G.lowerNeighborFinset k)
    (hnot_kj : ¬ G.lowerNeighborFinset k ⊆ G.lowerNeighborFinset j) :
    G.HasDirectedP3 ∨ G.HasDirectedTwoK2 := by
  obtain ⟨x, hxj_mem, hxk_not⟩ := Finset.not_subset.mp hnot_jk
  obtain ⟨y, hyk_mem, hyj_not⟩ := Finset.not_subset.mp hnot_kj
  rcases mem_lowerNeighborFinset_iff.mp hxj_mem with ⟨hxj, hG_xj⟩
  rcases mem_lowerNeighborFinset_iff.mp hyk_mem with ⟨hyk, hG_yk⟩
  have hnot_xk : ¬ G.Adj x k := fun hadj ↦
    hxk_not (mem_lowerNeighborFinset_iff.mpr ⟨lt_trans hxj hjk, hadj⟩)
  by_cases hG_jk : G.Adj j k
  · exact Or.inl ⟨x, j, k, hxj, hjk, hG_xj, hG_jk, hnot_xk⟩
  · have hxy_ne : x ≠ y := by rintro rfl; exact hnot_xk hG_yk
    have hjy_ne : j ≠ y := by rintro rfl; exact hG_jk hG_yk
    by_cases hG_xy : G.Adj x y
    · rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
      · exact Or.inl ⟨x, y, k, hxy, hyk, hG_xy, hG_yk, hnot_xk⟩
      · have hnot_yj : ¬ G.Adj y j := fun hadj ↦
          hyj_not (mem_lowerNeighborFinset_iff.mpr ⟨lt_trans hyx hxj, hadj⟩)
        exact Or.inl ⟨y, x, j, hyx, hxj, hG_xy.symm, hG_xj, hnot_yj⟩
    · by_cases hG_jy : G.Adj j y
      · have hjy : j < y := by
          rcases lt_or_gt_of_ne hjy_ne with hlt | hgt
          · exact hlt
          · exact (hyj_not (mem_lowerNeighborFinset_iff.mpr ⟨hgt, hG_jy.symm⟩)).elim
        exact Or.inl ⟨x, j, y, hxj, hjy, hG_xj, hG_jy, hG_xy⟩
      · exact Or.inr ⟨x, j, y, k, hxj, hyk, hxy_ne, ne_of_lt (lt_trans hxj hjk), hjy_ne,
          ne_of_lt hjk, hG_xj, hG_yk, hG_xy, hnot_xk, hG_jy, hG_jk⟩

/-- Forbidden-subgraph characterization of Shi-free graphs: `G` fails to admit a Shi-free ordering
if and only if it contains an induced monotone $P_3$ or an induced $2K_2$. -/
theorem not_hasShiFreeOrdering_iff_p3_or_twoK2 (G : SimpleGraph (Fin ℓ)) :
    ¬ G.HasShiFreeOrdering ↔ G.HasDirectedP3 ∨ G.HasDirectedTwoK2 := by
  rw [hasShiFreeOrdering_iff_forall_lower]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨j, k, hnot_jk, hnot_kj⟩
    have hne : j ≠ k := by rintro rfl; exact hnot_jk (Finset.Subset.refl _)
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact directed_p3_or_twoK2_of_incomparable hjk hnot_jk hnot_kj
    · exact directed_p3_or_twoK2_of_incomparable hkj hnot_kj hnot_jk
  · rintro (⟨a, b, c, hab, hbc, hG_ab, hG_bc, hnot_ac⟩ |
        ⟨a, b, c, d, hab, hcd, _, _, _, _, hG_ab, hG_cd, _, hnot_ad, hnot_bc, _⟩) htot
    · rcases htot b c with hsub | hsub
      · exact hnot_ac (mem_lowerNeighborFinset_iff.mp
          (hsub (mem_lowerNeighborFinset_iff.mpr ⟨hab, hG_ab⟩))).2
      · exact G.not_mem_lowerNeighborFinset_self b
          (hsub (mem_lowerNeighborFinset_iff.mpr ⟨hbc, hG_bc⟩))
    · rcases htot b d with hsub | hsub
      · exact hnot_ad (mem_lowerNeighborFinset_iff.mp
          (hsub (mem_lowerNeighborFinset_iff.mpr ⟨hab, hG_ab⟩))).2
      · exact hnot_bc (mem_lowerNeighborFinset_iff.mp
          (hsub (mem_lowerNeighborFinset_iff.mpr ⟨hcd, hG_cd⟩))).2.symm

/-- `G` has an induced directed $P_3$ if and only if some strictly monotone map `f : Fin 3 → Fin ℓ`
pulls `G` back to `shiPathThreeGraph`. -/
theorem hasDirectedP3_iff_exists_comap (G : SimpleGraph (Fin ℓ)) :
    G.HasDirectedP3 ↔ ∃ f : Fin 3 → Fin ℓ, StrictMono f ∧ G.comap f = shiPathThreeGraph := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hG_ab, hG_bc, hnot_ac⟩
    refine ⟨![a, b, c], fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [lt_trans hab hbc]
    · ext i j
      have hnca : ¬ G.Adj c a := fun h ↦ hnot_ac h.symm
      fin_cases i <;> fin_cases j <;>
        simp [shiPathThreeGraph_adj, hG_ab, hG_ab.symm, hG_bc, hG_bc.symm, hnot_ac, hnca]
  · rintro ⟨f, hf, hcomap⟩
    refine ⟨f 0, f 1, f 2, hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · have : (G.comap f).Adj 0 1 := by rw [hcomap]; simp
      exact this
    · have : (G.comap f).Adj 1 2 := by rw [hcomap]; simp
      exact this
    · intro h
      have : shiPathThreeGraph.Adj 0 2 := by rw [← hcomap]; exact h
      simp at this

/-- `G` has an induced directed $P_3$ if and only if there is a strictly monotone graph embedding
`shiPathThreeGraph ↪g G`. -/
theorem hasDirectedP3_iff_exists_embedding (G : SimpleGraph (Fin ℓ)) :
    G.HasDirectedP3 ↔ ∃ f : shiPathThreeGraph ↪g G, StrictMono f := by
  rw [hasDirectedP3_iff_exists_comap]
  refine ⟨fun ⟨f, hf, hcomap⟩ ↦ ⟨⟨⟨f, hf.injective⟩, fun {u v} ↦ ?_⟩, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, hf, f.comap_eq⟩⟩
  change (G.comap f).Adj u v ↔ shiPathThreeGraph.Adj u v
  rw [hcomap]

private lemma ordered_pair_of_ne {u v : Fin ℓ} (h : u ≠ v) :
    ∃ a b : Fin ℓ, a < b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨u, v, hlt, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨v, u, hgt, Or.inr ⟨rfl, rfl⟩⟩

/-- `G` has an induced $2K_2$ if and only if some injective map `f : Fin 4 → Fin ℓ` pulls `G` back
to `shiMatchingFourGraph`. -/
theorem hasDirectedTwoK2_iff_exists_comap (G : SimpleGraph (Fin ℓ)) :
    G.HasDirectedTwoK2 ↔
      ∃ f : Fin 4 → Fin ℓ, Function.Injective f ∧ G.comap f = shiMatchingFourGraph := by
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hG_ab, hG_cd, hnac, hnad, hnbc, hnbd⟩
    refine ⟨![a, b, c, d], fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp_all [ne_of_lt hab, ne_of_gt hab, ne_of_lt hcd, ne_of_gt hcd,
          hac.symm, had.symm, hbc.symm, hbd.symm]
    · ext i j
      have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
      have hnda : ¬ G.Adj d a := fun h ↦ hnad h.symm
      have hncb : ¬ G.Adj c b := fun h ↦ hnbc h.symm
      have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
      fin_cases i <;> fin_cases j <;>
        simp [shiMatchingFourGraph_adj, hG_ab, hG_ab.symm, hG_cd, hG_cd.symm,
          hnac, hnad, hnbc, hnbd, hnca, hnda, hncb, hndb]
  · rintro ⟨f, hfinj, hcomap⟩
    have hadj : ∀ u v : Fin 4, G.Adj (f u) (f v) ↔ shiMatchingFourGraph.Adj u v := fun u v ↦ by
      change (G.comap f).Adj u v ↔ shiMatchingFourGraph.Adj u v
      rw [hcomap]
    obtain ⟨a, b, hab, hab_eq⟩ := ordered_pair_of_ne (hfinj.ne (by decide : (0 : Fin 4) ≠ 1))
    obtain ⟨c, d, hcd, hcd_eq⟩ := ordered_pair_of_ne (hfinj.ne (by decide : (2 : Fin 4) ≠ 3))
    have h01 : G.Adj (f 0) (f 1) := (hadj 0 1).mpr (by simp)
    have h23 : G.Adj (f 2) (f 3) := (hadj 2 3).mpr (by simp)
    have h02 : ¬ G.Adj (f 0) (f 2) := by simp [hadj]
    have h03 : ¬ G.Adj (f 0) (f 3) := by simp [hadj]
    have h12 : ¬ G.Adj (f 1) (f 2) := by simp [hadj]
    have h13 : ¬ G.Adj (f 1) (f 3) := by simp [hadj]
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f 0, f 1, f 2, f 3, hab, hcd, hfinj.ne (by decide), hfinj.ne (by decide),
        hfinj.ne (by decide), hfinj.ne (by decide), h01, h23, h02, h03, h12, h13⟩
    · exact ⟨f 0, f 1, f 3, f 2, hab, hcd, hfinj.ne (by decide), hfinj.ne (by decide),
        hfinj.ne (by decide), hfinj.ne (by decide), h01, h23.symm, h03, h02, h13, h12⟩
    · exact ⟨f 1, f 0, f 2, f 3, hab, hcd, hfinj.ne (by decide), hfinj.ne (by decide),
        hfinj.ne (by decide), hfinj.ne (by decide), h01.symm, h23, h12, h13, h02, h03⟩
    · exact ⟨f 1, f 0, f 3, f 2, hab, hcd, hfinj.ne (by decide), hfinj.ne (by decide),
        hfinj.ne (by decide), hfinj.ne (by decide), h01.symm, h23.symm, h13, h12, h03, h02⟩

/-- `G` has an induced $2K_2$ if and only if `shiMatchingFourGraph` embeds into `G` as an induced
subgraph. -/
theorem hasDirectedTwoK2_iff_nonempty_embedding (G : SimpleGraph (Fin ℓ)) :
    G.HasDirectedTwoK2 ↔ Nonempty (shiMatchingFourGraph ↪g G) := by
  rw [hasDirectedTwoK2_iff_exists_comap]
  refine ⟨fun ⟨f, hfinj, hcomap⟩ ↦ ⟨⟨⟨f, hfinj⟩, fun {u v} ↦ ?_⟩⟩,
    fun ⟨f⟩ ↦ ⟨f, f.injective, f.comap_eq⟩⟩
  change (G.comap f).Adj u v ↔ shiMatchingFourGraph.Adj u v
  rw [hcomap]

end ForbiddenSubgraphs

section Witnesses

/-- `shiPathThreeGraph` contains a directed $P_3$ (`0 < 1 < 2`). -/
theorem hasDirectedP3_shiPathThreeGraph : shiPathThreeGraph.HasDirectedP3 :=
  ⟨0, 1, 2, by decide, by decide, by simp, by simp, by simp⟩

/-- `shiPathThreeGraph` has only `3` vertices and therefore cannot contain $2K_2$. -/
theorem not_hasDirectedTwoK2_shiPathThreeGraph : ¬ shiPathThreeGraph.HasDirectedTwoK2 := by
  rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, -⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- `shiPathThreeGraph` admits no Shi-free ordering. -/
theorem not_hasShiFreeOrdering_shiPathThreeGraph : ¬ shiPathThreeGraph.HasShiFreeOrdering :=
  (shiPathThreeGraph.not_hasShiFreeOrdering_iff_p3_or_twoK2).mpr
    (Or.inl hasDirectedP3_shiPathThreeGraph)

/-- `shiPathThreeGraph` is not right-closed. -/
theorem not_isRightClosed_shiPathThreeGraph : ¬ shiPathThreeGraph.IsRightClosed :=
  fun h ↦ not_hasShiFreeOrdering_shiPathThreeGraph h.hasShiFreeOrdering

/-- `shiMatchingFourGraph` contains an induced $2K_2$ (`0-1` and `2-3`). -/
theorem hasDirectedTwoK2_shiMatchingFourGraph : shiMatchingFourGraph.HasDirectedTwoK2 :=
  ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- `shiMatchingFourGraph` has maximum degree `1` and therefore contains no directed $P_3$. -/
theorem not_hasDirectedP3_shiMatchingFourGraph : ¬ shiMatchingFourGraph.HasDirectedP3 := by
  rintro ⟨a, b, c, hab, hbc, hG_ab, hG_bc, -⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- `shiMatchingFourGraph` admits no Shi-free ordering. -/
theorem not_hasShiFreeOrdering_shiMatchingFourGraph : ¬ shiMatchingFourGraph.HasShiFreeOrdering :=
  (shiMatchingFourGraph.not_hasShiFreeOrdering_iff_p3_or_twoK2).mpr
    (Or.inr hasDirectedTwoK2_shiMatchingFourGraph)

/-- `shiMatchingFourGraph` is not right-closed. -/
theorem not_isRightClosed_shiMatchingFourGraph : ¬ shiMatchingFourGraph.IsRightClosed :=
  fun h ↦ not_hasShiFreeOrdering_shiMatchingFourGraph h.hasShiFreeOrdering

/-- `shiSingleEdgeThreeGraph` is not right-closed (`0 < 1 < 2`, edge `0-1`, non-edge `0-2`). -/
theorem not_isRightClosed_shiSingleEdgeThreeGraph : ¬ shiSingleEdgeThreeGraph.IsRightClosed := by
  intro h
  have h02 : shiSingleEdgeThreeGraph.Adj 0 2 :=
    h (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2) (by simp)
  simp at h02

/-- `shiSingleEdgeThreeGraph` admits a Shi-free ordering despite not being right-closed. -/
theorem hasShiFreeOrdering_shiSingleEdgeThreeGraph :
    shiSingleEdgeThreeGraph.HasShiFreeOrdering := by
  have h0 : shiSingleEdgeThreeGraph.lowerNeighborFinset 0 = ∅ := lowerNeighborFinset_zero _
  have h2 : shiSingleEdgeThreeGraph.lowerNeighborFinset 2 = ∅ := by
    ext i; fin_cases i <;> simp
  rw [hasShiFreeOrdering_iff_forall_lower]
  intro j k
  fin_cases j <;> fin_cases k <;> simp [h0, h2]

/-- Positive witness: the complete graph `⊤` on `Fin 3` is right-closed. -/
theorem isRightClosed_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsRightClosed :=
  isRightClosed_top

/-- Positive witness: the complete graph `⊤` on `Fin 3` admits a Shi-free ordering. -/
theorem hasShiFreeOrdering_top_fin_three : (⊤ : SimpleGraph (Fin 3)).HasShiFreeOrdering :=
  hasShiFreeOrdering_top

/-- Positive witness: the empty graph `⊥` on `Fin 3` is right-closed. -/
theorem isRightClosed_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).IsRightClosed :=
  isRightClosed_bot

/-- Positive witness: the empty graph `⊥` on `Fin 3` admits a Shi-free ordering. -/
theorem hasShiFreeOrdering_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).HasShiFreeOrdering :=
  hasShiFreeOrdering_bot

end Witnesses

end SimpleGraph
