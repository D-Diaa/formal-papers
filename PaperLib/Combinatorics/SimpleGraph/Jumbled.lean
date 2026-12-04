module

public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import Mathlib.Analysis.Real.Sqrt

/-!
# Jumbled Graphs and Undirected Robust Expanders

This module formalizes Thomason's `(p, α)`-jumbled graphs, undirected robust `(ν, τ)`-expanders
via bidirected digraphs (`SimpleGraph.toDigraph`), and the quantitative implication showing that
sufficiently strong jumbled graphs are robust expanders, together with a sharp small-order
counterexample when `⌊τ * |V| / 4⌋₊ = 0`.

1. **Ordered edge count between subsets**:
   `SimpleGraph.edgeCountBetween` counts ordered adjacent pairs `(u, v) ∈ A ×ˢ B` (so edges inside
   `A ∩ B` are counted twice), with symmetry (`edgeCountBetween_comm`), neighborhood-sum
   characterization (`edgeCountBetween_eq_sum_ncard`), extremal formulas (`edgeCountBetween_bot`,
   `edgeCountBetween_top_of_disjoint`), monotonicity, and isomorphism invariance.
2. **Thomason's `(p, α)`-jumbled graphs**:
   `SimpleGraph.IsJumbled` requires
   `|(G.edgeCountBetween A B : ℝ) - p * #A * #B| ≤ α * Real.sqrt (#A * #B)` for all disjoint
   `A B : Finset V`, with monotonicity in `α`, isomorphism invariance, and extremal graphs.
3. **Undirected robust `(ν, τ)`-expanders**:
   `SimpleGraph.robustNeighborhood` and `SimpleGraph.IsRobustExpander` lift
   `Digraph.robustOutNeighborhood` and `Digraph.IsRobustOutExpander` along `SimpleGraph.toDigraph`,
   with the equivalent subset-existence characterization `isRobustExpander_iff_exists_subset`,
   monotonicity, and isomorphism invariance.
4. **Jumbled graphs are robust expanders and small-`n` sharpness**:
   `IsJumbled.isRobustExpander_of_floor` and `IsJumbled.isRobustExpander_of_four_dvd_tau_mul_card`
   establish robust expansion from `(p, ε * p * |V|)`-jumbledness under `1 ≤ ⌊τ * |V| / 4⌋₊`
   (respectively `∃ m ≥ 1, τ * |V| = 4 * m`), while `not_forall_isRobustExpander_of_isJumbled`
   refutes the unguarded statement on `Fin 2` (`K_2`) when `⌊τ * |V| / 4⌋₊ = 0`.

## Main declarations

* `SimpleGraph.edgeCountBetween`, `SimpleGraph.edgeCountBetween_def`,
  `SimpleGraph.edgeCountBetween_comm`, `SimpleGraph.edgeCountBetween_eq_sum_ncard`,
  `SimpleGraph.edgeCountBetween_top_of_disjoint`, `SimpleGraph.Iso.edgeCountBetween_map`
* `SimpleGraph.IsJumbled`, `SimpleGraph.isJumbled_def`, `SimpleGraph.isJumbled_iff`,
  `SimpleGraph.IsJumbled.mono_alpha`, `SimpleGraph.Iso.isJumbled_iff`
* `SimpleGraph.robustNeighborhood`, `SimpleGraph.robustNeighborhood_def`,
  `SimpleGraph.mem_robustNeighborhood_iff`, `SimpleGraph.IsRobustExpander`,
  `SimpleGraph.isRobustExpander_def`, `SimpleGraph.isRobustExpander_iff`,
  `SimpleGraph.isRobustExpander_iff_toDigraph_isRobustOutExpander`,
  `SimpleGraph.isRobustExpander_iff_exists_subset`, `SimpleGraph.IsRobustExpander.mono`,
  `SimpleGraph.Iso.isRobustExpander_iff`
* `SimpleGraph.IsJumbled.isRobustExpander_of_floor`,
  `SimpleGraph.IsJumbled.isRobustExpander_of_four_dvd_tau_mul_card`,
  `SimpleGraph.not_forall_isRobustExpander_of_isJumbled`
* `SimpleGraph.isJumbled_top_fin4`, `SimpleGraph.not_isJumbled_bot_fin4`,
  `SimpleGraph.isRobustExpander_top_fin4`, `SimpleGraph.not_isRobustExpander_bot_fin4`
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Ordered Edge Count Between Vertex Subsets -/

section EdgeCountBetween

variable {V : Type*}

/-- The number of ordered adjacent pairs `(u, v) ∈ A ×ˢ B` in a simple graph `G` (so edges with
both endpoints in `A ∩ B` are counted twice). -/
noncomputable def edgeCountBetween (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical exact #{p ∈ A ×ˢ B | G.Adj p.1 p.2}

/-- Definitional `Set.ncard` characterization of `SimpleGraph.edgeCountBetween`. -/
lemma edgeCountBetween_def (G : SimpleGraph V) (A B : Finset V) :
    G.edgeCountBetween A B = ({p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}).ncard := by
  classical
  rw [edgeCountBetween, ← Set.ncard_coe_finset]
  congr 1; ext p
  simp only [mem_coe, mem_filter, mem_product, Set.mem_ofPred, and_assoc]

/-- On a decidable adjacency relation, `G.edgeCountBetween A B` equals the filtered product
cardinality `#{p ∈ A ×ˢ B | G.Adj p.1 p.2}`. -/
theorem edgeCountBetween_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    G.edgeCountBetween A B = #{p ∈ A ×ˢ B | G.Adj p.1 p.2} := by
  rw [edgeCountBetween]; congr

/-- The ordered edge count between `A` and `B` is symmetric in `A` and `B`. -/
theorem edgeCountBetween_comm (G : SimpleGraph V) (A B : Finset V) :
    G.edgeCountBetween A B = G.edgeCountBetween B A := by
  classical
  rw [edgeCountBetween, edgeCountBetween]
  refine card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · intro p hp
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨p.swap, ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, Prod.swap_swap p⟩

/-- There are no edges leaving the empty vertex set. -/
@[simp] theorem edgeCountBetween_empty_left (G : SimpleGraph V) (B : Finset V) :
    G.edgeCountBetween ∅ B = 0 := by
  classical simp [edgeCountBetween]

/-- There are no edges entering the empty vertex set. -/
@[simp] theorem edgeCountBetween_empty_right (G : SimpleGraph V) (A : Finset V) :
    G.edgeCountBetween A ∅ = 0 := by
  classical simp [edgeCountBetween]

/-- The ordered edge count between `A` and `B` is the sum over `a ∈ A` of the number of neighbors
of `a` in `B`. -/
theorem edgeCountBetween_eq_sum_ncard (G : SimpleGraph V) (A B : Finset V) :
    G.edgeCountBetween A B = ∑ a ∈ A, (G.neighborSet a ∩ (B : Set V)).ncard := by
  classical
  rw [edgeCountBetween]
  have hbiUnion :
      {p ∈ A ×ˢ B | G.Adj p.1 p.2} =
        A.biUnion fun a ↦ ({a} : Finset V) ×ˢ {b ∈ B | G.Adj a b} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_singleton]
    exact ⟨fun ⟨⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, rfl, hb, hab⟩,
      fun ⟨_, ha, hEq, hb, hab⟩ ↦ ⟨⟨hEq ▸ ha, hb⟩, hEq ▸ hab⟩⟩
  rw [hbiUnion]
  have hdisj :
      (A : Set V).PairwiseDisjoint (fun a ↦ ({a} : Finset V) ×ˢ {b ∈ B | G.Adj a b}) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_product, mem_singleton] at hp₁ hp₂
    exact hne (hp₁.1.symm.trans hp₂.1)
  rw [card_biUnion hdisj]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [card_product, card_singleton, one_mul, ← Set.ncard_coe_finset]
  congr 1; ext b
  simp only [mem_coe, mem_filter, Set.mem_inter_iff, mem_neighborSet, and_comm]

/-- The empty graph `⊥` has zero edges between any two vertex subsets. -/
@[simp] theorem edgeCountBetween_bot (A B : Finset V) :
    (⊥ : SimpleGraph V).edgeCountBetween A B = 0 := by
  classical simp [edgeCountBetween]

/-- In the complete graph `⊤`, the ordered edge count between disjoint subsets `A` and `B` is
`#A * #B`. -/
theorem edgeCountBetween_top_of_disjoint {A B : Finset V} (h : Disjoint A B) :
    (⊤ : SimpleGraph V).edgeCountBetween A B = #A * #B := by
  classical
  rw [edgeCountBetween_eq_card_filter, filter_true_of_mem, card_product]
  intro p hp
  rw [mem_product] at hp
  exact fun heq ↦ Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)

/-- The ordered edge count between `A` and `B` is bounded above by `#A * #B`. -/
theorem edgeCountBetween_le_card_mul_card (G : SimpleGraph V) (A B : Finset V) :
    G.edgeCountBetween A B ≤ #A * #B := by
  classical
  rw [edgeCountBetween, ← card_product]
  exact card_filter_le _ _

/-- The ordered edge count is monotone in the graph and in both vertex subsets. -/
@[gcongr] theorem edgeCountBetween_mono {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    G₁.edgeCountBetween A₁ B₁ ≤ G₂.edgeCountBetween A₂ B₂ := by
  classical
  rw [edgeCountBetween, edgeCountBetween]
  refine card_le_card fun p hp ↦ ?_
  simp only [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hA hp.1.1, hB hp.1.2⟩, hG hp.2⟩

/-- Graph isomorphisms preserve ordered edge counts between mapped vertex subsets. -/
theorem Iso.edgeCountBetween_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (A B : Finset V) :
    H.edgeCountBetween (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) =
      G.edgeCountBetween A B := by
  classical
  rw [edgeCountBetween, edgeCountBetween]
  refine card_bij (fun q _ ↦ (φ.symm q.1, φ.symm q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product, mem_map, Equiv.coe_toEmbedding] at hq ⊢
    rcases hq with ⟨⟨⟨a, ha, haq⟩, ⟨b, hb, hbq⟩⟩, hadj⟩
    change φ a = q.1 at haq
    change φ b = q.2 at hbq
    have ha' : φ.symm q.1 = a := by rw [← haq]; exact φ.symm_apply_apply a
    have hb' : φ.symm q.2 = b := by rw [← hbq]; exact φ.symm_apply_apply b
    rw [ha', hb']
    exact ⟨⟨ha, hb⟩, φ.map_rel_iff.mp (by rw [haq, hbq]; exact hadj)⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (φ.symm.injective (congrArg Prod.fst h))
      (φ.symm.injective (congrArg Prod.snd h))
  · intro p hp
    simp only [mem_filter, mem_product, mem_map, Equiv.coe_toEmbedding] at hp ⊢
    refine ⟨(φ p.1, φ p.2), ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, φ.map_rel_iff.mpr hp.2⟩, ?_⟩
    exact Prod.ext (φ.symm_apply_apply p.1) (φ.symm_apply_apply p.2)

end EdgeCountBetween

/-! ### Section 2: Thomason's `(p, α)`-Jumbled Graphs -/

section Jumbled

variable {V : Type*}

/-- A simple graph `G` is **Thomason `(p, α)`-jumbled** if for all disjoint finite vertex subsets
`A, B : Finset V`,
`|(G.edgeCountBetween A B : ℝ) - p * #A * #B| ≤ α * Real.sqrt (#A * #B)`. -/
def IsJumbled (G : SimpleGraph V) (p α : ℝ) : Prop :=
  ∀ A B : Finset V, Disjoint A B →
    |(G.edgeCountBetween A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)| ≤
      α * Real.sqrt ((#A : ℝ) * (#B : ℝ))

/-- Definitional unfolding of `SimpleGraph.IsJumbled`. -/
lemma isJumbled_def (G : SimpleGraph V) (p α : ℝ) :
    G.IsJumbled p α =
      ∀ A B : Finset V, Disjoint A B →
        |(G.edgeCountBetween A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)| ≤
          α * Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by rfl

/-- Characterization of `SimpleGraph.IsJumbled`. -/
@[simp, grind =] theorem isJumbled_iff {G : SimpleGraph V} {p α : ℝ} :
    G.IsJumbled p α ↔
      ∀ A B : Finset V, Disjoint A B →
        |(G.edgeCountBetween A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)| ≤
          α * Real.sqrt ((#A : ℝ) * (#B : ℝ)) := Iff.rfl

/-- Increasing the discrepancy parameter `α` preserves `(p, α)`-jumbledness. -/
theorem IsJumbled.mono_alpha {G : SimpleGraph V} {p α₁ α₂ : ℝ}
    (h : G.IsJumbled p α₁) (hα : α₁ ≤ α₂) : G.IsJumbled p α₂ := fun A B hdisj ↦
  (h A B hdisj).trans (mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg _))

private lemma isJumbled_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {p α : ℝ} (hG : G.IsJumbled p α) : H.IsJumbled p α := by
  intro A B hdisj
  let A' : Finset V := A.map φ.symm.toEquiv.toEmbedding
  let B' : Finset V := B.map φ.symm.toEquiv.toEmbedding
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left] at hdisj ⊢
    intro v hvA hvB
    simp only [A', B', mem_map, Equiv.coe_toEmbedding] at hvA hvB
    rcases hvA with ⟨a, ha, rfl⟩
    rcases hvB with ⟨b, hb, hba⟩
    exact hdisj ha (φ.symm.injective hba ▸ hb)
  have hA' : A'.map φ.toEquiv.toEmbedding = A := by
    ext w
    simp only [A', mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ (φ.apply_symm_apply a ▸ h) ▸ ha,
      fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
  have hB' : B'.map φ.toEquiv.toEmbedding = B := by
    ext w
    simp only [B', mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ (φ.apply_symm_apply b ▸ h) ▸ hb,
      fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
  have hedge : H.edgeCountBetween A B = G.edgeCountBetween A' B' := by
    rw [← hA', ← hB', φ.edgeCountBetween_map A' B']
  rw [hedge, ← card_map φ.symm.toEquiv.toEmbedding, ← card_map φ.symm.toEquiv.toEmbedding]
  exact hG A' B' hdisj'

/-- Graph isomorphisms preserve and reflect `(p, α)`-jumbledness. -/
theorem Iso.isJumbled_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {p α : ℝ} : G.IsJumbled p α ↔ H.IsJumbled p α :=
  ⟨isJumbled_of_iso φ, isJumbled_of_iso φ.symm⟩

/-- The complete graph `⊤` is `(1, 0)`-jumbled. -/
theorem isJumbled_top_one_zero : (⊤ : SimpleGraph V).IsJumbled 1 0 := by
  intro A B hdisj
  rw [edgeCountBetween_top_of_disjoint hdisj]
  simp

/-- The empty graph `⊥` is `(0, 0)`-jumbled. -/
theorem isJumbled_bot_zero_zero : (⊥ : SimpleGraph V).IsJumbled 0 0 := by
  intro A B _
  simp

end Jumbled

/-! ### Section 3: Undirected Robust `(ν, τ)`-Expanders -/

section RobustExpander

variable {V : Type*} [Fintype V]

/-- The `ν`-**robust neighborhood** of a vertex subset `S : Finset V` in a finite simple graph `G`,
defined as the robust out-neighborhood of `S` in the bidirected digraph `G.toDigraph`. -/
noncomputable def robustNeighborhood (G : SimpleGraph V) (ν : ℝ) (S : Finset V) : Finset V :=
  G.toDigraph.robustOutNeighborhood ν S

/-- Definitional unfolding of `SimpleGraph.robustNeighborhood`. -/
lemma robustNeighborhood_def (G : SimpleGraph V) (ν : ℝ) (S : Finset V) :
    G.robustNeighborhood ν S = G.toDigraph.robustOutNeighborhood ν S := by rfl

/-- Membership characterization for `SimpleGraph.robustNeighborhood`: a vertex `v` lies in
`G.robustNeighborhood ν S` if and only if it has at least `ν * |V|` neighbors in `S`. -/
@[simp, grind =] theorem mem_robustNeighborhood_iff {G : SimpleGraph V} {ν : ℝ}
    {S : Finset V} {v : V} :
    v ∈ G.robustNeighborhood ν S ↔
      ν * (Fintype.card V : ℝ) ≤ ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) := by
  rw [robustNeighborhood_def, Digraph.mem_robustOutNeighborhood_iff]
  have hset : G.toDigraph.inNeighborSet v = G.neighborSet v := by
    ext u
    simp only [Digraph.mem_inNeighborSet_iff, toDigraph_adj, mem_neighborSet, adj_comm]
  rw [hset]

/-- A finite simple graph `G` on `V` is a **robust `(ν, τ)`-expander** if its bidirected digraph
`G.toDigraph` is a robust `(ν, τ)`-out-expander. -/
def IsRobustExpander (G : SimpleGraph V) (ν τ : ℝ) : Prop :=
  G.toDigraph.IsRobustOutExpander ν τ

/-- Definitional unfolding of `SimpleGraph.IsRobustExpander`. -/
lemma isRobustExpander_def (G : SimpleGraph V) (ν τ : ℝ) :
    G.IsRobustExpander ν τ = G.toDigraph.IsRobustOutExpander ν τ := by rfl

/-- Equivalence between undirected robust `(ν, τ)`-expansion of `G` and directed robust
`(ν, τ)`-out-expansion of `G.toDigraph`. -/
theorem isRobustExpander_iff_toDigraph_isRobustOutExpander {G : SimpleGraph V} {ν τ : ℝ} :
    G.IsRobustExpander ν τ ↔ G.toDigraph.IsRobustOutExpander ν τ := Iff.rfl

/-- Characterization of `SimpleGraph.IsRobustExpander` in terms of
`SimpleGraph.robustNeighborhood`. -/
@[simp, grind =] theorem isRobustExpander_iff {G : SimpleGraph V} {ν τ : ℝ} :
    G.IsRobustExpander ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(G.robustNeighborhood ν S) : ℝ) := by
  rw [isRobustExpander_def, Digraph.isRobustOutExpander_iff]
  rfl

/-- Subset-existence characterization of undirected robust `(ν, τ)`-expanders: `G` is a robust
`(ν, τ)`-expander if and only if for every `S : Finset V` with `τ * |V| ≤ #S ≤ (1 - τ) * |V|`,
there exists a subset `R : Finset V` of size at least `#S + ν * |V|` whose vertices each have at
least `ν * |V|` neighbors in `S`. -/
theorem isRobustExpander_iff_exists_subset {G : SimpleGraph V} {ν τ : ℝ} :
    G.IsRobustExpander ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        ∃ R : Finset V, (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#R : ℝ) ∧
          ∀ v ∈ R, ν * (Fintype.card V : ℝ) ≤ ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) := by
  rw [isRobustExpander_iff]
  refine ⟨fun h S hlow hhigh ↦ ⟨G.robustNeighborhood ν S, h S hlow hhigh,
      fun v hv ↦ mem_robustNeighborhood_iff.mp hv⟩, fun h S hlow hhigh ↦ ?_⟩
  obtain ⟨R, hRcard, hRdeg⟩ := h S hlow hhigh
  have hsub : R ⊆ G.robustNeighborhood ν S := fun v hv ↦ mem_robustNeighborhood_iff.mpr (hRdeg v hv)
  have hle : (#R : ℝ) ≤ (#(G.robustNeighborhood ν S) : ℝ) := by exact_mod_cast card_le_card hsub
  exact hRcard.trans hle

/-- Robust expansion is monotone in the graph `G` and the threshold `τ`, and antitone in the
expansion parameter `ν`. -/
theorem IsRobustExpander.mono {G₁ G₂ : SimpleGraph V} {ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : G₁.IsRobustExpander ν₁ τ₁) (hG : G₁ ≤ G₂) (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    G₂.IsRobustExpander ν₂ τ₂ :=
  Digraph.IsRobustOutExpander.mono h (toDigraph_mono hG) hν hτ

/-- Graph isomorphisms preserve and reflect robust `(ν, τ)`-expansion. -/
theorem Iso.isRobustExpander_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {ν τ : ℝ} : G.IsRobustExpander ν τ ↔ H.IsRobustExpander ν τ :=
  Digraph.Iso.isRobustOutExpander_iff (D := G.toDigraph) (E := H.toDigraph) φ

end RobustExpander

/-! ### Section 4: Jumbled Graphs Are Robust Expanders and Small-Order Sharpness -/

section JumbledToRobustExpander

/-- **Jumbled graphs are robust expanders (floor form)**: if `G` is `(p, ε * p * |V|)`-jumbled with
`0 < p ≤ 1`, `0 ≤ ε`, `0 < τ`, `1 ≤ ⌊τ * |V| / 4⌋₊`, and
`0 < ν < p * (⌊τ * |V| / 4⌋₊ / |V| - ε)`, then `G` is a robust `(ν, τ)`-expander. -/
theorem IsJumbled.isRobustExpander_of_floor {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p ε ν τ : ℝ} (hG : G.IsJumbled p (ε * p * Fintype.card V))
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hfloor : 1 ≤ ⌊τ * (Fintype.card V : ℝ) / 4⌋₊)
    (hν : 0 < ν)
    (hν_lt : ν < p * ((⌊τ * (Fintype.card V : ℝ) / 4⌋₊ : ℝ) / (Fintype.card V : ℝ) - ε)) :
    G.IsRobustExpander ν τ := by
  classical
  rw [isRobustExpander_iff]
  set n : ℝ := (Fintype.card V : ℝ)
  set k : ℕ := ⌊τ * n / 4⌋₊
  have hk_pos_nat : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hfloor
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hk_le : (k : ℝ) ≤ τ * n / 4 := Nat.floor_le (by positivity)
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := le_antisymm (not_lt.mp h) hn_nn
    rw [hn0, mul_zero, zero_div] at hk_le
    linarith
  have hν_lt_tau4 : ν < τ / 4 := by
    have hdiff_pos : 0 < (k : ℝ) / n - ε := by
      by_contra h
      have hle : p * ((k : ℝ) / n - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp h)
      linarith
    have h1 : p * ((k : ℝ) / n - ε) ≤ (k : ℝ) / n - ε :=
      mul_le_of_le_one_left hdiff_pos.le hp1
    have h2 : (k : ℝ) / n ≤ τ / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  intro S hlow hhigh
  have hk_le_S : k ≤ #S := by
    have hk_le_Sr : (k : ℝ) ≤ (#S : ℝ) := by linarith
    exact_mod_cast hk_le_Sr
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hk_le_S
  let T : Finset V :=
    (univ \ S').filter fun v ↦ ((G.neighborSet v ∩ (S' : Set V)).ncard : ℝ) < ν * n
  have hT_lt_k : #T < k := by
    by_contra hT_ge
    obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq (not_lt.mp hT_ge)
    have hdisj : Disjoint S' T' := by
      rw [Finset.disjoint_left]
      intro v hvS' hvT'
      have hvT : v ∈ T := hT'sub hvT'
      exact (mem_sdiff.mp (mem_filter.mp hvT).1).2 hvS'
    have hjumb := hG S' T' hdisj
    rw [hS'card, hT'card, Real.sqrt_mul_self hk_pos.le] at hjumb
    have hlow_e : p * (k : ℝ) * (k : ℝ) - ε * p * n * (k : ℝ) ≤ (G.edgeCountBetween S' T' : ℝ) := by
      linarith [(abs_le.mp hjumb).1]
    have hhigh_e : (G.edgeCountBetween S' T' : ℝ) ≤ (k : ℝ) * (ν * n) := by
      rw [edgeCountBetween_comm, edgeCountBetween_eq_sum_ncard, Nat.cast_sum]
      calc
        ∑ v ∈ T', ((G.neighborSet v ∩ (S' : Set V)).ncard : ℝ)
            ≤ ∑ _v ∈ T', (ν * n) :=
          sum_le_sum fun v hv ↦ le_of_lt (mem_filter.mp (hT'sub hv)).2
        _ = (k : ℝ) * (ν * n) := by rw [sum_const, hT'card, nsmul_eq_mul]
    have hmul : p * ((k : ℝ) / n - ε) * (k : ℝ) * n ≤ ν * (k : ℝ) * n := by
      have hrew :
          p * ((k : ℝ) / n - ε) * (k : ℝ) * n = p * (k : ℝ) * (k : ℝ) - ε * p * n * (k : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hkn_pos : 0 < (k : ℝ) * n := mul_pos hk_pos hn_pos
    have hcontr : p * ((k : ℝ) / n - ε) ≤ ν := by
      nlinarith [mul_assoc (p * ((k : ℝ) / n - ε)) (k : ℝ) n, mul_assoc ν (k : ℝ) n]
    linarith
  let R : Finset V := (univ \ S') \ T
  have hR_sub : R ⊆ G.robustNeighborhood ν S := by
    intro v hv
    rw [mem_robustNeighborhood_iff]
    have hv_sdiff : v ∈ univ \ S' := (mem_sdiff.mp hv).1
    have hv_notT : v ∉ T := (mem_sdiff.mp hv).2
    have hdeg_S' : ν * n ≤ ((G.neighborSet v ∩ (S' : Set V)).ncard : ℝ) := by
      by_contra hlt
      exact hv_notT (mem_filter.mpr ⟨hv_sdiff, not_le.mp hlt⟩)
    have hnc_le : (G.neighborSet v ∩ (S' : Set V)).ncard ≤
        (G.neighborSet v ∩ (S : Set V)).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (coe_subset.mpr hS'sub)) (Set.toFinite _)
    exact hdeg_S'.trans (by exact_mod_cast hnc_le)
  have hT_sub : T ⊆ univ \ S' := filter_subset _ _
  have hR_card_nat : #R + #T + k = Fintype.card V := by
    have h1 : #R + #T = #(univ \ S') := card_sdiff_add_card_eq_card hT_sub
    have h2 : #(univ \ S') + #S' = #(univ : Finset V) :=
      card_sdiff_add_card_eq_card (subset_univ S')
    rw [card_univ, hS'card] at h2
    omega
  have hR_card : (#R : ℝ) = n - (k : ℝ) - (#T : ℝ) := by
    have hR_cast : (#R : ℝ) + (#T : ℝ) + (k : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hR_card_nat
    linarith
  have hT_le_r : (#T : ℝ) ≤ (k : ℝ) := by exact_mod_cast hT_lt_k.le
  have hRN_ge : (#R : ℝ) ≤ (#(G.robustNeighborhood ν S) : ℝ) := by
    exact_mod_cast card_le_card hR_sub
  nlinarith

/-- **Jumbled graphs are robust expanders (exact divisibility form)**: if `G` is
`(p, ε * p * |V|)`-jumbled with `0 < p ≤ 1`, `0 ≤ ε`, `0 < τ`,
`∃ m : ℕ, 1 ≤ m ∧ τ * |V| = 4 * m`, and `0 < ν < p * (τ / 4 - ε)`, then `G` is a robust
`(ν, τ)`-expander. -/
theorem IsJumbled.isRobustExpander_of_four_dvd_tau_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p ε ν τ : ℝ}
    (hG : G.IsJumbled p (ε * p * Fintype.card V))
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hm : ∃ m : ℕ, 1 ≤ m ∧ τ * (Fintype.card V : ℝ) = 4 * m)
    (hν : 0 < ν) (hν_lt : ν < p * (τ / 4 - ε)) :
    G.IsRobustExpander ν τ := by
  rcases hm with ⟨m, hm1, hmeq⟩
  have hdiv : τ * (Fintype.card V : ℝ) / 4 = (m : ℝ) := by linarith
  have hfloor_eq : ⌊τ * (Fintype.card V : ℝ) / 4⌋₊ = m := by
    rw [hdiv, Nat.floor_natCast]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmeq
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    linarith
  have hfrac : (⌊τ * (Fintype.card V : ℝ) / 4⌋₊ : ℝ) / (Fintype.card V : ℝ) = τ / 4 := by
    rw [hfloor_eq, ← hdiv]
    field_simp [hn_ne]
  exact hG.isRobustExpander_of_floor hp hp1 hε hτ (hfloor_eq ▸ hm1) hν (hfrac.symm ▸ hν_lt)

/-- **Small-order counterexample to unguarded jumbled-to-robust-expander implication**: without
the hypothesis `1 ≤ ⌊τ * n / 4⌋₊`, the implication fails on `K_2` (`Fin 2`) with `p = 99 / 100`,
`ε = 1 / 198`, `α = 1 / 100`, `τ = 1 / 2`, and `ν = 1 / 10` (witnessed by `S = {0}`). -/
theorem not_forall_isRobustExpander_of_isJumbled :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p α ε ν τ : ℝ),
      0 < p → p < 1 → 0 < α → 0 < ε → α = ε * p * n → G.IsJumbled p α →
      0 < ν → ν < p * (τ / 4 - ε) → 0 < τ → τ < 1 → G.IsRobustExpander ν τ := by
  intro hall
  have hjumb : (⊤ : SimpleGraph (Fin 2)).IsJumbled (99 / 100) (1 / 100) := by
    intro A B hdisj
    rw [edgeCountBetween_top_of_disjoint hdisj, Nat.cast_mul]
    have hcard_sum : #A + #B ≤ 2 := by
      have hunion := card_union_of_disjoint hdisj
      have hle : #(A ∪ B) ≤ 2 := (card_le_univ _).trans_eq (by simp)
      omega
    have hcases : #A = 0 ∨ #B = 0 ∨ (#A = 1 ∧ #B = 1) := by omega
    rcases hcases with hA0 | hB0 | ⟨hA1, hB1⟩
    · simp [hA0]
    · simp [hB0]
    · simp only [hA1, hB1, Nat.cast_one, mul_one, Real.sqrt_one]
      norm_num
  have hexp := hall 2 ⊤ (99 / 100) (1 / 100) (1 / 198) (1 / 10) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hjumb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS := (isRobustExpander_iff.mp hexp) ({0} : Finset (Fin 2)) (by norm_num) (by norm_num)
  have h0_notMem : (0 : Fin 2) ∉ (⊤ : SimpleGraph (Fin 2)).robustNeighborhood (1 / 10) {0} := by
    rw [mem_robustNeighborhood_iff]
    have hemp : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 ∩ (({0} : Finset (Fin 2)) : Set (Fin 2)) =
        ∅ := by
      ext v
      simp only [Set.mem_inter_iff, mem_neighborSet, top_adj, mem_coe, mem_singleton,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hne rfl
      exact hne rfl
    rw [hemp, Set.ncard_empty]
    norm_num
  have hsub : (⊤ : SimpleGraph (Fin 2)).robustNeighborhood (1 / 10) {0} ⊆ {1} := by
    intro v hv
    fin_cases v
    · exact (h0_notMem hv).elim
    · simp
  have hcard_le : (#((⊤ : SimpleGraph (Fin 2)).robustNeighborhood (1 / 10) {0}) : ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_singleton _)
  norm_num at hS
  linarith

end JumbledToRobustExpander

/-! ### Section 5: Nontrivial Witnesses on `Fin 4` -/

section NontrivialWitnesses

/-- Positive non-vacuity witness on `Fin 4`: the complete graph `⊤` is `(1, 0)`-jumbled. -/
theorem isJumbled_top_fin4 : (⊤ : SimpleGraph (Fin 4)).IsJumbled 1 0 :=
  isJumbled_top_one_zero

/-- Negative non-tautology witness on `Fin 4`: the empty graph `⊥` is not `(1, 0)`-jumbled. -/
theorem not_isJumbled_bot_fin4 : ¬ (⊥ : SimpleGraph (Fin 4)).IsJumbled 1 0 := by
  intro h
  have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by decide
  have h0 := h {0, 1} {2, 3} hdisj
  simp only [edgeCountBetween_bot, Nat.cast_zero, zero_mul] at h0
  norm_num at h0

/-- Positive non-vacuity witness on `Fin 4`: the complete graph `⊤` is a robust
`(1 / 4, 1 / 2)`-expander. -/
theorem isRobustExpander_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsRobustExpander (1 / 4) (1 / 2) := by
  rw [isRobustExpander_iff_toDigraph_isRobustOutExpander, toDigraph_top_eq_loopless_top]
  exact Digraph.isRobustOutExpander_top_loopless_fin4

/-- Negative non-tautology witness on `Fin 4`: the empty graph `⊥` is not a robust
`(1 / 4, 1 / 2)`-expander. -/
theorem not_isRobustExpander_bot_fin4 :
    ¬ (⊥ : SimpleGraph (Fin 4)).IsRobustExpander (1 / 4) (1 / 2) := by
  intro hexp
  have h := (isRobustExpander_iff.mp hexp) ({0, 1} : Finset (Fin 4)) (by norm_num) (by norm_num)
  have hemp :
      (⊥ : SimpleGraph (Fin 4)).robustNeighborhood (1 / 4) ({0, 1} : Finset (Fin 4)) = ∅ := by
    ext v
    simp only [mem_robustNeighborhood_iff, notMem_empty, iff_false, not_le,
      neighborSet_bot, Set.empty_inter, Set.ncard_empty, Nat.cast_zero]
    norm_num
  rw [hemp, card_empty] at h
  norm_num at h

end NontrivialWitnesses

end SimpleGraph
