module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Dominating Graphs, Bipartite Parity, and Brouwer's Theorem

Reusable reconfiguration theory for dominating graphs of simple graphs on canonical
Mathlib `SimpleGraph` carriers:

1. **Dominating graphs and bounded-cardinality subgraphs**:
   the infinite/general dominating graph `SimpleGraph.dominatingGraph` on `{S : Set V //
   H.IsDominatingSet S}` with adjacency `X ∆ Y = {v}`, its finite-set counterpart
   `SimpleGraph.dominatingGraphFinset` on `H.dominatingFinsets`, graph-isomorphism covariance,
   the canonical isomorphism `SimpleGraph.dominatingGraphIsoFinset`, and the $k$-dominating
   induced subgraph `SimpleGraph.kDominatingGraph`.
2. **Bipartiteness and Hamiltonian parity obstructions**:
   the canonical `Bool`-coloring `SimpleGraph.dominatingGraphFinsetColoring` by subset-size
   parity, bipartiteness of dominating graphs, and general parity and color-imbalance obstructions
   for Hamiltonian cycles and Hamiltonian paths in bipartite graphs.
3. **Brouwer's parity theorem and non-Hamiltonicity**:
   Brouwer's theorem that every finite simple graph has an odd number of dominating sets (via the
   `Prod.swap` involution on non-adjacent disjoint pairs `(X, Y)`), and the immediate corollary
   that no finite dominating graph admits a Hamiltonian cycle.
4. **Traceability base cases and concrete witnesses**:
   Hamiltonian paths in `SimpleGraph.pathGraph m` (`1 ≤ m`) and in `H.dominatingGraph` for
   `Subsingleton V` and `pathGraph 2`, threshold witnesses for `SimpleGraph.kDominatingGraph` on
   `pathGraph 2` (`k = 1` vs. `k = 2`), and non-traceability of `(cycleGraph 4).dominatingGraph`
   via the bipartite imbalance bound.

## Main declarations

- **Dominating graphs**: `SimpleGraph.dominatingGraph`, `SimpleGraph.dominatingGraph_def`,
  `SimpleGraph.dominatingGraph_adj`, `SimpleGraph.dominatingGraph_adj_iff_insert_or_sdiff`,
  `SimpleGraph.dominatingGraph_adj_of_insert`, `SimpleGraph.dominatingGraph_adj_of_sdiff`,
  `SimpleGraph.Iso.dominatingGraphIso`, `SimpleGraph.dominatingGraphFinset`,
  `SimpleGraph.dominatingGraphFinset_def`, `SimpleGraph.dominatingGraphFinset_adj`,
  `SimpleGraph.dominatingGraphIsoFinset`, `SimpleGraph.Iso.dominatingGraphFinsetIso`,
  `SimpleGraph.hasHamiltonianPath_dominatingGraph_iff_finset`, `SimpleGraph.kDominatingGraph`,
  `SimpleGraph.kDominatingGraph_def`, `SimpleGraph.kDominatingGraph_adj`,
  `SimpleGraph.kDominatingGraphIsoOfCardLe`.
- **Bipartiteness and parity obstructions**: `SimpleGraph.dominatingGraphFinsetColoring`,
  `SimpleGraph.isBipartite_dominatingGraphFinset`, `SimpleGraph.isBipartite_dominatingGraph`,
  `SimpleGraph.isBipartite_kDominatingGraph`,
  `SimpleGraph.even_card_of_isBipartite_of_isHamiltonianCycle`,
  `SimpleGraph.abs_sum_coloring_bool_eq_of_preconnected`,
  `SimpleGraph.abs_sum_coloring_bool_le_one_of_hasHamiltonianPath`.
- **Brouwer's theorem and no Hamilton cycles**: `SimpleGraph.odd_card_dominatingFinsets`,
  `SimpleGraph.odd_natCard_dominatingGraph`,
  `SimpleGraph.not_exists_isHamiltonianCycle_dominatingGraphFinset`,
  `SimpleGraph.not_exists_isHamiltonianCycle_dominatingGraph`,
  `SimpleGraph.not_isHamiltonian_dominatingGraphFinset_of_two_le`,
  `SimpleGraph.not_isHamiltonian_dominatingGraphFinset_of_ne_bot`.
- **Base cases and concrete witnesses**: `SimpleGraph.hasHamiltonianPath_pathGraph`,
  `SimpleGraph.not_hasHamiltonianPath_pathGraph_zero`,
  `SimpleGraph.hasHamiltonianPath_dominatingGraph_of_subsingleton`,
  `SimpleGraph.hasHamiltonianPath_dominatingGraph_pathGraph_two`,
  `SimpleGraph.not_hasHamiltonianPath_kDominatingGraph_pathGraph_two_one`,
  `SimpleGraph.hasHamiltonianPath_kDominatingGraph_pathGraph_two_two`,
  `SimpleGraph.not_hasHamiltonianPath_dominatingGraph_cycleGraph_four`.
-/

@[expose] public section

open scoped symmDiff

namespace SimpleGraph

/-! ### 1. Dominating Graphs and Bounded-Cardinality Subgraphs -/

section DominatingGraph

variable {V W : Type*}

private lemma symmDiff_set_eq_singleton_iff (X Y : Set V) (v : V) :
    X ∆ Y = {v} ↔ (v ∉ X ∧ Y = insert v X) ∨ (v ∈ X ∧ Y = X \ {v}) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv : v ∈ X ∆ Y := h ▸ Set.mem_singleton v
    rw [Set.mem_symmDiff] at hv
    rcases hv with ⟨hvX, hvY⟩ | ⟨hvY, hvX⟩
    · refine Or.inr ⟨hvX, Set.ext fun w ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp [hvY]
      · have hnw : w ∉ X ∆ Y := by simp [h, hwv]
        rw [Set.mem_symmDiff] at hnw
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, hwv, not_false_eq_true, and_true]
        tauto
    · refine Or.inl ⟨hvX, Set.ext fun w ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp [hvY]
      · have hnw : w ∉ X ∆ Y := by simp [h, hwv]
        rw [Set.mem_symmDiff] at hnw
        simp only [Set.mem_insert_iff, hwv, false_or]
        tauto
  · rintro (⟨hvX, rfl⟩ | ⟨hvX, rfl⟩)
    · ext w; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hwv : w = v
      · subst hwv; simp [hvX]
      · simp [hwv]
    · ext w; simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hwv : w = v
      · subst hwv; simp [hvX]
      · simp [hwv]

private lemma symmDiff_finset_eq_singleton_iff [DecidableEq V] (X Y : Finset V) (v : V) :
    X ∆ Y = {v} ↔ (v ∉ X ∧ Y = insert v X) ∨ (v ∈ X ∧ Y = X.erase v) := by
  rw [← Finset.coe_inj, Finset.coe_symmDiff, Finset.coe_singleton,
    symmDiff_set_eq_singleton_iff]
  simp [← Finset.coe_inj, Finset.coe_erase]

/-- The **dominating graph** $\mathcal{G}_{\mathrm{dom}}(H)$ of a simple graph `H`: its vertices
are the dominating subsets `{S : Set V // H.IsDominatingSet S}` of `H`, and two dominating sets are
adjacent iff their symmetric difference is a singleton `{v}` (equivalently, one is obtained from
the other by inserting or removing a single vertex). -/
def dominatingGraph (H : SimpleGraph V) : SimpleGraph {S : Set V // H.IsDominatingSet S} where
  Adj X Y := ∃ v : V, X.1 ∆ Y.1 = {v}
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, by simpa [symmDiff_comm] using hv⟩⟩
  loopless := ⟨fun _ ⟨v, hv⟩ ↦ by simp at hv⟩

lemma dominatingGraph_def (H : SimpleGraph V) :
    H.dominatingGraph =
      { Adj := fun X Y ↦ ∃ v : V, X.1 ∆ Y.1 = {v}
        symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, by simpa [symmDiff_comm] using hv⟩⟩
        loopless := ⟨fun _ ⟨v, hv⟩ ↦ by simp at hv⟩ } := rfl

@[simp, grind =]
lemma dominatingGraph_adj (H : SimpleGraph V) (X Y : {S : Set V // H.IsDominatingSet S}) :
    H.dominatingGraph.Adj X Y ↔ ∃ v : V, X.1 ∆ Y.1 = {v} := Iff.rfl

/-- Two dominating sets are adjacent in `H.dominatingGraph` iff one is obtained from the other
by inserting a new vertex or removing an existing vertex. -/
theorem dominatingGraph_adj_iff_insert_or_sdiff (H : SimpleGraph V)
    (X Y : {S : Set V // H.IsDominatingSet S}) :
    H.dominatingGraph.Adj X Y ↔
      (∃ v ∉ X.1, Y.1 = insert v X.1) ∨ (∃ v ∈ X.1, Y.1 = X.1 \ {v}) := by
  rw [dominatingGraph_adj]
  simp only [symmDiff_set_eq_singleton_iff, exists_or]

lemma dominatingGraph_adj_of_insert {H : SimpleGraph V}
    {X Y : {S : Set V // H.IsDominatingSet S}} {v : V} (hv : v ∉ X.1)
    (hY : Y.1 = insert v X.1) : H.dominatingGraph.Adj X Y :=
  (H.dominatingGraph_adj_iff_insert_or_sdiff X Y).mpr (Or.inl ⟨v, hv, hY⟩)

lemma dominatingGraph_adj_of_sdiff {H : SimpleGraph V}
    {X Y : {S : Set V // H.IsDominatingSet S}} {v : V} (hv : v ∈ X.1)
    (hY : Y.1 = X.1 \ {v}) : H.dominatingGraph.Adj X Y :=
  (H.dominatingGraph_adj_iff_insert_or_sdiff X Y).mpr (Or.inr ⟨v, hv, hY⟩)

/-- A graph isomorphism `H₁ ≃g H₂` induces an isomorphism `H₁.dominatingGraph ≃g
H₂.dominatingGraph` via direct image. -/
def Iso.dominatingGraphIso {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    H₁.dominatingGraph ≃g H₂.dominatingGraph where
  toEquiv :=
    { toFun := fun X ↦ ⟨e '' X.1, (e.isDominatingSet_image_iff X.1).mpr X.2⟩
      invFun := fun Y ↦ ⟨e.symm '' Y.1, (e.symm.isDominatingSet_image_iff Y.1).mpr Y.2⟩
      left_inv := fun X ↦ Subtype.ext <| by simp [Set.image_image]
      right_inv := fun Y ↦ Subtype.ext <| by simp [Set.image_image] }
  map_rel_iff' {X Y} := by
    simp only [Equiv.coe_fn_mk, dominatingGraph_adj, ← Set.image_symmDiff e.injective]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e v, by rw [hv, Set.image_singleton]⟩⟩
    have := congrArg (e.symm '' ·) hw
    simpa [Set.image_image] using this

@[simp]
lemma Iso.dominatingGraphIso_apply_coe {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (X : {S : Set V // H₁.IsDominatingSet S}) :
    (e.dominatingGraphIso X).1 = e '' X.1 := rfl

@[simp]
lemma Iso.dominatingGraphIso_symm_apply_coe {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (Y : {S : Set W // H₂.IsDominatingSet S}) :
    (e.dominatingGraphIso.symm Y).1 = e.symm '' Y.1 := rfl

/-- The **finset dominating graph** of a finite simple graph `H` on vertex type
`H.dominatingFinsets`: two dominating finsets are adjacent iff their symmetric difference is a
singleton `{v}`. -/
def dominatingGraphFinset [Fintype V] (H : SimpleGraph V) : SimpleGraph H.dominatingFinsets where
  Adj X Y := ∃ v : V, (X.1 : Set V) ∆ (Y.1 : Set V) = {v}
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, by simpa [symmDiff_comm] using hv⟩⟩
  loopless := ⟨fun _ ⟨v, hv⟩ ↦ by simp at hv⟩

lemma dominatingGraphFinset_def [Fintype V] (H : SimpleGraph V) :
    H.dominatingGraphFinset =
      { Adj := fun X Y ↦ ∃ v : V, (X.1 : Set V) ∆ (Y.1 : Set V) = {v}
        symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, by simpa [symmDiff_comm] using hv⟩⟩
        loopless := ⟨fun _ ⟨v, hv⟩ ↦ by simp at hv⟩ } := rfl

@[simp, grind =]
lemma dominatingGraphFinset_adj [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X Y : H.dominatingFinsets) :
    H.dominatingGraphFinset.Adj X Y ↔ ∃ v : V, X.1 ∆ Y.1 = {v} := by
  simp [dominatingGraphFinset, ← Finset.coe_inj]

/-- Decidable adjacency instance for `SimpleGraph.dominatingGraphFinset`. -/
instance instDecidableRelDominatingGraphFinsetAdj [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : DecidableRel H.dominatingGraphFinset.Adj := fun X Y ↦
  decidable_of_iff (∃ v : V, X.1 ∆ Y.1 = {v}) (H.dominatingGraphFinset_adj X Y).symm

/-- Canonical graph isomorphism between `H.dominatingGraph` and `H.dominatingGraphFinset` for
a finite vertex type `V`. -/
noncomputable def dominatingGraphIsoFinset [Fintype V] (H : SimpleGraph V) :
    H.dominatingGraph ≃g H.dominatingGraphFinset where
  toEquiv :=
    { toFun := fun X ↦ by
        classical
        exact ⟨X.1.toFinset, (H.mem_dominatingFinsets _).mpr <| by simpa using X.2⟩
      invFun := fun D ↦ ⟨(D.1 : Set V), (H.mem_dominatingFinsets D.1).mp D.2⟩
      left_inv := fun X ↦ Subtype.ext <| by classical simp
      right_inv := fun D ↦ Subtype.ext <| by
        classical exact Finset.coe_injective (by simp) }
  map_rel_iff' {X Y} := by
    classical
    simp only [Equiv.coe_fn_mk, dominatingGraphFinset, dominatingGraph_adj, Set.coe_toFinset]

@[simp]
lemma coe_dominatingGraphIsoFinset_apply [Fintype V] (H : SimpleGraph V)
    (X : {S : Set V // H.IsDominatingSet S}) :
    ((H.dominatingGraphIsoFinset X).1 : Set V) = X.1 := by
  classical simp [dominatingGraphIsoFinset]

@[simp]
lemma dominatingGraphIsoFinset_symm_apply_coe [Fintype V] (H : SimpleGraph V)
    (D : H.dominatingFinsets) :
    (H.dominatingGraphIsoFinset.symm D).1 = (D.1 : Set V) := rfl

/-- Graph isomorphism covariance for `SimpleGraph.dominatingGraphFinset`. -/
def Iso.dominatingGraphFinsetIso [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    H₁.dominatingGraphFinset ≃g H₂.dominatingGraphFinset where
  toEquiv :=
    { toFun := fun X ↦ ⟨X.1.map e.toEquiv.toEmbedding, (H₂.mem_dominatingFinsets _).mpr <| by
        simpa [Finset.coe_map] using
          (e.isDominatingSet_image_iff (X.1 : Set V)).mpr ((H₁.mem_dominatingFinsets _).mp X.2)⟩
      invFun := fun Y ↦ ⟨Y.1.map e.symm.toEquiv.toEmbedding, (H₁.mem_dominatingFinsets _).mpr <| by
        simpa [Finset.coe_map] using
          (e.symm.isDominatingSet_image_iff (Y.1 : Set W)).mpr
            ((H₂.mem_dominatingFinsets _).mp Y.2)⟩
      left_inv := fun X ↦ Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
      right_inv := fun Y ↦ Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp }
  map_rel_iff' {X Y} := by
    simp only [dominatingGraphFinset, RelIso.coe_fn_toEquiv, Equiv.coe_fn_mk, Finset.coe_map,
      Equiv.coe_toEmbedding, ← Set.image_symmDiff e.injective]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e v, by rw [hv, Set.image_singleton]⟩⟩
    have := congrArg (e.symm '' ·) hw
    simpa [Set.image_image] using this

@[simp]
lemma Iso.dominatingGraphFinsetIso_apply_coe [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (X : H₁.dominatingFinsets) :
    (e.dominatingGraphFinsetIso X).1 = X.1.map e.toEquiv.toEmbedding := rfl

@[simp]
lemma Iso.dominatingGraphFinsetIso_symm_apply_coe [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (Y : H₂.dominatingFinsets) :
    (e.dominatingGraphFinsetIso.symm Y).1 = Y.1.map e.symm.toEquiv.toEmbedding := rfl

/-- On a finite vertex type, `H.dominatingGraph` has a Hamiltonian path iff
`H.dominatingGraphFinset` does. -/
theorem hasHamiltonianPath_dominatingGraph_iff_finset [Fintype V] (H : SimpleGraph V)
    [DecidableEq {S : Set V // H.IsDominatingSet S}]
    [DecidableEq H.dominatingFinsets] :
    H.dominatingGraph.HasHamiltonianPath ↔ H.dominatingGraphFinset.HasHamiltonianPath :=
  H.dominatingGraphIsoFinset.hasHamiltonianPath_iff

/-- The **$k$-dominating graph** $\mathcal{G}_{\mathrm{dom}}^k(H)$ of a finite graph `H`: the
subgraph of `H.dominatingGraphFinset` induced by dominating sets of cardinality at most `k`. -/
def kDominatingGraph [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    SimpleGraph {D : H.dominatingFinsets // D.1.card ≤ k} :=
  H.dominatingGraphFinset.induce {D | D.1.card ≤ k}

lemma kDominatingGraph_def [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    H.kDominatingGraph k = H.dominatingGraphFinset.induce {D | D.1.card ≤ k} := rfl

@[simp, grind =]
lemma kDominatingGraph_adj [Fintype V] (H : SimpleGraph V) (k : ℕ)
    (X Y : {D : H.dominatingFinsets // D.1.card ≤ k}) :
    (H.kDominatingGraph k).Adj X Y ↔ H.dominatingGraphFinset.Adj X.1 Y.1 := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.kDominatingGraph`. -/
instance instDecidableRelKDominatingGraphAdj [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (k : ℕ) : DecidableRel (H.kDominatingGraph k).Adj := fun X Y ↦
  inferInstanceAs (Decidable (H.dominatingGraphFinset.Adj X.1 Y.1))

/-- When `Fintype.card V ≤ k`, every dominating finset has cardinality at most `k`, so
`H.kDominatingGraph k` is isomorphic to `H.dominatingGraph`. -/
noncomputable def kDominatingGraphIsoOfCardLe [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : H.kDominatingGraph k ≃g H.dominatingGraph where
  toEquiv :=
    { toFun := fun X ↦ H.dominatingGraphIsoFinset.symm X.1
      invFun := fun S ↦ ⟨H.dominatingGraphIsoFinset S,
        (H.dominatingGraphIsoFinset S).1.card_le_univ.trans hk⟩
      left_inv := fun X ↦ Subtype.ext (H.dominatingGraphIsoFinset.apply_symm_apply X.1)
      right_inv := fun S ↦ H.dominatingGraphIsoFinset.symm_apply_apply S }
  map_rel_iff' {X Y} := by
    change H.dominatingGraph.Adj (H.dominatingGraphIsoFinset.symm X.1)
      (H.dominatingGraphIsoFinset.symm Y.1) ↔ (H.kDominatingGraph k).Adj X Y
    rw [kDominatingGraph_adj, H.dominatingGraphIsoFinset.symm.map_rel_iff]

@[simp]
lemma kDominatingGraphIsoOfCardLe_apply_coe [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) (X : {D : H.dominatingFinsets // D.1.card ≤ k}) :
    (H.kDominatingGraphIsoOfCardLe hk X).1 = (X.1.1 : Set V) := rfl

@[simp]
lemma kDominatingGraphIsoOfCardLe_symm_apply_coe [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) (S : {S : Set V // H.IsDominatingSet S}) :
    (((H.kDominatingGraphIsoOfCardLe hk).symm S).1.1 : Set V) = S.1 := by
  simp [kDominatingGraphIsoOfCardLe]

end DominatingGraph

/-! ### 2. Bipartiteness and General Hamiltonian Parity Obstructions -/

section BipartiteParity

variable {V : Type*}

/-- Canonical proper `Bool`-coloring of `H.dominatingGraphFinset` given by the parity of the
cardinality of each dominating finset. -/
noncomputable def dominatingGraphFinsetColoring [Fintype V] (H : SimpleGraph V) :
    H.dominatingGraphFinset.Coloring Bool :=
  Coloring.mk (fun D ↦ decide (Even D.1.card)) fun {X Y} hadj ↦ by
    classical
    rw [dominatingGraphFinset_adj] at hadj
    obtain ⟨v, hv⟩ := hadj
    have hne : Even X.1.card ↔ ¬ Even Y.1.card := by
      rw [symmDiff_finset_eq_singleton_iff] at hv
      rcases hv with ⟨hvX, hY⟩ | ⟨hvX, hY⟩
      · rw [hY, Finset.card_insert_of_notMem hvX, Nat.even_add_one, not_not]
      · have hX : X.1 = insert v Y.1 := by rw [hY, Finset.insert_erase hvX]
        have hvY : v ∉ Y.1 := by rw [hY]; exact Finset.notMem_erase v X.1
        rw [hX, Finset.card_insert_of_notMem hvY, Nat.even_add_one]
    by_cases h : Even Y.1.card <;> simp [hne, h]

@[simp]
lemma dominatingGraphFinsetColoring_apply [Fintype V] (H : SimpleGraph V)
    (D : H.dominatingFinsets) :
    H.dominatingGraphFinsetColoring D = decide (Even D.1.card) := rfl

/-- The finite dominating graph `H.dominatingGraphFinset` is bipartite. -/
theorem isBipartite_dominatingGraphFinset [Fintype V] (H : SimpleGraph V) :
    H.dominatingGraphFinset.IsBipartite := by
  simpa using H.dominatingGraphFinsetColoring.colorable

/-- For every finite vertex type `V`, `H.dominatingGraph` is bipartite. -/
theorem isBipartite_dominatingGraph [Finite V] (H : SimpleGraph V) :
    H.dominatingGraph.IsBipartite := by
  cases nonempty_fintype V
  let c : H.dominatingGraph.Coloring Bool :=
    H.dominatingGraphFinsetColoring.comp H.dominatingGraphIsoFinset.toHom
  simpa using c.colorable

/-- Every `k`-dominating graph `H.kDominatingGraph k` is bipartite. -/
theorem isBipartite_kDominatingGraph [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    (H.kDominatingGraph k).IsBipartite := by
  let f : H.kDominatingGraph k →g H.dominatingGraphFinset := ⟨Subtype.val, fun h ↦ h⟩
  let c : (H.kDominatingGraph k).Coloring Bool := H.dominatingGraphFinsetColoring.comp f
  simpa using c.colorable

/-- Every bipartite graph that contains a Hamiltonian cycle has an even number of vertices. -/
theorem even_card_of_isBipartite_of_isHamiltonianCycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.IsBipartite) {a : α} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) : Even (Fintype.card α) := by
  obtain ⟨c⟩ := hG
  let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  have heven : Even p.length := (c'.even_length_iff_congr p).mpr Iff.rfl
  rwa [hp.length_eq] at heven

/-- In a preconnected graph, any two `Bool`-colorings have the same absolute color-class
imbalance. -/
theorem abs_sum_coloring_bool_eq_of_preconnected {α : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : G.Preconnected) (c c' : G.Coloring Bool) :
    |∑ x : α, if c' x then (1 : ℤ) else -1| = |∑ x : α, if c x then (1 : ℤ) else -1| := by
  rcases c.eq_or_eq_recolorOfEquiv_boolNot hG c' with rfl | rfl
  · rfl
  · have hneg : (∑ x : α, if (G.recolorOfEquiv Equiv.boolNot c) x then (1 : ℤ) else -1) =
        - ∑ x : α, if c x then (1 : ℤ) else -1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if Equiv.boolNot (c x) then (1 : ℤ) else -1) =
        - (if c x then (1 : ℤ) else -1)
      cases c x <;> rfl
    rw [hneg, abs_neg]

private lemma sum_map_coloring_bool_walk {α : Type*} {G : SimpleGraph α}
    (c : G.Coloring Bool) {a b : α} (p : G.Walk a b) :
    (p.support.map fun x ↦ if c x then (1 : ℤ) else -1).sum =
      if Even p.length then (if c a then (1 : ℤ) else -1) else 0 := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hne : c u ≠ c v := c.valid hadj
    have hpair : (if c u then (1 : ℤ) else -1) + (if c v then (1 : ℤ) else -1) = 0 := by
      cases hcu : c u <;> cases hcv : c v <;> simp_all
    rw [Walk.support_cons, List.map_cons, List.sum_cons, ih, Walk.length_cons]
    by_cases hq : Even q.length
    · have hnq : ¬ Even (q.length + 1) := Nat.even_add_one.not.mpr (not_not.mpr hq)
      simp [hq, hnq, hpair]
    · have hnq : Even (q.length + 1) := Nat.even_add_one.mpr hq
      simp [hq, hnq]

/-- In a finite graph with a `Bool`-coloring, the existence of a Hamiltonian path forces the two
color classes to differ in size by at most `1`. -/
theorem abs_sum_coloring_bool_le_one_of_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (c : G.Coloring Bool) (hG : G.HasHamiltonianPath) :
    |∑ x : α, if c x then (1 : ℤ) else -1| ≤ 1 := by
  obtain ⟨u, v, p, hp⟩ := hG
  have hsum : (∑ x : α, if c x then (1 : ℤ) else -1) =
      (p.support.map fun x ↦ if c x then (1 : ℤ) else -1).sum := by
    rw [← hp.toFinset_support, List.sum_toFinset _ hp.isPath.support_nodup]
  rw [hsum, sum_map_coloring_bool_walk c p]
  split_ifs <;> norm_num

end BipartiteParity

/-! ### 3. Brouwer's Theorem and Non-Hamiltonicity of Dominating Graphs -/

section Brouwer

variable {V : Type*}

private lemma odd_card_of_involution_unique_fixedPt {α : Type*}
    (s : Finset α) (f : α → α) (x₀ : α) (hx₀ : x₀ ∈ s)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_fix : ∀ x ∈ s, f x = x ↔ x = x₀) : Odd s.card := by
  classical
  suffices h : Even (s.erase x₀).card by
    rw [← Finset.card_erase_add_one hx₀]
    exact h.add_one
  have hmain : ∀ t : Finset α,
      (∀ x ∈ t, f x ∈ t ∧ f (f x) = x ∧ f x ≠ x) → Even t.card := by
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro ht
      obtain rfl | ⟨x, hx⟩ := t.eq_empty_or_nonempty
      · exact Even.zero
      · obtain ⟨hfx_mem, hffx, hfx_ne⟩ := ht x hx
        have hsub : ({x, f x} : Finset α) ⊆ t := by
          simp [Finset.insert_subset_iff, hx, hfx_mem]
        have hcard2 : ({x, f x} : Finset α).card = 2 := Finset.card_pair hfx_ne.symm
        have hlt : t \ {x, f x} ⊂ t :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
            have hx' : x ∈ t \ {x, f x} := h.symm ▸ hx
            simp at hx'⟩
        have heven := ih (t \ {x, f x}) hlt fun y hy ↦ by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          obtain ⟨hy_t, hy_not⟩ := hy
          push Not at hy_not
          obtain ⟨hfy_t, hffy, hfy_ne⟩ := ht y hy_t
          refine ⟨⟨hfy_t, ?_⟩, hffy, hfy_ne⟩
          rintro (heq | heq)
          · exact hy_not.2 (by rw [← heq, hffy])
          · exact hy_not.1 (by rw [← hffx, ← heq, hffy])
        rw [← Finset.card_sdiff_add_card_eq_card hsub, hcard2]
        exact heven.add (by decide)
  refine hmain (s.erase x₀) fun x hx ↦ ?_
  rw [Finset.mem_erase] at hx
  refine ⟨Finset.mem_erase.mpr ⟨fun hfx0 ↦ hx.1 ?_, hf_mem x hx.2⟩, hf_inv x hx.2,
    fun hfix ↦ hx.1 ((hf_fix x hx.2).mp hfix)⟩
  calc x = f (f x) := (hf_inv x hx.2).symm
    _ = f x₀ := by rw [hfx0]
    _ = x₀ := (hf_fix x₀ hx₀).mpr rfl

/-- **Brouwer's theorem**: every finite simple graph has an odd number of dominating sets. -/
theorem odd_card_dominatingFinsets [Fintype V] (H : SimpleGraph V) :
    Odd H.dominatingFinsets.card := by
  classical
  let P : Finset (Finset V × Finset V) :=
    Finset.univ.filter fun p ↦ ∀ x ∈ p.1, ∀ y ∈ p.2, x ≠ y ∧ ¬ H.Adj x y
  have hP_odd : Odd P.card := by
    refine odd_card_of_involution_unique_fixedPt P Prod.swap (∅, ∅) (by simp [P]) ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      intro y hy x hx
      obtain ⟨hne, hnadj⟩ := hp x hx y hy
      exact ⟨hne.symm, fun h ↦ hnadj h.symm⟩
    · intro p _
      exact Prod.swap_swap p
    · intro p hp
      refine ⟨fun hswap ↦ ?_, fun h ↦ by simp [h]⟩
      have h12 : p.1 = p.2 := (congrArg Prod.fst hswap).symm
      have hmem : ∀ x ∈ p.1, False := fun x hx ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact (hp x hx x (h12 ▸ hx)).1 rfl
      have hp1 : p.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hmem
      exact Prod.ext hp1 (h12.symm.trans hp1)
  have hP_sum :
      P.card = ∑ Y : Finset V, 2 ^ (Finset.univ \ H.finsetClosedNeighborFinset Y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [← Finset.card_powerset]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
      (fun X hX ↦ ?_)
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, Finset.mem_sdiff, mem_finsetClosedNeighborFinset] at hp ⊢
      intro x hx hmem
      rcases hmem with hxY | ⟨y, hyY, hyx⟩
      · exact (hp.1 x hx x (hp.2.symm ▸ hxY)).1 rfl
      · exact (hp.1 x hx y (hp.2.symm ▸ hyY)).2 hyx.symm
    · simp only [Finset.mem_filter] at hp hq
      exact Prod.ext heq (hp.2.trans hq.2.symm)
    · simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
        mem_finsetClosedNeighborFinset, true_and, P, Finset.mem_filter] at hX ⊢
      refine ⟨(X, Y), ⟨fun x hx y hy ↦ ?_, rfl⟩, rfl⟩
      exact ⟨fun hxy ↦ hX hx (Or.inl (hxy ▸ hy)), fun hadj ↦ hX hx (Or.inr ⟨y, hy, hadj.symm⟩)⟩
  have hsplit : P.card = H.dominatingFinsets.card +
      ∑ Y ∈ Finset.univ \ H.dominatingFinsets,
        2 ^ (Finset.univ \ H.finsetClosedNeighborFinset Y).card := by
    rw [hP_sum, ← Finset.sum_sdiff (Finset.subset_univ H.dominatingFinsets), add_comm]
    congr 1
    have h1 : ∀ Y ∈ H.dominatingFinsets,
        2 ^ (Finset.univ \ H.finsetClosedNeighborFinset Y).card = 1 := fun Y hY ↦ by
      rw [mem_dominatingFinsets, isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ] at hY
      simp [hY]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have heven_tail : Even (∑ Y ∈ Finset.univ \ H.dominatingFinsets,
      2 ^ (Finset.univ \ H.finsetClosedNeighborFinset Y).card) := by
    refine Finset.even_sum _ fun Y hY ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_dominatingFinsets,
      isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ] at hY
    have hne : (Finset.univ \ H.finsetClosedNeighborFinset Y).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub ↦
        hY (Finset.eq_univ_iff_forall.mpr fun u ↦ hsub (Finset.mem_univ u))
    exact even_two.pow_of_ne_zero (Finset.card_pos.mpr hne).ne'
  rw [hsplit] at hP_odd
  exact (Nat.odd_add.mp hP_odd).mpr heven_tail

/-- Brouwer's theorem in `Nat.card` form for `SimpleGraph.dominatingGraph` over any
`[Finite V]`. -/
theorem odd_natCard_dominatingGraph [Finite V] (H : SimpleGraph V) :
    Odd (Nat.card {S : Set V // H.IsDominatingSet S}) := by
  cases nonempty_fintype V
  rw [Nat.card_congr H.dominatingGraphIsoFinset.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  exact H.odd_card_dominatingFinsets

/-- Every finite graph's finset dominating graph has no Hamiltonian cycle. -/
theorem not_exists_isHamiltonianCycle_dominatingGraphFinset [Fintype V] (H : SimpleGraph V)
    [DecidableEq H.dominatingFinsets] :
    ¬ ∃ (a : H.dominatingFinsets) (p : H.dominatingGraphFinset.Walk a a),
      p.IsHamiltonianCycle := by
  rintro ⟨a, p, hp⟩
  have heven : Even (Fintype.card H.dominatingFinsets) :=
    even_card_of_isBipartite_of_isHamiltonianCycle H.isBipartite_dominatingGraphFinset hp
  rw [Fintype.card_coe] at heven
  exact Nat.not_even_iff_odd.mpr H.odd_card_dominatingFinsets heven

/-- No finite simple graph's dominating graph contains a Hamiltonian cycle. -/
theorem not_exists_isHamiltonianCycle_dominatingGraph [Finite V] (H : SimpleGraph V)
    [DecidableEq {S : Set V // H.IsDominatingSet S}] :
    ¬ ∃ (a : {S : Set V // H.IsDominatingSet S}) (p : H.dominatingGraph.Walk a a),
      p.IsHamiltonianCycle := by
  cases nonempty_fintype V
  rintro ⟨a, p, hp⟩
  classical
  exact H.not_exists_isHamiltonianCycle_dominatingGraphFinset
    ⟨H.dominatingGraphIsoFinset a, p.map H.dominatingGraphIsoFinset.toHom,
      hp.map H.dominatingGraphIsoFinset.bijective⟩

/-- When `H.dominatingFinsets` has at least two elements, `H.dominatingGraphFinset` is not
Hamiltonian. -/
theorem not_isHamiltonian_dominatingGraphFinset_of_two_le [Fintype V] {H : SimpleGraph V}
    [DecidableEq H.dominatingFinsets] (hcard : 2 ≤ H.dominatingFinsets.card) :
    ¬ H.dominatingGraphFinset.IsHamiltonian := by
  intro hham
  have hne : Fintype.card H.dominatingFinsets ≠ 1 := by
    rw [Fintype.card_coe]
    omega
  exact H.not_exists_isHamiltonianCycle_dominatingGraphFinset (hham hne)

/-- Whenever `H ≠ ⊥`, `H` has at least two dominating sets, so `H.dominatingGraphFinset` is not
Hamiltonian. -/
theorem not_isHamiltonian_dominatingGraphFinset_of_ne_bot [Fintype V] {H : SimpleGraph V}
    [DecidableEq H.dominatingFinsets] (hH : H ≠ ⊥) :
    ¬ H.dominatingGraphFinset.IsHamiltonian := by
  classical
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hH
  have herase_dom : H.IsDominatingSet ((Finset.univ.erase u : Finset V) : Set V) := by
    intro w hw
    have hwu : w = u := by
      by_contra hne
      exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩))
    subst hwu
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩), huv⟩
  have hsub : {Finset.univ.erase u, Finset.univ} ⊆ H.dominatingFinsets := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact (H.mem_dominatingFinsets _).mpr herase_dom
    · exact H.univ_mem_dominatingFinsets
  have hne : (Finset.univ.erase u : Finset V) ≠ Finset.univ := fun heq ↦ by
    have := Finset.mem_univ u
    rw [← heq] at this
    exact Finset.notMem_erase u Finset.univ this
  refine not_isHamiltonian_dominatingGraphFinset_of_two_le ?_
  calc 2 = ({Finset.univ.erase u, Finset.univ} : Finset (Finset V)).card :=
        (Finset.card_pair hne).symm
    _ ≤ H.dominatingFinsets.card := Finset.card_le_card hsub

end Brouwer

/-! ### 4. Base Cases and Concrete Witnesses -/

section Witnesses

private def pathGraphWalkTo (n k : ℕ) (hk : k ≤ n) :
    (pathGraph (n + 1)).Walk 0 ⟨k, by omega⟩ :=
  match k with
  | 0 => Walk.nil
  | k + 1 => (pathGraphWalkTo n k (by omega)).concat (by simp [pathGraph_adj])

private lemma count_support_pathGraphWalkTo (n k : ℕ) (hk : k ≤ n) (x : Fin (n + 1)) :
    (pathGraphWalkTo n k hk).support.count x = if x.val ≤ k then 1 else 0 := by
  induction k with
  | zero =>
    change [0].count x = if x.val ≤ 0 then 1 else 0
    rw [List.count_singleton]
    by_cases hx : x = 0
    · simp [hx]
    · have hxval : x.val ≠ 0 := Fin.val_ne_of_ne hx
      have hpos : ¬ x.val ≤ 0 := by omega
      simp [Ne.symm hx, hpos]
  | succ k ih =>
    rw [pathGraphWalkTo, Walk.support_concat, List.count_append, List.count_singleton,
      ih (by omega)]
    by_cases hx : x = ⟨k + 1, by omega⟩
    · simp [hx]
    · have hne : x.val ≠ k + 1 := fun h ↦ hx (Fin.ext h)
      have hiff : x.val ≤ k + 1 ↔ x.val ≤ k := by omega
      simp [Ne.symm hx, hiff]

/-- Every nonempty path graph `pathGraph m` (`1 ≤ m`) admits a Hamiltonian path. -/
theorem hasHamiltonianPath_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).HasHamiltonianPath := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨0, ⟨n, by omega⟩, pathGraphWalkTo n n le_rfl, fun x ↦ ?_⟩
  simp [count_support_pathGraphWalkTo, Nat.le_of_lt_succ x.isLt]

/-- The empty path graph `pathGraph 0` has no Hamiltonian path. -/
theorem not_hasHamiltonianPath_pathGraph_zero :
    ¬ (pathGraph 0).HasHamiltonianPath := by
  rintro ⟨u, _⟩
  exact Fin.elim0 u

/-- For any subsingleton vertex type `V`, `H.dominatingGraph` has a single vertex and hence a
Hamiltonian path. -/
theorem hasHamiltonianPath_dominatingGraph_of_subsingleton {V : Type*} [Subsingleton V]
    (H : SimpleGraph V) [DecidableEq {S : Set V // H.IsDominatingSet S}] :
    H.dominatingGraph.HasHamiltonianPath := by
  have hsub : Subsingleton {S : Set V // H.IsDominatingSet S} := ⟨fun X Y ↦ by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact Subtype.ext
        ((Set.eq_empty_of_isEmpty X.1).trans (Set.eq_empty_of_isEmpty Y.1).symm)
    · have huniv : ∀ Z : {S : Set V // H.IsDominatingSet S}, Z.1 = Set.univ := fun Z ↦ by
        by_contra hne
        have hZ : Z.1 = ∅ := by
          by_contra hz
          obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hz
          exact hne (Set.eq_univ_iff_forall.mpr fun u ↦ Subsingleton.elim u w ▸ hw)
        have hv : v ∉ Z.1 := hZ ▸ Set.notMem_empty v
        obtain ⟨w, hw, _⟩ := Z.2 v hv
        exact (hZ ▸ hw : w ∈ (∅ : Set V))
      exact Subtype.ext ((huniv X).trans (huniv Y).symm)⟩
  let x₀ : {S : Set V // H.IsDominatingSet S} := ⟨Set.univ, H.isDominatingSet_univ⟩
  exact ⟨x₀, x₀, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩

private lemma isDominatingSet_pathGraph_two_iff (S : Finset (Fin 2)) :
    (pathGraph 2).IsDominatingSet (S : Set (Fin 2)) ↔
      S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · exact Or.inr (Or.inr
        (Finset.eq_univ_iff_forall.mpr fun x ↦ by fin_cases x <;> assumption))
    · exact Or.inl (Finset.ext fun x ↦ by fin_cases x <;> simp [h0, h1])
    · exact Or.inr (Or.inl (Finset.ext fun x ↦ by fin_cases x <;> simp [h0, h1]))
    · obtain ⟨v, hv, _⟩ := h 0 h0
      fin_cases v <;> contradiction
  · rcases h with rfl | rfl | rfl
    · intro u hu
      have hu1 : u = 1 := by fin_cases u <;> simp_all
      exact ⟨0, by simp, by simp [hu1, pathGraph_adj]⟩
    · intro u hu
      have hu0 : u = 0 := by fin_cases u <;> simp_all
      exact ⟨1, by simp, by simp [hu0, pathGraph_adj]⟩
    · simp

/-- The dominating graph of `pathGraph 2` ($K_2$) has a Hamiltonian path
`{0} — {0, 1} — {1}`. -/
theorem hasHamiltonianPath_dominatingGraph_pathGraph_two
    [DecidableEq {S : Set (Fin 2) // (pathGraph 2).IsDominatingSet S}] :
    (pathGraph 2).dominatingGraph.HasHamiltonianPath := by
  classical
  rw [hasHamiltonianPath_dominatingGraph_iff_finset]
  let S0 : (pathGraph 2).dominatingFinsets :=
    ⟨{0}, ((pathGraph 2).mem_dominatingFinsets _).mpr
      ((isDominatingSet_pathGraph_two_iff _).mpr (Or.inl rfl))⟩
  let S01 : (pathGraph 2).dominatingFinsets :=
    ⟨Finset.univ, ((pathGraph 2).mem_dominatingFinsets _).mpr
      ((isDominatingSet_pathGraph_two_iff _).mpr (Or.inr (Or.inr rfl)))⟩
  let S1 : (pathGraph 2).dominatingFinsets :=
    ⟨{1}, ((pathGraph 2).mem_dominatingFinsets _).mpr
      ((isDominatingSet_pathGraph_two_iff _).mpr (Or.inr (Or.inl rfl)))⟩
  have h1 : (pathGraph 2).dominatingGraphFinset.Adj S0 S01 := by
    rw [dominatingGraphFinset_adj]
    exact ⟨1, by decide⟩
  have h2 : (pathGraph 2).dominatingGraphFinset.Adj S01 S1 := by
    rw [dominatingGraphFinset_adj]
    exact ⟨0, by decide⟩
  have hne01 : S0 ≠ S01 := fun h ↦ by
    have := congrArg (fun X : (pathGraph 2).dominatingFinsets ↦ (1 : Fin 2) ∈ X.1) h
    simp [S0, S01] at this
  have hne02 : S0 ≠ S1 := fun h ↦ by
    have := congrArg (fun X : (pathGraph 2).dominatingFinsets ↦ (0 : Fin 2) ∈ X.1) h
    simp [S0, S1] at this
  have hne12 : S01 ≠ S1 := fun h ↦ by
    have := congrArg (fun X : (pathGraph 2).dominatingFinsets ↦ (0 : Fin 2) ∈ X.1) h
    simp [S01, S1] at this
  refine ⟨S0, S1, Walk.cons h1 (Walk.cons h2 Walk.nil), fun D ↦ ?_⟩
  have hmem := ((pathGraph 2).mem_dominatingFinsets D.1).mp D.2
  rw [isDominatingSet_pathGraph_two_iff] at hmem
  have hsupp : (Walk.cons h1 (Walk.cons h2 Walk.nil)).support = [S0, S01, S1] := rfl
  rw [hsupp]
  rcases hmem with hD | hD | hD
  · have : D = S0 := Subtype.ext hD
    subst this
    simp [hne01.symm, hne02.symm]
  · have : D = S1 := Subtype.ext hD
    subst this
    simp [hne02, hne12]
  · have : D = S01 := Subtype.ext hD
    subst this
    simp [hne01, hne12.symm]

/-- Negative threshold witness for `SimpleGraph.kDominatingGraph`: `(pathGraph 2).kDominatingGraph
1` is the edgeless graph on `{0}` and `{1}`, hence has no Hamiltonian path. -/
theorem not_hasHamiltonianPath_kDominatingGraph_pathGraph_two_one :
    ¬ ((pathGraph 2).kDominatingGraph 1).HasHamiltonianPath := by
  have hfalse : ∀ X : {D : (pathGraph 2).dominatingFinsets // D.1.card ≤ 1},
      (pathGraph 2).dominatingGraphFinsetColoring X.1 = false := by
    intro X
    have hX := ((pathGraph 2).mem_dominatingFinsets X.1.1).mp X.1.2
    rw [isDominatingSet_pathGraph_two_iff] at hX
    have hle := X.2
    rcases hX with h | h | h
    · simp [h]
    · simp [h]
    · simp [h] at hle
  have hbot : (pathGraph 2).kDominatingGraph 1 = ⊥ := by
    ext X Y
    simp only [kDominatingGraph_adj, bot_adj, iff_false]
    intro hadj
    have hne := (pathGraph 2).dominatingGraphFinsetColoring.valid hadj
    rw [hfalse X, hfalse Y] at hne
    exact hne rfl
  let X0 : {D : (pathGraph 2).dominatingFinsets // D.1.card ≤ 1} :=
    ⟨⟨{0}, ((pathGraph 2).mem_dominatingFinsets _).mpr
      ((isDominatingSet_pathGraph_two_iff _).mpr (Or.inl rfl))⟩, by simp⟩
  let X1 : {D : (pathGraph 2).dominatingFinsets // D.1.card ≤ 1} :=
    ⟨⟨{1}, ((pathGraph 2).mem_dominatingFinsets _).mpr
      ((isDominatingSet_pathGraph_two_iff _).mpr (Or.inr (Or.inl rfl)))⟩, by simp⟩
  have : Nontrivial {D : (pathGraph 2).dominatingFinsets // D.1.card ≤ 1} :=
    ⟨⟨X0, X1, fun h ↦ by
      have := congrArg
        (fun X : {D : (pathGraph 2).dominatingFinsets // D.1.card ≤ 1} ↦ (0 : Fin 2) ∈ X.1.1) h
      simp [X0, X1] at this⟩⟩
  rw [hbot]
  exact not_hasHamiltonianPath_bot

/-- Positive threshold witness for `SimpleGraph.kDominatingGraph`: `(pathGraph 2).kDominatingGraph
2` recovers the full dominating graph of `pathGraph 2` and admits a Hamiltonian path. -/
theorem hasHamiltonianPath_kDominatingGraph_pathGraph_two_two :
    ((pathGraph 2).kDominatingGraph 2).HasHamiltonianPath := by
  classical
  exact (kDominatingGraphIsoOfCardLe (pathGraph 2) (by decide)).hasHamiltonianPath_iff.mpr
    hasHamiltonianPath_dominatingGraph_pathGraph_two

/-- Concrete non-traceability witness via the bipartite imbalance bound: `(cycleGraph
4).dominatingGraph` has `7` dominating sets of even size (six of size `2` and one of size `4`) and
`4` of odd size (size `3`), giving imbalance `|7 - 4| = 3 > 1`, so it has no Hamiltonian path. -/
theorem not_hasHamiltonianPath_dominatingGraph_cycleGraph_four
    [DecidableEq {S : Set (Fin 4) // (cycleGraph 4).IsDominatingSet S}] :
    ¬ (cycleGraph 4).dominatingGraph.HasHamiltonianPath := by
  classical
  rw [hasHamiltonianPath_dominatingGraph_iff_finset]
  intro hham
  have hle := abs_sum_coloring_bool_le_one_of_hasHamiltonianPath
    (cycleGraph 4).dominatingGraphFinsetColoring hham
  have hdom : ∀ S : Finset (Fin 4),
      (cycleGraph 4).IsDominatingSet (S : Set (Fin 4)) ↔ 2 ≤ S.card := by
    intro S
    refine ⟨fun hS ↦ ?_, fun hS u hu ↦ ?_⟩
    · by_contra! hlt
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hS
        simp [not_isEmpty_of_nonempty] at hS
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        fin_cases v
        · obtain ⟨w, hw, hadj⟩ := hS 2 (by simp)
          simp only [Finset.mem_coe, Finset.mem_singleton] at hw
          subst hw; revert hadj; decide
        · obtain ⟨w, hw, hadj⟩ := hS 3 (by simp)
          simp only [Finset.mem_coe, Finset.mem_singleton] at hw
          subst hw; revert hadj; decide
        · obtain ⟨w, hw, hadj⟩ := hS 0 (by simp)
          simp only [Finset.mem_coe, Finset.mem_singleton] at hw
          subst hw; revert hadj; decide
        · obtain ⟨w, hw, hadj⟩ := hS 1 (by simp)
          simp only [Finset.mem_coe, Finset.mem_singleton] at hw
          subst hw; revert hadj; decide
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
      by_cases hau : (cycleGraph 4).Adj u a
      · exact ⟨a, ha, hau⟩
      · by_cases hbu : (cycleGraph 4).Adj u b
        · exact ⟨b, hb, hbu⟩
        · exfalso
          have hpair_adj : ∀ u a b : Fin 4, u ≠ a → u ≠ b →
              ¬ (cycleGraph 4).Adj u a → ¬ (cycleGraph 4).Adj u b → a = b := by decide
          have hua : u ≠ a := fun h ↦ hu (h ▸ ha)
          have hub : u ≠ b := fun h ↦ hu (h ▸ hb)
          exact hab (hpair_adj u a b hua hub hau hbu)
  let domC4 : Finset (Finset (Fin 4)) := Finset.univ.filter fun S : Finset (Fin 4) ↦ 2 ≤ S.card
  have hsum_eq : (∑ D : (cycleGraph 4).dominatingFinsets,
      if (cycleGraph 4).dominatingGraphFinsetColoring D then (1 : ℤ) else -1) =
      ∑ S ∈ domC4, if Even S.card then (1 : ℤ) else -1 := by
    refine Finset.sum_bij (fun D _ ↦ D.1)
      (fun D _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hdom D.1).mp (((cycleGraph 4).mem_dominatingFinsets D.1).mp D.2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, ((cycleGraph 4).mem_dominatingFinsets S).mpr
        ((hdom S).mpr (Finset.mem_filter.mp hS).2)⟩, Finset.mem_univ _, rfl⟩)
      (fun D _ ↦ by simp)
  have hfib : (∑ S ∈ domC4, if Even S.card then (1 : ℤ) else -1) =
      ∑ k ∈ ({2, 3, 4} : Finset ℕ),
        ((Nat.choose 4 k : ℤ) * if Even k then (1 : ℤ) else -1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := ({2, 3, 4} : Finset ℕ))
      fun S hS ↦ by
        have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
        have h4 : S.card ≤ 4 := S.card_le_univ.trans_eq (Fintype.card_fin 4)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfilt : domC4.filter (fun S ↦ S.card = k) = Finset.univ.powersetCard k := by
      ext S
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        omega
      simp only [domC4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk2, h⟩⟩
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], hfilt,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hval : (∑ k ∈ ({2, 3, 4} : Finset ℕ),
      ((Nat.choose 4 k : ℤ) * if Even k then (1 : ℤ) else -1)) = 3 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    decide
  rw [hsum_eq, hfib, hval] at hle
  norm_num at hle

end Witnesses

end SimpleGraph
