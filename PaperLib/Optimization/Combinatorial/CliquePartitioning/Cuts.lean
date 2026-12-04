module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Undirected Graph Cuts, Cut Weights, and Connectivity Duality

This module develops undirected crossing-edge sets, real-valued cut weights,
two-shore vertex bipartitions, connectivity-cut duality, and induced-subgraph cut pullbacks on
`SimpleGraph V`:

- **Undirected crossing edges** (`SimpleGraph.interedgeSet`): the set $\delta_G(S, T) \subseteq
  E(G)$ of undirected edges with one endpoint in $S$ and one endpoint in $T$, together with shore
  symmetry, empty-shore vanishing, finite union decomposition, disjointness under pairwise
  disjoint shores, `Set.ncard` additivity, and singleton-shore neighbor characterizations.
- **Weighted cut values** (`SimpleGraph.cutWeight`): the real-valued finitely supported sum
  $w(\delta_G(S, T)) = \sum_{e \in \delta_G(S, T)} w(e)$ via `∑ᶠ`, together with symmetry,
  disjoint-shore additivity, vertexwise singleton-cut decompositions, and adjacent-neighbor sum
  formulas.
- **Two-shore graph cuts and connectivity duality** (`SimpleGraph.IsGraphCut`): non-trivial
  two-shore partitions $(S, T)$ of $V$, strict shore-cardinality bounds, existence iff $|V| \ge 2$
  on finite vertex types, and the exact equivalence between graph connectivity and nonemptiness of
  $\delta_G(S, T)$ across all two-shore cuts on nonempty graphs.
- **Induced-subgraph cut pullbacks** (`SimpleGraph.induceEdgeWeight`): pullback of edge weights
  and cut values/cardinalities to `G.induce U`.

## Main declarations

- `SimpleGraph.interedgeSet`, `SimpleGraph.mem_interedgeSet_iff`,
  `SimpleGraph.mk_mem_interedgeSet_iff_of_disjoint`, `SimpleGraph.interedgeSet_comm`,
  `SimpleGraph.interedgeSet_union_left`, `SimpleGraph.interedgeSet_union_right`,
  `SimpleGraph.disjoint_interedgeSet_left`, `SimpleGraph.disjoint_interedgeSet_right`,
  `SimpleGraph.ncard_interedgeSet_union_left`, `SimpleGraph.ncard_interedgeSet_union_right`,
  `SimpleGraph.ncard_interedgeSet_singleton_left`,
  `SimpleGraph.ncard_interedgeSet_singleton_left_le`,
  `SimpleGraph.interedgeSet_singleton_subset_eq`,
  `SimpleGraph.exists_mem_interedgeSet_singleton_nonempty`.
- `SimpleGraph.cutWeight`, `SimpleGraph.cutWeight_comm`, `SimpleGraph.cutWeight_union_left`,
  `SimpleGraph.cutWeight_union_right`, `SimpleGraph.cutWeight_eq_finsum_singleton_left`,
  `SimpleGraph.cutWeight_eq_finsum_singleton_right`, `SimpleGraph.cutWeight_singleton_left_eq`,
  `SimpleGraph.cutWeight_singleton_right_eq`, `SimpleGraph.cutWeight_singleton_subset_eq`,
  `SimpleGraph.cutWeight_singleton_singleton_adj`.
- `SimpleGraph.IsGraphCut`, `SimpleGraph.IsGraphCut.symm`,
  `SimpleGraph.IsGraphCut.ncard_lt_natCard_left`, `SimpleGraph.IsGraphCut.ncard_lt_natCard_right`,
  `SimpleGraph.exists_isGraphCut_iff`, `SimpleGraph.Connected.interedgeSet_nonempty_of_isGraphCut`,
  `SimpleGraph.exists_isGraphCut_interedgeSet_eq_empty_of_not_connected`,
  `SimpleGraph.connected_iff_forall_isGraphCut_interedgeSet_nonempty`.
- `SimpleGraph.induceEdgeWeight`, `SimpleGraph.induceEdgeWeight_mk_mem`,
  `SimpleGraph.induceEdgeWeight_mk`, `SimpleGraph.interedgeSet_induce_eq_empty_iff`,
  `SimpleGraph.ncard_interedgeSet_induce`, `SimpleGraph.cutWeight_induce`.
-/

public section

namespace SimpleGraph

/-! ### 1. Undirected Crossing Edges -/

section InteredgeSet

variable {V : Type*}

/-- The set $\delta_G(S, T) \subseteq E(G)$ of undirected edges of `G` with one endpoint in `S`
and one endpoint in `T`. -/
@[expose]
def interedgeSet (G : SimpleGraph V) (S T : Set V) : Set G.edgeSet :=
  {e | ∃ i ∈ S, ∃ j ∈ T, e.1 = s(i, j)}

/-- Definitional expansion of `SimpleGraph.interedgeSet`. -/
lemma interedgeSet_def (G : SimpleGraph V) (S T : Set V) :
    G.interedgeSet S T = {e | ∃ i ∈ S, ∃ j ∈ T, e.1 = s(i, j)} :=
  rfl

/-- Membership characterization for `SimpleGraph.interedgeSet`. -/
@[grind =]
theorem mem_interedgeSet_iff {G : SimpleGraph V} {S T : Set V} {e : G.edgeSet} :
    e ∈ G.interedgeSet S T ↔ ∃ i ∈ S, ∃ j ∈ T, e.1 = s(i, j) :=
  Iff.rfl

/-- For disjoint vertex sets `S` and `T`, an adjacent edge `s(i, j)` belongs to
`G.interedgeSet S T` if and only if its endpoints lie in opposite shores. -/
theorem mk_mem_interedgeSet_iff_of_disjoint {G : SimpleGraph V} {S T : Set V}
    (hST : Disjoint S T) {i j : V} (hadj : G.Adj i j) :
    (⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∈ G.interedgeSet S T ↔
      (i ∈ S ∧ j ∈ T) ∨ (i ∈ T ∧ j ∈ S) := by
  rw [mem_interedgeSet_iff]
  constructor
  · rintro ⟨u, huS, v, hvT, heq⟩
    change (s(i, j) : Sym2 V) = s(u, v) at heq
    have hu_mem : u ∈ (s(i, j) : Sym2 V) := heq ▸ Sym2.mem_mk_left u v
    have hv_mem : v ∈ (s(i, j) : Sym2 V) := heq ▸ Sym2.mem_mk_right u v
    rcases Sym2.mem_iff.mp hu_mem with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hST huS hvT)
    · exact Or.inl ⟨huS, hvT⟩
    · exact Or.inr ⟨hvT, huS⟩
    · exact False.elim (Set.disjoint_left.mp hST huS hvT)
  · rintro (⟨hiS, hjT⟩ | ⟨hiT, hjS⟩)
    · exact ⟨i, hiS, j, hjT, rfl⟩
    · exact ⟨j, hjS, i, hiT, Sym2.eq_swap⟩

/-- Symmetry of the crossing-edge set in its two shores. -/
theorem interedgeSet_comm (G : SimpleGraph V) (S T : Set V) :
    G.interedgeSet S T = G.interedgeSet T S := by
  ext e
  simp only [mem_interedgeSet_iff]
  exact ⟨fun ⟨i, hi, j, hj, h⟩ ↦ ⟨j, hj, i, hi, h.trans Sym2.eq_swap⟩,
    fun ⟨j, hj, i, hi, h⟩ ↦ ⟨i, hi, j, hj, h.trans Sym2.eq_swap⟩⟩

/-- No edges cross when the left shore is empty. -/
@[simp]
theorem interedgeSet_empty_left (G : SimpleGraph V) (T : Set V) :
    G.interedgeSet ∅ T = ∅ := by
  ext e
  simp [mem_interedgeSet_iff]

/-- No edges cross when the right shore is empty. -/
@[simp]
theorem interedgeSet_empty_right (G : SimpleGraph V) (S : Set V) :
    G.interedgeSet S ∅ = ∅ := by
  ext e
  simp [mem_interedgeSet_iff]

/-- Crossing edges from a union on the left decompose as the union of crossing-edge sets. -/
theorem interedgeSet_union_left (G : SimpleGraph V) (S₁ S₂ T : Set V) :
    G.interedgeSet (S₁ ∪ S₂) T = G.interedgeSet S₁ T ∪ G.interedgeSet S₂ T := by
  ext e
  simp only [mem_interedgeSet_iff, Set.mem_union]
  constructor
  · rintro ⟨i, hi₁ | hi₂, j, hj, he⟩
    · exact Or.inl ⟨i, hi₁, j, hj, he⟩
    · exact Or.inr ⟨i, hi₂, j, hj, he⟩
  · rintro (⟨i, hi₁, j, hj, he⟩ | ⟨i, hi₂, j, hj, he⟩)
    · exact ⟨i, Or.inl hi₁, j, hj, he⟩
    · exact ⟨i, Or.inr hi₂, j, hj, he⟩

/-- Crossing edges into a union on the right decompose as the union of crossing-edge sets. -/
theorem interedgeSet_union_right (G : SimpleGraph V) (S T₁ T₂ : Set V) :
    G.interedgeSet S (T₁ ∪ T₂) = G.interedgeSet S T₁ ∪ G.interedgeSet S T₂ := by
  rw [interedgeSet_comm, interedgeSet_union_left, interedgeSet_comm G T₁ S,
    interedgeSet_comm G T₂ S]

/-- For pairwise disjoint vertex sets `S₁`, `S₂`, and `T`, the crossing-edge sets
`G.interedgeSet S₁ T` and `G.interedgeSet S₂ T` are disjoint. -/
theorem disjoint_interedgeSet_left (G : SimpleGraph V) {S₁ S₂ T : Set V}
    (hdisj : Disjoint S₁ S₂) (hS₁T : Disjoint S₁ T) (hS₂T : Disjoint S₂ T) :
    Disjoint (G.interedgeSet S₁ T) (G.interedgeSet S₂ T) := by
  have hST : Disjoint (S₁ ∪ S₂) T := hS₁T.union_left hS₂T
  rw [Set.disjoint_left]
  rintro e ⟨i₁, hi₁, j₁, hj₁, he₁⟩ ⟨i₂, hi₂, j₂, _, he₂⟩
  have hsym : (s(i₁, j₁) : Sym2 V) = s(i₂, j₂) := he₁.symm.trans he₂
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.disjoint_left.mp hdisj hi₁ hi₂
  · exact Set.disjoint_left.mp hST (Or.inr hi₂) hj₁

/-- For pairwise disjoint vertex sets `S`, `T₁`, and `T₂`, the crossing-edge sets
`G.interedgeSet S T₁` and `G.interedgeSet S T₂` are disjoint. -/
theorem disjoint_interedgeSet_right (G : SimpleGraph V) {S T₁ T₂ : Set V}
    (hdisj : Disjoint T₁ T₂) (hST₁ : Disjoint S T₁) (hST₂ : Disjoint S T₂) :
    Disjoint (G.interedgeSet S T₁) (G.interedgeSet S T₂) := by
  rw [interedgeSet_comm G S T₁, interedgeSet_comm G S T₂]
  exact G.disjoint_interedgeSet_left hdisj hST₁.symm hST₂.symm

/-- Restricting the right shore `T` to neighbors of `s` preserves `G.interedgeSet {s} T`. -/
theorem interedgeSet_singleton_subset_eq (G : SimpleGraph V) (s : V) (T : Set V) :
    G.interedgeSet {s} {u ∈ T | G.Adj s u} = G.interedgeSet {s} T := by
  ext e
  simp only [mem_interedgeSet_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, u, ⟨huT, _⟩, he⟩
    rw [hi] at he
    exact ⟨s, rfl, u, huT, he⟩
  · rintro ⟨i, hi, u, huT, he⟩
    rw [hi] at he
    have hadj : G.Adj s u := G.mem_edgeSet.mp (he ▸ e.2)
    exact ⟨s, rfl, u, ⟨huT, hadj⟩, he⟩

/-- If `G.interedgeSet S T` is nonempty, then some vertex `s ∈ S` has nonempty
`G.interedgeSet {s} T`. -/
theorem exists_mem_interedgeSet_singleton_nonempty {G : SimpleGraph V} {S T : Set V}
    (hne : (G.interedgeSet S T).Nonempty) :
    ∃ s ∈ S, (G.interedgeSet {s} T).Nonempty := by
  obtain ⟨e, i, hiS, j, hjT, he⟩ := hne
  exact ⟨i, hiS, e, i, rfl, j, hjT, he⟩

private def singletonLeftEdgeMap (G : SimpleGraph V) (s : V) (T : Set V) :
    {u : V // u ∈ T ∧ G.Adj s u} → G.edgeSet :=
  fun u ↦ ⟨s(s, u.1), G.mem_edgeSet.mpr u.2.2⟩

private lemma singletonLeftEdgeMap_injective (G : SimpleGraph V) {s : V} {T : Set V}
    (hsT : s ∉ T) : Function.Injective (singletonLeftEdgeMap G s T) := by
  intro u₁ u₂ h
  have hsym : (s(s, u₁.1) : Sym2 V) = s(s, u₂.1) := Subtype.ext_iff.mp h
  rcases Sym2.eq_iff.mp hsym with ⟨_, hu⟩ | ⟨hsu₂, _⟩
  · exact Subtype.ext hu
  · exact False.elim (hsT (hsu₂ ▸ u₂.2.1))

private lemma range_singletonLeftEdgeMap (G : SimpleGraph V) (s : V) (T : Set V) :
    Set.range (singletonLeftEdgeMap G s T) = G.interedgeSet {s} T := by
  ext e
  simp only [Set.mem_range, singletonLeftEdgeMap, mem_interedgeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨s, rfl, u.1, u.2.1, rfl⟩
  · rintro ⟨i, hi, u, huT, he⟩
    rw [hi] at he
    have hadj : G.Adj s u := G.mem_edgeSet.mp (he ▸ e.2)
    exact ⟨⟨u, huT, hadj⟩, Subtype.ext he.symm⟩

end InteredgeSet

section InteredgeSetFinite

variable {V : Type*}

/-- On a finite vertex type, crossing-edge cardinality is additive across pairwise disjoint
unions in the left shore. -/
theorem ncard_interedgeSet_union_left [Finite V] (G : SimpleGraph V) {S₁ S₂ T : Set V}
    (hdisj : Disjoint S₁ S₂) (hS₁T : Disjoint S₁ T) (hS₂T : Disjoint S₂ T) :
    (G.interedgeSet (S₁ ∪ S₂) T).ncard =
      (G.interedgeSet S₁ T).ncard + (G.interedgeSet S₂ T).ncard := by
  rw [G.interedgeSet_union_left]
  exact Set.ncard_union_eq (G.disjoint_interedgeSet_left hdisj hS₁T hS₂T)

/-- On a finite vertex type, crossing-edge cardinality is additive across pairwise disjoint
unions in the right shore. -/
theorem ncard_interedgeSet_union_right [Finite V] (G : SimpleGraph V) {S T₁ T₂ : Set V}
    (hdisj : Disjoint T₁ T₂) (hST₁ : Disjoint S T₁) (hST₂ : Disjoint S T₂) :
    (G.interedgeSet S (T₁ ∪ T₂)).ncard =
      (G.interedgeSet S T₁).ncard + (G.interedgeSet S T₂).ncard := by
  rw [G.interedgeSet_union_right]
  exact Set.ncard_union_eq (G.disjoint_interedgeSet_right hdisj hST₁ hST₂)

/-- The `Set.ncard` of edges crossing from `{s}` to `T` (`s ∉ T`) equals the `Set.ncard` of
neighbors of `s` in `T`. -/
theorem ncard_interedgeSet_singleton_left (G : SimpleGraph V) {s : V} {T : Set V}
    (hsT : s ∉ T) :
    (G.interedgeSet {s} T).ncard = {u ∈ T | G.Adj s u}.ncard := by
  rw [← G.range_singletonLeftEdgeMap s T, ← Set.image_univ,
    Set.ncard_image_of_injective _ (G.singletonLeftEdgeMap_injective hsT),
    Set.ncard_univ]
  exact (Set.ncard_def {u ∈ T | G.Adj s u}).symm

/-- On a finite vertex type, at most `T.ncard` edges cross from `{s}` to `T` when `s ∉ T`. -/
theorem ncard_interedgeSet_singleton_left_le [Finite V] (G : SimpleGraph V) {s : V} {T : Set V}
    (hsT : s ∉ T) :
    (G.interedgeSet {s} T).ncard ≤ T.ncard := by
  rw [G.ncard_interedgeSet_singleton_left hsT]
  exact Set.ncard_le_ncard fun _ h ↦ h.1

end InteredgeSetFinite

/-! ### 2. Weighted Cut Values -/

section CutWeight

variable {V : Type*}

/-- The weighted cut value $w(\delta_G(S, T)) = \sum_{e \in \delta_G(S, T)} w(e)$ between vertex
sets `S` and `T`. -/
@[expose]
noncomputable def cutWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) : ℝ :=
  ∑ᶠ e ∈ G.interedgeSet S T, w e

/-- Definitional expansion of `SimpleGraph.cutWeight`. -/
lemma cutWeight_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) :
    G.cutWeight w S T = ∑ᶠ e ∈ G.interedgeSet S T, w e :=
  rfl

/-- Symmetry of the weighted cut value in its two shores. -/
theorem cutWeight_comm (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) :
    G.cutWeight w S T = G.cutWeight w T S := by
  rw [cutWeight_def, cutWeight_def, G.interedgeSet_comm S T]

/-- The cut weight vanishes when the left shore is empty. -/
@[simp]
theorem cutWeight_empty_left (G : SimpleGraph V) (w : G.edgeSet → ℝ) (T : Set V) :
    G.cutWeight w ∅ T = 0 := by
  simp [cutWeight_def]

/-- The cut weight vanishes when the right shore is empty. -/
@[simp]
theorem cutWeight_empty_right (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S : Set V) :
    G.cutWeight w S ∅ = 0 := by
  simp [cutWeight_def]

/-- If no edges cross between `S` and `T`, then `G.cutWeight w S T = 0`. -/
theorem cutWeight_eq_zero_of_interedgeSet_eq_empty {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    {S T : Set V} (h : G.interedgeSet S T = ∅) :
    G.cutWeight w S T = 0 := by
  rw [cutWeight_def, h, finsum_mem_empty]

/-- Restricting the right shore `T` to neighbors of `s` preserves `G.cutWeight w {s} T`. -/
theorem cutWeight_singleton_subset_eq (G : SimpleGraph V) (w : G.edgeSet → ℝ) (s : V)
    (T : Set V) :
    G.cutWeight w {s} {u ∈ T | G.Adj s u} = G.cutWeight w {s} T := by
  rw [cutWeight_def, cutWeight_def, G.interedgeSet_singleton_subset_eq]

/-- Cut weight between adjacent singleton shores `{a}` and `{x}` evaluates to the edge weight
`w ⟨s(a, x), _⟩`. -/
theorem cutWeight_singleton_singleton_adj (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {a x : V} (hadj : G.Adj a x) :
    G.cutWeight w {a} {x} = w ⟨s(a, x), G.mem_edgeSet.mpr hadj⟩ := by
  rw [cutWeight_def]
  have hset : G.interedgeSet {a} {x} = {⟨s(a, x), G.mem_edgeSet.mpr hadj⟩} := by
    ext e
    simp only [mem_interedgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi, j, hj, he⟩ ↦ Subtype.ext (he.trans (by subst hi; subst hj; rfl)),
      fun he ↦ ⟨a, rfl, x, rfl, congrArg Subtype.val he⟩⟩
  rw [hset, finsum_mem_singleton]

/-- On a finite vertex type, cut weight is additive across pairwise disjoint unions in the left
shore. -/
theorem cutWeight_union_left [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {S₁ S₂ T : Set V} (hdisj : Disjoint S₁ S₂) (hS₁T : Disjoint S₁ T) (hS₂T : Disjoint S₂ T) :
    G.cutWeight w (S₁ ∪ S₂) T = G.cutWeight w S₁ T + G.cutWeight w S₂ T := by
  rw [cutWeight_def, G.interedgeSet_union_left,
    finsum_mem_union (G.disjoint_interedgeSet_left hdisj hS₁T hS₂T) (Set.toFinite _)
      (Set.toFinite _),
    ← cutWeight_def, ← cutWeight_def]

/-- On a finite vertex type, cut weight is additive across pairwise disjoint unions in the right
shore. -/
theorem cutWeight_union_right [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {S T₁ T₂ : Set V} (hdisj : Disjoint T₁ T₂) (hST₁ : Disjoint S T₁) (hST₂ : Disjoint S T₂) :
    G.cutWeight w S (T₁ ∪ T₂) = G.cutWeight w S T₁ + G.cutWeight w S T₂ := by
  rw [cutWeight_def, G.interedgeSet_union_right,
    finsum_mem_union (G.disjoint_interedgeSet_right hdisj hST₁ hST₂) (Set.toFinite _)
      (Set.toFinite _),
    ← cutWeight_def, ← cutWeight_def]

/-- On a finite vertex type, the cut weight between disjoint shores `S` and `T` decomposes as the
sum over `s ∈ S` of singleton-shore cut weights `G.cutWeight w {s} T`. -/
theorem cutWeight_eq_finsum_singleton_left [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {S T : Set V} (hST : Disjoint S T) :
    G.cutWeight w S T = ∑ᶠ s ∈ S, G.cutWeight w {s} T := by
  refine Set.Finite.induction_on
    (motive := fun s _ ↦ Disjoint s T → G.cutWeight w s T = ∑ᶠ x ∈ s, G.cutWeight w {x} T)
    S S.toFinite ?_ ?_ hST
  · intro _
    simp
  · intro a S₀ haS₀ hS₀ ih hins
    obtain ⟨haT, hS₀T⟩ := Set.disjoint_insert_left.mp hins
    have h_eq : insert a S₀ = {a} ∪ S₀ := (Set.singleton_union).symm
    rw [finsum_mem_insert _ haS₀ hS₀, h_eq,
      G.cutWeight_union_left w (Set.disjoint_singleton_left.mpr haS₀)
        (Set.disjoint_singleton_left.mpr haT) hS₀T,
      ih hS₀T]

/-- On a finite vertex type, the cut weight between disjoint shores `S` and `T` decomposes as the
sum over `t ∈ T` of singleton-shore cut weights `G.cutWeight w S {t}`. -/
theorem cutWeight_eq_finsum_singleton_right [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {S T : Set V} (hST : Disjoint S T) :
    G.cutWeight w S T = ∑ᶠ t ∈ T, G.cutWeight w S {t} := by
  rw [G.cutWeight_comm w S T, G.cutWeight_eq_finsum_singleton_left w hST.symm]
  exact finsum_congr fun t ↦ finsum_congr fun _ ↦ G.cutWeight_comm w {t} S

/-- When `s ∉ T`, `G.cutWeight w {s} T` equals the finitely supported sum of `w` over neighbors
`u ∈ T` adjacent to `s`. -/
theorem cutWeight_singleton_left_eq (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {s : V} {T : Set V} (hsT : s ∉ T) :
    G.cutWeight w {s} T =
      ∑ᶠ u : {u : V // u ∈ T ∧ G.Adj s u}, w ⟨s(s, u.1), G.mem_edgeSet.mpr u.2.2⟩ := by
  rw [cutWeight_def, ← G.range_singletonLeftEdgeMap s T,
    finsum_mem_range (G.singletonLeftEdgeMap_injective hsT)]
  rfl

/-- When `t ∉ S`, `G.cutWeight w S {t}` equals the finitely supported sum of `w` over neighbors
`u ∈ S` adjacent to `t`. -/
theorem cutWeight_singleton_right_eq (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {S : Set V} {t : V} (htS : t ∉ S) :
    G.cutWeight w S {t} =
      ∑ᶠ u : {u : V // u ∈ S ∧ G.Adj u t}, w ⟨s(u.1, t), G.mem_edgeSet.mpr u.2.2⟩ := by
  rw [G.cutWeight_comm w S {t}, G.cutWeight_singleton_left_eq w htS]
  let e : {u : V // u ∈ S ∧ G.Adj u t} ≃ {u : V // u ∈ S ∧ G.Adj t u} :=
    { toFun := fun u ↦ ⟨u.1, u.2.1, u.2.2.symm⟩
      invFun := fun u ↦ ⟨u.1, u.2.1, u.2.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun u ↦ congrArg w (Subtype.ext ?_)
  exact Sym2.eq_swap

end CutWeight

/-! ### 3. Two-Shore Graph Cuts and Connectivity Duality -/

section GraphCut

variable {V : Type*}

/-- A *two-shore graph cut* on `V` is a bipartition `(S, T)` of `Set.univ` into two nonempty
disjoint vertex subsets. -/
@[expose]
def IsGraphCut (S T : Set V) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = Set.univ

/-- Definitional expansion of `SimpleGraph.IsGraphCut`. -/
lemma isGraphCut_def (S T : Set V) :
    IsGraphCut S T ↔ S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = Set.univ :=
  Iff.rfl

/-- Unfolding equivalence for `SimpleGraph.IsGraphCut`. -/
@[grind =]
theorem isGraphCut_iff {S T : Set V} :
    IsGraphCut S T ↔ S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = Set.univ :=
  Iff.rfl

/-- Swapping the two shores preserves `IsGraphCut`. -/
theorem IsGraphCut.symm {S T : Set V} (h : IsGraphCut S T) : IsGraphCut T S :=
  ⟨h.2.1, h.1, h.2.2.1.symm, Set.union_comm S T ▸ h.2.2.2⟩

/-- On a finite vertex type, the left shore of any two-shore cut has strictly fewer than
`Nat.card V` vertices. -/
theorem IsGraphCut.ncard_lt_natCard_left [Finite V] {S T : Set V} (h : IsGraphCut S T) :
    S.ncard < Nat.card V := by
  have huniv : S.ncard + T.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq h.2.2.1, h.2.2.2, Set.ncard_univ]
  have hTpos : 0 < T.ncard := h.2.1.ncard_pos
  omega

/-- On a finite vertex type, the right shore of any two-shore cut has strictly fewer than
`Nat.card V` vertices. -/
theorem IsGraphCut.ncard_lt_natCard_right [Finite V] {S T : Set V} (h : IsGraphCut S T) :
    T.ncard < Nat.card V :=
  h.symm.ncard_lt_natCard_left

/-- On a finite vertex type, a two-shore graph cut exists if and only if `2 ≤ Nat.card V`. -/
theorem exists_isGraphCut_iff [Finite V] :
    (∃ S T : Set V, IsGraphCut S T) ↔ 2 ≤ Nat.card V := by
  constructor
  · rintro ⟨S, T, h⟩
    have hSpos : 0 < S.ncard := h.1.ncard_pos
    have hlt := h.ncard_lt_natCard_left
    omega
  · intro hcard
    obtain ⟨a, b, -, -, hab⟩ :=
      (Set.one_lt_ncard_iff (s := (Set.univ : Set V))).mp (by rw [Set.ncard_univ]; omega)
    refine ⟨{a}, {a}ᶜ, Set.singleton_nonempty a, ⟨b, fun h ↦ hab h.symm⟩,
      disjoint_compl_right, Set.union_compl_self {a}⟩

/-- Every two-shore graph cut of a connected graph has at least one crossing edge. -/
theorem Connected.interedgeSet_nonempty_of_isGraphCut {G : SimpleGraph V} (hG : G.Connected)
    {S T : Set V} (hST : IsGraphCut S T) :
    (G.interedgeSet S T).Nonempty := by
  obtain ⟨s, hs⟩ := hST.1
  obtain ⟨t, ht⟩ := hST.2.1
  obtain ⟨p⟩ := hG s t
  induction p with
  | nil =>
    exact False.elim (Set.disjoint_left.mp hST.2.2.1 hs ht)
  | @cons u v _ hadj q ih =>
    have hv_univ : v ∈ S ∪ T := hST.2.2.2 ▸ Set.mem_univ v
    rcases hv_univ with hvS | hvT
    · exact ih hvS ht
    · exact ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, u, hs, v, hvT, rfl⟩

/-- Every disconnected graph on a nonempty vertex type admits a two-shore graph cut with empty
crossing-edge set. -/
theorem exists_isGraphCut_interedgeSet_eq_empty_of_not_connected [Nonempty V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    ∃ S T : Set V, IsGraphCut S T ∧ G.interedgeSet S T = ∅ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let S : Set V := {u | G.Reachable v₀ u}
  have hSne : S.Nonempty := ⟨v₀, Reachable.refl v₀⟩
  have hSc_ne : Sᶜ.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hnot
    apply hG
    refine ⟨fun x y ↦ ?_⟩
    have hx : G.Reachable v₀ x := Set.ext_iff.mp hnot x |>.mpr (Set.mem_univ x)
    have hy : G.Reachable v₀ y := Set.ext_iff.mp hnot y |>.mpr (Set.mem_univ y)
    exact hx.symm.trans hy
  refine ⟨S, Sᶜ, ⟨hSne, hSc_ne, disjoint_compl_right, Set.union_compl_self S⟩, ?_⟩
  ext e
  simp only [mem_interedgeSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, hiS, j, hjSc, he⟩
  have hadj : G.Adj i j := G.mem_edgeSet.mp (he ▸ e.2)
  exact hjSc (hiS.trans hadj.reachable)

/-- Connectivity-cut duality: a simple graph `G` is connected if and only if `V` is nonempty and
every two-shore graph cut has at least one crossing edge. -/
theorem connected_iff_forall_isGraphCut_interedgeSet_nonempty {G : SimpleGraph V} :
    G.Connected ↔
      Nonempty V ∧ ∀ ⦃S T : Set V⦄, IsGraphCut S T → (G.interedgeSet S T).Nonempty := by
  constructor
  · exact fun hG ↦ ⟨hG.nonempty, fun _ _ hST ↦ hG.interedgeSet_nonempty_of_isGraphCut hST⟩
  · rintro ⟨hne, hcuts⟩
    by_contra hG
    obtain ⟨S, T, hST, hemp⟩ := exists_isGraphCut_interedgeSet_eq_empty_of_not_connected hG
    exact (hcuts hST).ne_empty hemp

end GraphCut

/-! ### 4. Induced Subgraph Pullbacks -/

section Induce

variable {V : Type*}

/-- Pullback of an edge-weight function `w : G.edgeSet → ℝ` to the induced subgraph
`G.induce U` along vertex inclusion. -/
@[expose]
def induceEdgeWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ) (U : Set V) :
    (G.induce U).edgeSet → ℝ :=
  fun e ↦ w ((Embedding.induce U).mapEdgeSet e)

/-- Definitional expansion of `SimpleGraph.induceEdgeWeight`. -/
lemma induceEdgeWeight_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (U : Set V) :
    G.induceEdgeWeight w U = fun e ↦ w ((Embedding.induce U).mapEdgeSet e) :=
  rfl

/-- Evaluating `G.induceEdgeWeight w U` on an induced edge `⟨s(u, v), he⟩` yields `w` on the
ambient edge `s(u.1, v.1)`. -/
@[simp, grind =]
theorem induceEdgeWeight_mk_mem (G : SimpleGraph V) (w : G.edgeSet → ℝ) (U : Set V)
    (u v : U) (he : s(u, v) ∈ (G.induce U).edgeSet) :
    G.induceEdgeWeight w U ⟨s(u, v), he⟩ =
      w ⟨s(u.1, v.1), G.mem_edgeSet.mpr ((G.induce U).mem_edgeSet.mp he)⟩ :=
  rfl

/-- Evaluating `G.induceEdgeWeight w U` on an induced edge `s(u, v)` witnessed by
`h : (G.induce U).Adj u v` yields `w` on `s(u.1, v.1)`. -/
@[grind =]
theorem induceEdgeWeight_mk (G : SimpleGraph V) (w : G.edgeSet → ℝ) (U : Set V) {u v : U}
    (h : (G.induce U).Adj u v) :
    G.induceEdgeWeight w U ⟨s(u, v), (G.induce U).mem_edgeSet.mpr h⟩ =
      w ⟨s(u.1, v.1), G.mem_edgeSet.mpr h⟩ :=
  rfl

private lemma image_mapEdgeSet_interedgeSet_induce (G : SimpleGraph V) (U : Set V)
    (A B : Set U) :
    (Embedding.induce U).mapEdgeSet '' (G.induce U).interedgeSet A B =
      G.interedgeSet (Subtype.val '' A) (Subtype.val '' B) := by
  ext e'
  simp only [Set.mem_image, mem_interedgeSet_iff]
  constructor
  · rintro ⟨e, ⟨a, ha, b, hb, he⟩, rfl⟩
    refine ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, ?_⟩
    change Sym2.map Subtype.val e.1 = s(a.1, b.1)
    rw [he]
    rfl
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he'⟩
    have hadj : (G.induce U).Adj a b := G.mem_edgeSet.mp (he' ▸ e'.2)
    refine ⟨⟨s(a, b), (G.induce U).mem_edgeSet.mpr hadj⟩, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    exact Subtype.ext he'.symm

/-- Crossing edges vanish in `G.induce U` between `A` and `B` if and only if they vanish in `G`
between `Subtype.val '' A` and `Subtype.val '' B`. -/
theorem interedgeSet_induce_eq_empty_iff (G : SimpleGraph V) (U : Set V) (A B : Set U) :
    (G.induce U).interedgeSet A B = ∅ ↔
      G.interedgeSet (Subtype.val '' A) (Subtype.val '' B) = ∅ := by
  rw [← G.image_mapEdgeSet_interedgeSet_induce U A B, Set.image_eq_empty]

/-- The `Set.ncard` of crossing edges in `G.induce U` between `A` and `B` equals the `Set.ncard`
of crossing edges in `G` between `Subtype.val '' A` and `Subtype.val '' B`. -/
theorem ncard_interedgeSet_induce (G : SimpleGraph V) (U : Set V) (A B : Set U) :
    ((G.induce U).interedgeSet A B).ncard =
      (G.interedgeSet (Subtype.val '' A) (Subtype.val '' B)).ncard := by
  rw [← G.image_mapEdgeSet_interedgeSet_induce U A B,
    Set.ncard_image_of_injective _ (Embedding.induce U).mapEdgeSet.injective]

/-- The cut weight in `G.induce U` with `G.induceEdgeWeight w U` between `A` and `B` equals the
cut weight in `G` between `Subtype.val '' A` and `Subtype.val '' B`. -/
theorem cutWeight_induce (G : SimpleGraph V) (w : G.edgeSet → ℝ) (U : Set V)
    (A B : Set U) :
    (G.induce U).cutWeight (G.induceEdgeWeight w U) A B =
      G.cutWeight w (Subtype.val '' A) (Subtype.val '' B) := by
  rw [cutWeight_def, cutWeight_def, ← G.image_mapEdgeSet_interedgeSet_induce U A B,
    finsum_mem_image (Embedding.induce U).mapEdgeSet.injective.injOn]
  rfl

end Induce

end SimpleGraph
