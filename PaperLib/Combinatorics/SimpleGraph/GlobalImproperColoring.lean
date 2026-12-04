module

public import PaperLib.Combinatorics.SimpleGraph.DegreeDecomposition
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Global Improper Colorings, Local vs. Global Stability Numbers, and Edge-Deletion Number

This module develops the theory of *global improper* (average-defect) vertex colorings,
comparing them with local defective colorings, local and global stability numbers, and the
minimum edge-deletion number to $k$-colorability on canonical `SimpleGraph V` carriers under
standard Lean axioms.

Given a simple graph `G : SimpleGraph V` and a coloring `c : V → α`, the monochromatic edge set
`G.monoEdgeSet c` consists of edges `s(u, v) ∈ G.edgeSet` with `c u = c v`, and `G.monoEdgeGraph c`
is the corresponding spanning subgraph of monochromatic edges. A coloring `c` is *globally
`t`-improper* (`G.IsGlobalImproperColoring t c`) if `G.monoEdgeSet c` is finite and
`2 * (G.monoEdgeSet c).ncard ≤ t * Nat.card V` (equivalently, `(G.monoEdgeGraph c).averageDegree`
is at most `t` when `V` is finite and nonempty). Minimizing the palette size yields
`G.globalImproperChromaticNumber t`.

Alongside global colorability, we formalize local `t`-stable sets (`G.IsLocalStableSet t S`,
bridged to `IsDegKIndepSet G (t + 1) S`) and global `t`-stable sets (`G.IsGlobalStableSet t S`,
requiring `2 * (G.induce S).edgeSet.ncard ≤ t * S.ncard`), their associated stability numbers
`G.localStabilityNumber t` and `G.globalStabilityNumber t`, and the `k`-colorability edge-deletion
number `G.deletionNumber k`, proving the exact correspondence
`G.globalImproperChromaticNumber t ≤ k ↔ 2 * G.deletionNumber k ≤ t * Fintype.card V`
for `1 ≤ k` on finite graphs.

## Main declarations

- `SimpleGraph.monoEdgeSet`, `SimpleGraph.monoEdgeGraph`,
  `SimpleGraph.two_mul_ncard_monoEdgeSet_eq_sum_ncard_monoNeighborSet`,
  `SimpleGraph.ncard_monoEdgeSet_eq_sum_induce_edgeSet`
- `SimpleGraph.IsGlobalImproperColoring`,
  `SimpleGraph.isGlobalImproperColoring_iff_averageDegree_le`,
  `SimpleGraph.isGlobalImproperColoring_zero_iff`,
  `SimpleGraph.IsImproperColoring.isGlobalImproperColoring`
- `SimpleGraph.GlobalImproperColorable`, `SimpleGraph.globalImproperChromaticNumber`,
  `SimpleGraph.globalImproperChromaticNumber_le_iff_globalImproperColorable`,
  `SimpleGraph.globalImproperChromaticNumber_zero_eq_chromaticNumber`,
  `SimpleGraph.globalImproperChromaticNumber_le_improperChromaticNumber`
- `SimpleGraph.IsLocalStableSet`, `SimpleGraph.localStabilityNumber`,
  `SimpleGraph.localStabilityNumber_zero_eq_indepNum`,
  `SimpleGraph.card_le_toNat_improperChromaticNumber_mul_localStabilityNumber`
- `SimpleGraph.IsGlobalStableSet`, `SimpleGraph.globalStabilityNumber`,
  `SimpleGraph.isGlobalStableSet_iff_averageDegree_induce_le`,
  `SimpleGraph.IsLocalStableSet.isGlobalStableSet`,
  `SimpleGraph.localStabilityNumber_le_globalStabilityNumber`,
  `SimpleGraph.globalStabilityNumber_zero_eq_indepNum`
- `SimpleGraph.deletionNumber`, `SimpleGraph.deletionNumber_eq_sInf_monoEdgeSet_ncard`,
  `SimpleGraph.abs_deletionNumber_sub_le_ncard_symmDiff`,
  `SimpleGraph.globalImproperChromaticNumber_le_iff_deletionNumber_le`
- Concrete separation witnesses on `⊤ : SimpleGraph (Fin 4)` and `⊤ : SimpleGraph (Fin 5)`.
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

private lemma enat_biInf_le_iff {P : ℕ → Prop} (hmono : ∀ {m n : ℕ}, m ≤ n → P m → P n)
    {k : ℕ} : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≤ (k : ℕ∞) ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hne : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  have hex : ∃ m, P m := by
    by_contra! hall; exact hne (by simp [hall])
  have hcast : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) = ((sInf {n : ℕ | P n} : ℕ) : ℕ∞) :=
    (ENat.natCast_sInf hex).symm
  rw [hcast, Nat.cast_le] at h
  exact hmono h (Nat.sInf_mem hex)

/-! ### 1. Monochromatic Edge Set and Monochromatic Spanning Subgraph -/

section MonoEdgeSet

variable {V W α β : Type*}

/-- The set of monochromatic edges of `G` under a vertex coloring `c : V → α`. -/
def monoEdgeSet (G : SimpleGraph V) (c : V → α) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u v : V, G.Adj u v ∧ c u = c v ∧ e = s(u, v)}

/-- Definitional expansion of `SimpleGraph.monoEdgeSet`. -/
lemma monoEdgeSet_def (G : SimpleGraph V) (c : V → α) :
    G.monoEdgeSet c = {e : Sym2 V | ∃ u v : V, G.Adj u v ∧ c u = c v ∧ e = s(u, v)} := by rfl

/-- Membership characterization of `SimpleGraph.monoEdgeSet`. -/
theorem mem_monoEdgeSet_iff {G : SimpleGraph V} {c : V → α} {e : Sym2 V} :
    e ∈ G.monoEdgeSet c ↔ ∃ u v : V, G.Adj u v ∧ c u = c v ∧ e = s(u, v) := Iff.rfl

/-- Pair membership characterization of `SimpleGraph.monoEdgeSet`. -/
@[simp, grind =] theorem mk_mem_monoEdgeSet_iff {G : SimpleGraph V} {c : V → α} {u v : V} :
    s(u, v) ∈ G.monoEdgeSet c ↔ G.Adj u v ∧ c u = c v := by
  refine ⟨fun ⟨x, y, hadj, hcol, heq⟩ ↦ ?_, fun ⟨hadj, hcol⟩ ↦ ⟨u, v, hadj, hcol, rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hadj, hcol⟩
  · exact ⟨hadj.symm, hcol.symm⟩

/-- Every monochromatic edge of `G` belongs to `G.edgeSet`. -/
theorem monoEdgeSet_subset_edgeSet (G : SimpleGraph V) (c : V → α) :
    G.monoEdgeSet c ⊆ G.edgeSet := by
  rintro e ⟨u, v, hadj, _, rfl⟩
  exact hadj

/-- Passing to a spanning subgraph `G₁ ≤ G₂` shrinks `monoEdgeSet`. -/
theorem monoEdgeSet_anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (c : V → α) :
    G₁.monoEdgeSet c ⊆ G₂.monoEdgeSet c := by
  rintro e ⟨u, v, hadj, hcol, rfl⟩
  exact ⟨u, v, hG hadj, hcol, rfl⟩

/-- Post-composing a coloring with an injective map leaves `monoEdgeSet` unchanged. -/
@[simp] theorem monoEdgeSet_comp_of_injective (G : SimpleGraph V) (c : V → α) {f : α → β}
    (hf : Function.Injective f) :
    G.monoEdgeSet (f ∘ c) = G.monoEdgeSet c := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [hf.eq_iff]

/-- Graph isomorphisms preserve the cardinality of `monoEdgeSet`. -/
theorem Iso.ncard_monoEdgeSet_eq {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (c' : W → α) :
    (G.monoEdgeSet (c' ∘ φ)).ncard = (G'.monoEdgeSet c').ncard := by
  have himg : Sym2.map φ '' G.monoEdgeSet (c' ∘ φ) = G'.monoEdgeSet c' := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨u, rfl⟩ := φ.surjective x
      obtain ⟨v, rfl⟩ := φ.surjective y
      simp only [Set.mem_image, mk_mem_monoEdgeSet_iff]
      refine ⟨?_, fun h ↦ ⟨s(u, v), mk_mem_monoEdgeSet_iff.mpr ⟨φ.map_adj_iff.mp h.1, h.2⟩, rfl⟩⟩
      rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hua : u = a := φ.injective ha.symm
          have hvb : v = b := φ.injective hb.symm
          subst hua hvb
          rcases mk_mem_monoEdgeSet_iff.mp he' with ⟨hadj, hcol⟩
          exact ⟨φ.map_adj_iff.mpr hadj, hcol⟩
        · have hub : u = b := φ.injective hb.symm
          have hva : v = a := φ.injective ha.symm
          subst hub hva
          rcases mk_mem_monoEdgeSet_iff.mp he' with ⟨hadj, hcol⟩
          exact ⟨φ.map_adj_iff.mpr hadj.symm, hcol.symm⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-- The spanning subgraph of `G` consisting of edges that are monochromatic under `c`. -/
def monoEdgeGraph (G : SimpleGraph V) (c : V → α) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional adjacency expansion of `SimpleGraph.monoEdgeGraph`. -/
lemma monoEdgeGraph_def (G : SimpleGraph V) (c : V → α) :
    (G.monoEdgeGraph c).Adj = fun u v ↦ G.Adj u v ∧ c u = c v := by rfl

/-- Adjacency characterization of `SimpleGraph.monoEdgeGraph`. -/
@[simp, grind =] theorem monoEdgeGraph_adj {G : SimpleGraph V} {c : V → α} {u v : V} :
    (G.monoEdgeGraph c).Adj u v ↔ G.Adj u v ∧ c u = c v := Iff.rfl

/-- `G.monoEdgeGraph c` is a spanning subgraph of `G`. -/
theorem monoEdgeGraph_le (G : SimpleGraph V) (c : V → α) :
    G.monoEdgeGraph c ≤ G := fun _ _ h ↦ h.1

/-- The edge set of `G.monoEdgeGraph c` coincides with `G.monoEdgeSet c`. -/
@[simp] theorem edgeSet_monoEdgeGraph (G : SimpleGraph V) (c : V → α) :
    (G.monoEdgeGraph c).edgeSet = G.monoEdgeSet c := by
  ext e
  induction e using Sym2.ind with
  | _ u v => rw [mem_edgeSet, monoEdgeGraph_adj, mk_mem_monoEdgeSet_iff]

/-- Decidability of adjacency in `G.monoEdgeGraph c` when adjacency in `G` and equality in `α`
are decidable. -/
instance instDecidableRelMonoEdgeGraphAdj (G : SimpleGraph V) (c : V → α)
    [DecidableRel G.Adj] [DecidableEq α] : DecidableRel (G.monoEdgeGraph c).Adj :=
  fun _ _ ↦ decidable_of_iff' _ monoEdgeGraph_adj

/-- Handshaking identity for monochromatic edges on finite `V`:
`2 * (G.monoEdgeSet c).ncard = ∑ v : V, (G.monoNeighborSet c v).ncard`. -/
theorem two_mul_ncard_monoEdgeSet_eq_sum_ncard_monoNeighborSet [Fintype V] (G : SimpleGraph V)
    (c : V → α) :
    2 * (G.monoEdgeSet c).ncard = ∑ v : V, (G.monoNeighborSet c v).ncard := by
  classical
  let H := G.monoEdgeGraph c
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hedge : #H.edgeFinset = (G.monoEdgeSet c).ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_monoEdgeGraph]
  have hdeg : ∀ v : V, H.degree v = (G.monoNeighborSet c v).ncard := fun v ↦ by
    have hns : H.neighborSet v = G.monoNeighborSet c v := by
      ext w; simp [H, eq_comm]
    rw [← H.card_neighborFinset_eq_degree v, ← Set.ncard_coe_finset, coe_neighborFinset, hns]
  rw [← hedge, ← hsum]
  exact Finset.sum_congr rfl fun v _ ↦ hdeg v

/-- Decomposition of `(G.monoEdgeSet c).ncard` as the sum of edge counts of color-class induced
subgraphs. -/
theorem ncard_monoEdgeSet_eq_sum_induce_edgeSet [Finite V] [Fintype α] (G : SimpleGraph V)
    (c : V → α) :
    (G.monoEdgeSet c).ncard = ∑ a : α, (G.induce {v : V | c v = a}).edgeSet.ncard := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let f : ∀ a : α, Sym2 {v : V | c v = a} → Sym2 V := fun _ ↦ Sym2.map Subtype.val
  have hf_inj : ∀ a : α, Function.Injective (f a) :=
    fun _ ↦ Sym2.map.injective Subtype.val_injective
  let E : α → Finset (Sym2 V) :=
    fun a ↦ (G.induce {v : V | c v = a}).edgeFinset.map ⟨f a, hf_inj a⟩
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint E := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e ha hb
    simp only [E, Finset.mem_map, mem_edgeFinset, Function.Embedding.coeFn_mk] at ha hb
    rcases ha with ⟨ea, _, rfl⟩
    rcases hb with ⟨eb, _, heq⟩
    induction ea using Sym2.ind with
    | _ u₁ v₁ =>
      induction eb using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [f, Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨hu, _⟩ | ⟨_, hv⟩
        · exact hab (u₁.2.symm.trans (hu ▸ u₂.2))
        · exact hab (u₁.2.symm.trans (hv ▸ v₂.2))
  have hunion : (G.monoEdgeGraph c).edgeFinset = Finset.univ.biUnion E := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, monoEdgeGraph_adj, Finset.mem_biUnion,
        Finset.mem_univ, true_and, E, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨hadj, hcol⟩ ↦ ⟨c u, s(⟨u, rfl⟩, ⟨v, hcol.symm⟩), hadj, rfl⟩, ?_⟩
      rintro ⟨a, ea, hea, heq⟩
      induction ea using Sym2.ind with
      | _ x y =>
        simp only [f, Sym2.map_mk, Sym2.eq_iff] at heq
        have hadj : G.Adj x.1 y.1 := hea
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [← hx, ← hy]
          exact ⟨hadj, x.2.trans y.2.symm⟩
        · rw [← hx, ← hy]
          exact ⟨hadj.symm, y.2.trans x.2.symm⟩
  have hcard : #(G.monoEdgeGraph c).edgeFinset = ∑ a : α, #(E a) := by
    rw [hunion, Finset.card_biUnion hdisj]
  rw [← edgeSet_monoEdgeGraph G c, ← coe_edgeFinset, Set.ncard_coe_finset, hcard]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Finset.card_map]

end MonoEdgeSet

/-! ### 2. Global Improper Colorings -/

section GlobalImproperColoring

variable {V W α β : Type*}

/-- A coloring `c : V → α` is a *global `t`-improper coloring* of `G` if `G.monoEdgeSet c` is
finite and `2 * (G.monoEdgeSet c).ncard ≤ t * Nat.card V` (so the average monochromatic degree is
at most `t`). -/
def IsGlobalImproperColoring (G : SimpleGraph V) (t : ℝ) (c : V → α) : Prop :=
  (G.monoEdgeSet c).Finite ∧ 2 * ((G.monoEdgeSet c).ncard : ℝ) ≤ t * (Nat.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.IsGlobalImproperColoring`. -/
lemma isGlobalImproperColoring_def (G : SimpleGraph V) (t : ℝ) (c : V → α) :
    G.IsGlobalImproperColoring t c ↔
      (G.monoEdgeSet c).Finite ∧ 2 * ((G.monoEdgeSet c).ncard : ℝ) ≤ t * (Nat.card V : ℝ) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsGlobalImproperColoring`. -/
@[simp, grind =] theorem isGlobalImproperColoring_iff {G : SimpleGraph V} {t : ℝ} {c : V → α} :
    G.IsGlobalImproperColoring t c ↔
      (G.monoEdgeSet c).Finite ∧ 2 * ((G.monoEdgeSet c).ncard : ℝ) ≤ t * (Nat.card V : ℝ) :=
  Iff.rfl

/-- On finite `V`, `G.IsGlobalImproperColoring t c ↔ 2 * (G.monoEdgeSet c).ncard ≤ t * |V|`. -/
theorem isGlobalImproperColoring_iff_ncard_le [Finite V] {G : SimpleGraph V} {t : ℝ}
    {c : V → α} :
    G.IsGlobalImproperColoring t c ↔
      2 * ((G.monoEdgeSet c).ncard : ℝ) ≤ t * (Nat.card V : ℝ) := by
  simp [Set.toFinite]

/-- On finite nonempty `V`, `c` is a global `t`-improper coloring of `G` if and only if the
spanning monochromatic subgraph `G.monoEdgeGraph c` has average degree at most `t`. -/
theorem isGlobalImproperColoring_iff_averageDegree_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {t : ℝ} {c : V → α} [DecidableRel (G.monoEdgeGraph c).Adj] :
    G.IsGlobalImproperColoring t c ↔ (G.monoEdgeGraph c).averageDegree ≤ t := by
  rw [isGlobalImproperColoring_iff_ncard_le, averageDegree_def, Nat.card_eq_fintype_card,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hedge : (#(G.monoEdgeGraph c).edgeFinset : ℝ) = ((G.monoEdgeSet c).ncard : ℝ) := by
    exact_mod_cast (by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_monoEdgeGraph])
  rw [hedge]

/-- Relaxing the global defect threshold (`t₁ ≤ t₂`) preserves global improper colorings. -/
theorem IsGlobalImproperColoring.mono_defect {G : SimpleGraph V} {t₁ t₂ : ℝ} {c : V → α}
    (hc : G.IsGlobalImproperColoring t₁ c) (ht : t₁ ≤ t₂) :
    G.IsGlobalImproperColoring t₂ c :=
  ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩

/-- Passing to a spanning subgraph `G₁ ≤ G₂` preserves global improper colorings. -/
theorem IsGlobalImproperColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {t : ℝ}
    {c : V → α} (hc : G₂.IsGlobalImproperColoring t c) :
    G₁.IsGlobalImproperColoring t c := by
  have hsub := monoEdgeSet_anti_graph hG c
  have hle : ((G₁.monoEdgeSet c).ncard : ℝ) ≤ ((G₂.monoEdgeSet c).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub hc.1)
  exact ⟨hc.1.subset hsub, by linarith [hc.2]⟩

/-- Post-composing a global `t`-improper coloring with an injective map preserves global
`t`-improperness. -/
theorem IsGlobalImproperColoring.comp_of_injective {G : SimpleGraph V} {t : ℝ} {c : V → α}
    (hc : G.IsGlobalImproperColoring t c) {f : α → β} (hf : Function.Injective f) :
    G.IsGlobalImproperColoring t (f ∘ c) := by
  simpa [isGlobalImproperColoring_def, monoEdgeSet_comp_of_injective G c hf] using hc

/-- For injective `f`, `f ∘ c` is globally `t`-improper if and only if `c` is. -/
theorem isGlobalImproperColoring_comp_iff_of_injective {G : SimpleGraph V} {t : ℝ} {c : V → α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsGlobalImproperColoring t (f ∘ c) ↔ G.IsGlobalImproperColoring t c := by
  simp [isGlobalImproperColoring_def, monoEdgeSet_comp_of_injective G c hf]

/-- Graph isomorphisms preserve and reflect global `t`-improper colorings under precomposition. -/
theorem Iso.isGlobalImproperColoring_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {t : ℝ} {c' : W → α} :
    G.IsGlobalImproperColoring t (c' ∘ φ) ↔ G'.IsGlobalImproperColoring t c' := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hfin : (G.monoEdgeSet (c' ∘ φ)).Finite ↔ (G'.monoEdgeSet c').Finite := by
    have himg : Sym2.map φ '' G.monoEdgeSet (c' ∘ φ) = G'.monoEdgeSet c' := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨u, rfl⟩ := φ.surjective x
        obtain ⟨v, rfl⟩ := φ.surjective y
        simp only [Set.mem_image, mk_mem_monoEdgeSet_iff]
        refine ⟨?_, fun h ↦ ⟨s(u, v), mk_mem_monoEdgeSet_iff.mpr ⟨φ.map_adj_iff.mp h.1, h.2⟩, rfl⟩⟩
        rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hua : u = a := φ.injective ha.symm
            have hvb : v = b := φ.injective hb.symm
            subst hua hvb
            rcases mk_mem_monoEdgeSet_iff.mp he' with ⟨hadj, hcol⟩
            exact ⟨φ.map_adj_iff.mpr hadj, hcol⟩
          · have hub : u = b := φ.injective hb.symm
            have hva : v = a := φ.injective ha.symm
            subst hub hva
            rcases mk_mem_monoEdgeSet_iff.mp he' with ⟨hadj, hcol⟩
            exact ⟨φ.map_adj_iff.mpr hadj.symm, hcol.symm⟩
    rw [← himg]
    exact (Set.finite_image_iff (Sym2.map.injective φ.injective).injOn).symm
  rw [isGlobalImproperColoring_def, isGlobalImproperColoring_def, hfin,
    φ.ncard_monoEdgeSet_eq c', hcard]

/-- `c` is a global `0`-improper coloring of `G` if and only if adjacent vertices receive distinct
colors (proper coloring). -/
theorem isGlobalImproperColoring_zero_iff {G : SimpleGraph V} {c : V → α} :
    G.IsGlobalImproperColoring 0 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [isGlobalImproperColoring_def]
  refine ⟨fun ⟨hfin, hle⟩ u v hadj heq ↦ ?_, fun h ↦ ?_⟩
  · have hzero : (G.monoEdgeSet c).ncard = 0 := by
      have hcast : ((G.monoEdgeSet c).ncard : ℝ) ≤ 0 := by linarith [hle]
      exact Nat.le_zero.mp (by exact_mod_cast hcast)
    have hemp : G.monoEdgeSet c = ∅ := (Set.ncard_eq_zero hfin).mp hzero
    have hmem : s(u, v) ∈ G.monoEdgeSet c := mk_mem_monoEdgeSet_iff.mpr ⟨hadj, heq⟩
    rw [hemp] at hmem
    exact hmem
  · have hemp : G.monoEdgeSet c = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mk_mem_monoEdgeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hadj ↦ h hadj
    rw [hemp]
    simp

/-- On finite `V`, every local `d`-improper coloring is globally `t`-improper whenever
`(d : ℝ) ≤ t`. -/
theorem IsImproperColoring.isGlobalImproperColoring [Finite V] {G : SimpleGraph V} {d : ℕ}
    {t : ℝ} {c : V → α} (ht : (d : ℝ) ≤ t) (hc : G.IsImproperColoring d c) :
    G.IsGlobalImproperColoring t c := by
  cases nonempty_fintype V
  rw [isGlobalImproperColoring_iff_ncard_le, Nat.card_eq_fintype_card]
  have hsum : 2 * (G.monoEdgeSet c).ncard ≤ d * Fintype.card V := by
    rw [two_mul_ncard_monoEdgeSet_eq_sum_ncard_monoNeighborSet]
    calc
      ∑ v : V, (G.monoNeighborSet c v).ncard ≤ ∑ _v : V, d :=
        Finset.sum_le_sum fun v _ ↦ (hc v).2
      _ = d * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcast : 2 * ((G.monoEdgeSet c).ncard : ℝ) ≤ (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hsum
  exact hcast.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

end GlobalImproperColoring

/-! ### 3. Global Improper Colorability and Global Defective Chromatic Number -/

section GlobalImproperChromaticNumber

variable {V W : Type*}

/-- `G` is *globally `n`-colorable with defect `t`* if it admits a global `t`-improper
`Fin n`-coloring. -/
def GlobalImproperColorable (G : SimpleGraph V) (t : ℝ) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, G.IsGlobalImproperColoring t c

/-- Definitional expansion of `SimpleGraph.GlobalImproperColorable`. -/
lemma globalImproperColorable_def (G : SimpleGraph V) (t : ℝ) (n : ℕ) :
    G.GlobalImproperColorable t n ↔ ∃ c : V → Fin n, G.IsGlobalImproperColoring t c := Iff.rfl

/-- Logical characterization of `SimpleGraph.GlobalImproperColorable`. -/
@[simp, grind =] theorem globalImproperColorable_iff {G : SimpleGraph V} {t : ℝ} {n : ℕ} :
    G.GlobalImproperColorable t n ↔ ∃ c : V → Fin n, G.IsGlobalImproperColoring t c := Iff.rfl

/-- Increasing the number of colors preserves `GlobalImproperColorable`. -/
theorem GlobalImproperColorable.mono_colors {G : SimpleGraph V} {t : ℝ} {n m : ℕ} (h : n ≤ m)
    (hc : G.GlobalImproperColorable t n) : G.GlobalImproperColorable t m :=
  let ⟨c, hc⟩ := hc; ⟨Fin.castLE h ∘ c, hc.comp_of_injective (Fin.castLE_injective h)⟩

/-- Relaxing the global defect threshold (`t₁ ≤ t₂`) preserves `GlobalImproperColorable`. -/
theorem GlobalImproperColorable.mono_defect {G : SimpleGraph V} {t₁ t₂ : ℝ} {n : ℕ} (h : t₁ ≤ t₂)
    (hc : G.GlobalImproperColorable t₁ n) : G.GlobalImproperColorable t₂ n :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.mono_defect h⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `GlobalImproperColorable`. -/
theorem GlobalImproperColorable.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {t : ℝ} {n : ℕ}
    (hc : G₂.GlobalImproperColorable t n) : G₁.GlobalImproperColorable t n :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.anti_graph hG⟩

/-- Global `0`-improper `n`-colorability coincides with proper `n`-colorability. -/
theorem globalImproperColorable_zero_iff_colorable {G : SimpleGraph V} {n : ℕ} :
    G.GlobalImproperColorable 0 n ↔ G.Colorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun hadj ↦ isGlobalImproperColoring_zero_iff.mp hc hadj⟩,
    fun ⟨c⟩ ↦ ⟨c, isGlobalImproperColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

/-- Graph isomorphisms preserve `GlobalImproperColorable`. -/
theorem Iso.globalImproperColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {t : ℝ} {n : ℕ} :
    G.GlobalImproperColorable t n ↔ H.GlobalImproperColorable t n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, e.symm.isGlobalImproperColoring_comp_iff.mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, e.isGlobalImproperColoring_comp_iff.mpr hc⟩⟩

/-- Every finite graph `G` is globally `(Nat.card V)`-colorable for any `0 ≤ t`. -/
theorem globalImproperColorable_natCard [Finite V] (G : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    G.GlobalImproperColorable t (Nat.card V) := by
  have hcol : G.Colorable (Nat.card V) := by
    let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    exact ⟨Coloring.mk e fun {_ _} hadj heq ↦ G.ne_of_adj hadj (e.injective heq)⟩
  exact (globalImproperColorable_zero_iff_colorable.mpr hcol).mono_defect ht

/-- The *global `t`-defective chromatic number* $\chi_t^g(G)$: the infimum of `n` such that `G`
is globally `n`-colorable with defect `t`. -/
noncomputable def globalImproperChromaticNumber (G : SimpleGraph V) (t : ℝ) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (G.GlobalImproperColorable t), (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.globalImproperChromaticNumber`. -/
lemma globalImproperChromaticNumber_def (G : SimpleGraph V) (t : ℝ) :
    G.globalImproperChromaticNumber t =
      ⨅ n ∈ Set.ofPred (G.GlobalImproperColorable t), (n : ℕ∞) := by rfl

/-- `G.globalImproperChromaticNumber t ≤ n` if and only if `G.GlobalImproperColorable t n`. -/
theorem globalImproperChromaticNumber_le_iff_globalImproperColorable {G : SimpleGraph V} {t : ℝ}
    {n : ℕ} :
    G.globalImproperChromaticNumber t ≤ n ↔ G.GlobalImproperColorable t n :=
  enat_biInf_le_iff fun h hc ↦ hc.mono_colors h

/-- The global defective chromatic number is antitone in the defect threshold (`t₁ ≤ t₂`). -/
theorem globalImproperChromaticNumber_anti_defect {G : SimpleGraph V} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    G.globalImproperChromaticNumber t₂ ≤ G.globalImproperChromaticNumber t₁ :=
  le_iInf₂ fun _ hn ↦
    globalImproperChromaticNumber_le_iff_globalImproperColorable.mpr (hn.mono_defect h)

/-- The global defective chromatic number is monotone with respect to spanning subgraphs. -/
theorem globalImproperChromaticNumber_mono_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (t : ℝ) :
    G₁.globalImproperChromaticNumber t ≤ G₂.globalImproperChromaticNumber t :=
  le_iInf₂ fun _ hn ↦
    globalImproperChromaticNumber_le_iff_globalImproperColorable.mpr (hn.anti_graph hG)

/-- At defect `0`, the global defective chromatic number equals the proper chromatic number. -/
@[simp] theorem globalImproperChromaticNumber_zero_eq_chromaticNumber (G : SimpleGraph V) :
    G.globalImproperChromaticNumber 0 = G.chromaticNumber := by
  rw [globalImproperChromaticNumber_def, chromaticNumber_eq_biInf]
  exact iInf_congr fun n ↦
    iInf_congr_Prop globalImproperColorable_zero_iff_colorable fun _ ↦ rfl

/-- On finite `V` with `0 ≤ t`,
`G.globalImproperChromaticNumber t ≤ G.improperChromaticNumber ⌊t⌋₊`. -/
theorem globalImproperChromaticNumber_le_improperChromaticNumber [Finite V] (G : SimpleGraph V)
    {t : ℝ} (ht : 0 ≤ t) :
    G.globalImproperChromaticNumber t ≤ G.improperChromaticNumber ⌊t⌋₊ :=
  le_iInf₂ fun _ hn ↦ globalImproperChromaticNumber_le_iff_globalImproperColorable.mpr <|
    let ⟨c, hc⟩ := hn
    ⟨c, hc.isGlobalImproperColoring (Nat.floor_le ht)⟩

/-- For any `0 ≤ t`, the global defective chromatic number is at most the proper chromatic
number. -/
theorem globalImproperChromaticNumber_le_chromaticNumber (G : SimpleGraph V) {t : ℝ}
    (ht : 0 ≤ t) :
    G.globalImproperChromaticNumber t ≤ G.chromaticNumber :=
  G.globalImproperChromaticNumber_zero_eq_chromaticNumber ▸
    G.globalImproperChromaticNumber_anti_defect ht

/-- On finite `V` with `0 ≤ t`, `G.globalImproperChromaticNumber t` is finite (not `⊤`). -/
theorem globalImproperChromaticNumber_ne_top [Finite V] (G : SimpleGraph V) {t : ℝ}
    (ht : 0 ≤ t) :
    G.globalImproperChromaticNumber t ≠ ⊤ :=
  (lt_of_le_of_lt
    (globalImproperChromaticNumber_le_iff_globalImproperColorable.mpr
      (G.globalImproperColorable_natCard ht))
    (ENat.natCast_lt_top _)).ne

/-- On finite `V` with `0 ≤ t`, casting `(G.globalImproperChromaticNumber t).toNat` back to `ℕ∞`
recovers `G.globalImproperChromaticNumber t`. -/
theorem coe_toNat_globalImproperChromaticNumber [Finite V] (G : SimpleGraph V) {t : ℝ}
    (ht : 0 ≤ t) :
    ((G.globalImproperChromaticNumber t).toNat : ℕ∞) = G.globalImproperChromaticNumber t :=
  ENat.natCast_toNat (G.globalImproperChromaticNumber_ne_top ht)

/-- On finite `V` with `0 ≤ t`, `G` is globally
`(G.globalImproperChromaticNumber t).toNat`-colorable with defect `t`. -/
theorem globalImproperColorable_toNat_globalImproperChromaticNumber [Finite V] (G : SimpleGraph V)
    {t : ℝ} (ht : 0 ≤ t) :
    G.GlobalImproperColorable t (G.globalImproperChromaticNumber t).toNat :=
  globalImproperChromaticNumber_le_iff_globalImproperColorable.mp
    (G.coe_toNat_globalImproperChromaticNumber ht).symm.le

/-- On finite `V` with `0 ≤ t`, `(G.globalImproperChromaticNumber t).toNat ≤ n` holds if and only
if `G.GlobalImproperColorable t n`. -/
theorem toNat_globalImproperChromaticNumber_le_iff [Finite V] {G : SimpleGraph V} {t : ℝ}
    (ht : 0 ≤ t) {n : ℕ} :
    (G.globalImproperChromaticNumber t).toNat ≤ n ↔ G.GlobalImproperColorable t n := by
  rw [← Nat.cast_le (α := ℕ∞), G.coe_toNat_globalImproperChromaticNumber ht,
    globalImproperChromaticNumber_le_iff_globalImproperColorable]

/-- On finite `V` with `0 ≤ t`, `n ≤ (G.globalImproperChromaticNumber t).toNat` holds if and only
if `n ≤ m` for all `m` with `G.GlobalImproperColorable t m`. -/
theorem le_toNat_globalImproperChromaticNumber_iff [Finite V] {G : SimpleGraph V} {t : ℝ}
    (ht : 0 ≤ t) {n : ℕ} :
    n ≤ (G.globalImproperChromaticNumber t).toNat ↔
      ∀ m, G.GlobalImproperColorable t m → n ≤ m :=
  ⟨fun hn _ hm ↦ hn.trans ((toNat_globalImproperChromaticNumber_le_iff ht).mpr hm),
    fun h ↦ h _ (G.globalImproperColorable_toNat_globalImproperChromaticNumber ht)⟩

/-- Graph isomorphisms preserve `globalImproperChromaticNumber`. -/
theorem Iso.globalImproperChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℝ) :
    G.globalImproperChromaticNumber t = H.globalImproperChromaticNumber t :=
  iInf_congr fun _ ↦ iInf_congr_Prop e.globalImproperColorable_iff fun _ ↦ rfl

end GlobalImproperChromaticNumber

/-! ### 4. Local Stable Sets and Local Stability Number -/

section LocalStability

variable {V W : Type*}

/-- A vertex subset `S : Set V` is *locally `t`-stable* in `G` if every vertex in `S` has at
most `t` neighbors in `S` (equivalently, `IsDegKIndepSet G (t + 1) S`). -/
def IsLocalStableSet (G : SimpleGraph V) (t : ℕ) (S : Set V) : Prop :=
  IsDegKIndepSet G (t + 1) S

/-- Definitional expansion of `SimpleGraph.IsLocalStableSet`. -/
lemma isLocalStableSet_def (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsLocalStableSet t S ↔ IsDegKIndepSet G (t + 1) S := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsLocalStableSet`. -/
@[simp, grind =] theorem isLocalStableSet_iff {G : SimpleGraph V} {t : ℕ} {S : Set V} :
    G.IsLocalStableSet t S ↔ IsDegKIndepSet G (t + 1) S := Iff.rfl

/-- Extended-cardinality characterization of `SimpleGraph.IsLocalStableSet`. -/
theorem isLocalStableSet_iff_encard_le {G : SimpleGraph V} {t : ℕ} {S : Set V} :
    G.IsLocalStableSet t S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).encard ≤ t :=
  isDegKIndepSet_succ_iff G t S

/-- For finite `S`, `S` is locally `t`-stable in `G` if and only if `Δ(G[S]) ≤ t`. -/
theorem isLocalStableSet_iff_maxDegree_induce_le {G : SimpleGraph V} {t : ℕ} {S : Set V}
    [Fintype S] [DecidableRel (G.induce S).Adj] :
    G.IsLocalStableSet t S ↔ (G.induce S).maxDegree ≤ t :=
  isDegKIndepSet_succ_iff_maxDegree_induce_le

/-- A subset is locally `0`-stable if and only if it is an independent set. -/
theorem isLocalStableSet_zero_iff_isIndepSet {G : SimpleGraph V} {S : Set V} :
    G.IsLocalStableSet 0 S ↔ G.IsIndepSet S :=
  isDegKIndepSet_one_iff_isIndepSet G S

/-- Monotonicity of `IsLocalStableSet` in the defect bound `t`. -/
theorem IsLocalStableSet.mono_defect {G : SimpleGraph V} {t₁ t₂ : ℕ} {S : Set V}
    (hS : G.IsLocalStableSet t₁ S) (ht : t₁ ≤ t₂) : G.IsLocalStableSet t₂ S :=
  hS.mono_k (Nat.add_le_add_right ht 1)

/-- Hereditary closure of `IsLocalStableSet` under subsets. -/
theorem IsLocalStableSet.subset {G : SimpleGraph V} {t : ℕ} {S T : Set V}
    (hS : G.IsLocalStableSet t S) (hT : T ⊆ S) : G.IsLocalStableSet t T :=
  IsDegKIndepSet.subset hS hT

/-- Antitonicity of `IsLocalStableSet` in the graph `G`. -/
theorem IsLocalStableSet.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {t : ℕ} {S : Set V}
    (hS : G₂.IsLocalStableSet t S) : G₁.IsLocalStableSet t S :=
  hS.of_le hG

/-- The *local `t`-stability number* of `G`: the maximum cardinality of a finite locally `t`-stable
subset of `V`, defined via `degKIndepNum G (t + 1)`. -/
noncomputable def localStabilityNumber (G : SimpleGraph V) (t : ℕ) : ℕ :=
  degKIndepNum G (t + 1)

/-- Definitional expansion of `SimpleGraph.localStabilityNumber`. -/
lemma localStabilityNumber_def (G : SimpleGraph V) (t : ℕ) :
    G.localStabilityNumber t = degKIndepNum G (t + 1) := by rfl

/-- At defect `0`, the local stability number equals Mathlib's `SimpleGraph.indepNum`. -/
@[simp] theorem localStabilityNumber_zero_eq_indepNum (G : SimpleGraph V) :
    G.localStabilityNumber 0 = G.indepNum := by
  rw [localStabilityNumber_def, zero_add, degKIndepNum_one]

/-- On finite `V`, `localStabilityNumber` is monotone in the defect bound `t`. -/
theorem localStabilityNumber_mono_defect [Finite V] (G : SimpleGraph V) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    G.localStabilityNumber t₁ ≤ G.localStabilityNumber t₂ :=
  degKIndepNum_mono G (Nat.add_le_add_right ht 1)

/-- On finite `V`, `localStabilityNumber` is antitone in the graph `G`. -/
theorem localStabilityNumber_anti_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    (t : ℕ) :
    G₂.localStabilityNumber t ≤ G₁.localStabilityNumber t :=
  degKIndepNum_of_le hG (t + 1)

/-- Graph isomorphisms preserve `localStabilityNumber`. -/
theorem Iso.localStabilityNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.localStabilityNumber t = H.localStabilityNumber t :=
  PaperLib.SimpleGraph.Iso.degKIndepNum_eq e (t + 1)

/-- Lower bound on the `t`-defective chromatic number via the local `t`-stability number:
`Fintype.card V ≤ (G.improperChromaticNumber t).toNat * G.localStabilityNumber t`. -/
theorem card_le_toNat_improperChromaticNumber_mul_localStabilityNumber [Fintype V]
    (G : SimpleGraph V) (t : ℕ) :
    Fintype.card V ≤ (G.improperChromaticNumber t).toNat * G.localStabilityNumber t := by
  rw [localStabilityNumber_def]
  exact G.card_le_toNat_improperChromaticNumber_mul_degKIndepNum t

end LocalStability

/-! ### 5. Global Stable Sets and Global Stability Number -/

section GlobalStability

variable {V : Type*}

/-- A vertex subset `S : Set V` is *globally `t`-stable* in `G` if `S` is finite and
`2 * (G.induce S).edgeSet.ncard ≤ t * S.ncard` (so the average degree of `G[S]` is at most `t`). -/
def IsGlobalStableSet (G : SimpleGraph V) (t : ℝ) (S : Set V) : Prop :=
  S.Finite ∧ 2 * ((G.induce S).edgeSet.ncard : ℝ) ≤ t * (S.ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.IsGlobalStableSet`. -/
lemma isGlobalStableSet_def (G : SimpleGraph V) (t : ℝ) (S : Set V) :
    G.IsGlobalStableSet t S ↔
      S.Finite ∧ 2 * ((G.induce S).edgeSet.ncard : ℝ) ≤ t * (S.ncard : ℝ) := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsGlobalStableSet`. -/
@[simp, grind =] theorem isGlobalStableSet_iff {G : SimpleGraph V} {t : ℝ} {S : Set V} :
    G.IsGlobalStableSet t S ↔
      S.Finite ∧ 2 * ((G.induce S).edgeSet.ncard : ℝ) ≤ t * (S.ncard : ℝ) := Iff.rfl

/-- The empty set is globally `t`-stable for every `t : ℝ`. -/
theorem isGlobalStableSet_empty (G : SimpleGraph V) (t : ℝ) : G.IsGlobalStableSet t ∅ := by
  have he : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u _ => exact u.2.elim
  simp [isGlobalStableSet_def, he]

/-- Any singleton `{v}` is globally `t`-stable whenever `0 ≤ t`. -/
theorem isGlobalStableSet_singleton (G : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) (v : V) :
    G.IsGlobalStableSet t {v} := by
  have he : (G.induce ({v} : Set V)).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x.1 = v := x.2
      have hy : y.1 = v := y.2
      simp only [mem_edgeSet, induce_adj, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact G.ne_of_adj hadj (hx.trans hy.symm)
  refine ⟨Set.finite_singleton v, ?_⟩
  rw [he, Set.ncard_empty, Set.ncard_singleton]
  simpa using ht

/-- For finite nonempty `S`, `G.IsGlobalStableSet t S ↔ (G.induce S).averageDegree ≤ t`. -/
theorem isGlobalStableSet_iff_averageDegree_induce_le {G : SimpleGraph V} {t : ℝ} {S : Set V}
    [Fintype S] [Nonempty S] [DecidableRel (G.induce S).Adj] :
    G.IsGlobalStableSet t S ↔ (G.induce S).averageDegree ≤ t := by
  rw [isGlobalStableSet_def, averageDegree_def,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hfin : S.Finite := Set.toFinite S
  have hcard : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
  have hedge : (G.induce S).edgeSet.ncard = #(G.induce S).edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcard, hedge]
  exact and_iff_right hfin

/-- Every finite locally `t`-stable set is globally `r`-stable for any real `r ≥ t`. -/
theorem IsLocalStableSet.isGlobalStableSet {G : SimpleGraph V} {t : ℕ} {r : ℝ} {S : Set V}
    (hfin : S.Finite) (htr : (t : ℝ) ≤ r) (hS : G.IsLocalStableSet t S) :
    G.IsGlobalStableSet r S := by
  let _ : Fintype S := hfin.fintype
  classical
  have hmax : (G.induce S).maxDegree ≤ t := isLocalStableSet_iff_maxDegree_induce_le.mp hS
  have hedge : 2 * #(G.induce S).edgeFinset ≤ t * Fintype.card S := by
    rw [← (G.induce S).sum_degrees_eq_twice_card_edges]
    calc
      ∑ u : S, (G.induce S).degree u ≤ ∑ _u : S, t :=
        Finset.sum_le_sum fun u _ ↦ ((G.induce S).degree_le_maxDegree u).trans hmax
      _ = t * Fintype.card S := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hnc_e : (G.induce S).edgeSet.ncard = #(G.induce S).edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hnc_s : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
  have hreal : 2 * ((G.induce S).edgeSet.ncard : ℝ) ≤ (t : ℝ) * (S.ncard : ℝ) := by
    rw [hnc_e, hnc_s]
    exact_mod_cast hedge
  exact ⟨hfin, hreal.trans (mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg _))⟩

/-- Relaxing the global defect threshold (`t₁ ≤ t₂`) preserves global stability. -/
theorem IsGlobalStableSet.mono_defect {G : SimpleGraph V} {t₁ t₂ : ℝ} {S : Set V}
    (hS : G.IsGlobalStableSet t₁ S) (ht : t₁ ≤ t₂) :
    G.IsGlobalStableSet t₂ S :=
  ⟨hS.1, hS.2.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves global stability. -/
theorem IsGlobalStableSet.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {t : ℝ} {S : Set V}
    (hS : G₂.IsGlobalStableSet t S) :
    G₁.IsGlobalStableSet t S := by
  let _ : Finite S := hS.1.to_subtype
  have hsub : (G₁.induce S).edgeSet ⊆ (G₂.induce S).edgeSet := by
    rintro e he
    induction e using Sym2.ind with
    | _ u v => exact hG he
  have hle : ((G₁.induce S).edgeSet.ncard : ℝ) ≤ ((G₂.induce S).edgeSet.ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
  exact ⟨hS.1, by linarith [hS.2]⟩

/-- The *global `t`-stability number* of `G`: the supremum of cardinalities of globally
`t`-stable vertex subsets of `G`. -/
noncomputable def globalStabilityNumber (G : SimpleGraph V) (t : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, G.IsGlobalStableSet t S ∧ S.ncard = k}

/-- Definitional expansion of `SimpleGraph.globalStabilityNumber`. -/
lemma globalStabilityNumber_def (G : SimpleGraph V) (t : ℝ) :
    G.globalStabilityNumber t =
      sSup {k : ℕ | ∃ S : Set V, G.IsGlobalStableSet t S ∧ S.ncard = k} := by rfl

private lemma bddAbove_setOf_isGlobalStableSet [Finite V] (G : SimpleGraph V) (t : ℝ) :
    BddAbove {k : ℕ | ∃ S : Set V, G.IsGlobalStableSet t S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, hcard⟩ ↦
    hcard ▸ (Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ).trans_eq (Set.ncard_univ V)⟩

private lemma nonempty_setOf_isGlobalStableSet (G : SimpleGraph V) (t : ℝ) :
    {k : ℕ | ∃ S : Set V, G.IsGlobalStableSet t S ∧ S.ncard = k}.Nonempty :=
  ⟨0, ∅, G.isGlobalStableSet_empty t, Set.ncard_empty _⟩

/-- Every globally `t`-stable set on finite `V` has cardinality at most
`G.globalStabilityNumber t`. -/
theorem IsGlobalStableSet.ncard_le_globalStabilityNumber [Finite V] {G : SimpleGraph V} {t : ℝ}
    {S : Set V} (hS : G.IsGlobalStableSet t S) :
    S.ncard ≤ G.globalStabilityNumber t :=
  le_csSup (G.bddAbove_setOf_isGlobalStableSet t) ⟨S, hS, rfl⟩

/-- On finite `V` with `0 ≤ t`, `G.localStabilityNumber ⌊t⌋₊ ≤ G.globalStabilityNumber t`. -/
theorem localStabilityNumber_le_globalStabilityNumber [Finite V] (G : SimpleGraph V) {t : ℝ}
    (ht : 0 ≤ t) :
    G.localStabilityNumber ⌊t⌋₊ ≤ G.globalStabilityNumber t := by
  obtain ⟨s, hs, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum G (⌊t⌋₊ + 1)
  have hloc : G.IsLocalStableSet ⌊t⌋₊ (s : Set V) := hs
  have hglob : G.IsGlobalStableSet t (s : Set V) :=
    hloc.isGlobalStableSet s.finite_toSet (Nat.floor_le ht)
  have hle := hglob.ncard_le_globalStabilityNumber
  rwa [Set.ncard_coe_finset, hcard] at hle

/-- On finite `V`, the global `0`-stability number equals Mathlib's `SimpleGraph.indepNum`. -/
theorem globalStabilityNumber_zero_eq_indepNum [Finite V] (G : SimpleGraph V) :
    G.globalStabilityNumber 0 = G.indepNum := by
  have hset : {k : ℕ | ∃ S : Set V, G.IsGlobalStableSet 0 S ∧ S.ncard = k} =
      {k : ℕ | ∃ s : Finset V, G.IsNIndepSet k s} := by
    ext k
    simp only [Set.mem_ofPred_eq, isGlobalStableSet_def, isNIndepSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨hfin, hle⟩, hcard⟩
      have hzero : (G.induce S).edgeSet.ncard = 0 := by
        have hcast : ((G.induce S).edgeSet.ncard : ℝ) ≤ 0 := by linarith
        exact Nat.le_zero.mp (by exact_mod_cast hcast)
      have hemp : (G.induce S).edgeSet = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
      have hind : G.IsIndepSet (hfin.toFinset : Set V) := by
        intro u hu v hv _ hadj
        have huS : u ∈ S := hfin.mem_toFinset.mp (Finset.mem_coe.mp hu)
        have hvS : v ∈ S := hfin.mem_toFinset.mp (Finset.mem_coe.mp hv)
        have hmem : s((⟨u, huS⟩ : S), ⟨v, hvS⟩) ∈ (G.induce S).edgeSet := hadj
        rw [hemp] at hmem
        exact hmem
      refine ⟨hfin.toFinset, hind, ?_⟩
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
    · rintro ⟨s, hind, hcard⟩
      have hemp : (G.induce (s : Set V)).edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeSet, induce_adj, Set.mem_empty_iff_false, iff_false]
          intro hadj
          exact hind u.2 v.2 (G.ne_of_adj hadj) hadj
      refine ⟨(s : Set V), ⟨s.finite_toSet, ?_⟩, ?_⟩
      · rw [hemp, Set.ncard_empty]
        norm_num
      · simpa [Set.ncard_coe_finset] using hcard
  rw [globalStabilityNumber_def, hset, indepNum]

/-- On finite `V`, `globalStabilityNumber` is monotone in the defect threshold `t`. -/
theorem globalStabilityNumber_mono_defect [Finite V] (G : SimpleGraph V) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    G.globalStabilityNumber t₁ ≤ G.globalStabilityNumber t₂ :=
  csSup_le_csSup (G.bddAbove_setOf_isGlobalStableSet t₂)
    (G.nonempty_setOf_isGlobalStableSet t₁) fun _ ⟨S, hS, hcard⟩ ↦ ⟨S, hS.mono_defect ht, hcard⟩

/-- On finite `V`, `globalStabilityNumber` is antitone in the graph `G`. -/
theorem globalStabilityNumber_anti_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    (t : ℝ) :
    G₂.globalStabilityNumber t ≤ G₁.globalStabilityNumber t :=
  csSup_le_csSup (G₁.bddAbove_setOf_isGlobalStableSet t)
    (G₂.nonempty_setOf_isGlobalStableSet t) fun _ ⟨S, hS, hcard⟩ ↦ ⟨S, hS.anti_graph hG, hcard⟩

/-- On finite `V`, some globally `t`-stable set attains `G.globalStabilityNumber t`. -/
theorem exists_isGlobalStableSet_eq_globalStabilityNumber [Finite V] (G : SimpleGraph V)
    (t : ℝ) :
    ∃ S : Set V, G.IsGlobalStableSet t S ∧ S.ncard = G.globalStabilityNumber t :=
  Nat.sSup_mem (G.nonempty_setOf_isGlobalStableSet t) (G.bddAbove_setOf_isGlobalStableSet t)

/-- On finite `V`, `G.globalStabilityNumber t < k` if and only if every globally `t`-stable set
has cardinality strictly less than `k`. -/
theorem globalStabilityNumber_lt_iff [Finite V] (G : SimpleGraph V) (t : ℝ) (k : ℕ) :
    G.globalStabilityNumber t < k ↔ ∀ S : Set V, G.IsGlobalStableSet t S → S.ncard < k := by
  refine ⟨fun hlt S hS ↦ lt_of_le_of_lt hS.ncard_le_globalStabilityNumber hlt, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isGlobalStableSet_eq_globalStabilityNumber t
  exact hcard ▸ h S hS

end GlobalStability

/-! ### 6. Edge-Deletion Number and Correspondence with Global Improper Chromatic Number -/

section DeletionNumber

variable {V : Type*}

/-- The *`k`-colorability edge-deletion number* of `G`: the minimum number of edges of a finite
spanning subgraph `F ≤ G` whose removal makes `G \ F` properly `k`-colorable. -/
noncomputable def deletionNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
    F.edgeSet.Finite ∧ F.edgeSet.ncard = m}

/-- Definitional expansion of `SimpleGraph.deletionNumber`. -/
lemma deletionNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.deletionNumber k = sInf {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
      F.edgeSet.Finite ∧ F.edgeSet.ncard = m} := by rfl

/-- On finite `V`, `G.deletionNumber k` equals the minimum number of monochromatic edges over all
`k`-colorings `c : V → Fin k`. -/
theorem deletionNumber_eq_sInf_monoEdgeSet_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.deletionNumber k = sInf {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m} := by
  rw [deletionNumber_def]
  have h1 : ∀ m ∈ {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
      F.edgeSet.Finite ∧ F.edgeSet.ncard = m},
      ∃ n ∈ {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m}, n ≤ m := by
    rintro m ⟨F, _, hcol, hfin, rfl⟩
    obtain ⟨c⟩ := hcol
    have hsub : G.monoEdgeSet c ⊆ F.edgeSet := by
      rintro e ⟨u, v, hadj, hcol_uv, rfl⟩
      by_contra hnot
      have hadj_sdiff : (G \ F).Adj u v := (sdiff_adj G F u v).mpr ⟨hadj, hnot⟩
      exact c.valid hadj_sdiff hcol_uv
    exact ⟨(G.monoEdgeSet c).ncard, ⟨c, rfl⟩, Set.ncard_le_ncard hsub hfin⟩
  have h2 : ∀ n ∈ {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m},
      ∃ m ∈ {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
        F.edgeSet.Finite ∧ F.edgeSet.ncard = m}, m ≤ n := by
    rintro n ⟨c, rfl⟩
    refine ⟨(G.monoEdgeSet c).ncard, ⟨G.monoEdgeGraph c, G.monoEdgeGraph_le c, ?_,
      Set.toFinite _, by rw [edgeSet_monoEdgeGraph]⟩, le_rfl⟩
    refine ⟨Coloring.mk c fun {u v} hadj heq ↦ ?_⟩
    rw [sdiff_adj, monoEdgeGraph_adj] at hadj
    exact hadj.2 ⟨hadj.1, heq⟩
  refine le_antisymm ?_ ?_
  · by_cases hne : {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m}.Nonempty
    · refine le_csInf hne fun n hn ↦ ?_
      obtain ⟨m, hm, hmn⟩ := h2 n hn
      exact (Nat.sInf_le hm).trans hmn
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
      have hne_del : {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
          F.edgeSet.Finite ∧ F.edgeSet.ncard = m} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro m hm
        obtain ⟨n, hn, _⟩ := h1 m hm
        exact hne ⟨n, hn⟩
      rw [hne_del, Nat.sInf_empty]
  · by_cases hne : {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
        F.edgeSet.Finite ∧ F.edgeSet.ncard = m}.Nonempty
    · refine le_csInf hne fun m hm ↦ ?_
      obtain ⟨n, hn, hnm⟩ := h1 m hm
      exact (Nat.sInf_le hn).trans hnm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
      have hne_col : {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro n hn
        obtain ⟨m, hm, _⟩ := h2 n hn
        exact hne ⟨m, hm⟩
      rw [hne_col, Nat.sInf_empty]

private lemma deletionNumber_set_nonempty [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k ∨ IsEmpty V) :
    {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
      F.edgeSet.Finite ∧ F.edgeSet.ncard = m}.Nonempty := by
  refine ⟨G.edgeSet.ncard, G, le_rfl, ?_, Set.toFinite _, rfl⟩
  rw [sdiff_self]
  rcases hk with hk | hemp
  · exact ⟨Coloring.mk (fun _ ↦ ⟨0, hk⟩) fun {_ _} hadj _ ↦ (bot_adj _ _).mp hadj⟩
  · exact ⟨Coloring.mk (fun v ↦ hemp.elim v) fun {v _} _ ↦ hemp.elim v⟩

/-- On finite `V`, when `1 ≤ k ∨ IsEmpty V`, `G.deletionNumber k ≤ m` holds if and only if
some spanning subgraph `F ≤ G` with `F.edgeSet.ncard ≤ m` leaves `G \ F` `k`-colorable. -/
theorem deletionNumber_le_iff [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hk : 1 ≤ k ∨ IsEmpty V) :
    G.deletionNumber k ≤ m ↔
      ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧ F.edgeSet.ncard ≤ m := by
  rw [deletionNumber_def]
  refine ⟨fun hle ↦ ?_, fun ⟨F, hFG, hcol, hnc⟩ ↦ ?_⟩
  · obtain ⟨F, hFG, hcol, _, hcard⟩ := Nat.sInf_mem (G.deletionNumber_set_nonempty hk)
    exact ⟨F, hFG, hcol, hcard.trans_le hle⟩
  · have hle : sInf {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ (G \ F).Colorable k ∧
        F.edgeSet.Finite ∧ F.edgeSet.ncard = m} ≤ F.edgeSet.ncard :=
      Nat.sInf_le ⟨F, hFG, hcol, Set.toFinite _, rfl⟩
    exact hle.trans hnc

/-- On finite `V`, `deletionNumber` is monotone in the graph `G`: if `G₁ ≤ G₂`, then
`G₁.deletionNumber k ≤ G₂.deletionNumber k`. -/
theorem deletionNumber_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (k : ℕ) :
    G₁.deletionNumber k ≤ G₂.deletionNumber k := by
  rw [deletionNumber_eq_sInf_monoEdgeSet_ncard, deletionNumber_eq_sInf_monoEdgeSet_ncard]
  by_cases hne : {m : ℕ | ∃ c : V → Fin k, (G₂.monoEdgeSet c).ncard = m}.Nonempty
  · refine le_csInf hne ?_
    rintro m ⟨c, rfl⟩
    have hle : (G₁.monoEdgeSet c).ncard ≤ (G₂.monoEdgeSet c).ncard :=
      Set.ncard_le_ncard (monoEdgeSet_anti_graph hG c) (Set.toFinite _)
    have h1 : sInf {m : ℕ | ∃ c : V → Fin k, (G₁.monoEdgeSet c).ncard = m} ≤
        (G₁.monoEdgeSet c).ncard := Nat.sInf_le ⟨c, rfl⟩
    exact h1.trans hle
  · have hemp : {m : ℕ | ∃ c : V → Fin k, (G₁.monoEdgeSet c).ncard = m} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro m ⟨c, rfl⟩
      exact hne ⟨(G₂.monoEdgeSet c).ncard, c, rfl⟩
    rw [hemp, Set.not_nonempty_iff_eq_empty.mp hne]

/-- On finite `V`, when `1 ≤ k`, `G.deletionNumber k ≤ G.edgeSet.ncard`. -/
theorem deletionNumber_le_edgeSet_ncard [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.deletionNumber k ≤ G.edgeSet.ncard :=
  (deletionNumber_le_iff (Or.inl hk)).mpr ⟨G, le_rfl, by
    rw [sdiff_self]
    exact ⟨Coloring.mk (fun _ ↦ ⟨0, hk⟩) fun {_ _} hadj _ ↦ (bot_adj _ _).mp hadj⟩, le_rfl⟩

private lemma deletionNumber_le_add_ncard_sdiff [Finite V] (G₁ G₂ : SimpleGraph V) (k : ℕ) :
    G₁.deletionNumber k ≤ G₂.deletionNumber k + (G₁.edgeSet \ G₂.edgeSet).ncard := by
  by_cases hk : 1 ≤ k ∨ IsEmpty V
  · have hne : {m : ℕ | ∃ c : V → Fin k, (G₂.monoEdgeSet c).ncard = m}.Nonempty := by
      rcases hk with hk | hemp
      · exact ⟨_, fun _ ↦ ⟨0, hk⟩, rfl⟩
      · exact ⟨_, fun v ↦ hemp.elim v, rfl⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    rw [← G₂.deletionNumber_eq_sInf_monoEdgeSet_ncard] at hc
    have hsub : G₁.monoEdgeSet c ⊆ G₂.monoEdgeSet c ∪ (G₁.edgeSet \ G₂.edgeSet) := by
      rintro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases mk_mem_monoEdgeSet_iff.mp he with ⟨hadj1, hcol⟩
        by_cases hadj2 : G₂.Adj u v
        · exact Or.inl (mk_mem_monoEdgeSet_iff.mpr ⟨hadj2, hcol⟩)
        · exact Or.inr ⟨hadj1, hadj2⟩
    have hnc : (G₁.monoEdgeSet c).ncard ≤
        (G₂.monoEdgeSet c).ncard + (G₁.edgeSet \ G₂.edgeSet).ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_union_le (G₂.monoEdgeSet c) (G₁.edgeSet \ G₂.edgeSet))
    have h1 : G₁.deletionNumber k ≤ (G₁.monoEdgeSet c).ncard := by
      rw [G₁.deletionNumber_eq_sInf_monoEdgeSet_ncard]
      exact Nat.sInf_le ⟨c, rfl⟩
    omega
  · rcases not_or.mp hk with ⟨hk1, hne_emp⟩
    have hk0 : k = 0 := by omega
    obtain ⟨v₀⟩ := not_isEmpty_iff.mp hne_emp
    subst hk0
    have hemp : {m : ℕ | ∃ c : V → Fin 0, (G₁.monoEdgeSet c).ncard = m} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨c, _⟩
      exact (c v₀).elim0
    rw [G₁.deletionNumber_eq_sInf_monoEdgeSet_ncard, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- One-sided edge-edit bound on `deletionNumber`:
`(G₁.deletionNumber k : ℤ) - G₂.deletionNumber k ≤ (G₁.edgeSet \ G₂.edgeSet).ncard`. -/
theorem deletionNumber_sdiff_sub_le [Finite V] (G₁ G₂ : SimpleGraph V) (k : ℕ) :
    (G₁.deletionNumber k : ℤ) - (G₂.deletionNumber k : ℤ) ≤
      ((G₁.edgeSet \ G₂.edgeSet).ncard : ℤ) := by
  have h : G₁.deletionNumber k ≤ G₂.deletionNumber k + (G₁.edgeSet \ G₂.edgeSet).ncard :=
    deletionNumber_le_add_ncard_sdiff G₁ G₂ k
  omega

/-- Symmetric edge-edit Lipschitz bound on `deletionNumber`:
`|(G₁.deletionNumber k : ℤ) - G₂.deletionNumber k| ≤ (symmDiff G₁.edgeSet G₂.edgeSet).ncard`. -/
theorem abs_deletionNumber_sub_le_ncard_symmDiff [Finite V] (G₁ G₂ : SimpleGraph V) (k : ℕ) :
    |(G₁.deletionNumber k : ℤ) - (G₂.deletionNumber k : ℤ)| ≤
      ((symmDiff G₁.edgeSet G₂.edgeSet).ncard : ℤ) := by
  have hsub1 : G₁.edgeSet \ G₂.edgeSet ⊆ symmDiff G₁.edgeSet G₂.edgeSet :=
    le_sup_left.trans (symmDiff_def _ _).ge
  have hsub2 : G₂.edgeSet \ G₁.edgeSet ⊆ symmDiff G₁.edgeSet G₂.edgeSet := by
    rw [symmDiff_comm]
    exact le_sup_left.trans (symmDiff_def _ _).ge
  have h1 : ((G₁.edgeSet \ G₂.edgeSet).ncard : ℤ) ≤
      ((symmDiff G₁.edgeSet G₂.edgeSet).ncard : ℤ) :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard hsub1 (Set.toFinite _))
  have h2 : ((G₂.edgeSet \ G₁.edgeSet).ncard : ℤ) ≤
      ((symmDiff G₁.edgeSet G₂.edgeSet).ncard : ℤ) :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard hsub2 (Set.toFinite _))
  have hs1 := deletionNumber_sdiff_sub_le G₁ G₂ k
  have hs2 := deletionNumber_sdiff_sub_le G₂ G₁ k
  rw [abs_sub_le_iff]
  omega

/-- **Exact correspondence between global improper chromatic number and deletion number.** On
finite `V`, for `1 ≤ k`, `G.globalImproperChromaticNumber t ≤ k` if and only if
`2 * (G.deletionNumber k : ℝ) ≤ t * (Fintype.card V : ℝ)`. -/
theorem globalImproperChromaticNumber_le_iff_deletionNumber_le [Fintype V] (G : SimpleGraph V)
    (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    G.globalImproperChromaticNumber t ≤ k ↔
      2 * (G.deletionNumber k : ℝ) ≤ t * (Fintype.card V : ℝ) := by
  rw [globalImproperChromaticNumber_le_iff_globalImproperColorable, globalImproperColorable_def]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [isGlobalImproperColoring_iff_ncard_le, Nat.card_eq_fintype_card] at hc
    have hdel : G.deletionNumber k ≤ (G.monoEdgeSet c).ncard := by
      rw [deletionNumber_eq_sInf_monoEdgeSet_ncard]
      exact Nat.sInf_le ⟨c, rfl⟩
    have hcast : (G.deletionNumber k : ℝ) ≤ ((G.monoEdgeSet c).ncard : ℝ) := by
      exact_mod_cast hdel
    linarith
  · have hne : {m : ℕ | ∃ c : V → Fin k, (G.monoEdgeSet c).ncard = m}.Nonempty :=
      ⟨_, fun _ ↦ ⟨0, hk⟩, rfl⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    rw [← G.deletionNumber_eq_sInf_monoEdgeSet_ncard] at hc
    refine ⟨c, isGlobalImproperColoring_iff_ncard_le.mpr ?_⟩
    rw [hc, Nat.card_eq_fintype_card]
    exact hle

end DeletionNumber

/-! ### 7. Concrete Finite Separation Witnesses on `K₄` and `K₅` -/

section Witnesses

private lemma card_monoEdgeSet_top_fin_four_two (c : Fin 4 → Fin 2) :
    2 ≤ ((⊤ : SimpleGraph (Fin 4)).monoEdgeSet c).ncard := by
  classical
  let S0 := Finset.univ.filter fun v : Fin 4 ↦ c v = 0
  let S1 := Finset.univ.filter fun v : Fin 4 ↦ c v = 1
  have hsum : #S0 + #S1 = 4 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 4)))
      (f := c) fun v _ ↦ Finset.mem_univ (c v)
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [Finset.card_univ, Fintype.card_fin, huniv, Finset.sum_pair (by decide)] at hpart
    exact hpart.symm
  have hchoose : 2 ≤ (#S0).choose 2 + (#S1).choose 2 := by
    have hle0 : #S0 ≤ 4 := Finset.card_le_univ S0
    interval_cases h0 : #S0 <;> (have h1 : #S1 = 4 - #S0 := by omega)
    all_goals rw [h1, h0]; decide
  have hind : ∀ i : Fin 2,
      ((⊤ : SimpleGraph (Fin 4)).induce {v : Fin 4 | c v = i}).edgeSet.ncard =
        (#(Finset.univ.filter fun v : Fin 4 ↦ c v = i)).choose 2 := fun i ↦ by
    have htop : (⊤ : SimpleGraph (Fin 4)).induce {v : Fin 4 | c v = i} = ⊤ := by
      ext u v; simp [Subtype.ext_iff]
    rw [htop, ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    have hcard : Fintype.card {v : Fin 4 | c v = i} =
        #(Finset.univ.filter fun v : Fin 4 ↦ c v = i) := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun v : Fin 4 ↦ c v = i) (by simp)]
    rw [hcard]
  rw [ncard_monoEdgeSet_eq_sum_induce_edgeSet]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), hind 0, hind 1]
  exact hchoose

/-- For `K₄` (`⊤ : SimpleGraph (Fin 4)`), the `2`-colorability edge-deletion number is `2`. -/
theorem deletionNumber_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).deletionNumber 2 = 2 := by
  rw [deletionNumber_eq_sInf_monoEdgeSet_ncard]
  refine le_antisymm ?_ ?_
  · let c : Fin 4 → Fin 2 := fun v ↦ if v.1 < 2 then 0 else 1
    have hnc : ((⊤ : SimpleGraph (Fin 4)).monoEdgeSet c).ncard = 2 := by
      have heq : (⊤ : SimpleGraph (Fin 4)).monoEdgeSet c = {s(0, 1), s(2, 3)} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mk_mem_monoEdgeSet_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [heq, Set.ncard_pair (by decide)]
    exact Nat.sInf_le ⟨c, hnc⟩
  · refine le_csInf ⟨_, fun _ ↦ 0, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    exact card_monoEdgeSet_top_fin_four_two c

/-- For `K₄` (`⊤ : SimpleGraph (Fin 4)`), the `3`-colorability edge-deletion number is `1`. -/
theorem deletionNumber_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).deletionNumber 3 = 1 := by
  rw [deletionNumber_eq_sInf_monoEdgeSet_ncard]
  refine le_antisymm ?_ ?_
  · let c : Fin 4 → Fin 3 :=
      fun v ↦ if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else 2
    have hnc : ((⊤ : SimpleGraph (Fin 4)).monoEdgeSet c).ncard = 1 := by
      have heq : (⊤ : SimpleGraph (Fin 4)).monoEdgeSet c = {s(0, 1)} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mk_mem_monoEdgeSet_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [heq, Set.ncard_singleton]
    exact Nat.sInf_le ⟨c, hnc⟩
  · refine le_csInf ⟨_, fun _ ↦ 0, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    by_contra! hlt
    have hzero : ((⊤ : SimpleGraph (Fin 4)).monoEdgeSet c).ncard = 0 := by omega
    have hemp : (⊤ : SimpleGraph (Fin 4)).monoEdgeSet c = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
    have hinj : Function.Injective c := by
      intro u v heq
      by_contra hne
      have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin 4)).monoEdgeSet c :=
        mk_mem_monoEdgeSet_iff.mpr ⟨hne, heq⟩
      rw [hemp] at hmem
      exact hmem
    have hcard := Fintype.card_le_of_injective c hinj
    simp at hcard

/-- Exact global `(1 / 2)`-defective chromatic number of `K₄`: `χ_{1/2}^g(K₄) = 3`. -/
theorem globalImproperChromaticNumber_top_fin_four_half :
    (⊤ : SimpleGraph (Fin 4)).globalImproperChromaticNumber (1 / 2) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
      globalImproperChromaticNumber_le_iff_deletionNumber_le _ _ (by decide),
      deletionNumber_top_fin_four_three, Fintype.card_fin]
    norm_num
  · rw [← not_lt]
    intro hlt
    have hle : (⊤ : SimpleGraph (Fin 4)).globalImproperChromaticNumber (1 / 2) ≤ (2 : ℕ) := by
      have hn : (⊤ : SimpleGraph (Fin 4)).globalImproperChromaticNumber (1 / 2) ≠ ⊤ :=
        (⊤ : SimpleGraph (Fin 4)).globalImproperChromaticNumber_ne_top (by norm_num)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
      rw [← hm] at hlt ⊢
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)
    rw [globalImproperChromaticNumber_le_iff_deletionNumber_le _ _ (by decide),
      deletionNumber_top_fin_four_two, Fintype.card_fin] at hle
    norm_num at hle

/-- Strict separation on `K₄`: at threshold `t = 1 / 2`,
`χ_{1/2}^g(K₄) = 3 < 4 = χ₀(K₄)` (`⌊1/2⌋₊ = 0`). -/
theorem globalImproperChromaticNumber_top_fin_four_lt_improper :
    (⊤ : SimpleGraph (Fin 4)).globalImproperChromaticNumber (1 / 2) <
      (⊤ : SimpleGraph (Fin 4)).improperChromaticNumber 0 := by
  rw [globalImproperChromaticNumber_top_fin_four_half,
    improperChromaticNumber_zero_eq_chromaticNumber, chromaticNumber_top, Fintype.card_fin]
  decide

private lemma card_monoEdgeSet_top_fin_five_two (c : Fin 5 → Fin 2) :
    4 ≤ ((⊤ : SimpleGraph (Fin 5)).monoEdgeSet c).ncard := by
  classical
  let S0 := Finset.univ.filter fun v : Fin 5 ↦ c v = 0
  let S1 := Finset.univ.filter fun v : Fin 5 ↦ c v = 1
  have hsum : #S0 + #S1 = 5 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
      (f := c) fun v _ ↦ Finset.mem_univ (c v)
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [Finset.card_univ, Fintype.card_fin, huniv, Finset.sum_pair (by decide)] at hpart
    exact hpart.symm
  have hchoose : 4 ≤ (#S0).choose 2 + (#S1).choose 2 := by
    have hle0 : #S0 ≤ 5 := Finset.card_le_univ S0
    interval_cases h0 : #S0 <;> (have h1 : #S1 = 5 - #S0 := by omega)
    all_goals rw [h1, h0]; decide
  have hind : ∀ i : Fin 2,
      ((⊤ : SimpleGraph (Fin 5)).induce {v : Fin 5 | c v = i}).edgeSet.ncard =
        (#(Finset.univ.filter fun v : Fin 5 ↦ c v = i)).choose 2 := fun i ↦ by
    have htop : (⊤ : SimpleGraph (Fin 5)).induce {v : Fin 5 | c v = i} = ⊤ := by
      ext u v; simp [Subtype.ext_iff]
    rw [htop, ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    have hcard : Fintype.card {v : Fin 5 | c v = i} =
        #(Finset.univ.filter fun v : Fin 5 ↦ c v = i) := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun v : Fin 5 ↦ c v = i) (by simp)]
    rw [hcard]
  rw [ncard_monoEdgeSet_eq_sum_induce_edgeSet]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), hind 0, hind 1]
  exact hchoose

/-- For `K₅` (`⊤ : SimpleGraph (Fin 5)`), the `2`-colorability edge-deletion number is `4`. -/
theorem deletionNumber_top_fin_five_two :
    (⊤ : SimpleGraph (Fin 5)).deletionNumber 2 = 4 := by
  rw [deletionNumber_eq_sInf_monoEdgeSet_ncard]
  refine le_antisymm ?_ ?_
  · let c : Fin 5 → Fin 2 := fun v ↦ if v.1 < 3 then 0 else 1
    have hnc : ((⊤ : SimpleGraph (Fin 5)).monoEdgeSet c).ncard = 4 := by
      have heq : (⊤ : SimpleGraph (Fin 5)).monoEdgeSet c =
          {s(0, 1), s(0, 2), s(1, 2), s(3, 4)} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mk_mem_monoEdgeSet_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [heq]
      have h1 : s((0 : Fin 5), 1) ∉ ({s(0, 2), s(1, 2), s(3, 4)} : Set (Sym2 (Fin 5))) := by
        decide
      have h2 : s((0 : Fin 5), 2) ∉ ({s(1, 2), s(3, 4)} : Set (Sym2 (Fin 5))) := by decide
      have h3 : s((1 : Fin 5), 2) ≠ s((3 : Fin 5), 4) := by decide
      rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_pair h3]
    exact Nat.sInf_le ⟨c, hnc⟩
  · refine le_csInf ⟨_, fun _ ↦ 0, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    exact card_monoEdgeSet_top_fin_five_two c

/-- Exact global `(8 / 5)`-defective chromatic number of `K₅`: `χ_{8/5}^g(K₅) = 2`, strictly
separating it from `χ₁(K₅) = 3`. -/
theorem globalImproperChromaticNumber_top_fin_five_eight_fifths :
    (⊤ : SimpleGraph (Fin 5)).globalImproperChromaticNumber (8 / 5) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      globalImproperChromaticNumber_le_iff_deletionNumber_le _ _ (by decide),
      deletionNumber_top_fin_five_two, Fintype.card_fin]
    norm_num
  · rw [← not_lt]
    intro hlt
    have hle : (⊤ : SimpleGraph (Fin 5)).globalImproperChromaticNumber (8 / 5) ≤ (1 : ℕ) := by
      have hn : (⊤ : SimpleGraph (Fin 5)).globalImproperChromaticNumber (8 / 5) ≠ ⊤ :=
        (⊤ : SimpleGraph (Fin 5)).globalImproperChromaticNumber_ne_top (by norm_num)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
      rw [← hm] at hlt ⊢
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)
    rw [globalImproperChromaticNumber_le_iff_deletionNumber_le _ _ (by decide)] at hle
    have h10 : (⊤ : SimpleGraph (Fin 5)).deletionNumber 1 = 10 := by
      rw [deletionNumber_eq_sInf_monoEdgeSet_ncard]
      have heq : {m : ℕ | ∃ c : Fin 5 → Fin 1,
          ((⊤ : SimpleGraph (Fin 5)).monoEdgeSet c).ncard = m} = {10} := by
        ext m
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨c, rfl⟩
          have huniv :
              (⊤ : SimpleGraph (Fin 5)).monoEdgeSet c = (⊤ : SimpleGraph (Fin 5)).edgeSet := by
            ext e
            induction e using Sym2.ind with
            | _ u v =>
              rw [mem_edgeSet, mk_mem_monoEdgeSet_iff]
              simp [Subsingleton.elim (c u) (c v)]
          rw [huniv, ← coe_edgeFinset, Set.ncard_coe_finset,
            card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
          decide
        · rintro rfl
          refine ⟨fun _ ↦ 0, ?_⟩
          have huniv : (⊤ : SimpleGraph (Fin 5)).monoEdgeSet (fun _ ↦ (0 : Fin 1)) =
              (⊤ : SimpleGraph (Fin 5)).edgeSet := by
            ext e
            induction e using Sym2.ind with
            | _ u v => rw [mem_edgeSet, mk_mem_monoEdgeSet_iff]; simp
          rw [huniv, ← coe_edgeFinset, Set.ncard_coe_finset,
            card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
          decide
      rw [heq, csInf_singleton]
    rw [h10, Fintype.card_fin] at hle
    norm_num at hle

/-- Exact global `1`-stability number of `K₄`: `α₁^g(K₄) = 2`. -/
theorem globalStabilityNumber_top_fin_four_one :
    (⊤ : SimpleGraph (Fin 4)).globalStabilityNumber 1 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, globalStabilityNumber_lt_iff]
    intro S hS
    by_contra! hge
    have htop : (⊤ : SimpleGraph (Fin 4)).induce S = ⊤ := by
      ext u v; simp [Subtype.ext_iff]
    have hedge : ((⊤ : SimpleGraph (Fin 4)).induce S).edgeSet.ncard = S.ncard.choose 2 := by
      let _ : Fintype S := hS.1.fintype
      rw [htop, ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hle := hS.2
    rw [hedge] at hle
    have hle4 : S.ncard ≤ 4 := by
      simpa using Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ
    interval_cases S.ncard
    · norm_num [show Nat.choose 3 2 = 3 by decide] at hle
    · norm_num [show Nat.choose 4 2 = 6 by decide] at hle
  · have hloc : (⊤ : SimpleGraph (Fin 4)).localStabilityNumber 1 = 2 := by
      rw [localStabilityNumber_def, degKIndepNum_top, Fintype.card_fin]
      decide
    have hle := (⊤ : SimpleGraph (Fin 4)).localStabilityNumber_le_globalStabilityNumber
      (t := 1) (by norm_num)
    rw [Nat.floor_one] at hle
    exact hloc ▸ hle

end Witnesses

end SimpleGraph
