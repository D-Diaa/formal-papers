module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chain Number, Chain-Like Obstructions, and Equivalence Coverings of Simple Graphs

This module develops the *chain number* (`PaperLib.SimpleGraph.chainNumber`) of simple graphs,
the three canonical chain-like graph families (half-graphs, threshold chain graphs, and
co-half-graphs) together with their double-Ramsey obstruction characterization, and the
*equivalence covering number* (`PaperLib.SimpleGraph.equivalenceCoveringNumber`) together with the
Lovász–Nešetřil–Pultr / Alon multilinear-polynomial lower bound on cycle complements under
standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.HasChainOfLength`, `PaperLib.SimpleGraph.chainNumber`: induced bi-chain
  configurations of length `k` and the chain number invariant of a simple graph.
* `PaperLib.SimpleGraph.halfGraph`, `PaperLib.SimpleGraph.thresholdChainGraph`,
  `PaperLib.SimpleGraph.coHalfGraph`: the canonical half-graph $H^{\circ\circ}_k$, threshold chain
  graph $H^{\bullet\circ}_k$, and co-half-graph $H^{\bullet\bullet}_k$ on `Fin k ⊕ Fin k`.
* `PaperLib.SimpleGraph.chainRamseyBound`: explicit iterated Erdős–Szekeres Ramsey threshold
  bounding chain number on $\{H^{\circ\circ}_m, H^{\bullet\circ}_m, H^{\bullet\bullet}_m\}$-free
  graphs.
* `PaperLib.SimpleGraph.IsEquivalenceGraph`, `PaperLib.SimpleGraph.HasEquivalenceCover`,
  `PaperLib.SimpleGraph.equivalenceCoveringNumber`: equivalence graphs (disjoint unions of cliques)
  and the minimum number of equivalence subgraphs whose edge union equals `G`.

## Main results

* `PaperLib.SimpleGraph.hasChainOfLength_chainNumber`,
  `PaperLib.SimpleGraph.chainNumber_mono_embedding`,
  `PaperLib.SimpleGraph.chainNumber_compl_le_succ`: attainment, induced-subgraph monotonicity, and
  complementation stability of chain number on finite simple graphs.
* `PaperLib.SimpleGraph.exists_chainLike_embedding_of_hasChainOfLength`: every graph of chain
  length at least `chainRamseyBound m` embeds `halfGraph m`, `thresholdChainGraph m`, or
  `coHalfGraph m` as an induced subgraph.
* `PaperLib.SimpleGraph.sub_two_le_two_pow_of_hasEquivalenceCover_compl_cycleGraph`,
  `PaperLib.SimpleGraph.logb_two_sub_one_le_equivalenceCoveringNumber_compl_cycleGraph`: for all
  `n ≥ 3`, `n - 2 ≤ 2 ^ equivalenceCoveringNumber (cycleGraph n)ᶜ`, and for all `n ≥ 4`,
  `Real.logb 2 n - 1 ≤ equivalenceCoveringNumber (cycleGraph n)ᶜ`.

## References

* L. Lovász, J. Nešetřil, and A. Pultr, "On a Product Dimension of Graphs",
  *J. Combin. Theory Ser. B* **29**:1 (1980), 47–67, `doi:10.1016/0095-8956(80)90043-X`.
* N. Alon, "Covering Graphs by the Minimum Number of Equivalence Relations",
  *Combinatorica* **6**:3 (1986), 201–206, `doi:10.1007/BF02579381`.
* M. Chudnovsky and V. Sivaraman, "Odd Holes in Bull-Free Graphs",
  *SIAM J. Discrete Math.* **32**:2 (2018), 951–955, `doi:10.1137/17M113130X`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset _root_.SimpleGraph
open scoped BigOperators

/-! ### 1. Chain Number and Induced Monotonicity -/

section ChainNumber

variable {V W : Type*}

/-- A simple graph `G` has a *chain of length `k`* if there exist disjoint `k`-element vertex
sequences `a, b : Fin k ↪ V` such that `G.Adj (a i) (b j) ↔ i ≤ j` for all `i, j : Fin k`. -/
@[expose]
def HasChainOfLength (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ a b : Fin k ↪ V, Disjoint (Set.range a) (Set.range b) ∧
    ∀ i j : Fin k, G.Adj (a i) (b j) ↔ i ≤ j

/-- Every simple graph has a chain of length `0`. -/
@[simp]
theorem hasChainOfLength_zero (G : SimpleGraph V) : HasChainOfLength G 0 :=
  ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, ⟨Fin.elim0, fun i ↦ i.elim0⟩, by simp, fun i ↦ i.elim0⟩

/-- Restricting a chain of length `k` to the first `l ≤ k` indices yields a chain of length `l`. -/
theorem HasChainOfLength.anti {G : SimpleGraph V} {k l : ℕ} (hlk : l ≤ k)
    (h : HasChainOfLength G k) : HasChainOfLength G l := by
  obtain ⟨a, b, hdisj, hadj⟩ := h
  let emb : Fin l ↪ Fin k := Fin.castLEEmb hlk
  refine ⟨emb.trans a, emb.trans b, ?_, fun i j ↦ ?_⟩
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact hdisj ⟨emb i, rfl⟩ ⟨emb j, heq⟩
  · simpa [emb] using hadj (Fin.castLE hlk i) (Fin.castLE hlk j)

/-- Induced subgraph embeddings preserve chains of length `k`. -/
theorem HasChainOfLength.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {k : ℕ} (h : HasChainOfLength G k) : HasChainOfLength H k := by
  obtain ⟨a, b, hdisj, hadj⟩ := h
  refine ⟨a.trans f.toEmbedding, b.trans f.toEmbedding, ?_, fun i j ↦ ?_⟩
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    have hij : a i = b j := f.injective heq.symm
    exact hdisj ⟨i, rfl⟩ ⟨j, hij.symm⟩
  · simp [f.map_adj_iff, hadj]

/-- Any chain of length `k` in a finite graph uses `2 * k` distinct vertices. -/
theorem HasChainOfLength.two_mul_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasChainOfLength G k) : 2 * k ≤ Fintype.card V := by
  obtain ⟨a, b, hdisj, _⟩ := h
  let sumEmb : Fin k ⊕ Fin k ↪ V :=
    { toFun := Sum.elim a b
      inj' := by
        rintro (i | i) (j | j) heq
        · exact congrArg Sum.inl (a.injective heq)
        · exact False.elim (Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, heq.symm⟩)
        · exact False.elim (Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨i, heq⟩)
        · exact congrArg Sum.inr (b.injective heq) }
  have hcard := Fintype.card_le_of_embedding sumEmb
  simpa [two_mul] using hcard

/-- The *chain number* `chainNumber G` of a simple graph `G` is the supremum of all `k : ℕ` for
which `G` contains a chain of length `k`. -/
noncomputable def chainNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | HasChainOfLength G k}

private theorem bddAbove_hasChainOfLength [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | HasChainOfLength G k} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V / 2, fun _ hk ↦ Nat.le_div_iff_mul_le (by positivity) |>.mpr
    (by linarith [hk.two_mul_le_card])⟩

/-- On a finite vertex type, `G` attains a chain of length `chainNumber G`. -/
theorem hasChainOfLength_chainNumber [Finite V] (G : SimpleGraph V) :
    HasChainOfLength G (chainNumber G) :=
  Nat.sSup_mem ⟨0, hasChainOfLength_zero G⟩ (bddAbove_hasChainOfLength G)

/-- Characterization of `k ≤ chainNumber G` on a finite vertex type. -/
theorem le_chainNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ chainNumber G ↔ HasChainOfLength G k :=
  ⟨fun hk ↦ (hasChainOfLength_chainNumber G).anti hk,
    fun hk ↦ le_csSup (bddAbove_hasChainOfLength G) hk⟩

/-- Characterization of `chainNumber G ≤ k` on a finite vertex type. -/
theorem chainNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    chainNumber G ≤ k ↔ ∀ l, HasChainOfLength G l → l ≤ k :=
  csSup_le_iff (bddAbove_hasChainOfLength G) ⟨0, hasChainOfLength_zero G⟩

/-- Induced subgraph embeddings cannot increase `chainNumber`. -/
theorem chainNumber_mono_embedding [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : chainNumber G ≤ chainNumber H :=
  le_chainNumber_iff.mpr ((hasChainOfLength_chainNumber G).of_embedding f)

/-- Taking the graph complement changes the chain number by at most `1`. -/
theorem chainNumber_compl_le_succ [Finite V] (G : SimpleGraph V) :
    chainNumber Gᶜ ≤ chainNumber G + 1 := by
  rw [chainNumber_le_iff]
  intro l hl
  rcases l with _ | k
  · exact Nat.zero_le _
  suffices HasChainOfLength G k by
    exact Nat.succ_le_succ (le_chainNumber_iff.mpr this)
  rcases eq_or_ne k 0 with rfl | hk
  · exact hasChainOfLength_zero G
  obtain ⟨a, b, hdisj, hadj⟩ := hl
  let a' : Fin k ↪ V := Fin.castSuccEmb.trans b
  let b' : Fin k ↪ V := (Fin.succEmb k).trans a
  refine ⟨a', b', ?_, fun i j ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    change a (Fin.succ j) = b (Fin.castSucc i) at heq
    exact Set.disjoint_left.mp hdisj ⟨Fin.succ j, rfl⟩ ⟨Fin.castSucc i, heq.symm⟩
  · have hne : a (Fin.succ j) ≠ b (Fin.castSucc i) := fun heq ↦
      Set.disjoint_left.mp hdisj ⟨Fin.succ j, rfl⟩ ⟨Fin.castSucc i, heq.symm⟩
    have hcompl : G.Adj (a' i) (b' j) ↔
        ¬Gᶜ.Adj (a (Fin.succ j)) (b (Fin.castSucc i)) := by
      dsimp [a', b']
      rw [G.adj_comm, _root_.SimpleGraph.compl_adj, not_and, Classical.not_not]
      exact ⟨fun h _ ↦ h, fun h ↦ h hne⟩
    rw [hcompl, hadj]
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega

end ChainNumber

/-! ### 2. Canonical Chain-Like Graphs and Ramsey Stability -/

section ChainLike

/-- The canonical *half-graph* $H^{\circ\circ}_k$ on `Fin k ⊕ Fin k`, with edges between
`Sum.inl i` and `Sum.inr j` whenever `i ≤ j`. -/
@[expose]
def halfGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => i ≤ j
    | Sum.inr j, Sum.inl i => i ≤ j
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | i <;> rcases v with j | j <;> exact h⟩
  loopless := ⟨fun u ↦ by rcases u with i | i <;> simp⟩

/-- The canonical *threshold chain graph* $H^{\bullet\circ}_k$ on `Fin k ⊕ Fin k`, obtained from
`halfGraph k` by turning the left part into a clique. -/
@[expose]
def thresholdChainGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr j => i ≤ j
    | Sum.inr j, Sum.inl i => i ≤ j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨fun u ↦ by rcases u with i | i <;> simp⟩

/-- The canonical *co-half-graph* $H^{\bullet\bullet}_k$ on `Fin k ⊕ Fin k`, obtained from
`thresholdChainGraph k` by turning both parts into cliques. -/
@[expose]
def coHalfGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr j => i ≤ j
    | Sum.inr j, Sum.inl i => i ≤ j
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨fun u ↦ by rcases u with i | i <;> simp⟩

@[simp]
theorem halfGraph_adj_inl_inl (k : ℕ) (i j : Fin k) :
    ¬(halfGraph k).Adj (Sum.inl i) (Sum.inl j) := not_false

@[simp]
theorem halfGraph_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (halfGraph k).Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j := Iff.rfl

@[simp]
theorem halfGraph_adj_inr_inl (k : ℕ) (j i : Fin k) :
    (halfGraph k).Adj (Sum.inr j) (Sum.inl i) ↔ i ≤ j := Iff.rfl

@[simp]
theorem halfGraph_adj_inr_inr (k : ℕ) (i j : Fin k) :
    ¬(halfGraph k).Adj (Sum.inr i) (Sum.inr j) := not_false

@[simp]
theorem thresholdChainGraph_adj_inl_inl (k : ℕ) (i j : Fin k) :
    (thresholdChainGraph k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp]
theorem thresholdChainGraph_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (thresholdChainGraph k).Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j := Iff.rfl

@[simp]
theorem thresholdChainGraph_adj_inr_inl (k : ℕ) (j i : Fin k) :
    (thresholdChainGraph k).Adj (Sum.inr j) (Sum.inl i) ↔ i ≤ j := Iff.rfl

@[simp]
theorem thresholdChainGraph_adj_inr_inr (k : ℕ) (i j : Fin k) :
    ¬(thresholdChainGraph k).Adj (Sum.inr i) (Sum.inr j) := not_false

@[simp]
theorem coHalfGraph_adj_inl_inl (k : ℕ) (i j : Fin k) :
    (coHalfGraph k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp]
theorem coHalfGraph_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (coHalfGraph k).Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j := Iff.rfl

@[simp]
theorem coHalfGraph_adj_inr_inl (k : ℕ) (j i : Fin k) :
    (coHalfGraph k).Adj (Sum.inr j) (Sum.inl i) ↔ i ≤ j := Iff.rfl

@[simp]
theorem coHalfGraph_adj_inr_inr (k : ℕ) (i j : Fin k) :
    (coHalfGraph k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

/-- `halfGraph k` contains a chain of length `k`. -/
theorem hasChainOfLength_halfGraph (k : ℕ) : HasChainOfLength (halfGraph k) k :=
  ⟨Function.Embedding.inl, Function.Embedding.inr,
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
    fun _ _ ↦ Iff.rfl⟩

/-- `thresholdChainGraph k` contains a chain of length `k`. -/
theorem hasChainOfLength_thresholdChainGraph (k : ℕ) :
    HasChainOfLength (thresholdChainGraph k) k :=
  ⟨Function.Embedding.inl, Function.Embedding.inr,
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
    fun _ _ ↦ Iff.rfl⟩

/-- `coHalfGraph k` contains a chain of length `k`. -/
theorem hasChainOfLength_coHalfGraph (k : ℕ) : HasChainOfLength (coHalfGraph k) k :=
  ⟨Function.Embedding.inl, Function.Embedding.inr,
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
    fun _ _ ↦ Iff.rfl⟩

/-- Iterated Erdős–Szekeres binomial Ramsey bound controlling chain number on chain-like-free
graphs. -/
def chainRamseyBound (m : ℕ) : ℕ :=
  let r := (m + m).choose m
  (r + r).choose r

private theorem extract_monotone_clique_or_indep {V : Type*} (G : SimpleGraph V) {n r : ℕ}
    (f : Fin n ↪ V) (hr : (r + r).choose r ≤ n) :
    ∃ e : Fin r ↪o Fin n,
      (∀ i j : Fin r, i ≠ j → G.Adj (f (e i)) (f (e j))) ∨
        (∀ i j : Fin r, i ≠ j → ¬G.Adj (f (e i)) (f (e j))) := by
  rcases eq_or_ne r 0 with rfl | hr_pos
  · refine ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩, Or.inl fun i ↦ i.elim0⟩
  have hcard : (r - 1 + (r - 1)).choose (r - 1) ≤ #(Finset.univ : Finset (Fin n)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : (r - 1 + (r - 1)).choose (r - 1) ≤ (r + r).choose r := by
      have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr_pos)).symm
      rw [hr1]
      have hstep1 : (r - 1 + (r - 1)).choose (r - 1) ≤ (r - 1 + 1 + (r - 1)).choose (r - 1) :=
        Nat.choose_le_choose (r - 1) (by omega)
      have hstep2 : (r - 1 + 1 + (r - 1)).choose (r - 1) ≤
          (r - 1 + 1 + (r - 1 + 1)).choose (r - 1 + 1) := by
        rw [show r - 1 + 1 + (r - 1 + 1) = (r - 1 + 1 + (r - 1)) + 1 by omega,
          Nat.choose_succ_succ']
        exact Nat.le_add_right _ _
      exact hstep1.trans hstep2
    exact hle.trans hr
  have hram := (G.comap f).exists_isNClique_or_isNIndepSet_of_choose_le (r - 1) (r - 1)
    Finset.univ hcard
  have hr_succ : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr_pos)
  rcases hram with ⟨t, _, hcl⟩ | ⟨t, _, hind⟩
  · have ht : t.card = r := hcl.2.trans hr_succ
    refine ⟨t.orderEmbOfFin ht, Or.inl fun i j hij ↦ ?_⟩
    exact hcl.1 (t.orderEmbOfFin_mem ht i) (t.orderEmbOfFin_mem ht j)
      ((t.orderEmbOfFin ht).injective.ne hij)
  · have ht : t.card = r := hind.2.trans hr_succ
    refine ⟨t.orderEmbOfFin ht, Or.inr fun i j hij ↦ ?_⟩
    exact hind.1 (t.orderEmbOfFin_mem ht i) (t.orderEmbOfFin_mem ht j)
      ((t.orderEmbOfFin ht).injective.ne hij)

/-- **Ramsey characterization of bounded chain number** (Chudnovsky–Sivaraman 2018): every graph
containing a chain of length `chainRamseyBound m` embeds `halfGraph m`, `thresholdChainGraph m`,
or `coHalfGraph m` as an induced subgraph. -/
theorem exists_chainLike_embedding_of_hasChainOfLength {V : Type*} {G : SimpleGraph V} (m : ℕ)
    (h : HasChainOfLength G (chainRamseyBound m)) :
    Nonempty (halfGraph m ↪g G) ∨ Nonempty (thresholdChainGraph m ↪g G) ∨
      Nonempty (coHalfGraph m ↪g G) := by
  rcases eq_or_ne m 0 with rfl | hm_pos
  · refine Or.inl ⟨{ toFun := Sum.elim Fin.elim0 Fin.elim0
                     inj' := by rintro (i | i) <;> exact i.elim0
                     map_rel_iff' := by rintro (i | i) <;> exact i.elim0 }⟩
  obtain ⟨a, b, hdisj, hadj⟩ := h
  let r := (m + m).choose m
  obtain ⟨e₁, ha_hom⟩ := extract_monotone_clique_or_indep G a (le_rfl : (r + r).choose r ≤ _)
  let a₁ : Fin r ↪ V := e₁.toEmbedding.trans a
  let b₁ : Fin r ↪ V := e₁.toEmbedding.trans b
  obtain ⟨e₂, hb_hom⟩ := extract_monotone_clique_or_indep G b₁ (le_rfl : (m + m).choose m ≤ r)
  let a₂ : Fin m ↪ V := e₂.toEmbedding.trans a₁
  let b₂ : Fin m ↪ V := e₂.toEmbedding.trans b₁
  have hdisj₂ : Disjoint (Set.range a₂) (Set.range b₂) := by
    rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact hdisj ⟨e₁ (e₂ i), rfl⟩ ⟨e₁ (e₂ j), heq⟩
  have hadj₂ : ∀ i j : Fin m, G.Adj (a₂ i) (b₂ j) ↔ i ≤ j := fun i j ↦ by
    simpa [a₂, b₂, a₁, b₁] using hadj (e₁ (e₂ i)) (e₁ (e₂ j))
  have hsum_inj : Function.Injective (Sum.elim a₂ b₂) := by
    rintro (i | i) (j | j) heq
    · exact congrArg Sum.inl (a₂.injective heq)
    · exact False.elim (Set.disjoint_left.mp hdisj₂ ⟨i, rfl⟩ ⟨j, heq.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hdisj₂ ⟨j, rfl⟩ ⟨i, heq⟩)
    · exact congrArg Sum.inr (b₂.injective heq)
  rcases ha_hom with ha_cl | ha_ind <;> rcases hb_hom with hb_cl | hb_ind
  · -- Both `a₂` and `b₂` are cliques: `coHalfGraph m`
    refine Or.inr (Or.inr ⟨{ toFun := Sum.elim a₂ b₂, inj' := hsum_inj, map_rel_iff' := ?_ }⟩)
    rintro (i | i) (j | j)
    · change G.Adj (a₂ i) (a₂ j) ↔ i ≠ j
      exact ⟨fun h heq ↦ h.ne (congrArg a₂ heq),
        fun hij ↦ ha_cl (e₂ i) (e₂ j) (e₂.injective.ne hij)⟩
    · exact hadj₂ i j
    · exact (G.adj_comm _ _).trans (hadj₂ j i)
    · change G.Adj (b₂ i) (b₂ j) ↔ i ≠ j
      exact ⟨fun h heq ↦ h.ne (congrArg b₂ heq), fun hij ↦ hb_cl i j hij⟩
  · -- `a₂` is a clique, `b₂` is an independent set: `thresholdChainGraph m`
    refine Or.inr (Or.inl ⟨{ toFun := Sum.elim a₂ b₂, inj' := hsum_inj, map_rel_iff' := ?_ }⟩)
    rintro (i | i) (j | j)
    · change G.Adj (a₂ i) (a₂ j) ↔ i ≠ j
      exact ⟨fun h heq ↦ h.ne (congrArg a₂ heq),
        fun hij ↦ ha_cl (e₂ i) (e₂ j) (e₂.injective.ne hij)⟩
    · exact hadj₂ i j
    · exact (G.adj_comm _ _).trans (hadj₂ j i)
    · change G.Adj (b₂ i) (b₂ j) ↔ False
      exact ⟨fun hadj_ij ↦ hb_ind i j (fun heq ↦ hadj_ij.ne (congrArg b₂ heq)) hadj_ij,
        False.elim⟩
  · -- `a₂` is an independent set, `b₂` is a clique: reverse indices & swap parts for `threshold`
    let rev : Fin m ↪ Fin m :=
      { toFun := fun i ↦ ⟨m - 1 - i.1, by omega⟩
        inj' := fun i j hij ↦ Fin.ext (by
          have hval : m - 1 - i.1 = m - 1 - j.1 := congrArg Fin.val hij
          have := i.2; have := j.2; omega) }
    let a₃ : Fin m ↪ V := rev.trans b₂
    let b₃ : Fin m ↪ V := rev.trans a₂
    have hsum₃_inj : Function.Injective (Sum.elim a₃ b₃) := by
      rintro (i | i) (j | j) heq
      · exact congrArg Sum.inl (a₃.injective heq)
      · change b₂ (rev i) = a₂ (rev j) at heq
        exact False.elim (Set.disjoint_left.mp hdisj₂ ⟨rev j, rfl⟩ ⟨rev i, heq⟩)
      · change a₂ (rev i) = b₂ (rev j) at heq
        exact False.elim (Set.disjoint_left.mp hdisj₂ ⟨rev i, rfl⟩ ⟨rev j, heq.symm⟩)
      · exact congrArg Sum.inr (b₃.injective heq)
    refine Or.inr (Or.inl ⟨{ toFun := Sum.elim a₃ b₃, inj' := hsum₃_inj, map_rel_iff' := ?_ }⟩)
    rintro (i | i) (j | j)
    · change G.Adj (b₂ (rev i)) (b₂ (rev j)) ↔ i ≠ j
      exact ⟨fun h heq ↦ h.ne (congrArg (fun k ↦ b₂ (rev k)) heq),
        fun hij ↦ hb_cl (rev i) (rev j) (rev.injective.ne hij)⟩
    · change G.Adj (b₂ (rev i)) (a₂ (rev j)) ↔ i ≤ j
      have hrev_val : ∀ x : Fin m, (rev x).1 = m - 1 - x.1 := fun _ ↦ rfl
      rw [G.adj_comm, hadj₂ (rev j) (rev i)]
      simp only [Fin.le_def, hrev_val]
      have := i.2; have := j.2; omega
    · change G.Adj (a₂ (rev i)) (b₂ (rev j)) ↔ j ≤ i
      have hrev_val : ∀ x : Fin m, (rev x).1 = m - 1 - x.1 := fun _ ↦ rfl
      rw [hadj₂ (rev i) (rev j)]
      simp only [Fin.le_def, hrev_val]
      have := i.2; have := j.2; omega
    · change G.Adj (a₂ (rev i)) (a₂ (rev j)) ↔ False
      exact ⟨fun hadj_ij ↦
        ha_ind (e₂ (rev i)) (e₂ (rev j))
          (e₂.injective.ne (rev.injective.ne fun heq ↦
            hadj_ij.ne (congrArg (fun k ↦ a₂ (rev k)) heq))) hadj_ij,
        False.elim⟩
  · -- Both `a₂` and `b₂` are independent sets: `halfGraph m`
    refine Or.inl ⟨{ toFun := Sum.elim a₂ b₂, inj' := hsum_inj, map_rel_iff' := ?_ }⟩
    rintro (i | i) (j | j)
    · change G.Adj (a₂ i) (a₂ j) ↔ False
      exact ⟨fun hadj_ij ↦
        ha_ind (e₂ i) (e₂ j) (e₂.injective.ne fun heq ↦ hadj_ij.ne (congrArg a₂ heq)) hadj_ij,
        False.elim⟩
    · exact hadj₂ i j
    · exact (G.adj_comm _ _).trans (hadj₂ j i)
    · change G.Adj (b₂ i) (b₂ j) ↔ False
      exact ⟨fun hadj_ij ↦ hb_ind i j (fun heq ↦ hadj_ij.ne (congrArg b₂ heq)) hadj_ij,
        False.elim⟩

end ChainLike

/-! ### 3. Equivalence Graphs and Cycle-Complement Covering Bounds -/

section EquivalenceCovering

variable {V : Type*}

/-- A simple graph `G` is an *equivalence graph* (disjoint union of cliques, or $P_3$-free graph)
if adjacency is transitive on distinct vertices. -/
@[expose]
def IsEquivalenceGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

/-- Adjacency in an equivalence graph is transitive on distinct vertices. -/
theorem IsEquivalenceGraph.trans_ne {G : SimpleGraph V} (h : IsEquivalenceGraph G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hne : u ≠ w) : G.Adj u w :=
  h huv hvw hne

/-- A simple graph fails to be an equivalence graph iff it contains three vertices `u, v, w`
with `G.Adj u v`, `G.Adj v w`, `u ≠ w`, and `¬G.Adj u w`. -/
theorem not_isEquivalenceGraph_iff {G : SimpleGraph V} :
    ¬IsEquivalenceGraph G ↔ ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ ¬G.Adj u w := by
  simp only [IsEquivalenceGraph, not_forall, exists_prop]

/-- The edgeless graph `⊥` is an equivalence graph. -/
@[simp]
theorem isEquivalenceGraph_bot : IsEquivalenceGraph (⊥ : SimpleGraph V) :=
  fun _ _ _ h ↦ False.elim h

/-- `G` admits an *equivalence cover of size `k`* if there exist `k` equivalence graphs on `V`
whose edge union equals `G`. -/
@[expose]
def HasEquivalenceCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V, (∀ i, IsEquivalenceGraph (F i)) ∧
    ∀ u v : V, G.Adj u v ↔ ∃ i : Fin k, (F i).Adj u v

/-- The *equivalence covering number* `equivalenceCoveringNumber G` is the minimum `k : ℕ` for
which `G` admits an equivalence cover of size `k`. -/
noncomputable def equivalenceCoveringNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasEquivalenceCover G k}

/-- Every finite simple graph admits a finite equivalence cover (by single-edge equivalence
subgraphs). -/
theorem exists_hasEquivalenceCover [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, HasEquivalenceCover G k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eEquiv := Fintype.equivFin (Sym2 V)
  refine ⟨Fintype.card (Sym2 V), fun i ↦
    let e := eEquiv.symm i
    if e ∈ G.edgeSet then _root_.SimpleGraph.fromEdgeSet {e} else ⊥, ?_, fun u v ↦ ?_⟩
  · intro i
    dsimp only
    split_ifs with he
    · intro x y z hxy hyz hxz
      simp only [_root_.SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy hyz
      have h1 : s(x, y) = s(y, z) := hxy.1.trans hyz.1.symm
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨hxy_eq, _⟩ | ⟨hxz_eq, _⟩
      · exact False.elim (hxy.2 hxy_eq)
      · exact False.elim (hxz hxz_eq)
    · exact isEquivalenceGraph_bot
  · constructor
    · intro huv
      refine ⟨eEquiv s(u, v), ?_⟩
      simp [Equiv.symm_apply_apply, G.mem_edgeSet.mpr huv, huv.ne]
    · rintro ⟨i, hi⟩
      dsimp only at hi
      split_ifs at hi with he
      · simp only [_root_.SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hi
        rw [← G.mem_edgeSet, hi.1]
        exact he
      · exact False.elim hi

/-- On a finite vertex type, `G` admits an equivalence cover of size
`equivalenceCoveringNumber G`. -/
theorem hasEquivalenceCover_equivalenceCoveringNumber [Finite V] (G : SimpleGraph V) :
    HasEquivalenceCover G (equivalenceCoveringNumber G) :=
  Nat.sInf_mem (s := {k : ℕ | HasEquivalenceCover G k}) (exists_hasEquivalenceCover G)

/-- `equivalenceCoveringNumber G ≤ k` whenever `HasEquivalenceCover G k`. -/
theorem equivalenceCoveringNumber_le_of_hasEquivalenceCover {G : SimpleGraph V} {k : ℕ}
    (h : HasEquivalenceCover G k) : equivalenceCoveringNumber G ≤ k :=
  Nat.sInf_le h

/-- The edgeless graph `⊥` has equivalence covering number `0`. -/
@[simp]
theorem equivalenceCoveringNumber_bot : equivalenceCoveringNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero <| equivalenceCoveringNumber_le_of_hasEquivalenceCover
    ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ ↦ by simp⟩

/-- The complement of `cycleGraph 3` is edgeless and therefore has equivalence covering number
`0`. -/
theorem equivalenceCoveringNumber_compl_cycleGraph_three :
    equivalenceCoveringNumber (cycleGraph 3)ᶜ = 0 := by
  have hbot : (cycleGraph 3)ᶜ = ⊥ := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  rw [hbot, equivalenceCoveringNumber_bot]

private noncomputable def minClassRep {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  (Finset.univ.filter fun w : Fin n ↦ w = v ∨ H.Adj v w).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩

private theorem minClassRep_eq_iff {n : ℕ} {H : SimpleGraph (Fin n)} (hH : IsEquivalenceGraph H)
    (u v : Fin n) : minClassRep H u = minClassRep H v ↔ u = v ∨ H.Adj u v := by
  classical
  constructor
  · intro heq
    let m := minClassRep H u
    have hmu : m ∈ Finset.univ.filter (fun w : Fin n ↦ w = u ∨ H.Adj u w) :=
      Finset.min'_mem _ _
    have hmv : m ∈ Finset.univ.filter (fun w : Fin n ↦ w = v ∨ H.Adj v w) := by
      simpa [m, minClassRep, heq] using
        (Finset.min'_mem
          (Finset.univ.filter fun w : Fin n ↦ w = v ∨ H.Adj v w)
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩)
    rcases (Finset.mem_filter.mp hmu).2 with hm1 | hum <;>
      rcases (Finset.mem_filter.mp hmv).2 with hm2 | hvm
    · exact Or.inl (hm1.symm.trans hm2)
    · exact Or.inr (hm1 ▸ hvm.symm)
    · exact Or.inr (hm2 ▸ hum)
    · by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hH hum hvm.symm huv)
  · intro huv
    suffices
        (Finset.univ.filter fun w : Fin n ↦ w = u ∨ H.Adj u w) =
          (Finset.univ.filter fun w : Fin n ↦ w = v ∨ H.Adj v w) by
      simp only [minClassRep]
      congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases huv with rfl | huv_adj
    · rfl
    · constructor
      · rintro (rfl | huw)
        · exact Or.inr huv_adj.symm
        · by_cases hwv : w = v
          · exact Or.inl hwv
          · exact Or.inr (hH huv_adj.symm huw (Ne.symm hwv))
      · rintro (rfl | hvw)
        · exact Or.inr huv_adj
        · by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr (hH huv_adj hvw (Ne.symm hwu))

/-- **Lovász–Nešetřil–Pultr (1980) / Alon (1986) multilinear-polynomial bound**: if
`(cycleGraph n)ᶜ` (`n ≥ 3`) is covered by `k` equivalence graphs, then `n - 2 ≤ 2 ^ k`. -/
theorem sub_two_le_two_pow_of_hasEquivalenceCover_compl_cycleGraph {n k : ℕ} (hn : 3 ≤ n)
    (hcov : HasEquivalenceCover (cycleGraph n)ᶜ k) : n - 2 ≤ 2 ^ k := by
  obtain ⟨F, hF_eq, hF_cov⟩ := hcov
  let m := n - 2
  have _ : NeZero n := ⟨by omega⟩
  let uVert (u : Fin m) : Fin n := ⟨u.1, by omega⟩
  let vVert (v : Fin m) : Fin n := ⟨v.1 + 1, by omega⟩
  let cVal (i : Fin k) (w : Fin n) : ℝ := ((minClassRep (F i) w).1 : ℝ)
  -- Represent `∏ i, (x i - cVal i (uVert u))` in the `2 ^ k`-dimensional monomial basis
  let coeffVec (u : Fin m) : Finset (Fin k) → ℝ :=
    fun S ↦ ∏ i ∈ Sᶜ, (-cVal i (uVert u))
  let evalAt (v : Fin m) : (Finset (Fin k) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ S : Finset (Fin k), w S * (∏ i ∈ S, cVal i (vVert v))
      map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have heval_prod (u v : Fin m) :
      evalAt v (coeffVec u) = ∏ i : Fin k, (cVal i (vVert v) - cVal i (uVert u)) := by
    change (∑ S : Finset (Fin k), (∏ i ∈ Sᶜ, -cVal i (uVert u)) * (∏ i ∈ S, cVal i (vVert v))) =
      ∏ i : Fin k, (cVal i (vVert v) - cVal i (uVert u))
    simp_rw [sub_eq_add_neg]
    rw [Fintype.prod_add]
    exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  have hdiag_ne (u : Fin m) : evalAt u (coeffVec u) ≠ 0 := by
    rw [heval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
    intro hce
    dsimp [cVal] at hce
    have hnat : (minClassRep (F i) (vVert u)).1 = (minClassRep (F i) (uVert u)).1 := by
      exact_mod_cast hce
    have hrep : minClassRep (F i) (uVert u) = minClassRep (F i) (vVert u) :=
      Fin.ext hnat.symm
    rcases (minClassRep_eq_iff (hF_eq i) (uVert u) (vVert u)).mp hrep with heq | hadj_Fi
    · have : u.1 = u.1 + 1 := congrArg Fin.val heq
      omega
    · have hadj_compl : (cycleGraph n)ᶜ.Adj (uVert u) (vVert u) :=
        (hF_cov _ _).mpr ⟨i, hadj_Fi⟩
      have hadj_cyc : (cycleGraph n).Adj (uVert u) (vVert u) := by
        rw [cycleGraph_adj']
        right
        have hsub : vVert u - uVert u = ⟨1, by omega⟩ := by
          ext
          rw [Fin.val_sub]
          dsimp [uVert, vVert]
          have : u.1 < m := u.2
          have heq : n - u.1 + (u.1 + 1) = n + 1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hsub]
      exact hadj_compl.2 hadj_cyc
  have habove_zero {u v : Fin m} (huv : u < v) : evalAt v (coeffVec u) = 0 := by
    rw [heval_prod]
    have hnot_cyc : ¬(cycleGraph n).Adj (uVert u) (vVert v) := by
      rw [cycleGraph_adj']
      rintro (h1 | h2)
      · rw [Fin.val_sub] at h1
        dsimp [uVert, vVert] at h1
        have hu_lt : u.1 < m := u.2
        have hv_lt : v.1 < m := v.2
        have huv' : u.1 < v.1 := huv
        have hmod : (n - (v.1 + 1) + u.1) % n = n - (v.1 + 1) + u.1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · rw [Fin.val_sub] at h2
        dsimp [uVert, vVert] at h2
        have hu_lt : u.1 < m := u.2
        have hv_lt : v.1 < m := v.2
        have huv' : u.1 < v.1 := huv
        have hmod : (n - u.1 + (v.1 + 1)) % n = (v.1 + 1) - u.1 := by
          have heq : n - u.1 + (v.1 + 1) = n + ((v.1 + 1) - u.1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
    have hne_uv : uVert u ≠ vVert v := by
      intro heq
      have hval : u.1 = v.1 + 1 := congrArg Fin.val heq
      have : u.1 < v.1 := huv
      omega
    have hadj_compl : (cycleGraph n)ᶜ.Adj (uVert u) (vVert v) :=
      (SimpleGraph.compl_adj _ _ _).mpr ⟨hne_uv, hnot_cyc⟩
    obtain ⟨i, hi⟩ := (hF_cov _ _).mp hadj_compl
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hrep : minClassRep (F i) (uVert u) = minClassRep (F i) (vVert v) :=
      (minClassRep_eq_iff (hF_eq i) _ _).mpr (Or.inr hi)
    simp [cVal, hrep]
  have hlin : LinearIndependent ℝ coeffVec := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    suffices ∀ r : ℕ, ∀ u : Fin m, m - r ≤ u.1 → g u = 0 by
      intro u
      exact this m u (by omega)
    intro r
    induction r with
    | zero =>
      intro u hu
      omega
    | succ r ih =>
      intro u hu
      by_cases hgt : m - r ≤ u.1
      · exact ih u hgt
      · have heval0 : evalAt u (∑ w : Fin m, g w • coeffVec w) = 0 := by
          rw [hg, map_zero]
        rw [map_sum] at heval0
        have hsingle : (∑ w : Fin m, evalAt u (g w • coeffVec w)) =
            g u * evalAt u (coeffVec u) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu
            rw [map_smul, smul_eq_mul]
            rcases lt_trichotomy w u with hlt | rfl | hgt_w
            · rw [habove_zero hlt, mul_zero]
            · exact False.elim (hwu rfl)
            · have hw_ge : m - r ≤ w.1 := by
                have : u.1 < w.1 := hgt_w
                omega
              rw [ih w hw_ge, zero_mul]
          · intro hu_mem
            exact False.elim (hu_mem (Finset.mem_univ u))
        rw [hsingle] at heval0
        exact (mul_eq_zero.mp heval0).resolve_right (hdiag_ne u)
  have hcard := hlin.fintype_card_le_finrank
  simpa [m, Module.finrank_pi] using hcard

/-- For every `n ≥ 3`, `n - 2 ≤ 2 ^ equivalenceCoveringNumber (cycleGraph n)ᶜ`. -/
theorem sub_two_le_two_pow_equivalenceCoveringNumber_compl_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ 2 ^ equivalenceCoveringNumber (cycleGraph n)ᶜ :=
  sub_two_le_two_pow_of_hasEquivalenceCover_compl_cycleGraph hn
    (hasEquivalenceCover_equivalenceCoveringNumber (cycleGraph n)ᶜ)

/-- **Lovász–Nešetřil–Pultr (1980) / Alon (1986)**: for every `n ≥ 4`, the equivalence covering
number of the complement of `cycleGraph n` is at least `log₂ n - 1`. -/
theorem logb_two_sub_one_le_equivalenceCoveringNumber_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 (n : ℝ) - 1 ≤ (equivalenceCoveringNumber (cycleGraph n)ᶜ : ℝ) := by
  let k := equivalenceCoveringNumber (cycleGraph n)ᶜ
  have hpow : n - 2 ≤ 2 ^ k :=
    sub_two_le_two_pow_equivalenceCoveringNumber_compl_cycleGraph (by omega)
  have hk_pos : 1 ≤ k := by
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, pow_zero] at hpow
      omega
    · omega
  have h2_le : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
  have hn_le : n ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnR_le : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have h1 : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hn_le
    have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact h1.trans_eq h2
  have hlog : Real.logb 2 (n : ℝ) ≤ (k : ℝ) + 1 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hnR_pos).mpr hnR_le
  linarith

end EquivalenceCovering

end PaperLib.SimpleGraph
