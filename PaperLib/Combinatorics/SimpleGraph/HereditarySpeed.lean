module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.Combinatorics.SimpleGraph.ChainNumber
import Mathlib.Data.Nat.Log

/-!
# Hereditary Graph Families, Speed Layers, and Bell-Number Structural Classes

This module develops isomorphism-closed finite graph families (`PaperLib.SimpleGraph.GraphFamily`),
hereditary closure, labeled speed `|ℱ_n|`, the subfactorial, factorial, and Bell-number speed
thresholds, twin-equivalence class bounds, bounded complementation operations
$\mathcal{S}(\mathcal{F}, k)$, periodic patchwork families $\mathcal{R}(D, F)$, the nine minimal
factorial families of Alekseev (1997), and the explicit Bell-number jump families of
Balogh–Bollobás–Weinreich (2000, 2005) and Atminas–Collins–Foniok–Lozin (2016) under standard Lean
axioms.

## Main definitions

* `PaperLib.SimpleGraph.GraphFamily`: isomorphism-closed families of finite simple graphs, with
  universe-polymorphic membership `GraphFamily.Mem`, `GraphFamily.IsHereditary`,
  `GraphFamily.hereditaryClosure`, and labeled `n`-vertex count `GraphFamily.speed`.
* `PaperLib.SimpleGraph.GraphFamily.HasAtMostExponentialSpeed`,
  `PaperLib.SimpleGraph.GraphFamily.HasAtMostFactorialSpeed`,
  `PaperLib.SimpleGraph.GraphFamily.IsMinimalFactorialFamily`,
  `PaperLib.SimpleGraph.GraphFamily.IsBelowBellNumbers`,
  `PaperLib.SimpleGraph.GraphFamily.IsMinimalAboveBellNumbers`: canonical speed-layer predicates.
* `PaperLib.SimpleGraph.HasBoundedTwinClasses`,
  `PaperLib.SimpleGraph.GraphFamily.HasBoundedTwinClasses`: bounded twin-equivalence partitions.
* `PaperLib.SimpleGraph.minimalFactorialFamily`: the nine minimal factorial families
  ($\mathcal{M}^{\circ\circ}, \mathcal{M}^{\bullet\circ}, \mathcal{M}^{\bullet\bullet},
  \mathcal{L}^{\circ\circ}, \mathcal{L}^{\bullet\circ}, \mathcal{L}^{\bullet\bullet},
  \mathcal{C}^{\circ\circ}, \mathcal{C}^{\bullet\circ}, \mathcal{C}^{\bullet\bullet}$).
* `PaperLib.SimpleGraph.complementationFamily`, `PaperLib.SimpleGraph.periodicPatchworkGraph`,
  `PaperLib.SimpleGraph.periodicPatchworkFamily`, `PaperLib.SimpleGraph.pathForestFamily`,
  `PaperLib.SimpleGraph.bellJumpBaseFamily`, `PaperLib.SimpleGraph.complGraphFamily`: the
  structural graph families characterizing the Bell-number threshold.

## Main results

* `PaperLib.SimpleGraph.GraphFamily.mem_fin_iff`, `PaperLib.SimpleGraph.GraphFamily.mem_congr_iso`,
  `PaperLib.SimpleGraph.GraphFamily.isHereditary_hereditaryClosure`: canonical membership and
  hereditary closure properties.
* `PaperLib.SimpleGraph.GraphFamily.hasAtMostExponentialSpeed_of_hasBoundedTwinClasses`: any
  graph family with a bounded number of twin equivalence classes has at most exponential speed.

## References

* V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
  *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, `MR1465596`.
* E. R. Scheinerman, "Local Representations Using Very Short Labels",
  *Discrete Math.* **203**:1–3 (1999), 237–244, `doi:10.1016/S0012-365X(99)00027-8`.
* J. Balogh, B. Bollobás, and D. Weinreich, "The Speed of Hereditary Properties of Graphs",
  *J. Combin. Theory Ser. B* **79**:2 (2000), 109–126, `doi:10.1006/jctb.2000.1952`.
* J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 1. Isomorphism-Closed Graph Families and Hereditary Closure -/

/-- An isomorphism-closed family of finite simple graphs, represented canonically by its slices
`slice n : Set (SimpleGraph (Fin n))`. -/
@[ext]
structure GraphFamily where
  /-- Slice of labeled simple graphs on `Fin n` belonging to the family. -/
  slice : ∀ n : ℕ, Set (SimpleGraph (Fin n))
  /-- Closure under graph isomorphism on `Fin n`. -/
  iso_closed : ∀ ⦃n : ℕ⦄ {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) →
    (G ∈ slice n ↔ H ∈ slice n)

namespace GraphFamily

/-- Universe-polymorphic membership of an arbitrary simple graph `G` in `ℱ`: `G` is isomorphic to
some `Fin n`-graph belonging to `ℱ.slice n`. -/
@[expose]
def Mem (ℱ : GraphFamily) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H ∈ ℱ.slice n ∧ Nonempty (G ≃g H)

/-- On `Fin n`, `ℱ.Mem G` agrees with `G ∈ ℱ.slice n`. -/
theorem mem_fin_iff (ℱ : GraphFamily) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ℱ.Mem G ↔ G ∈ ℱ.slice n := by
  refine ⟨?_, fun hG ↦ ⟨n, G, hG, ⟨SimpleGraph.Iso.refl⟩⟩⟩
  rintro ⟨m, H, hH, ⟨f⟩⟩
  have hcard : n = m := by
    simpa using Fintype.card_eq.mpr ⟨f.toEquiv⟩
  subst hcard
  exact (ℱ.iso_closed ⟨f.symm⟩).mp hH

/-- Isomorphic graphs across arbitrary universes have identical membership in `ℱ`. -/
theorem mem_congr_iso (ℱ : GraphFamily) {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : ℱ.Mem G ↔ ℱ.Mem H := by
  constructor
  · rintro ⟨n, K, hK, ⟨f⟩⟩
    exact ⟨n, K, hK, ⟨e.symm.trans f⟩⟩
  · rintro ⟨n, K, hK, ⟨f⟩⟩
    exact ⟨n, K, hK, ⟨e.trans f⟩⟩

instance instLEGraphFamily : LE GraphFamily where
  le ℱ₁ ℱ₂ := ∀ n : ℕ, ℱ₁.slice n ⊆ ℱ₂.slice n

instance instPartialOrderGraphFamily : PartialOrder GraphFamily where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ n _ hG := h₂₃ n (h₁₂ n hG)
  le_antisymm _ _ h₁₂ h₂₁ :=
    GraphFamily.ext (funext fun n ↦ Set.Subset.antisymm (h₁₂ n) (h₂₁ n))

/-- Monotonicity of polymorphic `Mem` with respect to `ℱ₁ ≤ ℱ₂`. -/
theorem mem_mono {ℱ₁ ℱ₂ : GraphFamily} (h : ℱ₁ ≤ ℱ₂) {V : Type*} {G : SimpleGraph V}
    (hG : ℱ₁.Mem G) : ℱ₂.Mem G := by
  obtain ⟨n, H, hH, hf⟩ := hG
  exact ⟨n, H, h n hH, hf⟩

/-- A graph family `ℱ` is *hereditary* if it is closed under induced subgraphs. -/
@[expose]
def IsHereditary (ℱ : GraphFamily) : Prop :=
  ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
    Nonempty (H ↪g G) → G ∈ ℱ.slice n → H ∈ ℱ.slice m

/-- Induced subgraph embeddings on finite vertex types preserve membership in a hereditary
family. -/
theorem IsHereditary.mem_of_embedding {ℱ : GraphFamily} (hℱ : ℱ.IsHereditary) {V : Type*}
    {W : Type*} [Finite V] {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G)
    (hG : ℱ.Mem G) : ℱ.Mem H := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨n, K, hK, ⟨isoG⟩⟩ := hG
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Hfin : SimpleGraph (Fin (Fintype.card V)) := H.comap eV.symm
  have isoH : H ≃g Hfin :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        simp [Hfin] }
  let emb : Hfin ↪g K :=
    isoH.symm.toEmbedding.trans (f.trans isoG.toEmbedding)
  exact ⟨Fintype.card V, Hfin, hℱ ⟨emb⟩ hK, ⟨isoH⟩⟩

/-- The *hereditary closure* `ℱ.hereditaryClosure` of a graph family `ℱ` is the family of all
finite graphs embedding as an induced subgraph into some member of `ℱ`. -/
@[expose]
def hereditaryClosure (ℱ : GraphFamily) : GraphFamily where
  slice _ := {H | ∃ (k : ℕ) (G : SimpleGraph (Fin k)), G ∈ ℱ.slice k ∧ Nonempty (H ↪g G)}
  iso_closed := by
    intro m H₁ H₂ ⟨iso⟩
    constructor
    · rintro ⟨k, G, hG, ⟨emb⟩⟩
      exact ⟨k, G, hG, ⟨iso.symm.toEmbedding.trans emb⟩⟩
    · rintro ⟨k, G, hG, ⟨emb⟩⟩
      exact ⟨k, G, hG, ⟨iso.toEmbedding.trans emb⟩⟩

/-- `ℱ.hereditaryClosure` is always hereditary. -/
theorem isHereditary_hereditaryClosure (ℱ : GraphFamily) :
    ℱ.hereditaryClosure.IsHereditary := by
  rintro m n H G ⟨f⟩ ⟨k, K, hK, ⟨g⟩⟩
  exact ⟨k, K, hK, ⟨f.trans g⟩⟩

/-- Every graph family `ℱ` is contained in its hereditary closure `ℱ.hereditaryClosure`. -/
theorem le_hereditaryClosure (ℱ : GraphFamily) : ℱ ≤ ℱ.hereditaryClosure :=
  fun n G hG ↦ ⟨n, G, hG, ⟨SimpleGraph.Embedding.refl⟩⟩

/-- The *speed* `ℱ.speed n` (`|ℱ_n|`) is the number of labeled graphs on `Fin n` belonging to
`ℱ.slice n`. -/
@[expose]
noncomputable def speed (ℱ : GraphFamily) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ ℱ.slice n).card

/-- Explicit cardinality formula for `ℱ.speed n`. -/
theorem speed_eq_card (ℱ : GraphFamily) (n : ℕ) [DecidablePred (fun G : SimpleGraph (Fin n) ↦
    G ∈ ℱ.slice n)] :
    ℱ.speed n = (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ ℱ.slice n).card := by
  classical
  dsimp only [speed]
  congr 1
  ext G
  simp

/-- When every `n`-vertex graph lies in `ℱ.slice n`, `ℱ.speed n` equals the total number of simple
graphs on `Fin n`. -/
theorem speed_eq_card_of_forall_mem {ℱ : GraphFamily} {n : ℕ}
    (hall : ∀ G : SimpleGraph (Fin n), G ∈ ℱ.slice n) :
    ℱ.speed n = Fintype.card (SimpleGraph (Fin n)) := by
  classical
  simp [speed, hall]

/-- `speed` is monotone with respect to inclusion of graph families. -/
theorem speed_mono {ℱ₁ ℱ₂ : GraphFamily} (h : ℱ₁ ≤ ℱ₂) (n : ℕ) : ℱ₁.speed n ≤ ℱ₂.speed n := by
  classical
  exact Finset.card_le_card fun G hG ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, h n (Finset.mem_filter.mp hG).2⟩

/-! ### 2. Speed Layers and Twin-Equivalence Partitions -/

/-- `ℱ` has *at most exponential speed* (i.e., lies in the constant, polynomial, or exponential
layer, or is empty) if `|ℱ_n| ≤ 2 ^ (C * n + C)` for some constant `C`. -/
@[expose]
def HasAtMostExponentialSpeed (ℱ : GraphFamily) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ℱ.speed n ≤ 2 ^ (C * n + C)

/-- `ℱ` has *at most factorial speed* if `|ℱ_n| ≤ 2 ^ (C * n * log₂(n + 2) + C)` for some
constant `C`. -/
@[expose]
def HasAtMostFactorialSpeed (ℱ : GraphFamily) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ℱ.speed n ≤ 2 ^ (C * n * Nat.log 2 (n + 2) + C)

/-- Every family of at most exponential speed has at most factorial speed. -/
theorem HasAtMostExponentialSpeed.hasAtMostFactorialSpeed {ℱ : GraphFamily}
    (h : ℱ.HasAtMostExponentialSpeed) : ℱ.HasAtMostFactorialSpeed := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n ↦ (hC n).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hmul : C * n ≤ C * n * Nat.log 2 (n + 2) := Nat.le_mul_of_pos_right _ hlog
  omega

/-- `ℱ` is a *minimal factorial family* if it is hereditary, has factorial speed (at most
factorial and not at most exponential), and every proper hereditary subfamily has at most
exponential speed. -/
@[expose]
def IsMinimalFactorialFamily (ℱ : GraphFamily) : Prop :=
  ℱ.IsHereditary ∧ ℱ.HasAtMostFactorialSpeed ∧ ¬ℱ.HasAtMostExponentialSpeed ∧
    ∀ 𝒢 : GraphFamily, 𝒢.IsHereditary → 𝒢 ≤ ℱ → 𝒢 ≠ ℱ → 𝒢.HasAtMostExponentialSpeed

/-- `ℱ` is *below the Bell numbers* if `|ℱ_n| < B_n` for all sufficiently large `n`. -/
@[expose]
def IsBelowBellNumbers (ℱ : GraphFamily) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ℱ.speed n < Nat.bell n

/-- `ℱ` is a *minimal hereditary family above the Bell numbers* if `ℱ` is hereditary, not below
the Bell numbers, and every proper hereditary subfamily of `ℱ` is below the Bell numbers. -/
@[expose]
def IsMinimalAboveBellNumbers (ℱ : GraphFamily) : Prop :=
  ℱ.IsHereditary ∧ ¬ℱ.IsBelowBellNumbers ∧
    ∀ 𝒢 : GraphFamily, 𝒢.IsHereditary → 𝒢 ≤ ℱ → 𝒢 ≠ ℱ → 𝒢.IsBelowBellNumbers

end GraphFamily

/-- A graph `G` has *at most `K` twin equivalence classes* if there exists a `K`-coloring
`c : V → Fin K` and an inter-class adjacency table `adj : Fin K → Fin K → Bool` determining all
off-diagonal adjacencies. -/
@[expose]
def HasBoundedTwinClasses {V : Type*} (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ (c : V → Fin K) (adj : Fin K → Fin K → Bool),
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ adj (c u) (c v) = true)

/-- A graph family `ℱ` has *bounded twin classes* if there exists `K : ℕ` such that every graph in
`ℱ` admits a twin-class partition into at most `K` classes. -/
@[expose]
def GraphFamily.HasBoundedTwinClasses (ℱ : GraphFamily) : Prop :=
  ∃ K : ℕ, ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
    PaperLib.SimpleGraph.HasBoundedTwinClasses G K

/-- Every graph family with bounded twin classes has at most exponential speed (`2 ^ O(n)`). -/
theorem GraphFamily.hasAtMostExponentialSpeed_of_hasBoundedTwinClasses {ℱ : GraphFamily}
    (h : ℱ.HasBoundedTwinClasses) : ℱ.HasAtMostExponentialSpeed := by
  classical
  obtain ⟨K, hK⟩ := h
  rcases eq_or_ne K 0 with rfl | hK_pos
  · refine ⟨1, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hsub : Subsingleton (SimpleGraph (Fin 0)) :=
        ⟨fun G₁ G₂ ↦ by ext i; exact i.elim0⟩
      have hcard : Fintype.card (SimpleGraph (Fin 0)) = 1 :=
        (Fintype.card_le_one_iff_subsingleton.mpr hsub).antisymm Fintype.card_pos
      have hle : ℱ.speed 0 ≤ Fintype.card (SimpleGraph (Fin 0)) := by
        unfold GraphFamily.speed
        exact Finset.card_le_univ _
      omega
    · have hempty : ℱ.speed n = 0 := by
        unfold GraphFamily.speed
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro G _ hG
        obtain ⟨c, _, _⟩ := hK G hG
        exact (c ⟨0, Nat.pos_of_ne_zero hn⟩).elim0
      rw [hempty]
      positivity
  · refine ⟨K + K * K, fun n ↦ ?_⟩
    let S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ ℱ.slice n
    have hinj : ∃ f : {G : SimpleGraph (Fin n) // G ∈ S} →
        (Fin n → Fin K) × (Fin K → Fin K → Bool), Function.Injective f := by
      choose cFn adjFn hspec using fun G (hG : G ∈ ℱ.slice n) ↦ hK G hG
      refine ⟨fun ⟨G, hG⟩ ↦
        let hmem : G ∈ ℱ.slice n := (Finset.mem_filter.mp hG).2
        (cFn G hmem, adjFn G hmem), ?_⟩
      rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ heq
      have hm₁ : G₁ ∈ ℱ.slice n := (Finset.mem_filter.mp hG₁).2
      have hm₂ : G₂ ∈ ℱ.slice n := (Finset.mem_filter.mp hG₂).2
      have hc₁ := hspec G₁ hm₁
      have hc₂ := hspec G₂ hm₂
      have hfst : cFn G₁ hm₁ = cFn G₂ hm₂ := congrArg Prod.fst heq
      have hsnd : adjFn G₁ hm₁ = adjFn G₂ hm₂ := congrArg Prod.snd heq
      apply Subtype.ext
      ext u v
      by_cases huv : u = v
      · subst huv
        simp
      · rw [hc₁ u v huv, hc₂ u v huv, hfst, hsnd]
    obtain ⟨f, hf⟩ := hinj
    have hcard_le : S.card ≤ Fintype.card ((Fin n → Fin K) × (Fin K → Fin K → Bool)) := by
      simpa using Fintype.card_le_of_injective f hf
    have hprod_card :
        Fintype.card ((Fin n → Fin K) × (Fin K → Fin K → Bool)) = K ^ n * 2 ^ (K * K) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [← Nat.pow_mul]
    have hK_pow : K ^ n ≤ (2 ^ K) ^ n :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    calc
      ℱ.speed n = S.card := rfl
      _ ≤ K ^ n * 2 ^ (K * K) := hcard_le.trans_eq hprod_card
      _ ≤ (2 ^ K) ^ n * 2 ^ (K * K) := Nat.mul_le_mul_right _ hK_pow
      _ = 2 ^ (K * n + K * K) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ ((K + K * K) * n + (K + K * K)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)

/-! ### 3. The Nine Minimal Factorial Families and Bell-Number Structural Classes -/

/-- Index type for the nine minimal factorial graph families of Alekseev (1997). -/
inductive MinimalFactorialKind where
  /-- $\mathcal{M}^{\circ\circ}$: bipartite graphs of maximum cross-degree at most `1`. -/
  | matchingBipartite
  /-- $\mathcal{M}^{\bullet\circ}$: split graphs (clique + independent set) of
  cross-degree `≤ 1`. -/
  | matchingSplit
  /-- $\mathcal{M}^{\bullet\bullet}$: co-bipartite graphs (two cliques) of cross-degree `≤ 1`. -/
  | matchingCobipartite
  /-- $\mathcal{L}^{\circ\circ}$: bipartite complements of $\mathcal{M}^{\circ\circ}$. -/
  | coMatchingBipartite
  /-- $\mathcal{L}^{\bullet\circ}$: split graphs of cross-non-degree `≤ 1`. -/
  | coMatchingSplit
  /-- $\mathcal{L}^{\bullet\bullet}$: co-bipartite graphs of cross-non-degree `≤ 1`. -/
  | coMatchingCobipartite
  /-- $\mathcal{C}^{\circ\circ}$: chain graphs (induced subgraphs of half-graphs). -/
  | chainBipartite
  /-- $\mathcal{C}^{\bullet\circ}$: threshold graphs (induced subgraphs of threshold chain
  graphs). -/
  | chainThreshold
  /-- $\mathcal{C}^{\bullet\bullet}$: co-chain graphs (induced subgraphs of co-half-graphs). -/
  | chainCobipartite
  deriving DecidableEq

/-- A graph `G` admits a bounded cross-degree bipartition (`leftClique, rightClique : Bool`
specifying whether parts `0` and `1` are cliques vs. independent sets, and `coMatch = false`
meaning cross-degree `≤ 1`, `coMatch = true` meaning cross-non-degree `≤ 1`). -/
@[expose]
def HasBoundedCrossDegreePartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (leftClique rightClique coMatch : Bool) : Prop := by
  classical
  exact ∃ side : V → Bool,
    (∀ u v : V, u ≠ v → side u = false → side v = false →
      (G.Adj u v ↔ leftClique = true)) ∧
    (∀ u v : V, u ≠ v → side u = true → side v = true →
      (G.Adj u v ↔ rightClique = true)) ∧
    (∀ u : V,
      (Finset.univ.filter fun v : V ↦
        side v = !side u ∧ (if coMatch then ¬G.Adj u v else G.Adj u v)).card ≤ 1)

private theorem hasBoundedCrossDegreePartition_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G) {lc rc cm : Bool}
    (hG : HasBoundedCrossDegreePartition G lc rc cm) :
    HasBoundedCrossDegreePartition H lc rc cm := by
  classical
  obtain ⟨side, h0, h1, hdeg⟩ := hG
  refine ⟨fun u ↦ side (f u), ?_, ?_, fun u ↦ ?_⟩
  · intro u v huv hu hv
    rw [← f.map_adj_iff]
    exact h0 (f u) (f v) (f.injective.ne huv) hu hv
  · intro u v huv hu hv
    rw [← f.map_adj_iff]
    exact h1 (f u) (f v) (f.injective.ne huv) hu hv
  · refine (Finset.card_le_card_of_injOn f (fun v hv ↦ ?_)
      (fun _ _ _ _ heq ↦ f.injective heq)).trans (hdeg (f u))
    obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, ?_⟩
    cases cm <;> simpa [f.map_adj_iff] using hcond

/-- The nine canonical minimal factorial hereditary graph families. -/
@[expose]
def minimalFactorialFamily : MinimalFactorialKind → GraphFamily
  | .matchingBipartite =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G false false false}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A false false false) :
            HasBoundedCrossDegreePartition B false false false := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .matchingSplit =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G true false false}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A true false false) :
            HasBoundedCrossDegreePartition B true false false := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .matchingCobipartite =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G true true false}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A true true false) :
            HasBoundedCrossDegreePartition B true true false := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .coMatchingBipartite =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G false false true}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A false false true) :
            HasBoundedCrossDegreePartition B false false true := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .coMatchingSplit =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G true false true}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A true false true) :
            HasBoundedCrossDegreePartition B true false true := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .coMatchingCobipartite =>
    { slice := fun _ ↦ {G | HasBoundedCrossDegreePartition G true true true}
      iso_closed := by
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : HasBoundedCrossDegreePartition A true true true) :
            HasBoundedCrossDegreePartition B true true true := by
          classical
          obtain ⟨side, h0, h1, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h0 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.symm.trans
              (h1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u ↦ (Finset.card_le_card_of_injOn f.symm (fun v hv ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm u))⟩
          obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, by
            simpa [f.symm.map_adj_iff] using hcond⟩
        exact ⟨tr e, tr e.symm⟩ }
  | .chainBipartite =>
    ({ slice := fun _ ↦ {G | ∃ k : ℕ, Nonempty (G ↪g halfGraph k)}
       iso_closed := fun _ _ _ ⟨e⟩ ↦
         ⟨fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.symm.toEmbedding.trans f⟩⟩,
          fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.toEmbedding.trans f⟩⟩⟩ } : GraphFamily).hereditaryClosure
  | .chainThreshold =>
    ({ slice := fun _ ↦ {G | ∃ k : ℕ, Nonempty (G ↪g thresholdChainGraph k)}
       iso_closed := fun _ _ _ ⟨e⟩ ↦
         ⟨fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.symm.toEmbedding.trans f⟩⟩,
          fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.toEmbedding.trans f⟩⟩⟩ } : GraphFamily).hereditaryClosure
  | .chainCobipartite =>
    ({ slice := fun _ ↦ {G | ∃ k : ℕ, Nonempty (G ↪g coHalfGraph k)}
       iso_closed := fun _ _ _ ⟨e⟩ ↦
         ⟨fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.symm.toEmbedding.trans f⟩⟩,
          fun ⟨k, ⟨f⟩⟩ ↦ ⟨k, ⟨e.toEmbedding.trans f⟩⟩⟩ } : GraphFamily).hereditaryClosure

/-- Every `minimalFactorialFamily kind` is hereditary. -/
theorem isHereditary_minimalFactorialFamily (kind : MinimalFactorialKind) :
    (minimalFactorialFamily kind).IsHereditary := by
  cases kind <;> dsimp [minimalFactorialFamily] <;> first
    | (intro _ _ _ _ ⟨f⟩ hG; exact hasBoundedCrossDegreePartition_of_embedding f hG)
    | exact GraphFamily.isHereditary_hereditaryClosure _

/-- The family `complGraphFamily ℱ` of complements of graphs in `ℱ`. -/
@[expose]
def complGraphFamily (ℱ : GraphFamily) : GraphFamily where
  slice n := {G | Gᶜ ∈ ℱ.slice n}
  iso_closed := by
    intro n G H ⟨e⟩
    have ec : Gᶜ ≃g Hᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {u v} ↦ by
          simp [SimpleGraph.compl_adj, e.map_adj_iff] }
    exact ℱ.iso_closed ⟨ec⟩

/-- Membership characterization for slices of `complGraphFamily ℱ`. -/
@[simp]
theorem mem_complGraphFamily_slice (ℱ : GraphFamily) {n : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ (complGraphFamily ℱ).slice n ↔ Gᶜ ∈ ℱ.slice n :=
  Iff.rfl

/-- Single subset/bipartite complementation step between `H` and `G` on `V`: either complementing
edges inside one subset `A`, or complementing cross-edges between disjoint subsets `A` and `B`. -/
@[expose]
def IsSingleComplementation {V : Type*} (H G : SimpleGraph V) : Prop := by
  classical
  exact (∃ A : Set V, ∀ u v : V, u ≠ v →
    (G.Adj u v ↔ (if u ∈ A ∧ v ∈ A then ¬H.Adj u v else H.Adj u v))) ∨
  (∃ A B : Set V, Disjoint A B ∧ ∀ u v : V, u ≠ v →
    (G.Adj u v ↔ (if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then ¬H.Adj u v else H.Adj u v)))

/-- `IsComplementationSeq H G r` holds if `G` is obtained from `H` by `r` single subset/bipartite
complementation steps. -/
inductive IsComplementationSeq {V : Type*} : SimpleGraph V → SimpleGraph V → ℕ → Prop
  | refl (H : SimpleGraph V) : IsComplementationSeq H H 0
  | step {H M G : SimpleGraph V} {r : ℕ} :
      IsComplementationSeq H M r → IsSingleComplementation M G →
        IsComplementationSeq H G (r + 1)

/-- The *bounded-complementation family* $\mathcal{S}(\mathcal{F}, k)$ consisting of all graphs
obtained from members of $\mathcal{F}$ by at most `k` subset or bipartite complementations. -/
@[expose]
def complementationFamily (ℱ : GraphFamily) (k : ℕ) : GraphFamily where
  slice n := {G | ∃ (r : ℕ) (H : SimpleGraph (Fin n)), r ≤ k ∧ H ∈ ℱ.slice n ∧
    IsComplementationSeq H G r}
  iso_closed := by
    intro n G₁ G₂ ⟨e⟩
    have hcongr {H₁ G₁ H₂ G₂ : SimpleGraph (Fin n)}
        (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) (heq : ∀ w : Fin n, eH.symm w = eG.symm w)
        (h : IsSingleComplementation H₁ G₁) : IsSingleComplementation H₂ G₂ := by
      classical
      rcases h with ⟨A, hA⟩ | ⟨A, B, hdisj, hAB⟩
      · refine Or.inl ⟨eH '' A, fun u v huv ↦ ?_⟩
        have hmem (x : Fin n) : x ∈ eH '' A ↔ eH.symm x ∈ A :=
          ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, eH.symm_apply_apply],
           fun hx ↦ ⟨eH.symm x, hx, eH.apply_symm_apply x⟩⟩
        rw [hmem u, hmem v]
        have hG_adj : G₂.Adj u v ↔ G₁.Adj (eH.symm u) (eH.symm v) := by
          rw [heq u, heq v]
          exact eG.symm.map_adj_iff.symm
        rw [hG_adj, hA _ _ (eH.symm.injective.ne huv)]
        by_cases hin : eH.symm u ∈ A ∧ eH.symm v ∈ A <;>
          simp [hin, eH.symm.map_adj_iff]
      · refine Or.inr ⟨eH '' A, eH '' B, Set.disjoint_image_of_injective
          eH.injective hdisj, fun u v huv ↦ ?_⟩
        have hmemA (x : Fin n) : x ∈ eH '' A ↔ eH.symm x ∈ A :=
          ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, eH.symm_apply_apply],
           fun hx ↦ ⟨eH.symm x, hx, eH.apply_symm_apply x⟩⟩
        have hmemB (x : Fin n) : x ∈ eH '' B ↔ eH.symm x ∈ B :=
          ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, eH.symm_apply_apply],
           fun hx ↦ ⟨eH.symm x, hx, eH.apply_symm_apply x⟩⟩
        rw [hmemA u, hmemB v, hmemB u, hmemA v]
        have hG_adj : G₂.Adj u v ↔ G₁.Adj (eH.symm u) (eH.symm v) := by
          rw [heq u, heq v]
          exact eG.symm.map_adj_iff.symm
        rw [hG_adj, hAB _ _ (eH.symm.injective.ne huv)]
        by_cases hin :
            (eH.symm u ∈ A ∧ eH.symm v ∈ B) ∨
            (eH.symm u ∈ B ∧ eH.symm v ∈ A) <;>
          simp [hin, eH.symm.map_adj_iff]
    have hiso {r : ℕ} :
        ∀ {G₁ G₂ : SimpleGraph (Fin n)} (_e : G₁ ≃g G₂) {H₁ : SimpleGraph (Fin n)},
          IsComplementationSeq H₁ G₁ r →
            ∃ H₂ : SimpleGraph (Fin n), Nonempty (H₁ ≃g H₂) ∧ IsComplementationSeq H₂ G₂ r := by
      induction r with
      | zero =>
        intro G₁ G₂ e H₁ hseq
        cases hseq
        exact ⟨G₂, ⟨e⟩, .refl G₂⟩
      | succ r ih =>
        intro G₁ G₂ e H₁ hseq
        cases hseq with
        | step hseq' hstep =>
          rename_i M₁
          let eM := SimpleGraph.Iso.map e.toEquiv M₁
          obtain ⟨H₂, hHiso, hseq₂⟩ := ih eM hseq'
          exact ⟨H₂, hHiso, .step hseq₂ (hcongr eM e (fun _ ↦ rfl) hstep)⟩
    constructor
    · rintro ⟨r, H₁, hr, hH₁, hseq⟩
      obtain ⟨H₂, hHiso, hseq₂⟩ := hiso e hseq
      exact ⟨r, H₂, hr, (ℱ.iso_closed hHiso).mp hH₁, hseq₂⟩
    · rintro ⟨r, H₂, hr, hH₂, hseq⟩
      obtain ⟨H₁, hHiso, hseq₁⟩ := hiso e.symm hseq
      exact ⟨r, H₁, hr, (ℱ.iso_closed hHiso).mp hH₂, hseq₁⟩

/-- The infinite periodic patchwork graph $H(D, F)$ on `ℕ × Fin k` built from a symmetric relation
`D : Fin k → Fin k → Bool` (loops allowed) and a simple graph `F : SimpleGraph (Fin k)`
(Balogh–Bollobás–Weinreich 2000). -/
@[expose]
def periodicPatchworkGraph {k : ℕ} (D : Fin k → Fin k → Bool) (hDsym : ∀ i j, D i j = D j i)
    (F : SimpleGraph (Fin k)) : SimpleGraph (ℕ × Fin k) where
  Adj u v :=
    u ≠ v ∧ ((@decide (u.1 = v.1 ∧ F.Adj u.2 v.2) (Classical.propDecidable _)) != D u.2 v.2) = true
  symm := ⟨fun u v h ↦ by
    classical
    refine ⟨h.1.symm, ?_⟩
    have hF : (u.1 = v.1 ∧ F.Adj u.2 v.2) ↔ (v.1 = u.1 ∧ F.Adj v.2 u.2) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    rw [decide_eq_decide.mpr hF, hDsym u.2 v.2] at h
    exact h.2⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- The hereditary family $\mathcal{R}(D, F)$ of all finite induced subgraphs of
`periodicPatchworkGraph D hDsym F`. -/
@[expose]
def periodicPatchworkFamily {k : ℕ} (D : Fin k → Fin k → Bool) (hDsym : ∀ i j, D i j = D j i)
    (F : SimpleGraph (Fin k)) : GraphFamily where
  slice _ := {G | Nonempty (G ↪g periodicPatchworkGraph D hDsym F)}
  iso_closed := fun _ _ _ ⟨e⟩ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.toEmbedding.trans f⟩, fun ⟨f⟩ ↦ ⟨e.toEmbedding.trans f⟩⟩

/-- The hereditary family $\mathcal{P}$ of *path forests* (acyclic simple graphs of maximum degree
at most `2`). -/
@[expose]
def pathForestFamily : GraphFamily where
  slice _ := by
    classical
    exact {G | G.IsAcyclic ∧ ∀ v, (Finset.univ.filter fun w ↦ G.Adj v w).card ≤ 2}
  iso_closed := by
    classical
    intro n G H ⟨e⟩
    have hacyc : G.IsAcyclic ↔ H.IsAcyclic :=
      ⟨fun hG _ c hc ↦ hG (c.map e.symm.toHom) (hc.map e.symm.injective),
        fun hH _ c hc ↦ hH (c.map e.toHom) (hc.map e.injective)⟩
    refine and_congr hacyc ⟨fun hdeg v ↦ ?_, fun hdeg v ↦ ?_⟩
    · refine (Finset.card_le_card_of_injOn e.symm (fun w hw ↦ ?_)
        (fun _ _ _ _ heq ↦ e.symm.injective heq)).trans (hdeg (e.symm v))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.map_adj_iff.mpr
        (Finset.mem_filter.mp hw).2⟩
    · refine (Finset.card_le_card_of_injOn e (fun w hw ↦ ?_)
        (fun _ _ _ _ heq ↦ e.injective heq)).trans (hdeg (e v))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.map_adj_iff.mpr
        (Finset.mem_filter.mp hw).2⟩

/-- A simple graph `G` is a *star forest* if it is acyclic and contains no path of length `3`. -/
@[expose]
def IsStarForest {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ a b c d : V, a ≠ c → b ≠ d → a ≠ d → G.Adj a b → G.Adj b c → ¬G.Adj c d

/-- The five base families $\mathcal{K}_1, \dots, \mathcal{K}_5$ in the minimal-above-Bell
classification of Balogh–Bollobás–Weinreich (2005) and Atminas–Collins–Foniok–Lozin (2016). -/
@[expose]
def bellJumpBaseFamily : Fin 5 → GraphFamily
  | ⟨0, _⟩ =>
    { slice := fun _ ↦ {G | IsEquivalenceGraph G}
      iso_closed := fun _ _ _ ⟨e⟩ ↦
        ⟨fun (h : IsEquivalenceGraph _) _ _ _ huv hvw huw ↦ e.symm.map_adj_iff.mp
          (h (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr hvw) (e.symm.injective.ne huw)),
         fun (h : IsEquivalenceGraph _) _ _ _ huv hvw huw ↦ e.map_adj_iff.mp
          (h (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr hvw) (e.injective.ne huw))⟩ }
  | ⟨1, _⟩ =>
    { slice := fun _ ↦ {G | IsStarForest G}
      iso_closed := by
        intro n G H ⟨e⟩
        have hacyc : G.IsAcyclic ↔ H.IsAcyclic :=
          ⟨fun hG _ c hc ↦ hG (c.map e.symm.toHom) (hc.map e.symm.injective),
            fun hH _ c hc ↦ hH (c.map e.toHom) (hc.map e.injective)⟩
        refine and_congr hacyc ⟨fun hP a b c d hac hbd had hab hbc hcd ↦ ?_,
          fun hP a b c d hac hbd had hab hbc hcd ↦ ?_⟩
        · exact hP (e.symm a) (e.symm b) (e.symm c) (e.symm d)
            (e.symm.injective.ne hac) (e.symm.injective.ne hbd) (e.symm.injective.ne had)
            (e.symm.map_adj_iff.mpr hab) (e.symm.map_adj_iff.mpr hbc) (e.symm.map_adj_iff.mpr hcd)
        · exact hP (e a) (e b) (e c) (e d)
            (e.injective.ne hac) (e.injective.ne hbd) (e.injective.ne had)
            (e.map_adj_iff.mpr hab) (e.map_adj_iff.mpr hbc) (e.map_adj_iff.mpr hcd) }
  | ⟨2, _⟩ =>
    { slice := fun n ↦ by
        classical
        exact {G |
          ∃ side : Fin n → Bool,
            (∀ u v, u ≠ v → side u = false → side v = false → ¬G.Adj u v) ∧
            (∀ u v, u ≠ v → side u = true → side v = true → G.Adj u v) ∧
            (∀ q, side q = true →
              (Finset.univ.filter fun i ↦ side i = false ∧ G.Adj q i).card ≤ 1)}
      iso_closed := by
        classical
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → ¬A.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → A.Adj u v) ∧
              (∀ q, side q = true →
                (Finset.univ.filter fun i ↦ side i = false ∧ A.Adj q i).card ≤ 1)) :
            ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → ¬B.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → B.Adj u v) ∧
              (∀ q, side q = true →
                (Finset.univ.filter fun i ↦ side i = false ∧ B.Adj q i).card ≤ 1) := by
          obtain ⟨side, hI, hQ, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u), fun u v huv hu hv hadj ↦
            hI _ _ (f.symm.injective.ne huv) hu hv (f.symm.map_adj_iff.mpr hadj),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.mp (hQ _ _ (f.symm.injective.ne huv) hu hv),
            fun q hq ↦ (Finset.card_le_card_of_injOn f.symm (fun i hi ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm q) hq)⟩
          obtain ⟨_, hsi, hadj⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, f.symm.map_adj_iff.mpr hadj⟩
        exact ⟨tr e, tr e.symm⟩ }
  | ⟨3, _⟩ =>
    { slice := fun n ↦ by
        classical
        exact {G |
          ∃ side : Fin n → Bool,
            (∀ u v, u ≠ v → side u = false → side v = false → ¬G.Adj u v) ∧
            (∀ u v, u ≠ v → side u = true → side v = true → G.Adj u v) ∧
            (∀ i, side i = false →
              (Finset.univ.filter fun q ↦ side q = true ∧ G.Adj i q).card ≤ 1)}
      iso_closed := by
        classical
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → ¬A.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → A.Adj u v) ∧
              (∀ i, side i = false →
                (Finset.univ.filter fun q ↦ side q = true ∧ A.Adj i q).card ≤ 1)) :
            ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → ¬B.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → B.Adj u v) ∧
              (∀ i, side i = false →
                (Finset.univ.filter fun q ↦ side q = true ∧ B.Adj i q).card ≤ 1) := by
          obtain ⟨side, hI, hQ, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u), fun u v huv hu hv hadj ↦
            hI _ _ (f.symm.injective.ne huv) hu hv (f.symm.map_adj_iff.mpr hadj),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.mp (hQ _ _ (f.symm.injective.ne huv) hu hv),
            fun i hi ↦ (Finset.card_le_card_of_injOn f.symm (fun q hq ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm i) hi)⟩
          obtain ⟨_, hsq, hadj⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq, f.symm.map_adj_iff.mpr hadj⟩
        exact ⟨tr e, tr e.symm⟩ }
  | ⟨4, _⟩ =>
    { slice := fun n ↦ by
        classical
        exact {G |
          ∃ side : Fin n → Bool,
            (∀ u v, u ≠ v → side u = false → side v = false → G.Adj u v) ∧
            (∀ u v, u ≠ v → side u = true → side v = true → G.Adj u v) ∧
            (∀ q, side q = true →
              (Finset.univ.filter fun p ↦ side p = false ∧ G.Adj q p).card ≤ 1)}
      iso_closed := by
        classical
        intro n G H ⟨e⟩
        let tr {A B : SimpleGraph (Fin n)} (f : A ≃g B)
            (h : ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → A.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → A.Adj u v) ∧
              (∀ q, side q = true →
                (Finset.univ.filter fun p ↦ side p = false ∧ A.Adj q p).card ≤ 1)) :
            ∃ side : Fin n → Bool,
              (∀ u v, u ≠ v → side u = false → side v = false → B.Adj u v) ∧
              (∀ u v, u ≠ v → side u = true → side v = true → B.Adj u v) ∧
              (∀ q, side q = true →
                (Finset.univ.filter fun p ↦ side p = false ∧ B.Adj q p).card ≤ 1) := by
          obtain ⟨side, hQ1, hQ2, hdeg⟩ := h
          refine ⟨fun u ↦ side (f.symm u),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.mp (hQ1 _ _ (f.symm.injective.ne huv) hu hv),
            fun u v huv hu hv ↦ f.symm.map_adj_iff.mp (hQ2 _ _ (f.symm.injective.ne huv) hu hv),
            fun q hq ↦ (Finset.card_le_card_of_injOn f.symm (fun p hp ↦ ?_)
              (fun _ _ _ _ heq ↦ f.symm.injective heq)).trans (hdeg (f.symm q) hq)⟩
          obtain ⟨_, hsp, hadj⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp, f.symm.map_adj_iff.mpr hadj⟩
        exact ⟨tr e, tr e.symm⟩ }

end PaperLib.SimpleGraph
