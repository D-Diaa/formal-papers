module

public import PaperLib.Combinatorics.Domination.MultiDomination
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Annihilation Number of a Simple Graph and Pepper's Bound

This module defines the **annihilation number** `SimpleGraph.annihilationNumber` ($a(G)$) of a
finite simple graph in terms of the canonical nondecreasing degree sequence
`SimpleGraph.sortedDegreeSeq` (`PaperLib.Combinatorics.Domination.MultiDomination`),
introduced by Pepper (2004, 2009) as the largest $k \le |V(G)|$ such that the $k$ smallest vertex
degrees sum to at most $|E(G)|$. It develops its basic API (threshold laws, subset-sum
characterization, isomorphism invariance, and edgeless evaluation), proves **Pepper's bound**
$\alpha(G) \le a(G)$, computes the exact formula $a(G) = \lfloor |V(G)| / 2 \rfloor$ for
$r$-regular graphs with $r > 0$, and provides concrete small-graph witnesses.

## Main declarations

- `SimpleGraph.annihilationNumber`, `SimpleGraph.annihilationNumber_def`,
  `SimpleGraph.annihilationNumber_le_card`, `SimpleGraph.le_annihilationNumber_iff`,
  `SimpleGraph.le_annihilationNumber_iff_exists_finset`,
  `SimpleGraph.annihilationNumber_eq_sSup_exists_finset`,
  `SimpleGraph.annihilationNumber_of_isEmpty`, `SimpleGraph.annihilationNumber_bot`,
  `SimpleGraph.Iso.annihilationNumber_eq`:
  definition and API for the annihilation number $a(G)$ on top of `SimpleGraph.sortedDegreeSeq`.
- `SimpleGraph.sum_degree_le_card_edgeFinset_of_isIndepSet`,
  `SimpleGraph.indepNum_le_annihilationNumber`:
  Pepper's degree-sum bound on independent sets and Pepper's inequality $\alpha(G) \le a(G)$.
- `SimpleGraph.IsRegularOfDegree.annihilationNumber_eq_div_two`:
  exact value $a(G) = \lfloor |V(G)| / 2 \rfloor$ for $r$-regular graphs with $r > 0$.
- `SimpleGraph.annihilationNumber_completeGraph_fin3`,
  `SimpleGraph.annihilationNumber_pathGraph_three`,
  `SimpleGraph.annihilationNumber_cycleGraph_four`:
  concrete evaluations on $K_3$, $P_3$, and $C_4$.
-/

public section

namespace SimpleGraph

/-! ### 1. Annihilation Number and Basic Properties -/

section AnnihilationNumber

variable {V W : Type*}

private lemma sum_take_mono_le_sum_finset {n k : ℕ} (hk : k ≤ n) {a : Fin n → ℕ}
    (ha : Monotone a) {T : Finset (Fin n)} (hT : T.card = k) :
    ∑ i : Fin k, a (Fin.castLE hk i) ≤ ∑ j ∈ T, a j := by
  let φ : Fin k ≃o T := T.orderIsoOfFin hT
  have hval : ∀ i : Fin k, i.val ≤ (φ i).1.val := by
    intro i
    rcases i with ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hlt : φ ⟨m, hm'⟩ < φ ⟨m + 1, hm⟩ := φ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') hlt)
  calc
    ∑ i : Fin k, a (Fin.castLE hk i) ≤ ∑ i : Fin k, a (φ i).1 :=
      Finset.sum_le_sum fun i _ ↦ ha (Fin.le_def.mpr (hval i))
    _ = ∑ j ∈ T, a j := by
      rw [← Finset.sum_coe_sort T]
      exact Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl

private lemma sum_take_sortedDegreeSeq_eq_min_finset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    (∃ S : Finset V, S.card = k ∧
        ∑ v ∈ S, G.degree v = ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i)) ∧
      ∀ S : Finset V, S.card = k →
        ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ ∑ v ∈ S, G.degree v := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort ((fun v ↦ G.degree v) ∘ e.symm)
  let ord : Fin (Fintype.card V) ≃ V := σ.trans e.symm
  have hseq : ∀ i : Fin (Fintype.card V), G.sortedDegreeSeq i = G.degree (ord i) := fun i ↦ by
    rw [G.sortedDegreeSeq_eq_comp_sort e]
    rfl
  let S₀ : Finset V := Finset.univ.image fun i : Fin k ↦ ord (Fin.castLE hk i)
  have hinj : Function.Injective (fun i : Fin k ↦ ord (Fin.castLE hk i)) := fun _ _ hij ↦
    Fin.ext (congrArg Fin.val (Fin.castLE_injective hk (ord.injective hij)))
  have hS₀_card : S₀.card = k := by
    dsimp only [S₀]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS₀_sum :
      ∑ v ∈ S₀, G.degree v = ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) := by
    dsimp only [S₀]
    rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ (hseq (Fin.castLE hk i)).symm
  refine ⟨⟨S₀, hS₀_card, hS₀_sum⟩, fun S hScard ↦ ?_⟩
  let T : Finset (Fin (Fintype.card V)) := S.map ord.symm.toEmbedding
  have hT_card : T.card = k := by simp [T, hScard]
  have hS_sum : ∑ v ∈ S, G.degree v = ∑ j ∈ T, G.sortedDegreeSeq j := by
    dsimp only [T]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change G.degree v = G.sortedDegreeSeq (ord.symm v)
    rw [hseq, ord.apply_symm_apply]
  rw [hS_sum]
  exact sum_take_mono_le_sum_finset hk G.monotone_sortedDegreeSeq hT_card

/-- The **annihilation number** `G.annihilationNumber` ($a(G)$) of a finite simple graph `G`:
the largest $k \le |V(G)|$ such that the $k$ smallest vertex degrees of `G`
(`SimpleGraph.sortedDegreeSeq`) sum to at most $|E(G)|$. -/
@[expose]
noncomputable def annihilationNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ hk : k ≤ Fintype.card V,
    ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ G.edgeFinset.card}

private lemma annihilationSet_congr [Fintype V] (G : SimpleGraph V) (f₁ f₂ : Fintype G.edgeSet) :
    {k : ℕ | ∃ hk : k ≤ Fintype.card V,
        ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤
          (@SimpleGraph.edgeFinset V G f₁).card} =
      {k : ℕ | ∃ hk : k ≤ Fintype.card V,
        ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤
          (@SimpleGraph.edgeFinset V G f₂).card} := by
  obtain rfl := Subsingleton.elim f₁ f₂
  rfl

/-- Definitional expansion of `SimpleGraph.annihilationNumber` for any decidable adjacency. -/
lemma annihilationNumber_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.annihilationNumber =
      sSup {k : ℕ | ∃ hk : k ≤ Fintype.card V,
        ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ G.edgeFinset.card} := by
  unfold annihilationNumber
  exact congrArg sSup (annihilationSet_congr G _ _)

private lemma bddAbove_annihilationSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove {k : ℕ | ∃ hk : k ≤ Fintype.card V,
      ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ G.edgeFinset.card} :=
  ⟨Fintype.card V, fun _ ⟨hk, _⟩ ↦ hk⟩

private lemma zero_mem_annihilationSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ∈ {k : ℕ | ∃ hk : k ≤ Fintype.card V,
      ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ G.edgeFinset.card} :=
  ⟨Nat.zero_le _, by simp⟩

/-- The annihilation number never exceeds the number of vertices. -/
theorem annihilationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.annihilationNumber ≤ Fintype.card V := by
  classical
  rw [G.annihilationNumber_def]
  exact csSup_le ⟨0, zero_mem_annihilationSet G⟩ fun _ ⟨hk, _⟩ ↦ hk

private lemma sum_take_sortedDegreeSeq_mono [Fintype V] (G : SimpleGraph V)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Fintype.card V) :
    ∑ i : Fin j, G.sortedDegreeSeq (Fin.castLE (hjk.trans hk) i) ≤
      ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) := by
  calc
    ∑ i : Fin j, G.sortedDegreeSeq (Fin.castLE (hjk.trans hk) i)
        = ∑ i ∈ Finset.univ.map (Fin.castLEEmb hjk), G.sortedDegreeSeq (Fin.castLE hk i) := by
          rw [Finset.sum_map]
          rfl
    _ ≤ ∑ i ∈ Finset.univ, G.sortedDegreeSeq (Fin.castLE hk i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Threshold characterization of `SimpleGraph.annihilationNumber`: $k \le a(G)$ iff
$k \le |V(G)|$ and the $k$ smallest degrees of `G` sum to at most $|E(G)|$. -/
theorem le_annihilationNumber_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} :
    k ≤ G.annihilationNumber ↔
      ∃ hk : k ≤ Fintype.card V,
        ∑ i : Fin k, G.sortedDegreeSeq (Fin.castLE hk i) ≤ G.edgeFinset.card := by
  classical
  rw [G.annihilationNumber_def]
  constructor
  · intro hk
    have hmem :
        sSup {j : ℕ | ∃ hj : j ≤ Fintype.card V,
            ∑ i : Fin j, G.sortedDegreeSeq (Fin.castLE hj i) ≤ G.edgeFinset.card} ∈
          {j : ℕ | ∃ hj : j ≤ Fintype.card V,
            ∑ i : Fin j, G.sortedDegreeSeq (Fin.castLE hj i) ≤ G.edgeFinset.card} :=
      Nat.sSup_mem ⟨0, zero_mem_annihilationSet G⟩ (bddAbove_annihilationSet G)
    obtain ⟨hm_le, hm_sum⟩ := hmem
    exact ⟨hk.trans hm_le, (sum_take_sortedDegreeSeq_mono G hk hm_le).trans hm_sum⟩
  · intro hk
    exact le_csSup (bddAbove_annihilationSet G) hk

/-- Subset-sum characterization of `SimpleGraph.annihilationNumber`: $k \le a(G)$ iff `G`
admits a vertex subset $S$ of size $k$ with $\sum_{v \in S} \deg_G(v) \le |E(G)|$. -/
theorem le_annihilationNumber_iff_exists_finset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} :
    k ≤ G.annihilationNumber ↔
      ∃ S : Finset V, S.card = k ∧ ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
  rw [le_annihilationNumber_iff]
  constructor
  · rintro ⟨hk, hsum⟩
    obtain ⟨⟨S, hScard, hSsum⟩, -⟩ := sum_take_sortedDegreeSeq_eq_min_finset G hk
    exact ⟨S, hScard, hSsum.symm ▸ hsum⟩
  · rintro ⟨S, rfl, hsum⟩
    have hle : S.card ≤ Fintype.card V := S.card_le_univ
    obtain ⟨-, hmin⟩ := sum_take_sortedDegreeSeq_eq_min_finset G hle
    exact ⟨hle, (hmin S rfl).trans hsum⟩

/-- Alternative supremum formula for `SimpleGraph.annihilationNumber` over vertex finsets. -/
theorem annihilationNumber_eq_sSup_exists_finset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.annihilationNumber =
      sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card} := by
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨Fintype.card V, by rintro k ⟨S, rfl, _⟩; exact S.card_le_univ⟩
      (le_annihilationNumber_iff_exists_finset G |>.mp le_rfl)
  · refine csSup_le ⟨0, ∅, rfl, by simp⟩ fun k hk ↦ ?_
    exact (le_annihilationNumber_iff_exists_finset G).mpr hk

/-- An empty graph has annihilation number `0`. -/
@[simp]
theorem annihilationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.annihilationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.annihilationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Every edgeless finite graph has annihilation number equal to its vertex cardinality. -/
@[simp]
theorem annihilationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).annihilationNumber = Fintype.card V := by
  classical
  refine le_antisymm (⊥ : SimpleGraph V).annihilationNumber_le_card ?_
  rw [le_annihilationNumber_iff_exists_finset]
  exact ⟨Finset.univ, Finset.card_univ, by simp⟩

/-- Isomorphic finite simple graphs have equal annihilation numbers. -/
theorem Iso.annihilationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.annihilationNumber = H.annihilationNumber := by
  classical
  rw [G.annihilationNumber_eq_sSup_exists_finset, H.annihilationNumber_eq_sSup_exists_finset]
  congr 1
  ext k
  have hedge : G.edgeFinset.card = H.edgeFinset.card := e.card_edgeFinset_eq
  refine ⟨fun ⟨S, hScard, hSsum⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, by simp [hScard], ?_⟩,
    fun ⟨T, hTcard, hTsum⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, by simp [hTcard], ?_⟩⟩
  · rw [Finset.sum_map, ← hedge]
    simpa [e.degree_eq] using hSsum
  · rw [Finset.sum_map, hedge]
    simpa [e.symm.degree_eq] using hTsum

end AnnihilationNumber

/-! ### 2. Pepper's Bound and Regular Graph Formula -/

section PepperAndRegular

variable {V : Type*}

/-- **Pepper's degree-sum bound on independent sets**: for any independent set `I` of a finite
simple graph `G`, the sum of degrees of vertices in `I` is at most `G.edgeFinset.card`. -/
theorem sum_degree_le_card_edgeFinset_of_isIndepSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∑ v ∈ I, G.degree v ≤ G.edgeFinset.card := by
  classical
  have hdisj : (I : Set V).PairwiseDisjoint fun v ↦ G.incidenceFinset v := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro e heu hev
    rw [mem_incidenceFinset] at heu hev
    have he_mem : e ∈ G.edgeSet := heu.1
    have hue : u ∈ e := heu.2
    have hve : v ∈ e := hev.2
    have he_eq : e = s(u, v) := by
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hue hve
      rcases hue with rfl | rfl <;> rcases hve with rfl | rfl <;> simp_all [Sym2.eq_swap]
    have hadj : G.Adj u v := by
      rw [← mem_edgeSet, ← he_eq]
      exact he_mem
    exact hI hu hv huv hadj
  calc
    ∑ v ∈ I, G.degree v = ∑ v ∈ I, (G.incidenceFinset v).card := by
      refine Finset.sum_congr rfl fun v _ ↦ (G.card_incidenceFinset_eq_degree v).symm
    _ = (I.biUnion fun v ↦ G.incidenceFinset v).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ ↦
        G.incidenceFinset_subset v)

/-- **Pepper's theorem (2004, 2009)**: for every finite simple graph `G`, the independence number
is bounded above by the annihilation number, $\alpha(G) \le a(G)$. -/
theorem indepNum_le_annihilationNumber [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ G.annihilationNumber := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  rw [← hcard, le_annihilationNumber_iff_exists_finset]
  exact ⟨I, rfl, sum_degree_le_card_edgeFinset_of_isIndepSet hI.isIndepSet⟩

/-- For every finite $r$-regular simple graph `G` with $r > 0$,
$a(G) = \lfloor |V(G)| / 2 \rfloor$. -/
theorem IsRegularOfDegree.annihilationNumber_eq_div_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.annihilationNumber = Fintype.card V / 2 := by
  have hm : 2 * G.edgeFinset.card = r * Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hreg_sum : ∑ v : V, G.degree v = r * Fintype.card V := by
      simp [hreg.degree_eq, mul_comm]
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSsum⟩ :=
      (le_annihilationNumber_iff_exists_finset G).mp (le_rfl : G.annihilationNumber ≤ _)
    have hsum_eq : ∑ v ∈ S, G.degree v = r * S.card := by
      simp [hreg.degree_eq, mul_comm]
    rw [hsum_eq, hScard] at hSsum
    have h2 : 2 * (r * G.annihilationNumber) ≤ r * Fintype.card V := by omega
    have hmul : r * (2 * G.annihilationNumber) ≤ r * Fintype.card V := by linarith
    have hle : 2 * G.annihilationNumber ≤ Fintype.card V := Nat.le_of_mul_le_mul_left hmul hr
    omega
  · obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := Fintype.card V / 2)
      ((Finset.card_univ (α := V)).symm ▸ Nat.div_le_self (Fintype.card V) 2)
    rw [le_annihilationNumber_iff_exists_finset]
    refine ⟨T, hTcard, ?_⟩
    have hsum_eq : ∑ v ∈ T, G.degree v = r * T.card := by
      simp [hreg.degree_eq, mul_comm]
    rw [hsum_eq, hTcard]
    have hdiv : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
    nlinarith

end PepperAndRegular

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- On the triangle `K₃`, `a(K₃) = 1`. -/
theorem annihilationNumber_completeGraph_fin3 :
    (⊤ : SimpleGraph (Fin 3)).annihilationNumber = 1 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (IsRegularOfDegree.top (V := Fin 3))
  rw [hreg.annihilationNumber_eq_div_two (by decide), Fintype.card_fin]

/-- On the three-vertex path `P₃`, the degree sequence is `(1, 1, 2)` and `m = 2`, so
`a(P₃) = 2`. -/
theorem annihilationNumber_pathGraph_three : (pathGraph 3).annihilationNumber = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h3 : 3 ≤ (pathGraph 3).annihilationNumber := by omega
    obtain ⟨S, hScard, hSsum⟩ := (le_annihilationNumber_iff_exists_finset (pathGraph 3)).mp h3
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    subst hSuniv
    have hcard_e : (pathGraph 3).edgeFinset.card = 2 := by decide
    have hsum_d : ∑ v : Fin 3, (pathGraph 3).degree v = 4 := by decide
    omega
  · rw [le_annihilationNumber_iff_exists_finset]
    refine ⟨{0, 2}, by decide, ?_⟩
    have h1 : ∑ v ∈ ({0, 2} : Finset (Fin 3)), (pathGraph 3).degree v = 2 := by decide
    have h2 : (pathGraph 3).edgeFinset.card = 2 := by decide
    omega

/-- On the `4`-cycle `C₄`, `a(C₄) = 2`. -/
theorem annihilationNumber_cycleGraph_four : (cycleGraph 4).annihilationNumber = 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := by
    intro v
    fin_cases v <;> decide
  rw [hreg.annihilationNumber_eq_div_two (by decide), Fintype.card_fin]

end Witnesses

end SimpleGraph
