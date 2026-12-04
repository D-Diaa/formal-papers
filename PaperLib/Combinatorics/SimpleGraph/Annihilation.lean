module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Sort

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Probability.Combinatorics.ExtremalGraph.Independence
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# Caro–Wei Sums and the Annihilation Number of a Simple Graph

This module develops degree-sequence lower and upper bounds for the independence number
`SimpleGraph.indepNum` of a finite simple graph, together with exact evaluations on paths, cycles,
and connected graphs of maximum degree at most `2`:

1. **Caro–Wei sum (`seqCaroWeiSum`, `caroWeiSum`)**: the reciprocal degree sum
   $\mathrm{cw}(d) = \sum_{v \in V} \frac{1}{d(v) + 1}$ of a sequence `d : V → ℕ` and its
   `DecidableRel`-free graph specialization `G.caroWeiSum`, invariance under vertex equivalences
   and graph isomorphisms, positivity, formulas on constant sequences and regular graphs, and the
   Caro–Wei lower bound `G.caroWeiSum ≤ (G.indepNum : ℝ)`.
2. **Sorted nondecreasing degree sequences (`sortedDegrees`)**: the nondecreasing rearrangement of
   `d : V → ℕ`, its length, pairwise order, sum, equivalence invariance, prefix-sum monotonicity,
   and extremal subset-sum theorem identifying `((sortedDegrees d).take j).sum` with the minimum of
   `∑ v ∈ S, d v` over all `j`-element finsets `S : Finset V`.
3. **Sequence and graph annihilation numbers (`seqAnnihilationNum`, `annihilationNum`) and
   Pepper's bound**: Pepper's annihilation number $a(G)$, prefix-sum and subset-existence threshold
   equivalences, evaluations on edgeless, regular, and nontrivial complete graphs, and Pepper's
   upper bound `G.indepNum ≤ G.annihilationNum` (yielding
   `G.caroWeiSum ≤ G.indepNum ≤ G.annihilationNum`).
4. **Exact formulas for paths, cycles, and connected graphs of maximum degree `≤ 2`**:
   `(pathGraph n).indepNum = (pathGraph n).annihilationNum = (n + 1) / 2` for all `n : ℕ`,
   `(cycleGraph n).indepNum = (cycleGraph n).annihilationNum = n / 2` for all `3 ≤ n`, and
   `G.annihilationNum = G.indepNum` for every finite connected graph of maximum degree at most `2`,
   together with finite benchmark and hypothesis-sharpness witnesses on `K_2`, `K_4`, `P_4`, `C_5`,
   and `cycleGraph 3 ⊕g cycleGraph 3`.

## Main declarations

* `SimpleGraph.seqCaroWeiSum`, `SimpleGraph.seqCaroWeiSum_def`,
  `SimpleGraph.seqCaroWeiSum_of_isEmpty`, `SimpleGraph.seqCaroWeiSum_comp_equiv`,
  `SimpleGraph.seqCaroWeiSum_nonneg`, `SimpleGraph.seqCaroWeiSum_pos`,
  `SimpleGraph.seqCaroWeiSum_const`, `SimpleGraph.seqCaroWeiSum_zero`.
* `SimpleGraph.caroWeiSum`, `SimpleGraph.caroWeiSum_def`,
  `SimpleGraph.caroWeiSum_eq_seqCaroWeiSum_degree`,
  `SimpleGraph.caroWeiSum_eq_sum_inv_degree_add_one`, `SimpleGraph.Iso.caroWeiSum_eq`,
  `SimpleGraph.caroWeiSum_bot`, `SimpleGraph.caroWeiSum_top`,
  `SimpleGraph.IsRegularOfDegree.caroWeiSum_eq`, `SimpleGraph.caroWeiSum_le_indepNum`.
* `SimpleGraph.sortedDegrees`, `SimpleGraph.sortedDegrees_def`,
  `SimpleGraph.length_sortedDegrees`, `SimpleGraph.pairwise_le_sortedDegrees`,
  `SimpleGraph.sum_sortedDegrees`, `SimpleGraph.sortedDegrees_comp_equiv`,
  `SimpleGraph.sortedDegrees_const`, `SimpleGraph.take_sortedDegrees_sum_mono`,
  `SimpleGraph.take_sortedDegrees_sum_le_sum_of_card_eq`,
  `SimpleGraph.exists_finset_card_eq_and_sum_eq_take_sortedDegrees`.
* `SimpleGraph.seqAnnihilationNum`, `SimpleGraph.seqAnnihilationNum_def`,
  `SimpleGraph.seqAnnihilationNum_le_card`, `SimpleGraph.take_seqAnnihilationNum_sum_le`,
  `SimpleGraph.lt_take_sum_of_seqAnnihilationNum_lt`, `SimpleGraph.le_seqAnnihilationNum_iff`,
  `SimpleGraph.le_seqAnnihilationNum_iff_exists_finset`,
  `SimpleGraph.seqAnnihilationNum_comp_equiv`, `SimpleGraph.seqAnnihilationNum_zero`,
  `SimpleGraph.seqAnnihilationNum_const_of_pos`.
* `SimpleGraph.annihilationNum`, `SimpleGraph.annihilationNum_def`,
  `SimpleGraph.annihilationNum_eq_seqAnnihilationNum_degree`,
  `SimpleGraph.le_annihilationNum_iff`, `SimpleGraph.le_annihilationNum_iff_card_edgeFinset`,
  `SimpleGraph.le_annihilationNum_iff_exists_finset`,
  `SimpleGraph.le_annihilationNum_iff_exists_finset_card_edgeFinset`,
  `SimpleGraph.Iso.annihilationNum_eq`, `SimpleGraph.annihilationNum_bot`,
  `SimpleGraph.IsRegularOfDegree.annihilationNum_eq`,
  `SimpleGraph.annihilationNum_top_of_nontrivial`,
  `SimpleGraph.indepNum_le_annihilationNum`, `SimpleGraph.caroWeiSum_le_annihilationNum`.
* `SimpleGraph.indepNum_pathGraph_eq`, `SimpleGraph.annihilationNum_pathGraph`,
  `SimpleGraph.annihilationNum_cycleGraph_of_three_le`,
  `SimpleGraph.indepNum_cycleGraph_of_three_le`,
  `SimpleGraph.Connected.annihilationNum_eq_indepNum_of_degree_le_two`,
  `SimpleGraph.Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two`.
* `SimpleGraph.caroWeiSum_indepNum_annihilationNum_top_fin_two`,
  `SimpleGraph.caroWeiSum_indepNum_annihilationNum_top_fin_four`,
  `SimpleGraph.caroWeiSum_indepNum_annihilationNum_pathGraph_four`,
  `SimpleGraph.caroWeiSum_indepNum_annihilationNum_cycleGraph_five`,
  `SimpleGraph.annihilationNum_ne_indepNum_sum_cycleGraph_three`.
-/

@[expose] public section

open scoped Finset List

namespace SimpleGraph

/-! ### 1. Private Neighbor and Edge Cardinality Bridges -/

section Helpers

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v :=
  G.ncard_neighborSet v

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  have h := Set.ncard_coe_finset G.edgeFinset
  rwa [G.coe_edgeFinset] at h

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  simpa only [G.ncard_neighborSet_eq_degree, G.ncard_edgeSet_eq_card_edgeFinset] using
    G.sum_degrees_eq_twice_card_edges

private lemma Iso.ncard_neighborSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have hset : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    exact ⟨fun hadj ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hadj), e.apply_symm_apply w⟩,
      fun ⟨u, hadj, huw⟩ ↦ huw ▸ e.map_adj_iff.mpr hadj⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective]

end Helpers

/-! ### 2. Caro–Wei Sum for Sequences and Simple Graphs -/

section CaroWei

/-- The Caro–Wei reciprocal sum $\sum_{v \in V} \frac{1}{d(v) + 1}$ of a finite nonnegative integer
sequence `d : V → ℕ`. -/
noncomputable def seqCaroWeiSum {V : Type*} [Fintype V] (d : V → ℕ) : ℝ :=
  ∑ v : V, (1 : ℝ) / ((d v : ℝ) + 1)

/-- Definitional unfolding of `SimpleGraph.seqCaroWeiSum`. -/
theorem seqCaroWeiSum_def {V : Type*} [Fintype V] (d : V → ℕ) :
    seqCaroWeiSum d = ∑ v : V, (1 : ℝ) / ((d v : ℝ) + 1) :=
  rfl

/-- On an empty finite type, `seqCaroWeiSum` vanishes. -/
@[simp]
theorem seqCaroWeiSum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (d : V → ℕ) :
    seqCaroWeiSum d = 0 := by
  simp [seqCaroWeiSum_def]

/-- `seqCaroWeiSum` is invariant under precomposition by an equivalence of finite types. -/
@[simp, grind =]
theorem seqCaroWeiSum_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V) (d : V → ℕ) :
    seqCaroWeiSum (d ∘ e) = seqCaroWeiSum d := by
  simp only [seqCaroWeiSum_def, Function.comp_apply]
  exact Equiv.sum_comp e fun v ↦ (1 : ℝ) / ((d v : ℝ) + 1)

/-- The sequence Caro–Wei sum is always nonnegative. -/
theorem seqCaroWeiSum_nonneg {V : Type*} [Fintype V] (d : V → ℕ) :
    0 ≤ seqCaroWeiSum d :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- On a nonempty finite type, `seqCaroWeiSum d` is strictly positive. -/
theorem seqCaroWeiSum_pos {V : Type*} [Fintype V] [Nonempty V] (d : V → ℕ) :
    0 < seqCaroWeiSum d :=
  Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty

/-- For a constant sequence `c`, `seqCaroWeiSum` equals `|V| / (c + 1)`. -/
theorem seqCaroWeiSum_const {V : Type*} [Fintype V] (c : ℕ) :
    seqCaroWeiSum (fun _ : V ↦ c) = (Fintype.card V : ℝ) / ((c : ℝ) + 1) := by
  rw [seqCaroWeiSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- For the identically zero sequence `0 : V → ℕ`, `seqCaroWeiSum` equals `Fintype.card V`. -/
@[simp]
theorem seqCaroWeiSum_zero {V : Type*} [Fintype V] :
    seqCaroWeiSum (0 : V → ℕ) = (Fintype.card V : ℝ) := by
  rw [show (0 : V → ℕ) = fun _ : V ↦ 0 from rfl, seqCaroWeiSum_const]
  simp

/-- The Caro–Wei sum $\sum_{v \in V} \frac{1}{|N_G(v)| + 1}$ of a finite simple graph `G`,
formulated without requiring decidability of `G.Adj`. -/
noncomputable def caroWeiSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  seqCaroWeiSum fun v ↦ (G.neighborSet v).ncard

/-- Definitional unfolding of `SimpleGraph.caroWeiSum`. -/
theorem caroWeiSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.caroWeiSum = seqCaroWeiSum fun v ↦ (G.neighborSet v).ncard :=
  rfl

/-- Under decidable adjacency, `G.caroWeiSum` agrees with `seqCaroWeiSum (fun v ↦ G.degree v)`. -/
theorem caroWeiSum_eq_seqCaroWeiSum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.caroWeiSum = seqCaroWeiSum fun v ↦ G.degree v := by
  simp_rw [caroWeiSum_def, G.ncard_neighborSet_eq_degree]

/-- Under decidable adjacency, `G.caroWeiSum` expands as
`∑ v : V, 1 / ((G.degree v : ℝ) + 1)`. -/
theorem caroWeiSum_eq_sum_inv_degree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.caroWeiSum = ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
  rw [G.caroWeiSum_eq_seqCaroWeiSum_degree, seqCaroWeiSum_def]

/-- On an empty finite vertex type, `G.caroWeiSum = 0`. -/
@[simp]
theorem caroWeiSum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.caroWeiSum = 0 :=
  seqCaroWeiSum_of_isEmpty _

/-- Graph isomorphisms preserve the Caro–Wei sum. -/
theorem Iso.caroWeiSum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.caroWeiSum = H.caroWeiSum := by
  have hfun : (fun v : V ↦ (G.neighborSet v).ncard) =
      (fun w : W ↦ (H.neighborSet w).ncard) ∘ e.toEquiv := by
    funext v
    exact e.ncard_neighborSet_eq v
  rw [caroWeiSum_def, hfun, seqCaroWeiSum_comp_equiv, ← caroWeiSum_def]

/-- The Caro–Wei sum of any finite simple graph is nonnegative. -/
theorem caroWeiSum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.caroWeiSum :=
  seqCaroWeiSum_nonneg _

/-- On a nonempty finite vertex type, the Caro–Wei sum of any simple graph is strictly positive. -/
theorem caroWeiSum_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.caroWeiSum :=
  seqCaroWeiSum_pos _

/-- A `d`-regular simple graph on a finite vertex type `V` has Caro–Wei sum `|V| / (d + 1)`. -/
theorem IsRegularOfDegree.caroWeiSum_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.caroWeiSum = (Fintype.card V : ℝ) / ((d : ℝ) + 1) := by
  have hdeg : (fun v : V ↦ (G.neighborSet v).ncard) = fun _ : V ↦ d :=
    funext fun v ↦ (G.ncard_neighborSet v).trans (hreg v)
  rw [caroWeiSum_def, hdeg, seqCaroWeiSum_const]

/-- The edgeless graph `⊥` on `V` has Caro–Wei sum equal to `Fintype.card V`. -/
@[simp]
theorem caroWeiSum_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).caroWeiSum = (Fintype.card V : ℝ) := by
  simpa using (IsRegularOfDegree.bot (V := V)).caroWeiSum_eq

/-- On a nonempty finite vertex type `V`, the complete graph `⊤` has Caro–Wei sum `1`. -/
@[simp]
theorem caroWeiSum_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).caroWeiSum = 1 := by
  classical
  rw [IsRegularOfDegree.top.caroWeiSum_eq]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hden : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
  rw [hden, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- On an empty finite vertex type `V`, the complete graph `⊤` has Caro–Wei sum `0`. -/
theorem caroWeiSum_top_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    (⊤ : SimpleGraph V).caroWeiSum = 0 :=
  caroWeiSum_of_isEmpty ⊤

/-- **Caro–Wei bound**: for every simple graph `G` on a finite vertex type `V`,
`G.caroWeiSum ≤ (G.indepNum : ℝ)`. -/
theorem caroWeiSum_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.caroWeiSum ≤ (G.indepNum : ℝ) :=
  G.sum_inv_ncard_neighborSet_add_one_le_indepNum

end CaroWei

/-! ### 3. Sorted Nondecreasing Degree Sequences and Extremal Subset Sums -/

section SortedDegrees

/-- The nondecreasing sorted list of values of a finite sequence `d : V → ℕ`. -/
def sortedDegrees' {V : Type*} [Fintype V] (d : V → ℕ) : List ℕ :=
  (Finset.univ.val.map d).sort (· ≤ ·)

/-- Definitional unfolding of `SimpleGraph.sortedDegrees`. -/
theorem sortedDegrees_def' {V : Type*} [Fintype V] (d : V → ℕ) :
    sortedDegrees' d = (Finset.univ.val.map d).sort (· ≤ ·) :=
  rfl

private lemma coe_sortedDegrees {V : Type*} [Fintype V] (d : V → ℕ) :
    ((sortedDegrees' d : List ℕ) : Multiset ℕ) = Finset.univ.val.map d :=
  Multiset.sort_eq _ _

/-- The length of `sortedDegrees d` equals `Fintype.card V`. -/
@[simp, grind =]
theorem length_sortedDegrees' {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortedDegrees' d).length = Fintype.card V := by
  rw [sortedDegrees_def', Multiset.length_sort, Multiset.card_map, Finset.card_val,
      Finset.card_univ]

/-- The list `sortedDegrees d` is sorted in nondecreasing order (`Pairwise (· ≤ ·)`). -/
theorem pairwise_le_sortedDegrees {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortedDegrees' d).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- The sum of `sortedDegrees d` equals `∑ v, d v`. -/
@[simp, grind =]
theorem sum_sortedDegrees {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortedDegrees' d).sum = ∑ v, d v := by
  rw [← Multiset.sum_coe, coe_sortedDegrees]
  rfl

/-- On an empty finite type, `sortedDegrees d` is the empty list `[]`. -/
@[simp]
theorem sortedDegrees_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (d : V → ℕ) :
    sortedDegrees' d = [] := by
  rw [List.eq_nil_iff_length_eq_zero, length_sortedDegrees', Fintype.card_eq_zero]

/-- `sortedDegrees` is invariant under precomposition by an equivalence of finite types. -/
@[simp, grind =]
theorem sortedDegrees_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V) (d : V → ℕ) :
    sortedDegrees' (d ∘ e) = sortedDegrees' d := by
  have hval : (Finset.univ : Finset W).val.map (d ∘ e) = (Finset.univ : Finset V).val.map d := by
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map d) (congrArg Finset.val (Finset.map_univ_equiv e))
  rw [sortedDegrees_def', sortedDegrees_def', hval]

/-- The sorted list of a constant sequence `c` on `V` is `List.replicate (Fintype.card V) c`. -/
theorem sortedDegrees_const {V : Type*} [Fintype V] (c : ℕ) :
    sortedDegrees' (fun _ : V ↦ c) = List.replicate (Fintype.card V) c := by
  have hperm : sortedDegrees' (fun _ : V ↦ c) ~ List.replicate (Fintype.card V) c := by
    rw [← Multiset.coe_eq_coe, coe_sortedDegrees, Multiset.coe_replicate]
    simp
  exact hperm.eq_of_pairwise' (pairwise_le_sortedDegrees _)
    (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- Prefix sums of `sortedDegrees d` are monotone nondecreasing in the prefix length. -/
theorem take_sortedDegrees_sum_mono {V : Type*} [Fintype V] (d : V → ℕ) :
    Monotone fun j ↦ ((sortedDegrees' d).take j).sum := by
  intro i j hij
  dsimp only
  have hsplit : (sortedDegrees' d).take j =
      (sortedDegrees' d).take i ++ ((sortedDegrees' d).drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_of_le hij]
  rw [hsplit, List.sum_append]
  exact Nat.le_add_right _ _

/-- Existence of a vertex numbering `e : Fin (Fintype.card V) ≃ V` that orders `d` monotonically
and realizes `sortedDegrees d` as `List.ofFn (d ∘ e)`. -/
private lemma exists_equiv_fin_monotone_and_sortedDegrees_eq_ofFn {V : Type*} [Fintype V]
    (d : V → ℕ) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      Monotone (d ∘ e) ∧ sortedDegrees' d = List.ofFn (d ∘ e) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let π : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (d ∘ e₀)
  let e : Fin (Fintype.card V) ≃ V := π.trans e₀
  have hmono : Monotone (d ∘ e) := Tuple.monotone_sort (d ∘ e₀)
  refine ⟨e, hmono, ?_⟩
  have hperm : sortedDegrees' d ~ List.ofFn (d ∘ e) := by
    rw [← Multiset.coe_eq_coe, coe_sortedDegrees, List.ofFn_eq_map, ← Multiset.map_coe]
    have hfin : ((List.finRange (Fintype.card V) : List (Fin (Fintype.card V))) :
        Multiset (Fin (Fintype.card V))) = Finset.univ.val := rfl
    rw [hfin, ← Multiset.map_map]
    exact congrArg (Multiset.map d) (congrArg Finset.val (Finset.map_univ_equiv e)).symm
  exact hperm.eq_of_pairwise' (pairwise_le_sortedDegrees d) hmono.sortedLE_ofFn.pairwise

private lemma take_ofFn_eq_ofFn_castLE {n j : ℕ} (hj : j ≤ n) (f : Fin n → ℕ) :
    (List.ofFn f).take j = List.ofFn fun i : Fin j ↦ f (Fin.castLE hj i) := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp [Nat.min_eq_left hj]
  · simp

private lemma val_le_of_strictMono_fin {j n : ℕ} {g : Fin j → Fin n} (hg : StrictMono g)
    (i : Fin j) : i.1 ≤ (g i).1 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev : k ≤ (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
    have hstep : (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (g ⟨k + 1, hk⟩).1 :=
      Fin.lt_def.mp (hg (Fin.lt_def.mpr (Nat.lt_succ_self k)))
    change k + 1 ≤ (g ⟨k + 1, hk⟩).1
    omega

/-- **Extremal subset-sum lower bound**: for every `S : Finset V` with `#S = j`, the sum of the
`j` smallest entries `(sortedDegrees d).take j` is at most `∑ v ∈ S, d v`. -/
theorem take_sortedDegrees_sum_le_sum_of_card_eq {V : Type*} [Fintype V] (d : V → ℕ)
    {S : Finset V} {j : ℕ} (hS : #S = j) :
    ((sortedDegrees' d).take j).sum ≤ ∑ v ∈ S, d v := by
  have hj : j ≤ Fintype.card V := hS ▸ Finset.card_le_univ S
  obtain ⟨e, hmono, hsort⟩ := exists_equiv_fin_monotone_and_sortedDegrees_eq_ofFn d
  rw [hsort, take_ofFn_eq_ofFn_castLE hj, Fin.sum_ofFn]
  let T : Finset (Fin (Fintype.card V)) := S.map e.symm.toEmbedding
  have hT_card : #T = j := by rw [Finset.card_map, hS]
  have hT_sum : ∑ v ∈ S, d v = ∑ k ∈ T, d (e k) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  let φ : Fin j ≃o T := T.orderIsoOfFin hT_card
  have hstrict : StrictMono fun i : Fin j ↦ (φ i).1 :=
    fun a b hab ↦ Subtype.coe_lt_coe.mpr (φ.strictMono hab)
  have hle_idx : ∀ i : Fin j, Fin.castLE hj i ≤ (φ i).1 :=
    fun i ↦ Fin.le_def.mpr (val_le_of_strictMono_fin hstrict i)
  have hphi_sum : ∑ i : Fin j, d (e (φ i).1) = ∑ k ∈ T, d (e k) := by
    rw [← Finset.sum_coe_sort T fun k ↦ d (e k)]
    exact Equiv.sum_comp φ.toEquiv fun k : T ↦ d (e k.1)
  rw [hT_sum, ← hphi_sum]
  exact Finset.sum_le_sum fun i _ ↦ hmono (hle_idx i)

/-- Corollary of `take_sortedDegrees_sum_le_sum_of_card_eq` at `j = #S`. -/
theorem take_card_sortedDegrees_sum_le_sum {V : Type*} [Fintype V] (d : V → ℕ) (S : Finset V) :
    ((sortedDegrees' d).take #S).sum ≤ ∑ v ∈ S, d v :=
  take_sortedDegrees_sum_le_sum_of_card_eq d rfl

/-- **Extremal subset-sum attainment**: for every `j ≤ Fintype.card V`, there exists a finset
`S : Finset V` of cardinality `j` whose sum `∑ v ∈ S, d v` equals
`((sortedDegrees d).take j).sum`. -/
theorem exists_finset_card_eq_and_sum_eq_take_sortedDegrees {V : Type*} [Fintype V] (d : V → ℕ)
    {j : ℕ} (hj : j ≤ Fintype.card V) :
    ∃ S : Finset V, #S = j ∧ ∑ v ∈ S, d v = ((sortedDegrees' d).take j).sum := by
  obtain ⟨e, -, hsort⟩ := exists_equiv_fin_monotone_and_sortedDegrees_eq_ofFn d
  let emb : Fin j ↪ V := (Fin.castLEEmb hj).trans e.toEmbedding
  refine ⟨(Finset.univ : Finset (Fin j)).map emb, by simp, ?_⟩
  rw [Finset.sum_map, hsort, take_ofFn_eq_ofFn_castLE hj, Fin.sum_ofFn]
  rfl

end SortedDegrees

/-! ### 4. Sequence and Graph Annihilation Numbers and Pepper's Upper Bound -/

section Annihilation

/-- The **sequence annihilation number** of `d : V → ℕ` on a finite type `V`: the largest integer
`j ≤ Fintype.card V` such that the sum of the `j` smallest values of `d` is at most
`(∑ v, d v) / 2`. -/
def seqAnnihilationNum {V : Type*} [Fintype V] (d : V → ℕ) : ℕ :=
  ((Finset.Iic (Fintype.card V)).filter
    fun j ↦ ((sortedDegrees' d).take j).sum ≤ (∑ v, d v) / 2).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), by simp⟩⟩

/-- Definitional unfolding of `SimpleGraph.seqAnnihilationNum`. -/
theorem seqAnnihilationNum_def {V : Type*} [Fintype V] (d : V → ℕ) :
    seqAnnihilationNum d =
      ((Finset.Iic (Fintype.card V)).filter
        fun j ↦ ((sortedDegrees' d).take j).sum ≤ (∑ v, d v) / 2).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), by simp⟩⟩ :=
  rfl

private lemma seqAnnihilationNum_mem_filter {V : Type*} [Fintype V] (d : V → ℕ) :
    seqAnnihilationNum d ∈ (Finset.Iic (Fintype.card V)).filter
      fun j ↦ ((sortedDegrees' d).take j).sum ≤ (∑ v, d v) / 2 :=
  Finset.max'_mem _ _

/-- `seqAnnihilationNum d` never exceeds `Fintype.card V`. -/
theorem seqAnnihilationNum_le_card {V : Type*} [Fintype V] (d : V → ℕ) :
    seqAnnihilationNum d ≤ Fintype.card V :=
  Finset.mem_Iic.mp (Finset.mem_filter.mp (seqAnnihilationNum_mem_filter d)).1

/-- The `seqAnnihilationNum d` smallest entries of `d` sum to at most `(∑ v, d v) / 2`. -/
theorem take_seqAnnihilationNum_sum_le {V : Type*} [Fintype V] (d : V → ℕ) :
    ((sortedDegrees' d).take (seqAnnihilationNum d)).sum ≤ (∑ v, d v) / 2 :=
  (Finset.mem_filter.mp (seqAnnihilationNum_mem_filter d)).2

/-- Prefix-sum threshold characterization of `seqAnnihilationNum d`: `j ≤ seqAnnihilationNum d`
holds if and only if `j ≤ Fintype.card V` and `((sortedDegrees d).take j).sum ≤ (∑ v, d v) / 2`. -/
theorem le_seqAnnihilationNum_iff {V : Type*} [Fintype V] {d : V → ℕ} {j : ℕ} :
    j ≤ seqAnnihilationNum d ↔
      j ≤ Fintype.card V ∧ ((sortedDegrees' d).take j).sum ≤ (∑ v, d v) / 2 := by
  refine ⟨fun hj ↦ ⟨hj.trans (seqAnnihilationNum_le_card d),
      (take_sortedDegrees_sum_mono d hj).trans (take_seqAnnihilationNum_sum_le d)⟩,
    fun ⟨hj, hsum⟩ ↦ Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, hsum⟩)⟩

/-- Whenever `seqAnnihilationNum d < j ≤ Fintype.card V`, the `j` smallest entries of `d` have sum
strictly exceeding `(∑ v, d v) / 2`. -/
theorem lt_take_sum_of_seqAnnihilationNum_lt {V : Type*} [Fintype V] {d : V → ℕ} {j : ℕ}
    (hlt : seqAnnihilationNum d < j) (hj : j ≤ Fintype.card V) :
    (∑ v, d v) / 2 < ((sortedDegrees' d).take j).sum := by
  by_contra hle
  exact not_le_of_gt hlt (le_seqAnnihilationNum_iff.mpr ⟨hj, Nat.not_lt.mp hle⟩)

/-- Subset-sum threshold characterization of `seqAnnihilationNum d`: `j ≤ seqAnnihilationNum d`
holds if and only if there exists a finset `S : Finset V` of cardinality `j` with
`∑ v ∈ S, d v ≤ (∑ v, d v) / 2`. -/
theorem le_seqAnnihilationNum_iff_exists_finset {V : Type*} [Fintype V] {d : V → ℕ} {j : ℕ} :
    j ≤ seqAnnihilationNum d ↔
      ∃ S : Finset V, #S = j ∧ ∑ v ∈ S, d v ≤ (∑ v, d v) / 2 := by
  rw [le_seqAnnihilationNum_iff]
  refine ⟨fun ⟨hj, hsum⟩ ↦ ?_, fun ⟨S, hScard, hSsum⟩ ↦ ?_⟩
  · obtain ⟨S, hScard, hSeq⟩ := exists_finset_card_eq_and_sum_eq_take_sortedDegrees d hj
    exact ⟨S, hScard, hSeq.trans_le hsum⟩
  · exact ⟨hScard ▸ Finset.card_le_univ S,
      (take_sortedDegrees_sum_le_sum_of_card_eq d hScard).trans hSsum⟩

/-- On an empty finite type, `seqAnnihilationNum d = 0`. -/
@[simp]
theorem seqAnnihilationNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (d : V → ℕ) :
    seqAnnihilationNum d = 0 :=
  Nat.eq_zero_of_le_zero ((seqAnnihilationNum_le_card d).trans_eq Fintype.card_eq_zero)

/-- `seqAnnihilationNum` is invariant under precomposition by an equivalence of finite types. -/
@[simp, grind =]
theorem seqAnnihilationNum_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V) (d : V → ℕ) :
    seqAnnihilationNum (d ∘ e) = seqAnnihilationNum d := by
  have hsum : (∑ w : W, d (e w)) = ∑ v : V, d v := Equiv.sum_comp e d
  refine le_antisymm ?_ ?_
  · rw [le_seqAnnihilationNum_iff]
    refine ⟨(seqAnnihilationNum_le_card (d ∘ e)).trans_eq (Fintype.card_congr e), ?_⟩
    have htake := take_seqAnnihilationNum_sum_le (d ∘ e)
    rwa [sortedDegrees_comp_equiv, show (∑ w : W, (d ∘ e) w) = ∑ v : V, d v from hsum] at htake
  · rw [le_seqAnnihilationNum_iff]
    refine ⟨(seqAnnihilationNum_le_card d).trans_eq (Fintype.card_congr e).symm, ?_⟩
    rw [sortedDegrees_comp_equiv, show (∑ w : W, (d ∘ e) w) = ∑ v : V, d v from hsum]
    exact take_seqAnnihilationNum_sum_le d

/-- The identically zero sequence `0 : V → ℕ` has sequence annihilation number `Fintype.card V`. -/
@[simp]
theorem seqAnnihilationNum_zero {V : Type*} [Fintype V] :
    seqAnnihilationNum (0 : V → ℕ) = Fintype.card V := by
  refine le_antisymm (seqAnnihilationNum_le_card _) ?_
  rw [le_seqAnnihilationNum_iff_exists_finset]
  exact ⟨Finset.univ, Finset.card_univ, by simp⟩

/-- Every positive constant sequence `fun _ : V ↦ c` (`1 ≤ c`) has sequence annihilation number
`Fintype.card V / 2`. -/
theorem seqAnnihilationNum_const_of_pos {V : Type*} [Fintype V] {c : ℕ} (hc : 1 ≤ c) :
    seqAnnihilationNum (fun _ : V ↦ c) = Fintype.card V / 2 := by
  set n := Fintype.card V
  have hsum : (∑ _ : V, c) = n * c := by simp [n]
  have hiff : ∀ {j : ℕ}, j ≤ n → (((sortedDegrees' fun _ : V ↦ c).take j).sum ≤ (n * c) / 2 ↔
      j ≤ n / 2) := by
    intro j hj
    rw [sortedDegrees_const, List.take_replicate, Nat.min_eq_left hj, List.sum_replicate,
      smul_eq_mul, Nat.le_div_iff_mul_le zero_lt_two, mul_right_comm j c 2,
      Nat.mul_le_mul_right_iff (by omega : 0 < c), ← Nat.le_div_iff_mul_le zero_lt_two]
  refine le_antisymm ?_ ?_
  · have hle_n : seqAnnihilationNum (fun _ : V ↦ c) ≤ n := seqAnnihilationNum_le_card _
    have htake := take_seqAnnihilationNum_sum_le (fun _ : V ↦ c)
    rw [hsum] at htake
    exact (hiff hle_n).mp htake
  · rw [le_seqAnnihilationNum_iff, hsum]
    exact ⟨Nat.div_le_self n 2, (hiff (Nat.div_le_self n 2)).mpr le_rfl⟩

/-- **Pepper's annihilation number** $a(G)$ of a finite simple graph `G`: the sequence annihilation
number of its vertex neighbor-set cardinalities, defined without `[DecidableRel G.Adj]`. -/
noncomputable def annihilationNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  seqAnnihilationNum fun v ↦ (G.neighborSet v).ncard

/-- Definitional unfolding of `SimpleGraph.annihilationNum`. -/
theorem annihilationNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.annihilationNum = seqAnnihilationNum fun v ↦ (G.neighborSet v).ncard :=
  rfl

/-- Under decidable adjacency, `G.annihilationNum` equals
`seqAnnihilationNum (fun v ↦ G.degree v)`. -/
theorem annihilationNum_eq_seqAnnihilationNum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.annihilationNum = seqAnnihilationNum fun v ↦ G.degree v := by
  simp_rw [annihilationNum_def, G.ncard_neighborSet_eq_degree]

/-- `G.annihilationNum` never exceeds `Fintype.card V`. -/
theorem annihilationNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.annihilationNum ≤ Fintype.card V :=
  seqAnnihilationNum_le_card _

/-- On an empty finite vertex type, `G.annihilationNum = 0`. -/
@[simp]
theorem annihilationNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.annihilationNum = 0 :=
  seqAnnihilationNum_of_isEmpty _

/-- Prefix-sum threshold characterization of `G.annihilationNum` in terms of `G.edgeSet.ncard`. -/
theorem le_annihilationNum_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {j : ℕ} :
    j ≤ G.annihilationNum ↔
      j ≤ Fintype.card V ∧
        ((sortedDegrees' fun v ↦ (G.neighborSet v).ncard).take j).sum ≤ G.edgeSet.ncard := by
  rw [annihilationNum_def, le_seqAnnihilationNum_iff,
    G.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, Nat.mul_div_right _ zero_lt_two]

/-- Prefix-sum threshold characterization of `G.annihilationNum` in terms of `#G.edgeFinset`. -/
theorem le_annihilationNum_iff_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {j : ℕ} :
    j ≤ G.annihilationNum ↔
      j ≤ Fintype.card V ∧
        ((sortedDegrees' fun v ↦ G.degree v).take j).sum ≤ #G.edgeFinset := by
  have hdeg : (fun v ↦ (G.neighborSet v).ncard) = fun v ↦ G.degree v :=
    funext G.ncard_neighborSet_eq_degree
  rw [le_annihilationNum_iff, hdeg, G.ncard_edgeSet_eq_card_edgeFinset]

/-- Subset-sum threshold characterization of `G.annihilationNum` in terms of `G.edgeSet.ncard`. -/
theorem le_annihilationNum_iff_exists_finset {V : Type*} [Fintype V] {G : SimpleGraph V} {j : ℕ} :
    j ≤ G.annihilationNum ↔
      ∃ S : Finset V, #S = j ∧ ∑ v ∈ S, (G.neighborSet v).ncard ≤ G.edgeSet.ncard := by
  rw [annihilationNum_def, le_seqAnnihilationNum_iff_exists_finset,
    G.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, Nat.mul_div_right _ zero_lt_two]

/-- Subset-sum threshold characterization of `G.annihilationNum` in terms of `G.degree` and
`#G.edgeFinset`. -/
theorem le_annihilationNum_iff_exists_finset_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {j : ℕ} :
    j ≤ G.annihilationNum ↔
      ∃ S : Finset V, #S = j ∧ ∑ v ∈ S, G.degree v ≤ #G.edgeFinset := by
  simp_rw [le_annihilationNum_iff_exists_finset, G.ncard_neighborSet_eq_degree,
    G.ncard_edgeSet_eq_card_edgeFinset]

/-- Graph isomorphisms preserve the annihilation number. -/
theorem Iso.annihilationNum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.annihilationNum = H.annihilationNum := by
  have hfun : (fun v : V ↦ (G.neighborSet v).ncard) =
      (fun w : W ↦ (H.neighborSet w).ncard) ∘ e.toEquiv := by
    funext v
    exact e.ncard_neighborSet_eq v
  rw [annihilationNum_def, hfun, seqAnnihilationNum_comp_equiv, ← annihilationNum_def]

/-- The edgeless graph `⊥` on `V` has annihilation number `Fintype.card V`. -/
@[simp]
theorem annihilationNum_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).annihilationNum = Fintype.card V := by
  have hdeg : (fun v : V ↦ ((⊥ : SimpleGraph V).neighborSet v).ncard) = (0 : V → ℕ) :=
    funext fun _ ↦ by simp
  rw [annihilationNum_def, hdeg, seqAnnihilationNum_zero]

/-- Every `d`-regular simple graph with `1 ≤ d` has annihilation number `Fintype.card V / 2`. -/
theorem IsRegularOfDegree.annihilationNum_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.annihilationNum = Fintype.card V / 2 := by
  have hdeg : (fun v : V ↦ (G.neighborSet v).ncard) = fun _ : V ↦ d :=
    funext fun v ↦ (G.ncard_neighborSet v).trans (hreg v)
  rw [annihilationNum_def, hdeg, seqAnnihilationNum_const_of_pos hd]

/-- On a nontrivial finite vertex type (`2 ≤ Fintype.card V`), the complete graph `⊤` has
annihilation number `Fintype.card V / 2`. -/
@[simp]
theorem annihilationNum_top_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).annihilationNum = Fintype.card V / 2 := by
  classical
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  exact IsRegularOfDegree.top.annihilationNum_eq (by omega)

/-- **Pepper's annihilation upper bound** (Pepper 2004, 2009): for every simple graph `G` on a
finite vertex type `V`, `G.indepNum ≤ G.annihilationNum`. -/
theorem indepNum_le_annihilationNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ G.annihilationNum := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [le_annihilationNum_iff_exists_finset_card_edgeFinset]
  refine ⟨I, hI.card_eq, ?_⟩
  have hcover : G.edgeFinset ⊆ Iᶜ.biUnion fun v ↦ G.incidenceFinset v := by
    intro e he
    refine Sym2.ind (fun u w he' ↦ ?_) e he
    have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he')
    by_cases hu : u ∈ I
    · have hw : w ∈ Iᶜ := Finset.mem_compl.mpr fun hwI ↦
        hI.isIndepSet hu hwI (G.ne_of_adj hadj) hadj
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he', Sym2.mem_mk_right u w⟩
    · refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_compl.mpr hu, ?_⟩
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he', Sym2.mem_mk_left u w⟩
  have hcompl : #G.edgeFinset ≤ ∑ v ∈ Iᶜ, G.degree v := by
    calc
      #G.edgeFinset ≤ #(Iᶜ.biUnion fun v ↦ G.incidenceFinset v) := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ Iᶜ, #(G.incidenceFinset v) := Finset.card_biUnion_le
      _ = ∑ v ∈ Iᶜ, G.degree v := Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
  have hsplit : ∑ v ∈ I, G.degree v + ∑ v ∈ Iᶜ, G.degree v = 2 * #G.edgeFinset :=
    (Finset.sum_add_sum_compl I fun v ↦ G.degree v).trans G.sum_degrees_eq_twice_card_edges
  omega

/-- Combined degree-sequence sandwich bound `G.caroWeiSum ≤ (G.annihilationNum : ℝ)`. -/
theorem caroWeiSum_le_annihilationNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.caroWeiSum ≤ (G.annihilationNum : ℝ) :=
  G.caroWeiSum_le_indepNum.trans (Nat.cast_le.mpr G.indepNum_le_annihilationNum)

end Annihilation

/-! ### 5. Exact Independence and Annihilation Numbers on Paths, Cycles, and `Δ ≤ 2` Graphs -/

section PathsCyclesAndDegreeTwo

private lemma div_two_le_indepNum_pathGraph (n : ℕ) :
    (n + 1) / 2 ≤ (pathGraph n).indepNum := by
  let emb : Fin ((n + 1) / 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨2 * k.1, by omega⟩, fun a b h ↦ by
      have hval : 2 * a.1 = 2 * b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let I : Finset (Fin n) := (Finset.univ : Finset (Fin ((n + 1) / 2))).map emb
  have hcard : #I = (n + 1) / 2 := by simp [I]
  have hindep : (pathGraph n).IsIndepSet (I : Set (Fin n)) := by
    intro u hu v hv _ hadj
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    rw [pathGraph_adj] at hadj
    change 2 * a.1 + 1 = 2 * b.1 ∨ 2 * b.1 + 1 = 2 * a.1 at hadj
    omega
  exact hcard ▸ hindep.card_le_indepNum

private lemma degree_pathGraph_add_endpoint_indicator (m : ℕ) (v : Fin (m + 2)) :
    (pathGraph (m + 2)).degree v +
      (if v = 0 ∨ v = Fin.last (m + 1) then 1 else 0) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv0 : v = 0
  · subst hv0
    have hnb : (pathGraph (m + 2)).neighborFinset 0 = {⟨1, by omega⟩} := by
      ext u
      simp only [mem_neighborFinset, pathGraph_adj, Fin.val_zero, zero_add, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    simp [hnb]
  · by_cases hvl : v = Fin.last (m + 1)
    · subst hvl
      have hnb : (pathGraph (m + 2)).neighborFinset (Fin.last (m + 1)) = {⟨m, by omega⟩} := by
        ext u
        simp only [mem_neighborFinset, pathGraph_adj, Fin.val_last, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      simp [hnb]
    · have hv_gt : 0 < v.1 := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      have hv_lt : v.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2) fun h ↦
        hvl (Fin.ext h)
      let a : Fin (m + 2) := ⟨v.1 - 1, by omega⟩
      let b : Fin (m + 2) := ⟨v.1 + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [a, b] at this
        omega
      have hnb : (pathGraph (m + 2)).neighborFinset v = {a, b} := by
        ext u
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, a, b]
        omega
      simp [hv0, hvl, hnb, Finset.card_pair hab]

private lemma annihilationNum_pathGraph_le (n : ℕ) :
    (pathGraph n).annihilationNum ≤ (n + 1) / 2 := by
  match n with
  | 0 => exact (pathGraph 0).annihilationNum_le_card
  | 1 => simpa using (pathGraph 1).annihilationNum_le_card
  | m + 2 =>
    let B : Finset (Fin (m + 2)) := {0, Fin.last (m + 1)}
    have hB_card : #B ≤ 2 := Finset.card_le_two
    have hpt : ∀ v : Fin (m + 2),
        (pathGraph (m + 2)).degree v + (if v ∈ B then 1 else 0) = 2 := fun v ↦ by
      simpa [B, Finset.mem_insert, Finset.mem_singleton] using
        degree_pathGraph_add_endpoint_indicator m v
    have hB_univ : ∑ v : Fin (m + 2), (if v ∈ B then 1 else 0) = #B := by simp
    have hB_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hB_eq : #B = 2 := Finset.card_pair hB_ne
    have hall : 2 * #(pathGraph (m + 2)).edgeFinset + 2 = 2 * (m + 2) := by
      calc
        2 * #(pathGraph (m + 2)).edgeFinset + 2
            = (∑ v : Fin (m + 2), (pathGraph (m + 2)).degree v) +
                ∑ v : Fin (m + 2), (if v ∈ B then 1 else 0) := by
              rw [(pathGraph (m + 2)).sum_degrees_eq_twice_card_edges, hB_univ, hB_eq]
        _ = ∑ v : Fin (m + 2),
              ((pathGraph (m + 2)).degree v + (if v ∈ B then 1 else 0)) :=
              Finset.sum_add_distrib.symm
        _ = 2 * (m + 2) := by
              simp_rw [hpt]
              simp [mul_comm]
    have hedge : #(pathGraph (m + 2)).edgeFinset = m + 1 := by omega
    obtain ⟨S, hScard, hSsum⟩ := (le_annihilationNum_iff_exists_finset_card_edgeFinset.mp
      (le_refl (pathGraph (m + 2)).annihilationNum))
    have hSB : ∑ v ∈ S, (if v ∈ B then 1 else 0) ≤ 2 := by
      have hfilter : ∑ v ∈ S, (if v ∈ B then 1 else 0) = #(S.filter (· ∈ B)) := by
        rw [Finset.card_filter]
      rw [hfilter]
      exact (Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2).trans hB_card
    have h2S : 2 * #S = (∑ v ∈ S, (pathGraph (m + 2)).degree v) +
        ∑ v ∈ S, (if v ∈ B then 1 else 0) := by
      calc
        2 * #S = ∑ _v ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ v ∈ S, ((pathGraph (m + 2)).degree v + (if v ∈ B then 1 else 0)) :=
              Finset.sum_congr rfl fun v _ ↦ (hpt v).symm
        _ = (∑ v ∈ S, (pathGraph (m + 2)).degree v) + ∑ v ∈ S, (if v ∈ B then 1 else 0) :=
              Finset.sum_add_distrib
    omega

/-- For every `n : ℕ`, the independence number of `pathGraph n` is `(n + 1) / 2`. -/
theorem indepNum_pathGraph_eq (n : ℕ) : (pathGraph n).indepNum = (n + 1) / 2 :=
  le_antisymm
    ((pathGraph n).indepNum_le_annihilationNum.trans (annihilationNum_pathGraph_le n))
    (div_two_le_indepNum_pathGraph n)

/-- For every `n : ℕ`, the annihilation number of `pathGraph n` is `(n + 1) / 2`. -/
theorem annihilationNum_pathGraph (n : ℕ) : (pathGraph n).annihilationNum = (n + 1) / 2 :=
  le_antisymm
    (annihilationNum_pathGraph_le n)
    ((div_two_le_indepNum_pathGraph n).trans (pathGraph n).indepNum_le_annihilationNum)

/-- For every `n ≥ 3`, the annihilation number of `cycleGraph n` is `n / 2`. -/
theorem annihilationNum_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).annihilationNum = n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  simpa using hreg.annihilationNum_eq (by decide)

/-- For every `n ≥ 3`, the independence number of `cycleGraph n` is `n / 2`. -/
theorem indepNum_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).indepNum = n / 2 := by
  refine le_antisymm
    ((cycleGraph n).indepNum_le_annihilationNum.trans
      (annihilationNum_cycleGraph_of_three_le hn).le) ?_
  let emb : Fin (n / 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨2 * k.1, by omega⟩, fun a b h ↦ by
      have hval : 2 * a.1 = 2 * b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hemb : ∀ k : Fin (n / 2), (emb k).val = 2 * k.1 := fun _ ↦ rfl
  let I : Finset (Fin n) := (Finset.univ : Finset (Fin (n / 2))).map emb
  have hcard : #I = n / 2 := by simp [I]
  have hdiff_ne_one : ∀ a b : Fin (n / 2), (emb a - emb b).val ≠ 1 := by
    intro a b
    rcases le_or_gt b.1 a.1 with hle | hlt
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [hemb, hemb]; omega)), hemb, hemb]
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by rw [hemb, hemb]; omega)), hemb, hemb]
      omega
  have hindep : (cycleGraph n).IsIndepSet (I : Set (Fin n)) := by
    intro u hu v hv _ hadj
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    rcases cycleGraph_adj'.mp hadj with h1 | h2
    · exact hdiff_ne_one a b h1
    · exact hdiff_ne_one b a h2
  exact hcard ▸ hindep.card_le_indepNum

/-- Every finite connected simple graph in which every vertex has degree at most `2` satisfies
`G.annihilationNum = G.indepNum`. -/
theorem Connected.annihilationNum_eq_indepNum_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    G.annihilationNum = G.indepNum := by
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    hpath | ⟨hn, hcyc⟩
  · obtain ⟨e⟩ := hpath
    rw [e.annihilationNum_eq, indepNum_eq_of_iso e, annihilationNum_pathGraph,
      indepNum_pathGraph_eq]
  · obtain ⟨e⟩ := hcyc
    rw [e.annihilationNum_eq, indepNum_eq_of_iso e, annihilationNum_cycleGraph_of_three_le hn,
      indepNum_cycleGraph_of_three_le hn]

/-- Every finite connected simple graph of maximum degree `G.maxDegree ≤ 2` satisfies
`G.annihilationNum = G.indepNum`. -/
theorem Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : G.maxDegree ≤ 2) :
    G.annihilationNum = G.indepNum :=
  hconn.annihilationNum_eq_indepNum_of_degree_le_two fun v ↦ (G.degree_le_maxDegree v).trans hmax

end PathsCyclesAndDegreeTwo

/-! ### 6. Finite Benchmark Evaluations and Hypothesis-Sharpness Witnesses -/

section Benchmarks

/-- Benchmark on `K_2` (`⊤ : SimpleGraph (Fin 2)`): `caroWeiSum = 1`, `indepNum = 1`, and
`annihilationNum = 1`, witnessing simultaneous equality in `cw(G) ≤ α(G) ≤ a(G)`. -/
theorem caroWeiSum_indepNum_annihilationNum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).caroWeiSum = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).indepNum = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).annihilationNum = 1 :=
  ⟨caroWeiSum_top, indepNum_top_of_nonempty, by simp⟩

/-- Benchmark and sharpness witness on `K_4` (`⊤ : SimpleGraph (Fin 4)`): `K_4` is connected with
`maxDegree = 3`, `caroWeiSum = 1`, `indepNum = 1`, and `annihilationNum = 2`, witnessing both
strict inequality in Pepper's bound `indepNum < annihilationNum` and sharpness of the bound
`maxDegree ≤ 2` in `Connected.annihilationNum_eq_indepNum_of_maxDegree_le_two`. -/
theorem caroWeiSum_indepNum_annihilationNum_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
    (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 ∧
    (⊤ : SimpleGraph (Fin 4)).caroWeiSum = 1 ∧
    (⊤ : SimpleGraph (Fin 4)).indepNum = 1 ∧
    (⊤ : SimpleGraph (Fin 4)).annihilationNum = 2 :=
  ⟨connected_top, by simp [maxDegree_top], caroWeiSum_top, indepNum_top_of_nonempty, by simp⟩

/-- Benchmark on `P_4` (`pathGraph 4`): `caroWeiSum = 5 / 3`, `indepNum = 2`, and
`annihilationNum = 2`, witnessing `caroWeiSum < indepNum = annihilationNum`. -/
theorem caroWeiSum_indepNum_annihilationNum_pathGraph_four :
    (pathGraph 4).caroWeiSum = 5 / 3 ∧
    (pathGraph 4).indepNum = 2 ∧
    (pathGraph 4).annihilationNum = 2 := by
  refine ⟨?_, indepNum_pathGraph_eq 4, annihilationNum_pathGraph 4⟩
  rw [(pathGraph 4).caroWeiSum_eq_sum_inv_degree_add_one, Fin.sum_univ_four]
  have hd0 : (pathGraph 4).degree 0 = 1 := by decide
  have hd1 : (pathGraph 4).degree 1 = 2 := by decide
  have hd2 : (pathGraph 4).degree 2 = 2 := by decide
  have hd3 : (pathGraph 4).degree 3 = 1 := by decide
  rw [hd0, hd1, hd2, hd3]
  norm_num

/-- Benchmark on `C_5` (`cycleGraph 5`): `caroWeiSum = 5 / 3`, `indepNum = 2`, and
`annihilationNum = 2`. -/
theorem caroWeiSum_indepNum_annihilationNum_cycleGraph_five :
    (cycleGraph 5).caroWeiSum = 5 / 3 ∧
    (cycleGraph 5).indepNum = 2 ∧
    (cycleGraph 5).annihilationNum = 2 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  refine ⟨?_, indepNum_cycleGraph_of_three_le (by decide),
    annihilationNum_cycleGraph_of_three_le (by decide)⟩
  rw [hreg.caroWeiSum_eq]
  norm_num

/-- Disconnectedness sharpness witness on `cycleGraph 3 ⊕g cycleGraph 3`: the graph is
disconnected, every vertex has degree `2`, yet `indepNum = 2` while `annihilationNum = 3`, showing
that connectedness cannot be omitted in `Connected.annihilationNum_eq_indepNum_of_degree_le_two`. -/
theorem annihilationNum_ne_indepNum_sum_cycleGraph_three :
    ¬ (cycleGraph 3 ⊕g cycleGraph 3).Connected ∧
    (cycleGraph 3 ⊕g cycleGraph 3).IsRegularOfDegree 2 ∧
    (cycleGraph 3 ⊕g cycleGraph 3).indepNum = 2 ∧
    (cycleGraph 3 ⊕g cycleGraph 3).annihilationNum = 3 := by
  have hreg : (cycleGraph 3 ⊕g cycleGraph 3).IsRegularOfDegree 2 := by
    rintro (v | v)
    · rw [← ncard_neighborSet, neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet]
      exact cycleGraph_degree_three_le
    · rw [← ncard_neighborSet, neighborSet_sum_inr,
        Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet]
      exact cycleGraph_degree_three_le
  refine ⟨not_connected_sum, hreg, ?_, ?_⟩
  · rw [indepNum_sum_eq_add, indepNum_cycleGraph_of_three_le (by decide)]
  · simpa using hreg.annihilationNum_eq (by decide)

end Benchmarks

end SimpleGraph
