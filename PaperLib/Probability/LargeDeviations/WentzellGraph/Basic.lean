module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Support

/-!
# Freidlin–Wentzell $W$-Graphs, Directed Matrix-Tree Theorem, and Exact Hitting Formulas

Combinatorial and algebraic foundations of Freidlin–Wentzell $W$-graphs on an arbitrary finite
state space $L$. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.IsWGraph`, `PaperLib.ProbabilityTheory.starWGraph`,
  `PaperLib.ProbabilityTheory.wGraphSink`, `PaperLib.ProbabilityTheory.wGraphFinset`,
  `PaperLib.ProbabilityTheory.wGraphPathFinset`: $W$-graphs, star graphs, canonical terminal sink
  map, finite computable graph sets, and terminal-sink path partition.
- `PaperLib.ProbabilityTheory.wGraphWeight`, `PaperLib.ProbabilityTheory.wGraphCost`,
  `PaperLib.ProbabilityTheory.minWGraphCost`, `PaperLib.ProbabilityTheory.minWGraphPathCost`:
  multiplicative graph weights, additive edge costs, and minimal graph / path costs.
- `PaperLib.ProbabilityTheory.directedLaplacian`: directed out-degree Laplacian over a ring.
- `PaperLib.ProbabilityTheory.wGraphHittingProb`, `PaperLib.ProbabilityTheory.wGraphGreenEntry`,
  `PaperLib.ProbabilityTheory.wGraphExpectedHitTime`: exact $W$-graph hitting probabilities,
  Green's function entries, and expected hitting times.

## Main results

- `PaperLib.ProbabilityTheory.det_directedLaplacian_submatrix`,
  `PaperLib.ProbabilityTheory.det_one_sub_submatrix_eq_sum_wGraphWeight`: Directed Matrix-Tree
  Theorem over any commutative ring.
- `PaperLib.ProbabilityTheory.adjugate_directedLaplacian_submatrix`: exact path-partitioned
  $W$-graph formula for every entry of the adjugate of the restricted directed Laplacian.
- `PaperLib.ProbabilityTheory.wGraphGreenEntry_eq_inv`,
  `PaperLib.ProbabilityTheory.eq_wGraphExpectedHitTime_of_poisson`,
  `PaperLib.ProbabilityTheory.wGraphHittingProb_harmonic`,
  `PaperLib.ProbabilityTheory.eq_wGraphHittingProb_of_harmonic`: exact Markov chain hitting
  probabilities, Green's function entries, and expected hitting times.

## References

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
- A. D. Wentzell and M. I. Freidlin, *On small random perturbations of dynamical systems*, Russian
  Math. Surveys, 1970, doi:10.1070/rm1970v025n01abeh001254.
- B. Hajek, *Cooling Schedules for Optimal Annealing*, Math. Oper. Res., 1988,
  doi:10.1287/moor.13.2.311.
- D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  doi:10.1090/mbk/058.
-/

public section

open scoped BigOperators
open Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### $W$-Graphs, Terminal Sinks, and Path Partitions -/

section WGraphBasic

variable {L : Type*}

/-- A function `g : L → L` is a `$W$-graph` for a sink set `W : Finset L` if `g` fixes every
element of `W` and every state `i : L` reaches `W` after finitely many iterations of `g`. -/
@[expose] def IsWGraph (W : Finset L) (g : L → L) : Prop :=
  (∀ i ∈ W, g i = i) ∧ (∀ i, ∃ n : ℕ, g^[n] i ∈ W)

lemma isWGraph_iff (W : Finset L) (g : L → L) :
    IsWGraph W g ↔ (∀ i ∈ W, g i = i) ∧ (∀ i, ∃ n : ℕ, g^[n] i ∈ W) := Iff.rfl

lemma IsWGraph.apply_eq_of_mem {W : Finset L} {g : L → L} (hg : IsWGraph W g) {i : L}
    (hi : i ∈ W) : g i = i :=
  hg.1 i hi

lemma IsWGraph.iterate_eq_of_mem {W : Finset L} {g : L → L} (hg : IsWGraph W g) {i : L}
    (hi : i ∈ W) (n : ℕ) : g^[n] i = i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hg.1 i hi]

lemma IsWGraph.apply_ne_self {W : Finset L} {g : L → L} (hg : IsWGraph W g) {i : L}
    (hi : i ∉ W) : g i ≠ i := by
  intro hfix
  obtain ⟨n, hn⟩ := hg.2 i
  have hiter : ∀ k, g^[k] i = i := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  exact hi (hiter n ▸ hn)

lemma IsWGraph.iterate_ne_self_of_pos {W : Finset L} {g : L → L} (hg : IsWGraph W g) {i : L}
    (hi : i ∉ W) {k : ℕ} (hk : 0 < k) : g^[k] i ≠ i := by
  intro hcyc
  obtain ⟨n, hn⟩ := hg.2 i
  have hstep : ∀ q r, g^[q * k + r] i = g^[r] i := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, add_assoc, Function.iterate_add_apply,
        Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply, ih]
  have hmod : g^[n % k] i = g^[n] i := by
    have hdiv := Nat.div_add_mod n k
    rw [mul_comm] at hdiv
    conv_rhs => rw [← hdiv, hstep (n / k) (n % k)]
  have hmem_rem : g^[n % k] i ∈ W := hmod.symm ▸ hn
  have hback : g^[k - n % k] (g^[n % k] i) = i := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt n hk)), hcyc]
  rw [hg.iterate_eq_of_mem hmem_rem] at hback
  exact hi (hback ▸ hmem_rem)

lemma IsWGraph.id_of_univ [Fintype L] : IsWGraph (Finset.univ : Finset L) id :=
  ⟨fun _ _ ↦ rfl, fun i ↦ ⟨0, mem_univ i⟩⟩

/-- The star `$W$-graph` sending every non-sink state directly to a chosen sink `w₀ ∈ W`. -/
def starWGraph [DecidableEq L] (W : Finset L) (w₀ : L) : L → L :=
  fun i ↦ if i ∈ W then i else w₀

lemma starWGraph_def [DecidableEq L] (W : Finset L) (w₀ : L) :
    starWGraph W w₀ = fun i ↦ if i ∈ W then i else w₀ := by rfl

@[simp, grind =]
lemma starWGraph_apply [DecidableEq L] (W : Finset L) (w₀ i : L) :
    starWGraph W w₀ i = if i ∈ W then i else w₀ := by rfl

lemma isWGraph_starWGraph [DecidableEq L] {W : Finset L} {w₀ : L} (hw₀ : w₀ ∈ W) :
    IsWGraph W (starWGraph W w₀) := by
  refine ⟨fun i hi ↦ by simp [starWGraph, hi], fun i ↦ ?_⟩
  by_cases hi : i ∈ W
  · exact ⟨0, hi⟩
  · exact ⟨1, by simp [starWGraph, hi, hw₀]⟩

/-- Deleting the outgoing edge at `v` from a `$W$-graph` yields an `(insert v W)`-graph. -/
lemma IsWGraph.update_self_insert [DecidableEq L] {W : Finset L} {g : L → L} (hg : IsWGraph W g)
    (v : L) : IsWGraph (insert v W) (Function.update g v v) := by
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_insert.mp hi with rfl | hiW
    · simp
    · by_cases hiv : i = v
      · subst hiv; simp
      · rw [Function.update_of_ne hiv, hg.1 i hiW]
  · obtain ⟨n, hn⟩ := hg.2 i
    suffices h : ∀ k, (Function.update g v v)^[k] i = g^[k] i ∨
        (Function.update g v v)^[k] i = v by
      rcases h n with heq | heq
      · exact ⟨n, heq ▸ mem_insert_of_mem hn⟩
      · exact ⟨n, by rw [heq]; exact mem_insert_self v W⟩
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rcases ih with heq | heq
      · rw [Function.iterate_succ_apply', heq]
        by_cases hv : g^[k] i = v
        · right; rw [hv, Function.update_self]
        · left; rw [Function.update_of_ne hv, Function.iterate_succ_apply']
      · right; rw [Function.iterate_succ_apply', heq, Function.update_self]

end WGraphBasic

section WGraphFintype

variable {L : Type*} [Fintype L]

/-- The canonical terminal sink reached from `i` under a `$W$-graph` `g`, defined as the
`(Fintype.card L)`-fold iterate `g^[Fintype.card L] i`. -/
def wGraphSink (g : L → L) (i : L) : L :=
  g^[Fintype.card L] i

lemma wGraphSink_def (g : L → L) (i : L) :
    wGraphSink g i = g^[Fintype.card L] i := by rfl

private lemma iterate_card_mem_of_exists {W : Finset L} {g : L → L}
    (hfix : ∀ i ∈ W, g i = i) {i : L} (h : ∃ n : ℕ, g^[n] i ∈ W) :
    g^[Fintype.card L] i ∈ W := by
  classical
  have hstay : ∀ {x}, x ∈ W → ∀ m, g^[m] x = x := fun hx m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix _ hx]
  let n₀ := Nat.find h
  have hn₀ : g^[n₀] i ∈ W := Nat.find_spec h
  have hle : n₀ ≤ Fintype.card L := by
    by_contra hgt
    push Not at hgt
    have hinj : ¬ Function.Injective (fun k : Fin (Fintype.card L + 1) ↦ g^[k.val] i) := by
      intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
    rw [Function.Injective] at hinj; push Not at hinj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab_eq.symm hab_ne.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hab_ne.symm))
    have hb_lt : b.val < n₀ := lt_of_le_of_lt (Nat.le_of_lt_succ b.isLt) hgt
    have hmem : g^[a.val + (n₀ - b.val)] i ∈ W := by
      rw [add_comm, Function.iterate_add_apply, hab_eq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_of_lt hb_lt)]
      exact hn₀
    exact Nat.find_min h (by omega) hmem
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hstay hn₀]
  exact hn₀

/-- A functional graph `g` is a `$W$-graph` if and only if it fixes `W` and every vertex lands in
`W` after `Fintype.card L` steps. -/
lemma isWGraph_iff_iterate_card (W : Finset L) (g : L → L) :
    IsWGraph W g ↔ (∀ i ∈ W, g i = i) ∧ (∀ i, g^[Fintype.card L] i ∈ W) :=
  ⟨fun ⟨hf, hr⟩ ↦ ⟨hf, fun i ↦ iterate_card_mem_of_exists hf (hr i)⟩,
    fun ⟨hf, hc⟩ ↦ ⟨hf, fun i ↦ ⟨Fintype.card L, hc i⟩⟩⟩

lemma IsWGraph.wGraphSink_mem {W : Finset L} {g : L → L} (hg : IsWGraph W g) (i : L) :
    wGraphSink g i ∈ W :=
  ((isWGraph_iff_iterate_card W g).mp hg).2 i

lemma IsWGraph.wGraphSink_eq_of_mem {W : Finset L} {g : L → L} (hg : IsWGraph W g) {i : L}
    (hi : i ∈ W) : wGraphSink g i = i :=
  hg.iterate_eq_of_mem hi (Fintype.card L)

lemma IsWGraph.wGraphSink_apply {W : Finset L} {g : L → L} (hg : IsWGraph W g) (i : L) :
    wGraphSink g (g i) = wGraphSink g i := by
  rw [wGraphSink, wGraphSink, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact hg.apply_eq_of_mem (hg.wGraphSink_mem i)

lemma IsWGraph.iterate_eq_wGraphSink_of_mem {W : Finset L} {g : L → L} (hg : IsWGraph W g)
    {i : L} {n : ℕ} (hn : g^[n] i ∈ W) : g^[n] i = wGraphSink g i := by
  have hmem := hg.wGraphSink_mem i
  rw [wGraphSink] at hmem ⊢
  rcases le_total n (Fintype.card L) with hle | hle
  · rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hg.iterate_eq_of_mem hn]
  · rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hg.iterate_eq_of_mem hmem]

lemma IsWGraph.exists_iterate_eq_iff_wGraphSink_eq {W : Finset L} {g : L → L} (hg : IsWGraph W g)
    (i : L) {j : L} (hj : j ∈ W) : (∃ n : ℕ, g^[n] i = j) ↔ wGraphSink g i = j :=
  ⟨fun ⟨_, hn⟩ ↦ hn ▸ (hg.iterate_eq_wGraphSink_of_mem (hn.symm ▸ hj)).symm,
    fun h ↦ ⟨Fintype.card L, h⟩⟩

variable [DecidableEq L]

/-- Adding an edge `v → u` (`v ∉ W`) to an `(insert v W)`-graph `g'` whose path from `u` avoids `v`
produces a `$W$-graph`. -/
lemma IsWGraph.update_of_sink_ne {W : Finset L} {v u : L} {g' : L → L}
    (hv : v ∉ W) (hg' : IsWGraph (insert v W) g') (hsink : wGraphSink g' u ≠ v) :
    IsWGraph W (Function.update g' v u) := by
  have hfixW : ∀ i ∈ W, Function.update g' v u i = i := fun i hiW ↦ by
    have hiv : i ≠ v := fun h ↦ hv (h ▸ hiW)
    rw [Function.update_of_ne hiv, hg'.1 i (mem_insert_of_mem hiW)]
  have hpath_avoid : ∀ x, wGraphSink g' x ≠ v →
      ∀ k, (Function.update g' v u)^[k] x = g'^[k] x := fun x hx k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hnev : g'^[k] x ≠ v := fun heq ↦
        hx ((hg'.iterate_eq_wGraphSink_of_mem (heq ▸ mem_insert_self v W)).symm.trans heq)
      rw [Function.update_of_ne hnev]
  refine ⟨hfixW, fun i ↦ ?_⟩
  by_cases hi : wGraphSink g' i = v
  · have hex : ∃ n, g'^[n] i = v := ⟨Fintype.card L, hi⟩
    let m := Nat.find hex
    have hstep : ∀ k ≤ m, (Function.update g' v u)^[k] i = g'^[k] i := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
          Function.update_of_ne (Nat.find_min hex (Nat.lt_of_succ_le hk))]
    refine ⟨Fintype.card L + (m + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', hstep m le_rfl,
      Nat.find_spec hex, Function.update_self, hpath_avoid u hsink (Fintype.card L)]
    exact (mem_insert.mp (hg'.wGraphSink_mem u)).resolve_left hsink
  · refine ⟨Fintype.card L, ?_⟩
    rw [hpath_avoid i hi (Fintype.card L)]
    exact (mem_insert.mp (hg'.wGraphSink_mem i)).resolve_left hi

/-- Decidability of the `$W$-graph` predicate on a finite state space with decidable equality. -/
instance instDecidablePredIsWGraph (W : Finset L) : DecidablePred (IsWGraph W) :=
  fun g ↦ decidable_of_iff' _ (isWGraph_iff_iterate_card W g)

/-- The finite set of all `$W$-graphs` on `L` with sink set `W`. -/
def wGraphFinset (W : Finset L) : Finset (L → L) :=
  Finset.univ.filter (IsWGraph W)

lemma wGraphFinset_def (W : Finset L) :
    wGraphFinset W = Finset.univ.filter (IsWGraph W) := by rfl

@[simp, grind =]
lemma mem_wGraphFinset {W : Finset L} {g : L → L} :
    g ∈ wGraphFinset W ↔ IsWGraph W g := by
  simp [wGraphFinset]

lemma wGraphSink_starWGraph {W : Finset L} {w₀ : L} (hw₀ : w₀ ∈ W) {i : L} (hi : i ∉ W) :
    wGraphSink (starWGraph W w₀) i = w₀ := by
  have hg := isWGraph_starWGraph hw₀
  have h1 : (starWGraph W w₀)^[1] i = w₀ := by simp [starWGraph, hi]
  exact (hg.iterate_eq_wGraphSink_of_mem (h1.symm ▸ hw₀)).symm.trans h1

lemma wGraphFinset_nonempty_of_nonempty {W : Finset L} (hW : W.Nonempty) :
    (wGraphFinset W).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hW
  exact ⟨starWGraph W w₀, mem_wGraphFinset.mpr (isWGraph_starWGraph hw₀)⟩

lemma wGraphFinset_univ : wGraphFinset (Finset.univ : Finset L) = {id} := by
  ext g
  simp only [mem_wGraphFinset, mem_singleton]
  exact ⟨fun hg ↦ funext fun i ↦ hg.1 i (mem_univ i), fun h ↦ h ▸ IsWGraph.id_of_univ⟩

lemma wGraphFinset_empty_of_nonempty [Nonempty L] :
    wGraphFinset (∅ : Finset L) = ∅ := by
  ext g
  simp only [mem_wGraphFinset, notMem_empty, iff_false]
  intro hg
  obtain ⟨i⟩ := ‹Nonempty L›
  obtain ⟨_, hn⟩ := hg.2 i
  exact notMem_empty _ hn

/-- The set of `$W$-graphs` whose directed path starting from `i` terminates at `j`. -/
def wGraphPathFinset (W : Finset L) (i j : L) : Finset (L → L) :=
  (wGraphFinset W).filter (fun g ↦ wGraphSink g i = j)

lemma wGraphPathFinset_def (W : Finset L) (i j : L) :
    wGraphPathFinset W i j = (wGraphFinset W).filter (fun g ↦ wGraphSink g i = j) := by rfl

@[simp, grind =]
lemma mem_wGraphPathFinset {W : Finset L} {i j : L} {g : L → L} :
    g ∈ wGraphPathFinset W i j ↔ IsWGraph W g ∧ wGraphSink g i = j := by
  simp [wGraphPathFinset]

lemma mem_wGraphPathFinset_iff_exists {W : Finset L} {i j : L} (hj : j ∈ W) {g : L → L} :
    g ∈ wGraphPathFinset W i j ↔ IsWGraph W g ∧ ∃ n : ℕ, g^[n] i = j := by
  rw [mem_wGraphPathFinset]
  exact and_congr_right fun hg ↦ (hg.exists_iterate_eq_iff_wGraphSink_eq i hj).symm

lemma wGraphPathFinset_subset (W : Finset L) (i j : L) :
    wGraphPathFinset W i j ⊆ wGraphFinset W :=
  filter_subset _ _

lemma wGraphPathFinset_eq_empty_of_notMem {W : Finset L} (i : L) {j : L} (hj : j ∉ W) :
    wGraphPathFinset W i j = ∅ := by
  ext g
  simp only [mem_wGraphPathFinset, notMem_empty, iff_false, not_and]
  exact fun hg hsink ↦ hj (hsink ▸ hg.wGraphSink_mem i)

lemma wGraphPathFinset_of_mem {W : Finset L} {i : L} (hi : i ∈ W) (j : L) :
    wGraphPathFinset W i j = if i = j then wGraphFinset W else ∅ := by
  split_ifs with hij
  · subst hij
    ext g
    simp only [mem_wGraphPathFinset, mem_wGraphFinset, and_iff_left_iff_imp]
    exact fun hg ↦ hg.wGraphSink_eq_of_mem hi
  · ext g
    simp only [mem_wGraphPathFinset, notMem_empty, iff_false, not_and]
    exact fun hg hsink ↦ hij ((hg.wGraphSink_eq_of_mem hi).symm.trans hsink)

lemma wGraphPathFinset_self_of_mem {W : Finset L} {i : L} (hi : i ∈ W) :
    wGraphPathFinset W i i = wGraphFinset W := by
  rw [wGraphPathFinset_of_mem hi]; simp

lemma wGraphPathFinset_nonempty_of_notMem {W : Finset L} {i j : L} (hi : i ∉ W) (hj : j ∈ W) :
    (wGraphPathFinset W i j).Nonempty :=
  ⟨starWGraph W j, mem_wGraphPathFinset.mpr ⟨isWGraph_starWGraph hj, wGraphSink_starWGraph hj hi⟩⟩

lemma wGraphPathFinset_nonempty_of_mem {W : Finset L} {i j : L} (hj : j ∈ W)
    (hij : i ∉ W ∨ i = j) : (wGraphPathFinset W i j).Nonempty := by
  rcases hij with hi | rfl
  · exact wGraphPathFinset_nonempty_of_notMem hi hj
  · rw [wGraphPathFinset_self_of_mem hj]
    exact wGraphFinset_nonempty_of_nonempty ⟨i, hj⟩

/-- For every state `i : L`, the path sets `wGraphPathFinset W i j` (`j ∈ W`) are pairwise
disjoint. -/
lemma pairwiseDisjoint_wGraphPathFinset (W : Finset L) (i : L) :
    (W : Set L).PairwiseDisjoint (fun j ↦ wGraphPathFinset W i j) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (wGraphPathFinset W i j₁) (wGraphPathFinset W i j₂)
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  exact hne ((mem_wGraphPathFinset.mp hg₁).2.symm.trans (mem_wGraphPathFinset.mp hg₂).2)

/-- For every state `i : L`, the path sets `wGraphPathFinset W i j` (`j ∈ W`) partition
`wGraphFinset W`. -/
lemma biUnion_wGraphPathFinset (W : Finset L) (i : L) :
    W.biUnion (fun j ↦ wGraphPathFinset W i j) = wGraphFinset W := by
  ext g
  simp only [mem_biUnion, mem_wGraphPathFinset, mem_wGraphFinset]
  exact ⟨fun ⟨_, _, hg, _⟩ ↦ hg, fun hg ↦ ⟨wGraphSink g i, hg.wGraphSink_mem i, hg, rfl⟩⟩

end WGraphFintype

/-! ### Multiplicative Weights, Additive Costs, and Minimal Costs -/

section WeightAndCost

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Multiplicative weight of a functional graph `g` relative to sink set `W` and matrix `P`:
the product of `P i (g i)` over all non-sink vertices `i ∈ Wᶜ`. -/
def wGraphWeight {R : Type*} [CommMonoid R] (P : Matrix L L R) (W : Finset L) (g : L → L) : R :=
  ∏ i ∈ Wᶜ, P i (g i)

lemma wGraphWeight_def {R : Type*} [CommMonoid R] (P : Matrix L L R) (W : Finset L) (g : L → L) :
    wGraphWeight P W g = ∏ i ∈ Wᶜ, P i (g i) := by rfl

lemma wGraphWeight_nonneg (P : Matrix L L ℝ) (hP : ∀ i j, 0 ≤ P i j) (W : Finset L) (g : L → L) :
    0 ≤ wGraphWeight P W g :=
  Finset.prod_nonneg fun i _ ↦ hP i (g i)

lemma wGraphWeight_pos (P : Matrix L L ℝ) {W : Finset L} {g : L → L}
    (hP : ∀ i ∈ Wᶜ, 0 < P i (g i)) : 0 < wGraphWeight P W g :=
  Finset.prod_pos hP

lemma wGraphWeight_congr_on_compl {R : Type*} [CommMonoid R] (P : Matrix L L R) (W : Finset L)
    {g₁ g₂ : L → L} (h : ∀ i ∉ W, g₁ i = g₂ i) :
    wGraphWeight P W g₁ = wGraphWeight P W g₂ :=
  Finset.prod_congr rfl fun i hi ↦ by rw [h i (mem_compl.mp hi)]

/-- Additive edge cost of a functional graph `g` relative to sink set `W` and edge cost `V`:
the sum of `V i (g i)` over all non-sink vertices `i ∈ Wᶜ`. -/
def wGraphCost {M : Type*} [AddCommMonoid M] (V : L → L → M) (W : Finset L) (g : L → L) : M :=
  ∑ i ∈ Wᶜ, V i (g i)

lemma wGraphCost_def {M : Type*} [AddCommMonoid M] (V : L → L → M) (W : Finset L) (g : L → L) :
    wGraphCost V W g = ∑ i ∈ Wᶜ, V i (g i) := by rfl

lemma wGraphCost_nonneg (V : L → L → ℝ) (hV : ∀ i j, 0 ≤ V i j) (W : Finset L) (g : L → L) :
    0 ≤ wGraphCost V W g :=
  Finset.sum_nonneg fun i _ ↦ hV i (g i)

lemma wGraphCost_congr_on_compl {M : Type*} [AddCommMonoid M] (V : L → L → M) (W : Finset L)
    {g₁ g₂ : L → L} (h : ∀ i ∉ W, g₁ i = g₂ i) :
    wGraphCost V W g₁ = wGraphCost V W g₂ :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (mem_compl.mp hi)]

private lemma exists_finset_image_eq_sInf {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) : ∃ x ∈ s, f x = sInf (f '' (s : Set α)) := by
  classical
  have himg : (s.image f).Nonempty := hs.image f
  let m := (s.image f).min' himg
  have hm_mem : m ∈ s.image f := Finset.min'_mem _ himg
  have hm_least : IsLeast (f '' (s : Set α)) m := by
    refine ⟨by simpa using hm_mem, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hx)
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm_mem
  exact ⟨x, hx, hfx.trans hm_least.csInf_eq.symm⟩

/-- Minimal additive edge cost over all `$W$-graphs` in `wGraphFinset W`. -/
noncomputable def minWGraphCost (V : L → L → ℝ) (W : Finset L) : ℝ :=
  sInf (wGraphCost V W '' (wGraphFinset W : Set (L → L)))

lemma minWGraphCost_def (V : L → L → ℝ) (W : Finset L) :
    minWGraphCost V W = sInf (wGraphCost V W '' (wGraphFinset W : Set (L → L))) := by rfl

lemma minWGraphCost_le (V : L → L → ℝ) {W : Finset L} {g : L → L} (hg : g ∈ wGraphFinset W) :
    minWGraphCost V W ≤ wGraphCost V W g :=
  csInf_le ((wGraphFinset W).finite_toSet.image (wGraphCost V W)).bddBelow ⟨g, hg, rfl⟩

lemma exists_wGraphCost_eq_minWGraphCost (V : L → L → ℝ) {W : Finset L}
    (hW : (wGraphFinset W).Nonempty) :
    ∃ g ∈ wGraphFinset W, wGraphCost V W g = minWGraphCost V W :=
  exists_finset_image_eq_sInf (wGraphFinset W) (wGraphCost V W) hW

lemma le_minWGraphCost_iff (V : L → L → ℝ) {W : Finset L} (hW : (wGraphFinset W).Nonempty)
    {c : ℝ} : c ≤ minWGraphCost V W ↔ ∀ g ∈ wGraphFinset W, c ≤ wGraphCost V W g := by
  refine ⟨fun hc g hg ↦ le_trans hc (minWGraphCost_le V hg), fun h ↦ ?_⟩
  obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minWGraphCost V hW
  exact hEq ▸ h g hg

lemma minWGraphCost_le_iff (V : L → L → ℝ) {W : Finset L} (hW : (wGraphFinset W).Nonempty)
    {c : ℝ} : minWGraphCost V W ≤ c ↔ ∃ g ∈ wGraphFinset W, wGraphCost V W g ≤ c := by
  refine ⟨fun hc ↦ ?_, fun ⟨g, hg, hgc⟩ ↦ le_trans (minWGraphCost_le V hg) hgc⟩
  obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minWGraphCost V hW
  exact ⟨g, hg, hEq.le.trans hc⟩

/-- Minimal additive edge cost over all `$W$-graphs` sending `i` to `j`. -/
noncomputable def minWGraphPathCost (V : L → L → ℝ) (W : Finset L) (i j : L) : ℝ :=
  sInf (wGraphCost V W '' (wGraphPathFinset W i j : Set (L → L)))

lemma minWGraphPathCost_def (V : L → L → ℝ) (W : Finset L) (i j : L) :
    minWGraphPathCost V W i j =
      sInf (wGraphCost V W '' (wGraphPathFinset W i j : Set (L → L))) := by rfl

lemma minWGraphPathCost_le (V : L → L → ℝ) {W : Finset L} {i j : L} {g : L → L}
    (hg : g ∈ wGraphPathFinset W i j) :
    minWGraphPathCost V W i j ≤ wGraphCost V W g :=
  csInf_le ((wGraphPathFinset W i j).finite_toSet.image (wGraphCost V W)).bddBelow ⟨g, hg, rfl⟩

lemma exists_wGraphCost_eq_minWGraphPathCost (V : L → L → ℝ) {W : Finset L} {i j : L}
    (hne : (wGraphPathFinset W i j).Nonempty) :
    ∃ g ∈ wGraphPathFinset W i j, wGraphCost V W g = minWGraphPathCost V W i j :=
  exists_finset_image_eq_sInf (wGraphPathFinset W i j) (wGraphCost V W) hne

lemma minWGraphCost_le_minWGraphPathCost (V : L → L → ℝ) {W : Finset L} {i j : L}
    (hne : (wGraphPathFinset W i j).Nonempty) :
    minWGraphCost V W ≤ minWGraphPathCost V W i j := by
  obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minWGraphPathCost V hne
  exact hEq ▸ minWGraphCost_le V (wGraphPathFinset_subset W i j hg)

lemma minWGraphPathCost_self_of_mem (V : L → L → ℝ) {W : Finset L} {i : L} (hi : i ∈ W) :
    minWGraphPathCost V W i i = minWGraphCost V W := by
  rw [minWGraphPathCost, wGraphPathFinset_self_of_mem hi, minWGraphCost]

end WeightAndCost

/-! ### Directed Out-Degree Laplacian and the Directed Matrix-Tree Theorem -/

section DirectedMatrixTree

variable {L : Type*} [Fintype L] [DecidableEq L] {R : Type*} [CommRing R]

/-- The directed out-degree Laplacian of a weight matrix `A : Matrix L L R`: diagonal entry `(i, i)`
is the total off-diagonal outgoing weight `∑ k ∈ univ.erase i, A i k`, and off-diagonal entry
`(i, j)` (`i ≠ j`) is `-A i j`. -/
def directedLaplacian (A : Matrix L L R) : Matrix L L R :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j

lemma directedLaplacian_def (A : Matrix L L R) :
    directedLaplacian A =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j := by rfl

@[simp, grind =]
lemma directedLaplacian_apply_same (A : Matrix L L R) (i : L) :
    directedLaplacian A i i = ∑ k ∈ Finset.univ.erase i, A i k := by
  simp [directedLaplacian]

@[simp, grind =]
lemma directedLaplacian_apply_ne (A : Matrix L L R) {i j : L} (hij : i ≠ j) :
    directedLaplacian A i j = -A i j := by
  simp [directedLaplacian, hij]

/-- For a matrix `P` whose rows outside `W` sum to `1`, the restriction of `directedLaplacian P`
to `{i // i ∉ W}` coincides with `1 - P.submatrix Subtype.val Subtype.val`. -/
lemma directedLaplacian_submatrix_eq_one_sub (P : Matrix L L R) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1) :
    (directedLaplacian P).submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val =
      (1 : Matrix {i : L // i ∉ W} {i : L // i ∉ W} R) -
        P.submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [submatrix_apply, directedLaplacian_apply_same, Matrix.sub_apply, Matrix.one_apply_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ P u.val k) (Finset.mem_univ u.val)
    rw [hrow u.val u.property] at hsplit
    exact eq_sub_of_add_eq' hsplit
  · have hne : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    simp [submatrix_apply, directedLaplacian_apply_ne P hne, Matrix.sub_apply, one_apply_ne huv]

private def looplessFuncFinset (W : Finset L) : Finset (L → L) :=
  Finset.univ.filter fun g ↦ (∀ i ∈ W, g i = i) ∧ (∀ i ∉ W, g i ≠ i)

private lemma mem_looplessFuncFinset {W : Finset L} {g : L → L} :
    g ∈ looplessFuncFinset W ↔ (∀ i ∈ W, g i = i) ∧ (∀ i ∉ W, g i ≠ i) := by
  simp [looplessFuncFinset]

private lemma wGraphFinset_subset_looplessFuncFinset (W : Finset L) :
    wGraphFinset W ⊆ looplessFuncFinset W := fun _ hg ↦
  let hg' := mem_wGraphFinset.mp hg
  mem_looplessFuncFinset.mpr ⟨hg'.1, fun _ hi ↦ hg'.apply_ne_self hi⟩

private def IsPermCompat (W : Finset L) (g : L → L) (σ : Equiv.Perm {i : L // i ∉ W}) : Prop :=
  ∀ u : {i : L // i ∉ W}, σ u = u ∨ (σ u).val = g u.val

private instance instDecidableIsPermCompat (W : Finset L) (g : L → L) :
    DecidablePred (IsPermCompat W g) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _u, _))

private lemma det_directedLaplacian_submatrix_expand (A : Matrix L L R) (W : Finset L) :
    ((directedLaplacian A).submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val).det =
      ∑ g ∈ looplessFuncFinset W,
        (∑ σ ∈ Finset.univ.filter (IsPermCompat W g),
          ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card) *
        wGraphWeight A W g := by
  let U := {i : L // i ∉ W}
  let M : Matrix U U R := (directedLaplacian A).submatrix Subtype.val Subtype.val
  have hdet : M.det = ∑ σ : Equiv.Perm U, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ u : U, M u (σ u) := by
    rw [← det_transpose, det_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [transpose_apply]
  rw [hdet]
  have hterm : ∀ σ : Equiv.Perm U,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ u : U, M u (σ u) =
        ∑ g ∈ (looplessFuncFinset W).filter (fun g ↦ IsPermCompat W g σ),
          ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card * wGraphWeight A W g := by
    intro σ
    let S : U → Finset L := fun u ↦ if σ u = u then Finset.univ.erase u.val else {(σ u).val}
    have hprod_entry : ∏ u : U, M u (σ u) =
        (-1 : R) ^ σ.support.card * ∏ u : U, ∑ k ∈ S u, A u.val k := by
      have hfactor : ∀ u : U,
          M u (σ u) = (if σ u = u then (1 : R) else -1) * ∑ k ∈ S u, A u.val k := fun u ↦ by
        by_cases hfix : σ u = u
        · simp [M, S, hfix]
        · have hne : u.val ≠ (σ u).val := fun h ↦ hfix (Subtype.ext h.symm)
          simp [M, S, hfix, directedLaplacian_apply_ne A hne]
      rw [Finset.prod_congr rfl fun u _ ↦ hfactor u, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U ↦ σ u ≠ u)]
      have h1 : ∏ x ∈ Finset.univ.filter (fun u : U ↦ σ u ≠ u),
          (if σ x = x then (1 : R) else -1) = (-1 : R) ^ σ.support.card := by
        have hfilt : Finset.univ.filter (fun u : U ↦ σ u ≠ u) = σ.support := by
          ext u; simp [Equiv.Perm.mem_support]
        rw [hfilt]
        calc ∏ x ∈ σ.support, (if σ x = x then (1 : R) else -1)
            = ∏ _x ∈ σ.support, (-1 : R) :=
              Finset.prod_congr rfl fun x hx ↦ by simp [Equiv.Perm.mem_support.mp hx]
          _ = (-1 : R) ^ σ.support.card := Finset.prod_const (-1 : R)
      have h2 : ∏ x ∈ Finset.univ.filter (fun u : U ↦ ¬ σ u ≠ u),
          (if σ x = x then (1 : R) else -1) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by
          simp only [mem_filter, mem_univ, true_and, not_not] at hx; simp [hx]
      rw [h1, h2, mul_one]
    rw [hprod_entry, ← mul_assoc, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun f _ ↦ fun i ↦ if hi : i ∈ W then i else f ⟨i, hi⟩) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      rw [mem_filter, mem_looplessFuncFinset]
      refine ⟨⟨fun i hi ↦ by simp [hi], fun i hi ↦ ?_⟩, fun u ↦ ?_⟩
      · simp only [hi, ↓reduceDIte]
        have hfu := hf ⟨i, hi⟩; dsimp [S] at hfu
        split_ifs at hfu with hfix
        · exact (mem_erase.mp hfu).1
        · rw [mem_singleton.mp hfu]; exact fun h ↦ hfix (Subtype.ext h)
      · simp only [u.property, ↓reduceDIte]
        have hfu := hf u; dsimp [S] at hfu
        by_cases hfix : σ u = u
        · exact Or.inl hfix
        · simp only [hfix, ↓reduceIte, mem_singleton] at hfu; exact Or.inr hfu.symm
    · intro f₁ _ f₂ _ heq
      funext u; simpa [u.property] using congr_fun heq u.val
    · intro g hg
      rw [mem_filter, mem_looplessFuncFinset] at hg
      refine ⟨fun u ↦ g u.val, Fintype.mem_piFinset.mpr fun u ↦ ?_, funext fun i ↦ ?_⟩
      · dsimp [S]
        split_ifs with hfix
        · exact mem_erase.mpr ⟨hg.1.2 u.val u.property, mem_univ _⟩
        · rw [mem_singleton]; exact ((hg.2 u).resolve_left hfix).symm
      · by_cases hi : i ∈ W
        · simp [hi, hg.1.1 i hi]
        · simp [hi]
    · intro f _
      congr 1; rw [wGraphWeight]
      refine Finset.prod_bij (fun u _ ↦ u.val) (fun u _ ↦ mem_compl.mpr u.property)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, mem_compl.mp hi⟩, mem_univ _, rfl⟩)
        (fun u _ ↦ by simp [u.property])
  simp_rw [hterm]
  trans ∑ g ∈ looplessFuncFinset W,
      ∑ σ ∈ Finset.univ.filter (IsPermCompat W g),
        ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card * wGraphWeight A W g
  · simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_mul]

omit [Fintype L] [DecidableEq L] in
private lemma compat_perm_eq_one_of_isWGraph [Finite L] {W : Finset L} {g : L → L}
    (hg : IsWGraph W g) {σ : Equiv.Perm {i : L // i ∉ W}} (hσ : IsPermCompat W g σ) : σ = 1 := by
  ext u
  by_contra hne
  have hne' : σ u ≠ u := fun h ↦ hne (congr_arg Subtype.val h)
  have hiter : ∀ k : ℕ, ((σ ^ k) u).val = g^[k] u.val := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      have hne_k : σ ((σ ^ k) u) ≠ (σ ^ k) u := fun hfix ↦ hne' ((σ ^ k).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]))
      exact (hσ ((σ ^ k) u)).resolve_left hne_k
  have hcyc : g^[orderOf σ] u.val = u.val := by
    rw [← hiter (orderOf σ), pow_orderOf_eq_one, Equiv.Perm.one_apply]
  exact hg.iterate_ne_self_of_pos u.property (orderOf_pos σ) hcyc

private lemma exists_cycle_perm_of_not_isWGraph (W : Finset L) {g : L → L}
    (hg : g ∈ looplessFuncFinset W) (hnot : ¬ IsWGraph W g) :
    ∃ c₀ : Equiv.Perm {i : L // i ∉ W}, c₀.IsCycle ∧
      ∀ u ∈ c₀.support, (c₀ u).val = g u.val := by
  let U := {i : L // i ∉ W}
  have ⟨hfixW, hneSelf⟩ := mem_looplessFuncFinset.mp hg
  have ⟨i₀, hi₀⟩ : ∃ i₀ : L, ∀ n : ℕ, g^[n] i₀ ∉ W := by
    by_contra hall; push Not at hall; exact hnot ⟨hfixW, hall⟩
  have hinj : ¬ Function.Injective (fun k : Fin (Fintype.card L + 1) ↦ g^[k.val] i₀) := by
    intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
  rw [Function.Injective] at hinj; push Not at hinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
  have hper : ∃ x₀ : L, (∀ n, g^[n] x₀ ∉ W) ∧ ∃ p : ℕ, 0 < p ∧ g^[p] x₀ = x₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · exact ⟨g^[a.val] i₀, fun n ↦ by rw [← Function.iterate_add_apply]; exact hi₀ _,
        b.val - a.val, Nat.sub_pos_of_lt hlt, by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hab_eq]⟩
    · exact ⟨g^[b.val] i₀, fun n ↦ by rw [← Function.iterate_add_apply]; exact hi₀ _,
        a.val - b.val, Nat.sub_pos_of_lt hgt, by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hab_eq]⟩
  obtain ⟨x₀, hx₀_out, hper_ex⟩ := hper
  let p := Nat.find hper_ex
  have hp_pos : 0 < p := (Nat.find_spec hper_ex).1
  have hp_eq : g^[p] x₀ = x₀ := (Nat.find_spec hper_ex).2
  let cycPt : ℕ → U := fun k ↦ ⟨g^[k] x₀, hx₀_out k⟩
  have hcyc_per : ∀ k, cycPt (k + p) = cycPt k := fun k ↦
    Subtype.ext (by dsimp [cycPt]; rw [Function.iterate_add_apply, hp_eq])
  have hcyc_mod : ∀ k, cycPt (k % p) = cycPt k := fun k ↦ by
    have hstep : ∀ q r, cycPt (r + q * p) = cycPt r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, hcyc_per, ih]
    conv_rhs => rw [← Nat.div_add_mod k p, add_comm, mul_comm, hstep (k / p) (k % p)]
  let K : Finset U := (Finset.range p).image cycPt
  have hK_mem : ∀ u : U, u ∈ K ↔ ∃ k < p, cycPt k = u := fun u ↦ by simp [K]
  have hK_out : ∀ u ∈ K, g u.val ∉ W := fun u hu ↦ by
    obtain ⟨k, _, rfl⟩ := (hK_mem u).mp hu
    rw [show g (cycPt k).val = g^[k + 1] x₀ from (Function.iterate_succ_apply' g k x₀).symm]
    exact hx₀_out (k + 1)
  let cFun : U → U := fun u ↦ if hu : u ∈ K then ⟨g u.val, hK_out u hu⟩ else u
  have hcFun_cyc : ∀ k, cFun (cycPt k) = cycPt (k + 1) := fun k ↦ by
    have hmem : cycPt k ∈ K := (hK_mem _).mpr ⟨k % p, Nat.mod_lt _ hp_pos, hcyc_mod k⟩
    simp only [cFun, hmem, ↓reduceDIte]
    exact Subtype.ext (Function.iterate_succ_apply' g k x₀).symm
  have hcFun_iter_cyc : ∀ n k, cFun^[n] (cycPt k) = cycPt (k + n) := fun n ↦ by
    induction n with
    | zero => intro k; simp
    | succ n ih => intro k; rw [Function.iterate_succ_apply', ih k, hcFun_cyc, add_assoc]
  have hcFun_pow_p : ∀ u, cFun^[p] u = u := fun u ↦ by
    by_cases hu : u ∈ K
    · obtain ⟨k, _, rfl⟩ := (hK_mem u).mp hu; rw [hcFun_iter_cyc, hcyc_per]
    · have hfix : ∀ n, cFun^[n] u = u := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [cFun, hu]
      exact hfix p
  have hp_succ : (p - 1).succ = p := Nat.sub_add_cancel hp_pos
  let c₀ : Equiv.Perm U :=
    { toFun := cFun
      invFun := cFun^[p - 1]
      left_inv := fun u ↦ by
        have h := Function.iterate_succ_apply cFun (p - 1) u
        rw [hp_succ] at h; exact h.symm.trans (hcFun_pow_p u)
      right_inv := fun u ↦ by
        have h := Function.iterate_succ_apply' cFun (p - 1) u
        rw [hp_succ] at h; exact h.symm.trans (hcFun_pow_p u) }
  have hc₀_val : ∀ u ∈ K, (c₀ u).val = g u.val := fun u hu ↦ by
    change (cFun u).val = g u.val; simp [cFun, hu]
  have hc₀_support : c₀.support = K := by
    ext u; rw [Equiv.Perm.mem_support]
    refine ⟨fun hne ↦ by by_contra hu; exact hne (by change cFun u = u; simp [cFun, hu]),
      fun hu heq ↦ hneSelf u.val u.property (heq ▸ hc₀_val u hu).symm⟩
  refine ⟨c₀, ⟨cycPt 0, ?_, fun y hy ↦ ?_⟩, fun u hu ↦ hc₀_val u (hc₀_support ▸ hu)⟩
  · rw [← Equiv.Perm.mem_support, hc₀_support]; exact (hK_mem _).mpr ⟨0, hp_pos, rfl⟩
  · rw [← Equiv.Perm.mem_support, hc₀_support] at hy
    obtain ⟨k, _, rfl⟩ := (hK_mem y).mp hy
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    change cFun^[k] (cycPt 0) = cycPt k
    simpa using hcFun_iter_cyc k 0

private lemma sum_compat_perm_eq_zero_of_not_isWGraph (W : Finset L) {g : L → L}
    (hg : g ∈ looplessFuncFinset W) (hnot : ¬ IsWGraph W g) :
    ∑ σ ∈ Finset.univ.filter (IsPermCompat W g),
      ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card = 0 := by
  let U := {i : L // i ∉ W}
  obtain ⟨c₀, hc₀_cyc, hc₀_val⟩ := exists_cycle_perm_of_not_isWGraph W hg hnot
  let K := c₀.support
  have hc₀_notK : ∀ u ∉ K, c₀ u = u := fun u hu ↦ by simpa [K, Equiv.Perm.mem_support] using hu
  have hc₀_mem_iff : ∀ u, c₀ u ∈ K ↔ u ∈ K := fun u ↦ by simp [K, Equiv.Perm.mem_support]
  have hc₀_inv_apply : ∀ u, c₀⁻¹ (c₀ u) = u := fun u ↦ by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hc₀_apply_inv : ∀ u, c₀ (c₀⁻¹ u) = u := fun u ↦ by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hsign_c₀ : ((Equiv.Perm.sign c₀ : ℤ) : R) * (-1 : R) ^ c₀.support.card = -1 := by
    rw [hc₀_cyc.sign]; push_cast; rw [neg_mul, ← mul_pow]; simp
  have hcompat_dichotomy : ∀ σ : Equiv.Perm U, IsPermCompat W g σ →
      (∀ u ∈ K, σ u = u) ∨ (∀ u ∈ K, σ u = c₀ u) := by
    intro σ hσ
    by_cases hall : ∀ u ∈ K, σ u = u
    · exact Or.inl hall
    · right; push Not at hall
      obtain ⟨u₁, hu₁K, hne₁⟩ := hall
      have hstep : ∀ u ∈ K, σ u = c₀ u → σ (c₀ u) = c₀ (c₀ u) := fun u hu heq ↦ by
        have hne : σ (c₀ u) ≠ c₀ u := fun hfix ↦
          (Equiv.Perm.mem_support.mp hu) (σ.injective (hfix.trans heq.symm))
        exact Subtype.ext ((hσ (c₀ u)).resolve_left hne |>.trans
          (hc₀_val _ ((hc₀_mem_iff u).mpr hu)).symm)
      have heq₁ : σ u₁ = c₀ u₁ :=
        Subtype.ext ((hσ u₁).resolve_left hne₁ |>.trans (hc₀_val u₁ hu₁K).symm)
      have hpow : ∀ n : ℕ, σ ((c₀ ^ n) u₁) = c₀ ((c₀ ^ n) u₁) := fun n ↦ by
        induction n with
        | zero => simpa using heq₁
        | succ n ih =>
          have hmem : (c₀ ^ n) u₁ ∈ K := Equiv.Perm.mem_support.mpr fun hfix ↦
            Equiv.Perm.mem_support.mp hu₁K ((c₀ ^ n).injective (by
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]))
          rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep _ hmem ih
      intro u hu
      obtain ⟨m, rfl⟩ := hc₀_cyc.sameCycle (Equiv.Perm.mem_support.mp hu₁K)
        (Equiv.Perm.mem_support.mp hu)
      have hord_pos : 0 < orderOf c₀ := orderOf_pos c₀
      have hmod_nn : 0 ≤ m % (orderOf c₀ : ℤ) :=
        Int.emod_nonneg m (Int.natCast_ne_zero.mpr hord_pos.ne')
      have hz : c₀ ^ (m % (orderOf c₀ : ℤ)).toNat = c₀ ^ m := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]
        conv_rhs => rw [← Int.mul_ediv_add_emod m (orderOf c₀ : ℤ), zpow_add, zpow_mul,
          zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
      rw [← hz]; exact hpow _
  obtain ⟨u₀, hu₀K⟩ := hc₀_cyc.nonempty_support
  let toggle : Equiv.Perm U → Equiv.Perm U := fun σ ↦ if σ u₀ = u₀ then c₀ * σ else c₀⁻¹ * σ
  have htoggle_mem : ∀ σ, IsPermCompat W g σ → IsPermCompat W g (toggle σ) := by
    intro σ hσ
    rcases hcompat_dichotomy σ hσ with hfix | hmov
    · rw [show toggle σ = c₀ * σ by simp [toggle, hfix u₀ hu₀K]]
      intro u
      by_cases hu : u ∈ K
      · right; rw [Equiv.Perm.mul_apply, hfix u hu, hc₀_val u hu]
      · have hσu : σ u ∉ K := fun hm ↦ hu ((σ.injective (hfix (σ u) hm).symm) ▸ hm)
        rw [Equiv.Perm.mul_apply, hc₀_notK (σ u) hσu]; exact hσ u
    · have hne0 : σ u₀ ≠ u₀ := by rw [hmov u₀ hu₀K]; exact Equiv.Perm.mem_support.mp hu₀K
      rw [show toggle σ = c₀⁻¹ * σ by simp [toggle, hne0]]
      intro u
      by_cases hu : u ∈ K
      · left; rw [Equiv.Perm.mul_apply, hmov u hu, hc₀_inv_apply]
      · have hσu : σ u ∉ K := fun hm ↦ by
          have hinvK : c₀⁻¹ (σ u) ∈ K :=
            (hc₀_mem_iff (c₀⁻¹ (σ u))).mp (by rw [hc₀_apply_inv]; exact hm)
          have hσeq : σ (c₀⁻¹ (σ u)) = σ u := by rw [hmov _ hinvK, hc₀_apply_inv]
          exact hu ((σ.injective hσeq) ▸ hinvK)
        have hinv_eq : c₀⁻¹ (σ u) = σ u :=
          c₀.injective (by rw [hc₀_apply_inv, hc₀_notK _ hσu])
        rw [Equiv.Perm.mul_apply, hinv_eq]; exact hσ u
  have htoggle_invol : ∀ σ, IsPermCompat W g σ → toggle (toggle σ) = σ := by
    intro σ hσ
    rcases hcompat_dichotomy σ hσ with hfix | hmov
    · have h1 : toggle σ = c₀ * σ := by simp [toggle, hfix u₀ hu₀K]
      have hne0 : (c₀ * σ) u₀ ≠ u₀ := by
        rw [Equiv.Perm.mul_apply, hfix u₀ hu₀K]; exact Equiv.Perm.mem_support.mp hu₀K
      rw [h1, show toggle (c₀ * σ) = c₀⁻¹ * (c₀ * σ) by simp only [toggle, hne0, ↓reduceIte],
        inv_mul_cancel_left]
    · have hne0 : σ u₀ ≠ u₀ := by rw [hmov u₀ hu₀K]; exact Equiv.Perm.mem_support.mp hu₀K
      have h1 : toggle σ = c₀⁻¹ * σ := by simp [toggle, hne0]
      have hfix0 : (c₀⁻¹ * σ) u₀ = u₀ := by rw [Equiv.Perm.mul_apply, hmov u₀ hu₀K, hc₀_inv_apply]
      rw [h1, show toggle (c₀⁻¹ * σ) = c₀ * (c₀⁻¹ * σ) by simp only [toggle, hfix0, ↓reduceIte],
        mul_inv_cancel_left]
  have htoggle_ne : ∀ σ, IsPermCompat W g σ → toggle σ ≠ σ := by
    intro σ hσ heq
    rcases hcompat_dichotomy σ hσ with hfix | hmov
    · rw [show toggle σ = c₀ * σ by simp [toggle, hfix u₀ hu₀K]] at heq
      have h2 := congr_arg (fun τ : Equiv.Perm U ↦ τ u₀) heq
      rw [Equiv.Perm.mul_apply, hfix u₀ hu₀K] at h2
      exact Equiv.Perm.mem_support.mp hu₀K h2
    · have hne0 : σ u₀ ≠ u₀ := by rw [hmov u₀ hu₀K]; exact Equiv.Perm.mem_support.mp hu₀K
      rw [show toggle σ = c₀⁻¹ * σ by simp [toggle, hne0]] at heq
      have h2 := congr_arg (fun τ : Equiv.Perm U ↦ τ u₀) heq
      rw [Equiv.Perm.mul_apply, hmov u₀ hu₀K, hc₀_inv_apply] at h2
      exact hne0 (by rw [hmov u₀ hu₀K]; exact h2.symm)
  have hmul_neg : ∀ τ : Equiv.Perm U, (∀ u ∈ K, τ u = u) →
      ((Equiv.Perm.sign (c₀ * τ) : ℤ) : R) * (-1 : R) ^ (c₀ * τ).support.card =
        -(((Equiv.Perm.sign τ : ℤ) : R) * (-1 : R) ^ τ.support.card) := fun τ hfix ↦ by
    have hdisj : Equiv.Perm.Disjoint c₀ τ := fun u ↦
      if hu : u ∈ K then Or.inr (hfix u hu) else Or.inl (hc₀_notK u hu)
    rw [hdisj.support_mul, Finset.card_union_of_disjoint hdisj.disjoint_support, pow_add, map_mul]
    push_cast
    calc ((Equiv.Perm.sign c₀ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
            ((-1 : R) ^ c₀.support.card * (-1 : R) ^ τ.support.card)
        = (((Equiv.Perm.sign c₀ : ℤ) : R) * (-1 : R) ^ c₀.support.card) *
            (((Equiv.Perm.sign τ : ℤ) : R) * (-1 : R) ^ τ.support.card) := by ring
      _ = -(((Equiv.Perm.sign τ : ℤ) : R) * (-1 : R) ^ τ.support.card) := by
          rw [hsign_c₀, neg_one_mul]
  refine Finset.sum_involution (fun σ _ ↦ toggle σ) ?_
    (fun σ hσ _ ↦ htoggle_ne σ (mem_filter.mp hσ).2)
    (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ _, htoggle_mem σ (mem_filter.mp hσ).2⟩)
    (fun σ hσ ↦ htoggle_invol σ (mem_filter.mp hσ).2)
  intro σ hσ
  rcases hcompat_dichotomy σ (mem_filter.mp hσ).2 with hfix | hmov
  · rw [show toggle σ = c₀ * σ by simp [toggle, hfix u₀ hu₀K], hmul_neg σ hfix, add_neg_cancel]
  · have hne0 : σ u₀ ≠ u₀ := by rw [hmov u₀ hu₀K]; exact Equiv.Perm.mem_support.mp hu₀K
    have hτ_eq : toggle σ = c₀⁻¹ * σ := by simp [toggle, hne0]
    have hτ_fix : ∀ u ∈ K, (toggle σ) u = u := fun u hu ↦ by
      rw [hτ_eq, Equiv.Perm.mul_apply, hmov u hu, hc₀_inv_apply]
    have hneg := hmul_neg (toggle σ) hτ_fix
    rw [show c₀ * toggle σ = σ by rw [hτ_eq, mul_inv_cancel_left]] at hneg
    rw [hneg, neg_add_cancel]

/-- **Directed Matrix-Tree Theorem**: over any commutative ring `R`, the determinant of the
principal submatrix of `directedLaplacian A` indexed by `{i : L // i ∉ W}` equals the sum of
`wGraphWeight A W g` over all `$W$-graphs` `g ∈ wGraphFinset W`. -/
theorem det_directedLaplacian_submatrix (A : Matrix L L R) (W : Finset L) :
    ((directedLaplacian A).submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val).det =
      ∑ g ∈ wGraphFinset W, wGraphWeight A W g := by
  rw [det_directedLaplacian_submatrix_expand,
    ← Finset.sum_subset (wGraphFinset_subset_looplessFuncFinset W)]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hfilt : Finset.univ.filter (IsPermCompat W g) = {1} := by
      ext σ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨compat_perm_eq_one_of_isWGraph (mem_wGraphFinset.mp hg),
        fun h ↦ h ▸ fun _ ↦ Or.inl rfl⟩
    rw [hfilt, Finset.sum_singleton]; simp
  · intro g hg hnot
    rw [sum_compat_perm_eq_zero_of_not_isWGraph W hg (by simpa [mem_wGraphFinset] using hnot),
      zero_mul]

/-- **Directed Matrix-Tree Theorem for stochastic matrices**: if every row of `P` outside `W`
sums to `1`, then `det (1 - P|_{Wᶜ}) = ∑ g ∈ wGraphFinset W, wGraphWeight P W g`. -/
theorem det_one_sub_submatrix_eq_sum_wGraphWeight (P : Matrix L L R) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1) :
    ((1 : Matrix {i : L // i ∉ W} {i : L // i ∉ W} R) -
        P.submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val).det =
      ∑ g ∈ wGraphFinset W, wGraphWeight P W g := by
  rw [← directedLaplacian_submatrix_eq_one_sub P W hrow, det_directedLaplacian_submatrix]

/-! ### Exact Adjugate Formula for the Directed Laplacian -/

private lemma adjugate_directedLaplacian_submatrix_self
    (A : Matrix L L R) (W : Finset L) (v : {i : L // i ∉ W}) :
    ((directedLaplacian A).submatrix
      (Subtype.val : {i : L // i ∉ W} → L) Subtype.val).adjugate v v =
      ∑ g ∈ wGraphFinset (insert v.val W), wGraphWeight A (insert v.val W) g := by
  let U := {i : L // i ∉ W}
  let U' := {i : L // i ∉ insert v.val W}
  let M : Matrix U U R := (directedLaplacian A).submatrix Subtype.val Subtype.val
  let M' : Matrix U' U' R := (directedLaplacian A).submatrix Subtype.val Subtype.val
  rw [← det_directedLaplacian_submatrix A (insert v.val W)]
  change M.adjugate v v = M'.det
  rw [adjugate_apply, ← det_transpose, det_apply', ← det_transpose M', det_apply']
  let e : U' ≃ {u : U // u ≠ v} :=
    { toFun := fun x ↦ ⟨⟨x.val, fun hx ↦ x.property (mem_insert_of_mem hx)⟩,
        fun h ↦ x.property (by rw [congr_arg Subtype.val h]; exact mem_insert_self _ _)⟩
      invFun := fun u ↦ ⟨u.val.val, fun h ↦
        (mem_insert.mp h).elim (fun heq ↦ u.property (Subtype.ext heq)) u.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfilt : ∑ σ : Equiv.Perm U,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ u : U, (M.updateRow v (Pi.single v 1))ᵀ (σ u) u =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ v = v),
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ u : U, (M.updateRow v (Pi.single v 1))ᵀ (σ u) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hfix : σ v = v
    · simp [hfix]
    · simp only [hfix, ↓reduceIte]
      have hzero : ∏ u : U, (M.updateRow v (Pi.single v 1))ᵀ (σ u) u = 0 := by
        refine Finset.prod_eq_zero (mem_univ v) ?_
        rw [transpose_apply, updateRow_self, Pi.single_eq_of_ne hfix]
      rw [hzero, mul_zero]
  rw [hfilt]
  refine (Finset.sum_bij (fun τ _ ↦ Equiv.Perm.extendDomain τ e) ?_ ?_ ?_ ?_).symm
  · intro τ _
    exact mem_filter.mpr
      ⟨mem_univ _, Equiv.Perm.extendDomain_apply_not_subtype τ e (not_not.mpr rfl)⟩
  · intro τ₁ _ τ₂ _ heq
    ext x
    have h1 := congr_arg (fun σ : Equiv.Perm U ↦ σ (e x).val) heq
    simp only [Equiv.Perm.extendDomain_apply_image] at h1
    exact congr_arg (fun u : U ↦ u.val) h1
  · intro σ hσ
    have hfix : σ v = v := (mem_filter.mp hσ).2
    have hpres : ∀ u : U, u ≠ v → σ u ≠ v := fun u hu h ↦ hu (σ.injective (h.trans hfix.symm))
    have hpres_inv : ∀ u : U, u ≠ v → σ⁻¹ u ≠ v := fun u hu h ↦ hu (by
      have := congr_arg σ h
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hfix] at this
      exact this)
    let τ : Equiv.Perm U' :=
      { toFun := fun x ↦ e.symm ⟨σ (e x).val, hpres _ (e x).property⟩
        invFun := fun x ↦ e.symm ⟨σ⁻¹ (e x).val, hpres_inv _ (e x).property⟩
        left_inv := fun x ↦ Subtype.ext (by
          change (σ⁻¹ (σ (e x).val)).val = x.val
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]; rfl)
        right_inv := fun x ↦ Subtype.ext (by
          change (σ (σ⁻¹ (e x).val)).val = x.val
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]; rfl) }
    refine ⟨τ, mem_univ _, ?_⟩
    ext u
    by_cases huv : u = v
    · subst huv
      rw [Equiv.Perm.extendDomain_apply_not_subtype τ e (not_not.mpr rfl), hfix]
    · change (Equiv.Perm.extendDomain τ e u).val = (σ u).val
      rw [Equiv.Perm.extendDomain_apply_subtype τ e huv]; rfl
  · intro τ _
    rw [Equiv.Perm.sign_extendDomain]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ v)]
    have hv_one : (M.updateRow v (Pi.single v 1))ᵀ (Equiv.Perm.extendDomain τ e v) v = 1 := by
      rw [Equiv.Perm.extendDomain_apply_not_subtype τ e (not_not.mpr rfl)]
      simp [transpose_apply, updateRow_self]
    rw [hv_one, one_mul]
    refine Finset.prod_bij (fun x _ ↦ (e x).val)
      (fun x _ ↦ mem_erase.mpr ⟨(e x).property, mem_univ _⟩)
      (fun x₁ _ x₂ _ h ↦ e.injective (Subtype.ext h))
      (fun u hu ↦ ⟨e.symm ⟨u, (mem_erase.mp hu).1⟩, mem_univ _, by simp [e]⟩) fun x _ ↦ ?_
    simp only [transpose_apply, Equiv.Perm.extendDomain_apply_image, updateRow_ne (e x).property]
    rfl

/-- **Exact Adjugate / Green's Function Formula**: for any weight matrix `A : Matrix L L R` over a
commutative ring `R`, sink set `W`, and non-sink states `u, v : {i : L // i ∉ W}`, the `(u, v)`
entry of the adjugate of `(directedLaplacian A)|_{Wᶜ}` equals the total weight of all
`(insert v W)`-graphs whose path from `u` terminates at `v`. -/
theorem adjugate_directedLaplacian_submatrix
    (A : Matrix L L R) (W : Finset L) (u v : {i : L // i ∉ W}) :
    ((directedLaplacian A).submatrix
      (Subtype.val : {i : L // i ∉ W} → L) Subtype.val).adjugate u v =
      ∑ g ∈ wGraphPathFinset (insert v.val W) u.val v.val,
        wGraphWeight A (insert v.val W) g := by
  by_cases huv : u = v
  · subst huv
    rw [wGraphPathFinset_self_of_mem (mem_insert_self u.val W)]
    exact adjugate_directedLaplacian_submatrix_self A W u
  · have huv_val : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    let U := {i : L // i ∉ W}
    let M : Matrix U U R := (directedLaplacian A).submatrix Subtype.val Subtype.val
    let A₁ : Matrix L L R :=
      Matrix.of fun i j ↦ A i j + if i = v.val ∧ j = u.val then 1 else 0
    let M₁ : Matrix U U R := (directedLaplacian A₁).submatrix Subtype.val Subtype.val
    have hM₁_eq : M₁ = M.updateRow v (M v + (Pi.single v 1 - Pi.single u 1)) := by
      ext r c
      by_cases hrv : r = v
      · subst hrv
        rw [updateRow_self, Pi.add_apply, Pi.sub_apply]
        by_cases hcr : c = r
        · subst hcr
          simp only [M₁, M, submatrix_apply, directedLaplacian_apply_same, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm huv), sub_zero]
          have hA₁ : ∀ k ∈ Finset.univ.erase c.val,
              A₁ c.val k = A c.val k + if k = u.val then 1 else 0 := fun k _ ↦ by simp [A₁]
          rw [Finset.sum_congr rfl hA₁, Finset.sum_add_distrib]
          simp [mem_erase.mpr ⟨huv_val, mem_univ u.val⟩]
        · by_cases hcu : c = u
          · subst hcu
            simp only [M₁, M, A₁, submatrix_apply, directedLaplacian_apply_ne _ (Ne.symm huv_val),
              of_apply, and_self, ↓reduceIte, Pi.single_eq_of_ne huv, Pi.single_eq_same, zero_sub]
            ring
          · have hrc_val : r.val ≠ c.val := fun h ↦ hcr (Subtype.ext h.symm)
            have hcu_val : c.val ≠ u.val := fun h ↦ hcu (Subtype.ext h)
            simp [M₁, M, A₁, submatrix_apply, directedLaplacian_apply_ne _ hrc_val,
              Pi.single_eq_of_ne hcr, Pi.single_eq_of_ne hcu, hcu_val]
      · have hrv_val : r.val ≠ v.val := fun h ↦ hrv (Subtype.ext h)
        rw [updateRow_ne hrv]
        by_cases hrc : r = c
        · subst hrc
          simp only [M₁, M, submatrix_apply, directedLaplacian_apply_same]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [A₁, hrv_val]
        · have hrc_val : r.val ≠ c.val := fun h ↦ hrc (Subtype.ext h)
          simp [M₁, M, A₁, submatrix_apply, directedLaplacian_apply_ne _ hrc_val, hrv_val]
    have hdet_diff : M₁.det - M.det = M.adjugate v v - M.adjugate u v := by
      have h1 : M₁.det = M.det + (M.updateRow v (Pi.single v 1 - Pi.single u 1)).det := by
        rw [hM₁_eq, det_updateRow_add, updateRow_eq_self]
      have h2 : (M.updateRow v (Pi.single v 1 - Pi.single u 1)).det =
          M.adjugate v v - M.adjugate u v := by
        rw [sub_eq_add_neg, det_updateRow_add, ← neg_one_smul R (Pi.single u 1),
          det_updateRow_smul, ← adjugate_apply, ← adjugate_apply]
        ring
      rw [h1, h2]; ring
    have hgraph_diff : M₁.det - M.det =
        ∑ g' ∈ (wGraphFinset (insert v.val W)).filter (fun g' ↦ wGraphSink g' u.val ≠ v.val),
          wGraphWeight A (insert v.val W) g' := by
      rw [det_directedLaplacian_submatrix A₁ W, det_directedLaplacian_submatrix A W,
        ← Finset.sum_sub_distrib]
      have hcomp_eq : (insert v.val W)ᶜ = Wᶜ.erase v.val := by
        ext x; simp [mem_compl, mem_erase]
      have hterm_diff : ∀ g ∈ wGraphFinset W,
          wGraphWeight A₁ W g - wGraphWeight A W g =
            if g v.val = u.val then wGraphWeight A (insert v.val W) (Function.update g v.val v.val)
            else 0 := fun g _ ↦ by
        have hrest : ∏ i ∈ Wᶜ.erase v.val, A₁ i (g i) =
            wGraphWeight A (insert v.val W) (Function.update g v.val v.val) := by
          rw [wGraphWeight, hcomp_eq]
          exact Finset.prod_congr rfl fun i hi ↦ by
            have hiv := (mem_erase.mp hi).1; simp [A₁, hiv]
        have hrest_A : ∏ i ∈ Wᶜ.erase v.val, A i (g i) =
            wGraphWeight A (insert v.val W) (Function.update g v.val v.val) := by
          rw [wGraphWeight, hcomp_eq]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
        rw [wGraphWeight, wGraphWeight, ← Finset.mul_prod_erase Wᶜ _ (mem_compl.mpr v.property),
          ← Finset.mul_prod_erase Wᶜ _ (mem_compl.mpr v.property), hrest, hrest_A, ← sub_mul]
        by_cases hgu : g v.val = u.val <;> simp [A₁, hgu]
      rw [Finset.sum_congr rfl hterm_diff, ← Finset.sum_filter]
      refine Finset.sum_bij (fun g _ ↦ Function.update g v.val v.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro g hg
        have ⟨hgW, hgv⟩ := mem_filter.mp hg
        have hg_is := mem_wGraphFinset.mp hgW
        rw [mem_filter, mem_wGraphFinset]
        refine ⟨hg_is.update_self_insert v.val, fun hsink ↦ ?_⟩
        obtain ⟨n, hn⟩ := ((hg_is.update_self_insert v.val).exists_iterate_eq_iff_wGraphSink_eq
          u.val (mem_insert_self v.val W)).mpr hsink
        have hex : ∃ m, (Function.update g v.val v.val)^[m] u.val = v.val := ⟨n, hn⟩
        let m := Nat.find hex
        have hagree : ∀ k ≤ m, (Function.update g v.val v.val)^[k] u.val = g^[k] u.val := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk),
              Function.iterate_succ_apply']
            have hnev : g^[k] u.val ≠ v.val :=
              (ih (Nat.le_of_succ_le hk)) ▸ Nat.find_min hex (Nat.lt_of_succ_le hk)
            rw [Function.update_of_ne hnev]
        have hcyc : g^[m + 1] v.val = v.val := by
          rw [Function.iterate_succ_apply, hgv, ← hagree m le_rfl, Nat.find_spec hex]
        exact hg_is.iterate_ne_self_of_pos v.property (Nat.succ_pos m) hcyc
      · intro g₁ hg₁ g₂ hg₂ heq
        funext i
        by_cases hiv : i = v.val
        · subst hiv; rw [(mem_filter.mp hg₁).2, (mem_filter.mp hg₂).2]
        · simpa [Function.update_of_ne hiv] using congr_fun heq i
      · intro g' hg'
        have ⟨hg'W, hsink⟩ := mem_filter.mp hg'
        have hg'_is := mem_wGraphFinset.mp hg'W
        refine ⟨Function.update g' v.val u.val,
          mem_filter.mpr ⟨mem_wGraphFinset.mpr (hg'_is.update_of_sink_ne v.property hsink),
            Function.update_self ..⟩, funext fun i ↦ ?_⟩
        by_cases hiv : i = v.val
        · subst hiv; simp [hg'_is.apply_eq_of_mem (mem_insert_self v.val W)]
        · simp [Function.update_of_ne hiv]
    have hsplit := Finset.sum_filter_add_sum_filter_not (wGraphFinset (insert v.val W))
      (fun g' ↦ wGraphSink g' u.val = v.val) (fun g' ↦ wGraphWeight A (insert v.val W) g')
    rw [← adjugate_directedLaplacian_submatrix_self A W v, ← wGraphPathFinset_def,
      ← hgraph_diff, hdet_diff] at hsplit
    have hbal : M.adjugate v v =
        (∑ g ∈ wGraphPathFinset (insert v.val W) u.val v.val, wGraphWeight A (insert v.val W) g) +
        (M.adjugate v v - M.adjugate u v) := hsplit.symm
    change M.adjugate u v = _
    calc M.adjugate u v
        = M.adjugate v v - (M.adjugate v v - M.adjugate u v) := by ring
      _ = ∑ g ∈ wGraphPathFinset (insert v.val W) u.val v.val,
            wGraphWeight A (insert v.val W) g := by
          nth_rw 1 [hbal]; ring

end DirectedMatrixTree

/-! ### Exact Hitting Probabilities, Green's Function, and Expected Hitting Time -/

section ExactHitting

variable {L : Type*} [Fintype L] [DecidableEq L] {K : Type*} [Field K]

/-- Exact Freidlin--Wentzell hitting probability ratio: the weight of `$W$-graphs` sending `i` to
`j₀` divided by the total weight of all `$W$-graphs`. -/
def wGraphHittingProb (P : Matrix L L K) (W : Finset L) (i j₀ : L) : K :=
  (∑ g ∈ wGraphPathFinset W i j₀, wGraphWeight P W g) /
    (∑ g ∈ wGraphFinset W, wGraphWeight P W g)

lemma wGraphHittingProb_def (P : Matrix L L K) (W : Finset L) (i j₀ : L) :
    wGraphHittingProb P W i j₀ =
      (∑ g ∈ wGraphPathFinset W i j₀, wGraphWeight P W g) /
        (∑ g ∈ wGraphFinset W, wGraphWeight P W g) := by rfl

lemma wGraphHittingProb_mem (P : Matrix L L K) (W : Finset L) {i : L} (hi : i ∈ W) (j₀ : L)
    (hden : ∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0) :
    wGraphHittingProb P W i j₀ = if i = j₀ then 1 else 0 := by
  rw [wGraphHittingProb, wGraphPathFinset_of_mem hi j₀]
  split_ifs with h
  · exact div_self hden
  · simp

lemma sum_wGraphHittingProb (P : Matrix L L K) (W : Finset L) (i : L)
    (hden : ∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0) :
    ∑ j ∈ W, wGraphHittingProb P W i j = 1 := by
  simp_rw [wGraphHittingProb, ← Finset.sum_div]
  rw [← Finset.sum_biUnion (pairwiseDisjoint_wGraphPathFinset W i), biUnion_wGraphPathFinset]
  exact div_self hden

/-- Exact Freidlin--Wentzell Green's function entry `G(i, k)` (`i, k ∉ W`): weight of
`(insert k W)`-graphs sending `i` to `k` divided by the total `$W$-graph` weight. -/
def wGraphGreenEntry (P : Matrix L L K) (W : Finset L) (i k : L) : K :=
  (∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g) /
    (∑ g ∈ wGraphFinset W, wGraphWeight P W g)

lemma wGraphGreenEntry_def (P : Matrix L L K) (W : Finset L) (i k : L) :
    wGraphGreenEntry P W i k =
      (∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g) /
        (∑ g ∈ wGraphFinset W, wGraphWeight P W g) := by rfl

/-- Exact Freidlin--Wentzell expected hitting time formula: sum of `wGraphGreenEntry P W i k`
over all transient states `k ∈ Wᶜ`. -/
def wGraphExpectedHitTime (P : Matrix L L K) (W : Finset L) (i : L) : K :=
  (∑ k ∈ Wᶜ, ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g) /
    (∑ g ∈ wGraphFinset W, wGraphWeight P W g)

lemma wGraphExpectedHitTime_def (P : Matrix L L K) (W : Finset L) (i : L) :
    wGraphExpectedHitTime P W i =
      (∑ k ∈ Wᶜ, ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g) /
        (∑ g ∈ wGraphFinset W, wGraphWeight P W g) := by rfl

lemma wGraphExpectedHitTime_eq_sum_green (P : Matrix L L K) (W : Finset L) (i : L) :
    wGraphExpectedHitTime P W i = ∑ k ∈ Wᶜ, wGraphGreenEntry P W i k := by
  rw [wGraphExpectedHitTime, Finset.sum_div]; rfl

/-- **Exact Green's Function Identity**: for a matrix `P` whose rows outside `W` sum to `1`,
the `(u, v)` entry of `(1 - P|_{Wᶜ})⁻¹` equals `wGraphGreenEntry P W u.val v.val`. -/
theorem wGraphGreenEntry_eq_inv (P : Matrix L L K) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1) (u v : {i : L // i ∉ W}) :
    (((1 : Matrix {i : L // i ∉ W} {i : L // i ∉ W} K) -
        P.submatrix (Subtype.val : {i : L // i ∉ W} → L) Subtype.val)⁻¹ :
      Matrix {i : L // i ∉ W} {i : L // i ∉ W} K) u v =
      wGraphGreenEntry P W u.val v.val := by
  let U := {i : L // i ∉ W}
  let Q : Matrix U U K := 1 - P.submatrix Subtype.val Subtype.val
  have hQ_eq : Q = (directedLaplacian P).submatrix Subtype.val Subtype.val :=
    (directedLaplacian_submatrix_eq_one_sub P W hrow).symm
  have hdet_Q : Q.det = ∑ g ∈ wGraphFinset W, wGraphWeight P W g :=
    det_one_sub_submatrix_eq_sum_wGraphWeight P W hrow
  change Q⁻¹ u v = wGraphGreenEntry P W u.val v.val
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    hQ_eq, adjugate_directedLaplacian_submatrix, ← hQ_eq, hdet_Q,
    wGraphGreenEntry, div_eq_inv_mul]

private lemma one_sub_submatrix_mulVec_apply (P : Matrix L L K) (W : Finset L)
    (f : {x : L // x ∉ W} → K) (u : {x : L // x ∉ W}) :
    (((1 : Matrix {x : L // x ∉ W} {x : L // x ∉ W} K) -
        P.submatrix (Subtype.val : {x : L // x ∉ W} → L) Subtype.val) *ᵥ f) u =
      f u - ∑ v : {x : L // x ∉ W}, P u.val v.val * f v := by
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, submatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

private lemma sum_subtype_notMem_eq_of_zero_on (W : Finset L) (F : L → K)
    (hW : ∀ k ∈ W, F k = 0) :
    ∑ v : {x : L // x ∉ W}, F v.val = ∑ k : L, F k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∉ W)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k ∉ W), F k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hW k (not_not.mp (mem_filter.mp hk).2)
  rw [hzero, add_zero]
  exact Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Exact Expected Hitting Time / Poisson Equation**: if `P` has row sum `1` outside `W`,
`∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0`, and `m : L → K` satisfies `m j = 0` on `W` and
`m i = 1 + ∑ k, P i k * m k` for `i ∉ W`, then `m i = wGraphExpectedHitTime P W i` for `i ∉ W`. -/
theorem eq_wGraphExpectedHitTime_of_poisson (P : Matrix L L K) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1)
    (hden : ∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0)
    (m : L → K) (hmW : ∀ j ∈ W, m j = 0)
    (hpoiss : ∀ i ∉ W, m i = 1 + ∑ k : L, P i k * m k)
    {i : L} (hi : i ∉ W) :
    m i = wGraphExpectedHitTime P W i := by
  let U := {x : L // x ∉ W}
  let Q : Matrix U U K := 1 - P.submatrix Subtype.val Subtype.val
  have hdet_ne : Q.det ≠ 0 := by
    rw [det_one_sub_submatrix_eq_sum_wGraphWeight P W hrow]; exact hden
  have hQm : Q *ᵥ (fun u : U ↦ m u.val) = fun _ : U ↦ (1 : K) := by
    ext u
    rw [one_sub_submatrix_mulVec_apply,
      sum_subtype_notMem_eq_of_zero_on W (fun k ↦ P u.val k * m k)
        (fun k hk ↦ by rw [hmW k hk, mul_zero])]
    exact sub_eq_of_eq_add (hpoiss u.val u.property)
  have hinv : (fun u : U ↦ m u.val) = Q⁻¹ *ᵥ (fun _ : U ↦ (1 : K)) := by
    rw [← hQm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  have hval := congr_fun hinv ⟨i, hi⟩
  dsimp only [mulVec, dotProduct] at hval
  rw [hval, wGraphExpectedHitTime_eq_sum_green]
  refine Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ mem_compl.mpr u.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, mem_compl.mp hk⟩, mem_univ _, rfl⟩) ?_
  intro u _; rw [mul_one]; exact wGraphGreenEntry_eq_inv P W hrow ⟨i, hi⟩ u

private lemma sum_wGraphPathFinset_eq_sum_green_mul {R : Type*} [CommRing R]
    (P : Matrix L L R) (W : Finset L) {i j₀ : L} (hi : i ∉ W) (hj₀ : j₀ ∈ W) :
    ∑ g ∈ wGraphPathFinset W i j₀, wGraphWeight P W g =
      ∑ v : {x : L // x ∉ W},
        (∑ g' ∈ wGraphPathFinset (insert v.val W) i v.val,
          wGraphWeight P (insert v.val W) g') * P v.val j₀ := by
  let U := {x : L // x ∉ W}
  have hrhs : ∑ v : U,
        (∑ g' ∈ wGraphPathFinset (insert v.val W) i v.val,
          wGraphWeight P (insert v.val W) g') * P v.val j₀ =
      ∑ p ∈ (Finset.univ : Finset U).sigma (fun v ↦ wGraphPathFinset (insert v.val W) i v.val),
        wGraphWeight P (insert p.1.val W) p.2 * P p.1.val j₀ := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_mul _ _ _
  rw [hrhs]
  refine (Finset.sum_bij (fun p _ ↦ Function.update p.2 p.1.val j₀) ?_ ?_ ?_ ?_).symm
  · intro ⟨v, g'⟩ hp
    obtain ⟨hg'_is, hsink⟩ := mem_wGraphPathFinset.mp (Finset.mem_sigma.mp hp).2
    have hsink_j₀ : wGraphSink g' j₀ ≠ v.val := by
      rw [hg'_is.wGraphSink_eq_of_mem (mem_insert_of_mem hj₀)]
      exact fun h ↦ v.property (h ▸ hj₀)
    have hnew := hg'_is.update_of_sink_ne v.property hsink_j₀
    rw [mem_wGraphPathFinset]
    refine ⟨hnew, ?_⟩
    have hex : ∃ n, g'^[n] i = v.val := ⟨Fintype.card L, hsink⟩
    let m := Nat.find hex
    have hagree : ∀ k ≤ m, (Function.update g' v.val j₀)^[k] i = g'^[k] i := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
          Function.update_of_ne (Nat.find_min hex (Nat.lt_of_succ_le hk))]
    have hit : (Function.update g' v.val j₀)^[m + 1] i = j₀ := by
      rw [Function.iterate_succ_apply', hagree m le_rfl, Nat.find_spec hex, Function.update_self]
    exact (hnew.iterate_eq_wGraphSink_of_mem (hit.symm ▸ hj₀)).symm.trans hit
  · intro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ heq
    have hmem₁ : IsWGraph (insert v₁.val W) g₁ ∧ wGraphSink g₁ i = v₁.val :=
      mem_wGraphPathFinset.mp (Finset.mem_sigma.mp hp₁).2
    have hmem₂ : IsWGraph (insert v₂.val W) g₂ ∧ wGraphSink g₂ i = v₂.val :=
      mem_wGraphPathFinset.mp (Finset.mem_sigma.mp hp₂).2
    have hlast : ∀ (v : U) (g' : L → L) (hg' : IsWGraph (insert v.val W) g'),
        wGraphSink g' i = v.val →
        let g := Function.update g' v.val j₀
        let hreach : ∃ n, g^[n] i ∈ W :=
          (hg'.update_of_sink_ne v.property (by
            rw [hg'.wGraphSink_eq_of_mem (mem_insert_of_mem hj₀)]
            exact fun h ↦ v.property (h ▸ hj₀))).2 i
        g^[Nat.find hreach - 1] i = v.val := by
      intro v g' hg' hsink g hreach
      have hex' : ∃ n, g'^[n] i = v.val := ⟨Fintype.card L, hsink⟩
      let m' := Nat.find hex'
      have hagree : ∀ k ≤ m', g^[k] i = g'^[k] i := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
          dsimp only [g]
          exact Function.update_of_ne (Nat.find_min hex' (Nat.lt_of_succ_le hk)) _ _
      have hm_eq : Nat.find hreach = m' + 1 := by
        apply le_antisymm
        · refine Nat.find_min' hreach ?_
          rw [Function.iterate_succ_apply', hagree m' le_rfl, Nat.find_spec hex']
          dsimp only [g]; rw [Function.update_self]; exact hj₀
        · by_contra hlt; push Not at hlt
          have hmW : g'^[Nat.find hreach] i ∈ W :=
            hagree _ (Nat.le_of_lt_succ hlt) ▸ Nat.find_spec hreach
          exact v.property
            (((hg'.iterate_eq_wGraphSink_of_mem (mem_insert_of_mem hmW)).trans hsink) ▸ hmW)
      rw [hm_eq, Nat.add_sub_cancel, hagree m' le_rfl, Nat.find_spec hex']
    have hv_eq : v₁ = v₂ := by
      apply Subtype.ext
      have h1 := hlast v₁ g₁ hmem₁.1 hmem₁.2
      have h2 := hlast v₂ g₂ hmem₂.1 hmem₂.2
      dsimp only at h1 h2
      rw [← h1, ← h2]
      simp_rw [heq]
    subst hv_eq
    congr 1
    funext x
    by_cases hx : x = v₁.val
    · subst hx
      rw [hmem₁.1.apply_eq_of_mem (mem_insert_self v₁.val W),
        hmem₂.1.apply_eq_of_mem (mem_insert_self v₁.val W)]
    · simpa [Function.update_of_ne hx] using congr_fun heq x
  · intro g hg
    obtain ⟨hg_is, hsink⟩ := mem_wGraphPathFinset.mp hg
    have hex : ∃ n, g^[n] i ∈ W := hg_is.2 i
    let m := Nat.find hex
    have hmW : g^[m] i ∈ W := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, Function.iterate_zero_apply] at hmW; exact hi hmW
    let v_val := g^[m - 1] i
    have hv_notW : v_val ∉ W := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    have hgv : g v_val = j₀ := by
      have h1 : g v_val = g^[m] i := by
        have h := Function.iterate_succ_apply' g (m - 1) i
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos] at h; exact h.symm
      rw [h1, hg_is.iterate_eq_wGraphSink_of_mem hmW, hsink]
    let g' := Function.update g v_val v_val
    have hg'_is := hg_is.update_self_insert v_val
    have hagree : ∀ k ≤ m - 1, g'^[k] i = g^[k] i := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
        have hnev : g^[k] i ≠ v_val := fun heq ↦
          Nat.find_min hex (by omega)
            (show g^[k + 1] i ∈ W by rw [Function.iterate_succ_apply', heq, hgv]; exact hj₀)
        dsimp only [g']; exact Function.update_of_ne hnev _ _
    have hsink' : wGraphSink g' i = v_val := by
      have hm1 : g'^[m - 1] i = v_val := hagree (m - 1) le_rfl
      exact (hg'_is.iterate_eq_wGraphSink_of_mem
        (hm1.symm ▸ mem_insert_self v_val W)).symm.trans hm1
    refine ⟨⟨⟨v_val, hv_notW⟩, g'⟩,
      Finset.mem_sigma.mpr ⟨mem_univ _, mem_wGraphPathFinset.mpr ⟨hg'_is, hsink'⟩⟩,
      funext fun x ↦ ?_⟩
    by_cases hx : x = v_val
    · subst hx; simp [hgv]
    · simp [g', Function.update_of_ne hx]
  · intro ⟨v, g'⟩ _
    have hcomp : (insert v.val W)ᶜ = Wᶜ.erase v.val := by ext x; simp [mem_compl, mem_erase]
    rw [wGraphWeight_def, wGraphWeight_def, hcomp,
      ← Finset.mul_prod_erase Wᶜ _ (mem_compl.mpr v.property), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (mem_erase.mp hx).1]

/-- **Harmonicity of Exact Hitting Probabilities**: for a matrix `P` with row sums `1` outside `W`
and nonvanishing `$W$-graph` partition sum, `i ↦ wGraphHittingProb P W i j₀` is `P`-harmonic on
`Wᶜ` (for any `j₀ ∈ W`). -/
theorem wGraphHittingProb_harmonic (P : Matrix L L K) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1)
    (hden : ∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0)
    {j₀ : L} (hj₀ : j₀ ∈ W) {i : L} (hi : i ∉ W) :
    wGraphHittingProb P W i j₀ = ∑ k : L, P i k * wGraphHittingProb P W k j₀ := by
  let U := {x : L // x ∉ W}
  let Q : Matrix U U K := 1 - P.submatrix Subtype.val Subtype.val
  let b : U → K := fun v ↦ P v.val j₀
  have hdet_ne : Q.det ≠ 0 := by
    rw [det_one_sub_submatrix_eq_sum_wGraphWeight P W hrow]; exact hden
  have hh_eq : ∀ u : U, wGraphHittingProb P W u.val j₀ = (Q⁻¹ *ᵥ b) u := fun u ↦ by
    rw [wGraphHittingProb, sum_wGraphPathFinset_eq_sum_green_mul P W u.property hj₀, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hG := wGraphGreenEntry_eq_inv P W hrow u v
    dsimp only [Q, b] at hG ⊢
    rw [hG, wGraphGreenEntry_def, mul_div_right_comm]
  have hQh : (Q *ᵥ fun u : U ↦ wGraphHittingProb P W u.val j₀) ⟨i, hi⟩ = P i j₀ := by
    rw [show (fun u : U ↦ wGraphHittingProb P W u.val j₀) = Q⁻¹ *ᵥ b from funext hh_eq,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  rw [one_sub_submatrix_mulVec_apply] at hQh
  have hsplit : ∑ k : L, P i k * wGraphHittingProb P W k j₀ =
      (∑ u : U, P i u.val * wGraphHittingProb P W u.val j₀) + P i j₀ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∉ W)]
    congr 1
    · exact (Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, u.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · have hfilt : Finset.univ.filter (fun k ↦ ¬ k ∉ W) = W := by ext k; simp
      rw [hfilt]
      have hterm : ∀ k ∈ W, P i k * wGraphHittingProb P W k j₀ = if k = j₀ then P i j₀ else 0 :=
        fun k hk ↦ by rw [wGraphHittingProb_mem P W hk j₀ hden]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' W j₀]; simp [hj₀]
  rw [hsplit, add_comm]
  exact eq_add_of_sub_eq hQh

/-- **Uniqueness / Exact Hitting Probability Theorem**: if `P` has row sum `1` outside `W`,
`∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0`, and `h : L → K` is `P`-harmonic on `Wᶜ` with
boundary condition `h j = if j = j₀ then 1 else 0` for `j ∈ W`, then
`h i = wGraphHittingProb P W i j₀` for every `i : L`. -/
theorem eq_wGraphHittingProb_of_harmonic (P : Matrix L L K) (W : Finset L)
    (hrow : ∀ i ∉ W, ∑ j : L, P i j = 1)
    (hden : ∑ g ∈ wGraphFinset W, wGraphWeight P W g ≠ 0)
    {j₀ : L} (hj₀ : j₀ ∈ W) (h : L → K)
    (hhW : ∀ j ∈ W, h j = if j = j₀ then 1 else 0)
    (hharm : ∀ i ∉ W, h i = ∑ k : L, P i k * h k) (i : L) :
    h i = wGraphHittingProb P W i j₀ := by
  by_cases hi : i ∈ W
  · rw [hhW i hi, wGraphHittingProb_mem P W hi j₀ hden]
  · let U := {x : L // x ∉ W}
    let Q : Matrix U U K := 1 - P.submatrix Subtype.val Subtype.val
    have hdet_ne : Q.det ≠ 0 := by
      rw [det_one_sub_submatrix_eq_sum_wGraphWeight P W hrow]; exact hden
    have hQdiff : Q *ᵥ (fun u : U ↦ h u.val - wGraphHittingProb P W u.val j₀) = 0 := by
      ext u
      rw [one_sub_submatrix_mulVec_apply, Pi.zero_apply,
        sum_subtype_notMem_eq_of_zero_on W
          (fun k ↦ P u.val k * (h k - wGraphHittingProb P W k j₀))
          (fun k hk ↦ by rw [hhW k hk, wGraphHittingProb_mem P W hk j₀ hden, sub_self, mul_zero])]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← hharm u.val u.property, ← wGraphHittingProb_harmonic P W hrow hden hj₀ u.property,
        sub_self]
    have hzero_vec : (fun u : U ↦ h u.val - wGraphHittingProb P W u.val j₀) = 0 := by
      have h1 := congr_arg (Q⁻¹ *ᵥ ·) hQdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact sub_eq_zero.mp (congr_fun hzero_vec ⟨i, hi⟩)

end ExactHitting

end PaperLib.ProbabilityTheory
