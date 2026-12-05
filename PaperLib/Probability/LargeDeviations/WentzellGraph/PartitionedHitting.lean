/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Logic.Relation
public import PaperLib.MeasureTheory.MeasurableSpace.OrderedPartition
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.LargeDeviations.WentzellGraph.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Freidlin–Wentzell $W$-Graph Hitting-Time Bounds for Partitioned Markov Chains

This module develops Freidlin–Wentzell's $W$-graph hitting-time bounds for discrete-time Markov
chains on a general measurable space $(E, \mathcal{E})$ partitioned into finitely many nonempty
measurable cells $\{E_i\}_{i \in L}$ (Freidlin–Wentzell 1998, Chapter 6, §3, Lemma 3.4), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nonhitting edge subgraphs $G(i \not\to Q)$**: acyclic directed subgraphs on $L$ with
   $|L \setminus Q| - 1$ edges originating in $L \setminus Q$, no self-loops, out-degree at most $1$
   on $L \setminus Q$, no outgoing edges from $Q$, and no directed path from $i$ to $Q$. We
   construct the weight-preserving bijection between
   $\bigsqcup_{k \in L \setminus Q} G_{i \to k}(Q \cup \{k\})$ and $G(i \not\to Q)$, and
   characterize $G(i \not\to Q)$ as $Q$-graphs minus a single edge on the path from $i$ to $Q$.
2. **Restricted directed Laplacian positivity and comparison**: invertibility and entrywise strict
   positivity of $(L_A|_{(L \setminus Q) \times (L \setminus Q)})^{-1}$ for matrices with strictly
   positive off-diagonal entries out of $L \setminus Q$, together with the comparison principle for
   sub/super-solutions of $L_A|_{U \times U} v \le \mathbf{1}$ and
   $L_A|_{U \times U} v \ge \mathbf{1}$.
3. **Multiplicative stability and partitioned hitting-time bounds**: $a^{\pm(2r-1)}$ stability of
   $W$-graph hitting-time ratios, uniform finiteness of `Kernel.meanSetHittingTime` via minimal
   nonnegative superharmonic functions, the sharp $a^{\pm(2r-1)}$ bounds, Freidlin–Wentzell
   Lemma 3.4 with exponent $3 \cdot 4^r$, exact recovery at $a = 1$, and a three-state sharpness
   witness attaining $a^{\pm(2r-1)}$ at $r = 1$.

## Main definitions

- `PaperLib.ProbabilityTheory.partitionTargetSet`: target union $\bigcup_{j \in Q} E_j$.
- `PaperLib.ProbabilityTheory.IsNonhittingGraph`,
  `PaperLib.ProbabilityTheory.nonhittingGraphFinset`,
  `PaperLib.ProbabilityTheory.edgeGraphWeight`,
  `PaperLib.ProbabilityTheory.wGraphEdges`: nonhitting edge subgraphs $G(i \not\to Q)$ and weights.
- `PaperLib.ProbabilityTheory.nonhittingGraphEquiv`: weight-preserving bijection from
  $\bigsqcup_{k \notin Q} G_{i \to k}(Q \cup \{k\})$ to $G(i \not\to Q)$.

## Main results

- `PaperLib.ProbabilityTheory.sum_edgeGraphWeight_nonhittingGraphFinset`,
  `PaperLib.ProbabilityTheory.div_sum_wGraphWeight_eq_wGraphExpectedHitTime`,
  `PaperLib.ProbabilityTheory.mem_nonhittingGraphFinset_iff_exists_erase`.
- `PaperLib.ProbabilityTheory.inv_directedLaplacian_submatrix_pos`,
  `PaperLib.ProbabilityTheory.le_wGraphExpectedHitTime_of_directedLaplacian_mulVec_le`,
  `PaperLib.ProbabilityTheory.wGraphExpectedHitTime_le_of_le_directedLaplacian_mulVec`.
- `PaperLib.ProbabilityTheory.wGraphExpectedHitTime_stability`.
- `PaperLib.ProbabilityTheory.meanSetHittingTime_partition_le_inv_min`.
- `PaperLib.ProbabilityTheory.toReal_meanSetHittingTime_partition_bounds` (sharp $2r - 1$ bounds).
- `PaperLib.ProbabilityTheory.freidlinWentzell_partitioned_hittingTime_bounds` (Lemma 3.4).
- `PaperLib.ProbabilityTheory.toReal_meanSetHittingTime_partition_eq_of_one`,
  `PaperLib.ProbabilityTheory.threePointSharpness_attainment`.

## References

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 2nd ed.,
  Springer, 1998, Chapter 6, §3, Lemma 3.4, doi:10.1007/978-1-4612-0611-8.
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed.,
  Springer, 2012, doi:10.1007/978-3-642-25847-3.
-/

public section

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory Matrix ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Partitioned Target Sets and Nonhitting Subgraphs $G(i \not\to Q)$ -/

section PartitionAndGraphs

variable {E L : Type*} [MeasurableSpace E]

/-- Target region $A_Q = \bigcup_{j \in Q} E_j$ associated to a subset `Q : Finset L` of an
ordered measurable partition. -/
def partitionTargetSet (part : OrderedPartition E L) (Q : Finset L) : Set E :=
  ⋃ j ∈ Q, part.parts j

lemma partitionTargetSet_def (part : OrderedPartition E L) (Q : Finset L) :
    partitionTargetSet part Q = ⋃ j ∈ Q, part.parts j := by rfl

@[simp, grind =]
lemma mem_partitionTargetSet {part : OrderedPartition E L} {Q : Finset L} {x : E} :
    x ∈ partitionTargetSet part Q ↔ ∃ j ∈ Q, x ∈ part.parts j := by
  simp [partitionTargetSet]

@[measurability]
lemma measurableSet_partitionTargetSet (part : OrderedPartition E L) (Q : Finset L) :
    MeasurableSet (partitionTargetSet part Q) :=
  Finset.measurableSet_biUnion Q fun j _ ↦ part.measurable j

lemma subset_partitionTargetSet_of_mem (part : OrderedPartition E L) {Q : Finset L} {j : L}
    (hj : j ∈ Q) : part.parts j ⊆ partitionTargetSet part Q :=
  fun _ hx ↦ mem_partitionTargetSet.mpr ⟨j, hj, hx⟩

lemma notMem_partitionTargetSet_of_mem {part : OrderedPartition E L} {Q : Finset L} {i : L}
    (hi : i ∉ Q) {x : E} (hx : x ∈ part.parts i) : x ∉ partitionTargetSet part Q := by
  intro hmem
  rcases mem_partitionTargetSet.mp hmem with ⟨k, hkQ, hxk⟩
  exact hi ((part.eq_of_mem hx hxk) ▸ hkQ)

end PartitionAndGraphs

section EdgeGraphWeight

variable {L : Type*}

/-- Multiplicative edge-set weight $\pi_p(g) = \prod_{(u, v) \in g} p_{uv}$ of a directed edge set
`g : Finset (L × L)`. -/
def edgeGraphWeight {R : Type*} [CommMonoid R] (p : Matrix L L R) (g : Finset (L × L)) : R :=
  ∏ e ∈ g, p e.fst e.snd

lemma edgeGraphWeight_def {R : Type*} [CommMonoid R] (p : Matrix L L R) (g : Finset (L × L)) :
    edgeGraphWeight p g = ∏ e ∈ g, p e.fst e.snd := by rfl

@[simp]
lemma edgeGraphWeight_empty {R : Type*} [CommMonoid R] (p : Matrix L L R) :
    edgeGraphWeight p ∅ = 1 :=
  Finset.prod_empty

lemma edgeGraphWeight_nonneg (p : Matrix L L ℝ) (hp : ∀ u v, 0 ≤ p u v) (g : Finset (L × L)) :
    0 ≤ edgeGraphWeight p g :=
  Finset.prod_nonneg fun e _ ↦ hp e.fst e.snd

lemma edgeGraphWeight_pos (p : Matrix L L ℝ) {g : Finset (L × L)}
    (hp : ∀ e ∈ g, 0 < p e.fst e.snd) : 0 < edgeGraphWeight p g :=
  Finset.prod_pos hp

end EdgeGraphWeight

section NonhittingGraphs

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A finite directed edge set `g : Finset (L × L)` belongs to $G(i \not\to Q)$ if it has
`|Qᶜ| - 1` loopless edges originating in `Qᶜ`, out-degree at most `1` at every vertex, no
directed cycles, and no directed path from `i` to any vertex in `Q`. -/
@[expose] def IsNonhittingGraph (Q : Finset L) (i : L) (g : Finset (L × L)) : Prop :=
  g.card = Qᶜ.card - 1 ∧
    (∀ e ∈ g, e.fst ∉ Q ∧ e.fst ≠ e.snd) ∧
    (∀ u v₁ v₂ : L, (u, v₁) ∈ g → (u, v₂) ∈ g → v₁ = v₂) ∧
    (∀ u : L, ¬ Relation.TransGen (fun x y ↦ (x, y) ∈ g) u u) ∧
    (∀ q ∈ Q, ¬ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ g) i q)

lemma isNonhittingGraph_iff (Q : Finset L) (i : L) (g : Finset (L × L)) :
    IsNonhittingGraph Q i g ↔
      g.card = Qᶜ.card - 1 ∧
        (∀ e ∈ g, e.fst ∉ Q ∧ e.fst ≠ e.snd) ∧
        (∀ u v₁ v₂ : L, (u, v₁) ∈ g → (u, v₂) ∈ g → v₁ = v₂) ∧
        (∀ u : L, ¬ Relation.TransGen (fun x y ↦ (x, y) ∈ g) u u) ∧
        (∀ q ∈ Q, ¬ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ g) i q) :=
  Iff.rfl

/-- The finite set $G(i \not\to Q)$ of nonhitting acyclic edge subgraphs. -/
noncomputable def nonhittingGraphFinset (Q : Finset L) (i : L) : Finset (Finset (L × L)) := by
  classical
  exact Finset.univ.filter (IsNonhittingGraph Q i)

lemma nonhittingGraphFinset_def (Q : Finset L) (i : L) :
    nonhittingGraphFinset Q i = @Finset.filter (Finset (L × L)) (IsNonhittingGraph Q i)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_nonhittingGraphFinset {Q : Finset L} {i : L} {g : Finset (L × L)} :
    g ∈ nonhittingGraphFinset Q i ↔ IsNonhittingGraph Q i g := by
  classical
  simp [nonhittingGraphFinset]

/-- Directed edge set `{(u, g u) | u ∉ W}` associated to a functional graph `g : L → L` relative to
a sink set `W : Finset L`. -/
def wGraphEdges (W : Finset L) (g : L → L) : Finset (L × L) :=
  Wᶜ.image (fun u ↦ (u, g u))

lemma wGraphEdges_def (W : Finset L) (g : L → L) :
    wGraphEdges W g = Wᶜ.image (fun u ↦ (u, g u)) := by rfl

@[simp, grind =]
lemma mem_wGraphEdges {W : Finset L} {g : L → L} {e : L × L} :
    e ∈ wGraphEdges W g ↔ e.fst ∉ W ∧ e.snd = g e.fst := by
  simp only [wGraphEdges, Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨hu, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨e.fst, h1, Prod.ext rfl h2.symm⟩

lemma card_wGraphEdges (W : Finset L) (g : L → L) :
    (wGraphEdges W g).card = Wᶜ.card :=
  Finset.card_image_of_injective _ fun _ _ huv ↦ (Prod.ext_iff.mp huv).left

lemma edgeGraphWeight_wGraphEdges {R : Type*} [CommMonoid R] (p : Matrix L L R) (W : Finset L)
    (g : L → L) : edgeGraphWeight p (wGraphEdges W g) = wGraphWeight p W g := by
  rw [edgeGraphWeight, wGraphEdges,
    Finset.prod_image fun _ _ _ _ huv ↦ (Prod.ext_iff.mp huv).left, wGraphWeight_def]

end NonhittingGraphs

/-! ### Combinatorial Equivalence for $G(i \not\to Q)$ -/

section NonhittingBijection

variable {L : Type*} [Fintype L] [DecidableEq L]

private lemma reflTransGen_wGraphEdges_eq_iterate {W : Finset L} {h : L → L}
    {x y : L} (hxy : Relation.ReflTransGen (fun u v ↦ (u, v) ∈ wGraphEdges W h) x y) :
    ∃ n : ℕ, h^[n] x = y := by
  induction hxy with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, rfl⟩
    rw [mem_wGraphEdges] at hbc
    exact ⟨n + 1, by rw [Function.iterate_succ_apply', ← hbc.right]⟩

private lemma transGen_wGraphEdges_eq_iterate {W : Finset L} {h : L → L}
    {x y : L} (hxy : Relation.TransGen (fun u v ↦ (u, v) ∈ wGraphEdges W h) x y) :
    ∃ n : ℕ, 0 < n ∧ h^[n] x = y ∧ x ∉ W := by
  induction hxy with
  | single hx =>
    rw [mem_wGraphEdges] at hx
    exact ⟨1, Nat.one_pos, by simpa using hx.right.symm, hx.left⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, hn, rfl, hxW⟩
    rw [mem_wGraphEdges] at hbc
    exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply', ← hbc.right], hxW⟩

lemma wGraphEdges_insert_mem_nonhittingGraphFinset {Q : Finset L} {i k : L} (hk : k ∉ Q)
    {h : L → L} (hh : h ∈ wGraphPathFinset (insert k Q) i k) :
    wGraphEdges (insert k Q) h ∈ nonhittingGraphFinset Q i := by
  rw [mem_wGraphPathFinset] at hh
  rcases hh with ⟨hhW, hsink⟩
  rw [mem_nonhittingGraphFinset, isNonhittingGraph_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_wGraphEdges, Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.mpr hk)]
  · intro e he; rw [mem_wGraphEdges] at he
    exact ⟨fun hQ ↦ he.left (Finset.mem_insert_of_mem hQ),
      he.right ▸ (hhW.apply_ne_self he.left).symm⟩
  · intro u v₁ v₂ h1 h2; rw [mem_wGraphEdges] at h1 h2; exact h1.right.trans h2.right.symm
  · intro u hu; rcases transGen_wGraphEdges_eq_iterate hu with ⟨n, hn, hiter, huW⟩
    exact hhW.iterate_ne_self_of_pos huW hn hiter
  · intro q hq hiq; rcases reflTransGen_wGraphEdges_eq_iterate hiq with ⟨n, rfl⟩
    have hEq := hhW.iterate_eq_wGraphSink_of_mem (Finset.mem_insert_of_mem hq)
    rw [hsink] at hEq; exact hk (hEq ▸ hq)

private lemma existsUnique_sink_of_isNonhittingGraph {Q : Finset L} {i : L} (hi : i ∉ Q)
    {g : Finset (L × L)} (hg : IsNonhittingGraph Q i g) :
    ∃! k : L, k ∉ Q ∧ ∀ v : L, (k, v) ∉ g := by
  rcases hg with ⟨hcard, hdom, hfunc, _, _⟩
  let S : Finset L := g.image Prod.fst
  have hS_sub : S ⊆ Qᶜ := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
    exact Finset.mem_compl.mpr (hdom e he).left
  have hS_card : S.card = g.card := by
    rw [Finset.card_image_iff]
    rintro ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ heq
    dsimp only at heq; subst heq
    exact Prod.ext rfl (hfunc u₁ v₁ v₂ he₁ he₂)
  have hdiff_card : (Qᶜ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub, hS_card, hcard]
    have hpos : 0 < Qᶜ.card := Finset.card_pos.mpr ⟨i, Finset.mem_compl.mpr hi⟩
    omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨k, hk⟩
  refine ⟨k, ?_, ?_⟩
  · have hkmem : k ∈ Qᶜ \ S := hk ▸ Finset.mem_singleton_self k
    rw [Finset.mem_sdiff, Finset.mem_compl] at hkmem
    exact ⟨hkmem.left, fun v hkv ↦ hkmem.right (Finset.mem_image.mpr ⟨(k, v), hkv, rfl⟩)⟩
  · intro k' ⟨hk'Q, hk'g⟩
    have hk'mem : k' ∈ Qᶜ \ S := by
      rw [Finset.mem_sdiff, Finset.mem_compl]
      refine ⟨hk'Q, fun hk'S ↦ ?_⟩
      rcases Finset.mem_image.mp hk'S with ⟨e, he, rfl⟩
      exact hk'g e.snd he
    rwa [hk, Finset.mem_singleton] at hk'mem

private noncomputable def invFunOfNonhitting (Q : Finset L) {i : L} (hi : i ∉ Q)
    (g : Finset (L × L)) (hg : IsNonhittingGraph Q i g) :
    Σ k : {k : L // k ∉ Q}, {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val} := by
  classical
  let hu := existsUnique_sink_of_isNonhittingGraph hi hg
  let k : L := hu.choose
  have hkSpec : k ∉ Q ∧ ∀ v : L, (k, v) ∉ g := hu.choose_spec.left
  let h : L → L := fun u ↦ if hex : ∃ v : L, (u, v) ∈ g then hex.choose else u
  have hh_mem_insert : ∀ u ∈ insert k Q, h u = u := by
    intro u huW; simp only [h]
    split_ifs with hex
    · rcases hex with ⟨v, huv⟩
      rcases Finset.mem_insert.mp huW with rfl | huQ
      · exact False.elim (hkSpec.right v huv)
      · exact False.elim ((hg.right.left (u, v) huv).left huQ)
    · rfl
  have hh_edges : ∀ {u v : L}, u ∉ insert k Q → (h u = v ↔ (u, v) ∈ g) := by
    intro u v huW
    have huQ : u ∉ Q := fun hQ ↦ huW (Finset.mem_insert_of_mem hQ)
    have huk : u ≠ k := fun hEq ↦ huW (hEq ▸ Finset.mem_insert_self k Q)
    have hex : ∃ w : L, (u, w) ∈ g := by
      by_contra hnone; exact huk (hu.choose_spec.right u ⟨huQ, fun w hw ↦ hnone ⟨w, hw⟩⟩)
    have hval : h u = hex.choose := by simp [h, hex]
    rw [hval]
    exact ⟨fun heq ↦ heq ▸ hex.choose_spec,
      fun huv ↦ hg.right.right.left u hex.choose v hex.choose_spec huv⟩
  have hh_reach : ∀ u : L, ∃ n : ℕ, h^[n] u ∈ insert k Q := by
    intro u; by_contra hnever; push Not at hnever
    have hstep (m : ℕ) : (h^[m] u, h^[m + 1] u) ∈ g := by
      rw [Function.iterate_succ_apply']; exact (hh_edges (hnever m)).mp rfl
    have hinj_or_cycle (a b : ℕ) (hab : a < b) (heq : h^[a] u = h^[b] u) : False := by
      have htrans (d : ℕ) (hd : 0 < d) :
          Relation.TransGen (fun x y ↦ (x, y) ∈ g) (h^[a] u) (h^[a + d] u) := by
        induction d, hd using Nat.le_induction with
        | base => exact Relation.TransGen.single (hstep a)
        | succ m _ ih => rw [← Nat.add_assoc]; exact Relation.TransGen.tail ih (hstep (a + m))
      have hcyc := htrans (b - a) (Nat.sub_pos_of_lt hab)
      rw [Nat.add_sub_of_le hab.le, ← heq] at hcyc
      exact hg.right.right.right.left (h^[a] u) hcyc
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (Fintype.card L + 1) ↦ h^[m.val] u)
        (by simp) with ⟨a, b, hne, heq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hinj_or_cycle a.val b.val hlt heq
    · exact hinj_or_cycle b.val a.val hlt heq.symm
  have hhW : IsWGraph (insert k Q) h := ⟨hh_mem_insert, hh_reach⟩
  have hsink : wGraphSink h i = k := by
    rcases Finset.mem_insert.mp (hhW.wGraphSink_mem i) with hEq | hq
    · exact hEq
    · exfalso
      have hpath (m : ℕ) (hm : ∀ t < m, h^[t] i ∉ insert k Q) :
          Relation.ReflTransGen (fun x y ↦ (x, y) ∈ g) i (h^[m] i) := by
        induction m with
        | zero => exact Relation.ReflTransGen.refl
        | succ m ih =>
          refine Relation.ReflTransGen.tail (ih fun t ht ↦ hm t (Nat.lt_succ_of_lt ht)) ?_
          rw [Function.iterate_succ_apply']
          exact (hh_edges (hm m (Nat.lt_succ_self m))).mp rfl
      let n₀ := Nat.find (hh_reach i)
      have hr : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ g) i (wGraphSink h i) :=
        hhW.iterate_eq_wGraphSink_of_mem (Nat.find_spec (hh_reach i)) ▸
          hpath n₀ (fun t ht ↦ Nat.find_min (hh_reach i) ht)
      exact hg.right.right.right.right (wGraphSink h i) hq hr
  exact ⟨⟨k, hkSpec.left⟩, ⟨h, mem_wGraphPathFinset.mpr ⟨hhW, hsink⟩⟩⟩

private lemma invFunOfNonhitting_wGraphEdges (Q : Finset L) {i : L} (hi : i ∉ Q)
    (g : Finset (L × L)) (hg : IsNonhittingGraph Q i g) :
    wGraphEdges (insert (invFunOfNonhitting Q hi g hg).fst.val Q)
      (invFunOfNonhitting Q hi g hg).snd.val = g := by
  classical
  dsimp only [invFunOfNonhitting]
  set hu := existsUnique_sink_of_isNonhittingGraph hi hg
  set k : L := hu.choose
  have hkSpec : k ∉ Q ∧ ∀ v : L, (k, v) ∉ g := hu.choose_spec.left
  ext ⟨u, v⟩
  simp only [mem_wGraphEdges, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨huk, huQ⟩, hv⟩
    by_cases hex : ∃ w : L, (u, w) ∈ g
    · have hval : (if h : ∃ w : L, (u, w) ∈ g then h.choose else u) = hex.choose := by
        simp [hex]
      rw [hv, hval]; exact hex.choose_spec
    · exact False.elim (huk (hu.choose_spec.right u ⟨huQ, fun w hw ↦ hex ⟨w, hw⟩⟩))
  · intro huv
    have huQ : u ∉ Q := (hg.right.left (u, v) huv).left
    have huk : u ≠ k := fun hEq ↦ hkSpec.right v (hEq ▸ huv)
    have hex : ∃ w : L, (u, w) ∈ g := ⟨v, huv⟩
    refine ⟨⟨huk, huQ⟩, ?_⟩
    have hval : (if h : ∃ w : L, (u, w) ∈ g then h.choose else u) = hex.choose := by simp [hex]
    rw [hval]
    exact hg.right.right.left u v hex.choose huv hex.choose_spec

/-- Weight-preserving bijection $\Phi : \bigsqcup_{k \in Q^c} G_{i \to k}(Q \cup \{k\})
\xrightarrow{\sim} G(i \not\to Q)$ sending $(k, h)$ to the directed edge set
$\{(u, h(u)) : u \in Q^c \setminus \{k\}\}$. -/
noncomputable def nonhittingGraphEquiv (Q : Finset L) {i : L} (hi : i ∉ Q) :
    (Σ k : {k : L // k ∉ Q}, {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val}) ≃
      {g : Finset (L × L) // g ∈ nonhittingGraphFinset Q i} where
  toFun p :=
    ⟨wGraphEdges (insert p.fst.val Q) p.snd.val,
      wGraphEdges_insert_mem_nonhittingGraphFinset p.fst.property p.snd.property⟩
  invFun g := invFunOfNonhitting Q hi g.val (mem_nonhittingGraphFinset.mp g.property)
  left_inv p := by
    classical
    rcases p with ⟨⟨k, hk⟩, ⟨h, hh⟩⟩
    set g := wGraphEdges (insert k Q) h
    have hg : IsNonhittingGraph Q i g :=
      mem_nonhittingGraphFinset.mp (wGraphEdges_insert_mem_nonhittingGraphFinset hk hh)
    set res := invFunOfNonhitting Q hi g hg
    have hk_eq : res.fst.val = k := by
      refine ((existsUnique_sink_of_isNonhittingGraph hi hg).choose_spec.right k
        ⟨hk, fun v hv ↦ ?_⟩).symm
      exact (mem_wGraphEdges.mp hv).left (Finset.mem_insert_self k Q)
    have hh_eq : res.snd.val = h := by
      ext u
      have hEd := invFunOfNonhitting_wGraphEdges Q hi g hg
      by_cases hu : u ∈ insert k Q
      · exact ((mem_wGraphPathFinset.mp res.snd.property).left.apply_eq_of_mem
          (hk_eq ▸ hu)).trans ((mem_wGraphPathFinset.mp hh).left.apply_eq_of_mem hu).symm
      · have hu_res : u ∉ insert res.fst.val Q := by simpa [hk_eq] using hu
        have hmem : (u, res.snd.val u) ∈ wGraphEdges (insert res.fst.val Q) res.snd.val :=
          mem_wGraphEdges.mpr ⟨hu_res, rfl⟩
        rw [hEd] at hmem; exact (mem_wGraphEdges.mp hmem).right
    change res = ⟨⟨k, hk⟩, ⟨h, hh⟩⟩
    rcases res with ⟨⟨k', hk'⟩, ⟨h', hh'⟩⟩
    dsimp only at hk_eq hh_eq; subst hk_eq; subst hh_eq; rfl
  right_inv g := Subtype.ext
    (invFunOfNonhitting_wGraphEdges Q hi g.val (mem_nonhittingGraphFinset.mp g.property))

@[simp]
lemma nonhittingGraphEquiv_apply (Q : Finset L) {i : L} (hi : i ∉ Q)
    (p : Σ k : {k : L // k ∉ Q},
      {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val}) :
    (nonhittingGraphEquiv Q hi p).val = wGraphEdges (insert p.fst.val Q) p.snd.val := by
  rfl

lemma edgeGraphWeight_nonhittingGraphEquiv {R : Type*} [CommMonoid R] (p : Matrix L L R)
    (Q : Finset L) {i : L} (hi : i ∉ Q)
    (x : Σ k : {k : L // k ∉ Q},
      {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val}) :
    edgeGraphWeight p (nonhittingGraphEquiv Q hi x).val =
      wGraphWeight p (insert x.fst.val Q) x.snd.val := by
  rw [nonhittingGraphEquiv_apply, edgeGraphWeight_wGraphEdges]

@[simp]
lemma wGraphEdges_nonhittingGraphEquiv_symm (Q : Finset L) {i : L} (hi : i ∉ Q)
    (g : {g : Finset (L × L) // g ∈ nonhittingGraphFinset Q i}) :
    wGraphEdges (insert ((nonhittingGraphEquiv Q hi).symm g).fst.val Q)
      ((nonhittingGraphEquiv Q hi).symm g).snd.val = g.val := by
  have h := congrArg Subtype.val ((nonhittingGraphEquiv Q hi).apply_symm_apply g)
  simpa only [nonhittingGraphEquiv_apply] using h

lemma notMem_nonhittingGraphEquiv_symm_fst (Q : Finset L) {i : L} (hi : i ∉ Q)
    (g : {g : Finset (L × L) // g ∈ nonhittingGraphFinset Q i}) (v : L) :
    (((nonhittingGraphEquiv Q hi).symm g).fst.val, v) ∉ g.val := by
  rw [← wGraphEdges_nonhittingGraphEquiv_symm Q hi g, mem_wGraphEdges]
  exact fun h ↦ h.left (Finset.mem_insert_self _ Q)

lemma sum_edgeGraphWeight_nonhittingGraphFinset {R : Type*} [CommSemiring R] (p : Matrix L L R)
    (Q : Finset L) {i : L} (hi : i ∉ Q) :
    ∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g =
      ∑ k ∈ Qᶜ, ∑ h ∈ wGraphPathFinset (insert k Q) i k, wGraphWeight p (insert k Q) h := by
  rw [← Finset.sum_coe_sort (nonhittingGraphFinset Q i) (edgeGraphWeight p),
    ← Equiv.sum_comp (nonhittingGraphEquiv Q hi) (fun x ↦ edgeGraphWeight p x.val)]
  have hsigma :
      ∑ x : Σ k : {k : L // k ∉ Q},
          {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val},
          edgeGraphWeight p (nonhittingGraphEquiv Q hi x).val =
        ∑ k : {k : L // k ∉ Q},
          ∑ h : {h : L → L // h ∈ wGraphPathFinset (insert k.val Q) i k.val},
            wGraphWeight p (insert k.val Q) h.val := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦
      edgeGraphWeight_wGraphEdges p (insert k.val Q) h.val
  rw [hsigma]
  exact Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_compl.mpr k.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_compl.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ Finset.sum_coe_sort _ _)

lemma div_sum_wGraphWeight_eq_wGraphExpectedHitTime {K : Type*} [Field K] (p : Matrix L L K)
    (Q : Finset L) {i : L} (hi : i ∉ Q) :
    (∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
        (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g) =
      wGraphExpectedHitTime p Q i := by
  rw [sum_edgeGraphWeight_nonhittingGraphFinset p Q hi, wGraphExpectedHitTime_def]

lemma mem_nonhittingGraphFinset_iff_exists_erase {Q : Finset L} (hQ : Q.Nonempty) {i : L}
    (hi : i ∉ Q) (g : Finset (L × L)) :
    g ∈ nonhittingGraphFinset Q i ↔
      ∃ gtilde ∈ wGraphFinset Q, ∃ n : ℕ,
        gtilde^[n] i ∉ Q ∧
          g = (wGraphEdges Q gtilde).erase (gtilde^[n] i, gtilde (gtilde^[n] i)) := by
  constructor
  · intro hg
    rcases (nonhittingGraphEquiv Q hi).surjective ⟨g, hg⟩ with ⟨⟨⟨k, hk⟩, ⟨h, hh⟩⟩, hEq⟩
    have hg_eq : g = wGraphEdges (insert k Q) h := (congrArg Subtype.val hEq).symm
    rcases mem_wGraphPathFinset.mp hh with ⟨hhW, hsink⟩
    rcases hQ with ⟨q₀, hq₀⟩
    let gtilde : L → L := Function.update h k q₀
    have hgtildeW : IsWGraph Q gtilde := by
      refine ⟨fun w hw ↦ ?_, fun u ↦ ?_⟩
      · dsimp only [gtilde]; rw [Function.update_of_ne (fun hEq' : w = k ↦ hk (hEq' ▸ hw))]
        exact hhW.apply_eq_of_mem (Finset.mem_insert_of_mem hw)
      · have hpath (m : ℕ) (x : L) (hx : ∀ t < m, h^[t] x ≠ k) : gtilde^[m] x = h^[m] x := by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ih fun t ht ↦ hx t (Nat.lt_succ_of_lt ht)]
            dsimp only [gtilde]; rw [Function.update_of_ne (hx m (Nat.lt_succ_self m))]
        let m₀ := Nat.find (hhW.right u)
        have hEq_iter : gtilde^[m₀] u = h^[m₀] u :=
          hpath m₀ u fun t ht htk ↦ Nat.find_min (hhW.right u) ht (htk ▸ Finset.mem_insert_self k Q)
        rcases Finset.mem_insert.mp (Nat.find_spec (hhW.right u)) with hEq_k | hq
        · refine ⟨m₀ + 1, ?_⟩
          rw [Function.iterate_succ_apply', hEq_iter, hEq_k]
          dsimp only [gtilde]; rw [Function.update_self]; exact hq₀
        · exact ⟨m₀, hEq_iter.symm ▸ hq⟩
    have hex_n : ∃ n : ℕ, h^[n] i = k :=
      (hhW.exists_iterate_eq_iff_wGraphSink_eq i (Finset.mem_insert_self k Q)).mpr hsink
    let n₀ := Nat.find hex_n
    have hpath_i : ∀ m ≤ n₀, gtilde^[m] i = h^[m] i := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
        dsimp only [gtilde]; rw [Function.update_of_ne (Nat.find_min hex_n hm)]
    have hgtilde_n₀ : gtilde^[n₀] i = k := (hpath_i n₀ le_rfl).trans (Nat.find_spec hex_n)
    refine ⟨gtilde, mem_wGraphFinset.mpr hgtildeW, n₀, hgtilde_n₀.symm ▸ hk, ?_⟩
    rw [hg_eq, hgtilde_n₀]; dsimp only [gtilde]; rw [Function.update_self]
    ext ⟨u, v⟩
    simp only [mem_wGraphEdges, Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨huk, huQ⟩, rfl⟩
      exact ⟨fun hEq' ↦ huk hEq'.left, huQ, (Function.update_of_ne huk q₀ h).symm⟩
    · rintro ⟨hne, huQ, huv⟩
      have huk : u ≠ k := fun hEq' ↦ hne ⟨hEq', by rw [huv, hEq', Function.update_self]⟩
      exact ⟨⟨huk, huQ⟩, huv.trans (Function.update_of_ne huk q₀ h)⟩
  · rintro ⟨gtilde, hgtilde_mem, n, hnQ, rfl⟩
    rw [mem_wGraphFinset] at hgtilde_mem
    set k := gtilde^[n] i
    let h := Function.update gtilde k k
    have hh_mem : h ∈ wGraphPathFinset (insert k Q) i k := by
      rw [mem_wGraphPathFinset]
      have hhW : IsWGraph (insert k Q) h := hgtilde_mem.update_self_insert k
      refine ⟨hhW, ?_⟩
      have hpath : ∀ m ≤ n, h^[m] i = gtilde^[m] i := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
          have hne : gtilde^[m] i ≠ k := by
            intro hEq
            have hcycle : gtilde^[n - m] (gtilde^[m] i) = gtilde^[m] i := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_succ_le hm)]
              exact hEq.symm
            exact hgtilde_mem.iterate_ne_self_of_pos (hEq ▸ hnQ) (Nat.sub_pos_of_lt hm) hcycle
          exact Function.update_of_ne hne k gtilde
      have hn_mem : h^[n] i ∈ insert k Q := by rw [hpath n le_rfl]; exact Finset.mem_insert_self k Q
      rw [← hhW.iterate_eq_wGraphSink_of_mem hn_mem, hpath n le_rfl]
    have hg_eq : (wGraphEdges Q gtilde).erase (k, gtilde k) = wGraphEdges (insert k Q) h := by
      ext ⟨u, v⟩
      simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_wGraphEdges, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hne, huQ, rfl⟩
        have huk : u ≠ k := fun hEq ↦ hne ⟨hEq, hEq ▸ rfl⟩
        exact ⟨⟨huk, huQ⟩, (Function.update_of_ne huk k gtilde).symm⟩
      · rintro ⟨⟨huk, huQ⟩, rfl⟩
        exact ⟨fun hEq ↦ huk hEq.left, huQ, Function.update_of_ne huk k gtilde⟩
    rw [hg_eq]
    exact wGraphEdges_insert_mem_nonhittingGraphFinset hnQ hh_mem

end NonhittingBijection

/-! ### Restricted Directed Laplacian Positivity and Comparison Principle -/

section LaplacianComparison

variable {L : Type*} [Fintype L] [DecidableEq L]

lemma directedLaplacian_submatrix_det_pos {Q : Finset L} (hQ : Q.Nonempty) {A : Matrix L L ℝ}
    (hA : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v) :
    0 < ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L)).det := by
  rw [det_directedLaplacian_submatrix]
  refine Finset.sum_pos (fun g hg ↦ wGraphWeight_pos A fun u hu ↦ ?_)
    (wGraphFinset_nonempty_of_nonempty hQ)
  have huQ : u ∉ Q := Finset.mem_compl.mp hu
  exact hA u huQ (g u) ((mem_wGraphFinset.mp hg).apply_ne_self huQ)

lemma inv_directedLaplacian_submatrix_apply {Q : Finset L} {A : Matrix L L ℝ}
    (u v : {u : L // u ∉ Q}) :
    ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L))⁻¹ u v =
      wGraphGreenEntry A Q u.val v.val := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    adjugate_directedLaplacian_submatrix, det_directedLaplacian_submatrix, wGraphGreenEntry_def,
    div_eq_inv_mul]

lemma inv_directedLaplacian_submatrix_pos {Q : Finset L} (hQ : Q.Nonempty) {A : Matrix L L ℝ}
    (hA : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v) (u v : {u : L // u ∉ Q}) :
    0 < ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L))⁻¹ u v := by
  rw [inv_directedLaplacian_submatrix_apply u v, wGraphGreenEntry_def]
  refine div_pos ?_ ?_
  · refine Finset.sum_pos (fun g hg ↦ wGraphWeight_pos A fun w hw ↦ ?_) ?_
    · have hwQ : w ∉ insert v.val Q := Finset.mem_compl.mp hw
      exact hA w (fun hq ↦ hwQ (Finset.mem_insert_of_mem hq)) (g w)
        ((mem_wGraphPathFinset.mp hg).left.apply_ne_self hwQ)
    · have hv_mem : v.val ∈ insert v.val Q := Finset.mem_insert_self v.val Q
      by_cases huv : u = v
      · subst huv; exact wGraphPathFinset_nonempty_of_mem hv_mem (Or.inr rfl)
      · refine wGraphPathFinset_nonempty_of_notMem (fun hmem ↦ ?_) hv_mem
        rcases Finset.mem_insert.mp hmem with hEq | hq
        · exact huv (Subtype.ext hEq)
        · exact u.property hq
  · rw [← det_directedLaplacian_submatrix]
    exact directedLaplacian_submatrix_det_pos hQ hA

lemma inv_directedLaplacian_submatrix_mulVec_one {Q : Finset L}
    {A : Matrix L L ℝ} (i : {u : L // u ∉ Q}) :
    (((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L))⁻¹ *ᵥ
        (fun _ ↦ (1 : ℝ))) i =
      wGraphExpectedHitTime A Q i.val := by
  rw [Matrix.mulVec, dotProduct, wGraphExpectedHitTime_eq_sum_green]
  have hsum :
      ∑ k : {u : L // u ∉ Q},
          ((directedLaplacian A).submatrix
            (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L))⁻¹
            i k * 1 =
        ∑ k : {u : L // u ∉ Q}, wGraphGreenEntry A Q i.val k.val :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_one, inv_directedLaplacian_submatrix_apply i k]
  rw [hsum]
  exact Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_compl.mpr k.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_compl.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

lemma wGraphExpectedHitTime_pos {Q : Finset L} (hQ : Q.Nonempty) {A : Matrix L L ℝ}
    (hA : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v) {i : L} (hi : i ∉ Q) :
    0 < wGraphExpectedHitTime A Q i := by
  rw [← inv_directedLaplacian_submatrix_mulVec_one ⟨i, hi⟩, Matrix.mulVec, dotProduct]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  rw [mul_one]; exact inv_directedLaplacian_submatrix_pos hQ hA ⟨i, hi⟩ k

lemma le_wGraphExpectedHitTime_of_directedLaplacian_mulVec_le {Q : Finset L} (hQ : Q.Nonempty)
    {A : Matrix L L ℝ} (hA : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v) {v : {u : L // u ∉ Q} → ℝ}
    (hv : ∀ u, ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ v) u ≤ 1)
    (i : {u : L // u ∉ Q}) : v i ≤ wGraphExpectedHitTime A Q i.val := by
  let M : Matrix {u : L // u ∉ Q} {u : L // u ∉ Q} ℝ :=
    (directedLaplacian A).submatrix Subtype.val Subtype.val
  have hMinv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (directedLaplacian_submatrix_det_pos hQ hA).ne'.isUnit,
      Matrix.one_mulVec]
  rw [← inv_directedLaplacian_submatrix_mulVec_one i]
  calc
    v i = (M⁻¹ *ᵥ (M *ᵥ v)) i := (congrFun hMinv i).symm
    _ ≤ ∑ u : {u : L // u ∉ Q}, M⁻¹ i u * 1 := Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (hv u) (inv_directedLaplacian_submatrix_pos hQ hA i u).le
    _ = (M⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) i := rfl

lemma wGraphExpectedHitTime_le_of_le_directedLaplacian_mulVec {Q : Finset L} (hQ : Q.Nonempty)
    {A : Matrix L L ℝ} (hA : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v) {v : {u : L // u ∉ Q} → ℝ}
    (hv : ∀ u, 1 ≤ ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ v) u)
    (i : {u : L // u ∉ Q}) : wGraphExpectedHitTime A Q i.val ≤ v i := by
  let M : Matrix {u : L // u ∉ Q} {u : L // u ∉ Q} ℝ :=
    (directedLaplacian A).submatrix Subtype.val Subtype.val
  have hMinv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (directedLaplacian_submatrix_det_pos hQ hA).ne'.isUnit,
      Matrix.one_mulVec]
  rw [← inv_directedLaplacian_submatrix_mulVec_one i]
  calc
    (M⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) i
        ≤ ∑ u : {u : L // u ∉ Q}, M⁻¹ i u * (M *ᵥ v) u := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hv u) (inv_directedLaplacian_submatrix_pos hQ hA i u).le
    _ = v i := congrFun hMinv i

end LaplacianComparison

/-! ### Multiplicative Stability of $W$-Graph Hitting-Time Ratios -/

section WeightStability

variable {L : Type*} [Fintype L] [DecidableEq L]

private lemma wGraphWeight_stability_bounds {Q : Finset L} {a : ℝ} (ha : 1 ≤ a)
    {p A : Matrix L L ℝ} (hp : ∀ u ∉ Q, ∀ v ≠ u, 0 < p u v)
    (hA : ∀ u ∉ Q, ∀ v ≠ u, a⁻¹ * p u v ≤ A u v ∧ A u v ≤ a * p u v)
    {W : Finset L} (hQW : Q ⊆ W) {g : L → L} (hg : IsWGraph W g) :
    (a ^ Wᶜ.card)⁻¹ * wGraphWeight p W g ≤ wGraphWeight A W g ∧
      wGraphWeight A W g ≤ a ^ Wᶜ.card * wGraphWeight p W g := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hlo_fac : ∀ u ∈ Wᶜ, a⁻¹ * p u (g u) ≤ A u (g u) := fun u hu ↦
    (hA u (fun hq ↦ Finset.mem_compl.mp hu (hQW hq)) (g u)
      (hg.apply_ne_self (Finset.mem_compl.mp hu))).left
  have hhi_fac : ∀ u ∈ Wᶜ, A u (g u) ≤ a * p u (g u) := fun u hu ↦
    (hA u (fun hq ↦ Finset.mem_compl.mp hu (hQW hq)) (g u)
      (hg.apply_ne_self (Finset.mem_compl.mp hu))).right
  have hp_nonneg : ∀ u ∈ Wᶜ, 0 ≤ a⁻¹ * p u (g u) := fun u hu ↦
    mul_nonneg (inv_nonneg.mpr ha_pos.le)
      (hp u (fun hq ↦ Finset.mem_compl.mp hu (hQW hq)) (g u)
        (hg.apply_ne_self (Finset.mem_compl.mp hu))).le
  have hA_nonneg : ∀ u ∈ Wᶜ, 0 ≤ A u (g u) := fun u hu ↦ (hp_nonneg u hu).trans (hlo_fac u hu)
  constructor
  · calc
      (a ^ Wᶜ.card)⁻¹ * wGraphWeight p W g
          = (∏ _u ∈ Wᶜ, a⁻¹) * ∏ u ∈ Wᶜ, p u (g u) := by
            rw [Finset.prod_const, inv_pow, wGraphWeight_def]
      _ = ∏ u ∈ Wᶜ, (a⁻¹ * p u (g u)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ u ∈ Wᶜ, A u (g u) := Finset.prod_le_prod₀ hp_nonneg hlo_fac
      _ = wGraphWeight A W g := (wGraphWeight_def A W g).symm
  · calc
      wGraphWeight A W g = ∏ u ∈ Wᶜ, A u (g u) := wGraphWeight_def A W g
      _ ≤ ∏ u ∈ Wᶜ, (a * p u (g u)) := Finset.prod_le_prod₀ hA_nonneg hhi_fac
      _ = (∏ _u ∈ Wᶜ, a) * ∏ u ∈ Wᶜ, p u (g u) := Finset.prod_mul_distrib
      _ = a ^ Wᶜ.card * wGraphWeight p W g := by rw [Finset.prod_const, wGraphWeight_def]

lemma wGraphExpectedHitTime_stability {Q : Finset L} (hQ : Q.Nonempty) {a : ℝ} (ha : 1 ≤ a)
    {p A : Matrix L L ℝ} (hp : ∀ u ∉ Q, ∀ v ≠ u, 0 < p u v)
    (hA : ∀ u ∉ Q, ∀ v ≠ u, a⁻¹ * p u v ≤ A u v ∧ A u v ≤ a * p u v)
    {i : L} (hi : i ∉ Q) :
    a ^ (-(2 * (Qᶜ.card : ℤ) - 1)) * wGraphExpectedHitTime p Q i ≤ wGraphExpectedHitTime A Q i ∧
      wGraphExpectedHitTime A Q i ≤ a ^ (2 * (Qᶜ.card : ℤ) - 1) * wGraphExpectedHitTime p Q i := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set r : ℕ := Qᶜ.card
  have hr : 1 ≤ r := Finset.card_pos.mpr ⟨i, Finset.mem_compl.mpr hi⟩
  let Dp := ∑ g ∈ wGraphFinset Q, wGraphWeight p Q g
  let DA := ∑ g ∈ wGraphFinset Q, wGraphWeight A Q g
  let Np := ∑ k ∈ Qᶜ, ∑ g ∈ wGraphPathFinset (insert k Q) i k, wGraphWeight p (insert k Q) g
  let NA := ∑ k ∈ Qᶜ, ∑ g ∈ wGraphPathFinset (insert k Q) i k, wGraphWeight A (insert k Q) g
  have hDp_pos : 0 < Dp := by
    dsimp only [Dp]; rw [← det_directedLaplacian_submatrix]
    exact directedLaplacian_submatrix_det_pos hQ hp
  have hA_pos : ∀ u ∉ Q, ∀ v ≠ u, 0 < A u v :=
    fun u hu v hv ↦ lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (hp u hu v hv)) (hA u hu v hv).left
  have hDA_pos : 0 < DA := by
    dsimp only [DA]; rw [← det_directedLaplacian_submatrix]
    exact directedLaplacian_submatrix_det_pos hQ hA_pos
  have hNp_nonneg : 0 ≤ Np := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun g hg ↦
    (wGraphWeight_pos p fun u hu ↦ hp u
      (fun hq ↦ Finset.mem_compl.mp hu (Finset.mem_insert_of_mem hq))
      (g u) ((mem_wGraphPathFinset.mp hg).left.apply_ne_self (Finset.mem_compl.mp hu))).le
  have hNA_nonneg : 0 ≤ NA := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun g hg ↦
    (wGraphWeight_pos A fun u hu ↦
      hA_pos u (fun hq ↦ Finset.mem_compl.mp hu (Finset.mem_insert_of_mem hq))
        (g u) ((mem_wGraphPathFinset.mp hg).left.apply_ne_self (Finset.mem_compl.mp hu))).le
  have hD_bounds : (a ^ r)⁻¹ * Dp ≤ DA ∧ DA ≤ a ^ r * Dp := by
    refine ⟨?_, ?_⟩
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g hg ↦
        (wGraphWeight_stability_bounds ha hp hA Finset.Subset.rfl (mem_wGraphFinset.mp hg)).left
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g hg ↦
        (wGraphWeight_stability_bounds ha hp hA Finset.Subset.rfl (mem_wGraphFinset.mp hg)).right
  have hN_bounds : (a ^ (r - 1))⁻¹ * Np ≤ NA ∧ NA ≤ a ^ (r - 1) * Np := by
    have hcard (k : L) (hk : k ∈ Qᶜ) : (insert k Q)ᶜ.card = r - 1 := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem hk]
    refine ⟨?_, ?_⟩ <;> dsimp only [Np, NA] <;> simp_rw [Finset.mul_sum] <;>
      refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun g hg ↦ ?_
    · have hst := (wGraphWeight_stability_bounds ha hp hA (Finset.subset_insert k Q)
        (mem_wGraphPathFinset.mp hg).left).left
      rwa [hcard k hk] at hst
    · have hst := (wGraphWeight_stability_bounds ha hp hA (Finset.subset_insert k Q)
        (mem_wGraphPathFinset.mp hg).left).right
      rwa [hcard k hk] at hst
  have hexp_pos : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hpow_hi : a ^ (2 * (r : ℤ) - 1) = a ^ (2 * r - 1) := by rw [← hexp_pos, zpow_natCast]
  have hpow_lo : a ^ (-(2 * (r : ℤ) - 1)) = (a ^ (2 * r - 1))⁻¹ := by
    rw [_root_.zpow_neg, hpow_hi]
  rw [wGraphExpectedHitTime_def, wGraphExpectedHitTime_def]
  change a ^ (-(2 * (r : ℤ) - 1)) * (Np / Dp) ≤ NA / DA ∧
    NA / DA ≤ a ^ (2 * (r : ℤ) - 1) * (Np / Dp)
  rw [hpow_lo, hpow_hi]
  have hsplit : 2 * r - 1 = (r - 1) + r := by omega
  constructor
  · calc
      (a ^ (2 * r - 1))⁻¹ * (Np / Dp) = ((a ^ (r - 1))⁻¹ * Np) / (a ^ r * Dp) := by
        rw [hsplit, pow_add, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ NA / (a ^ r * Dp) :=
        div_le_div_of_nonneg_right hN_bounds.left (mul_nonneg (pow_nonneg ha_pos.le _) hDp_pos.le)
      _ ≤ NA / DA := div_le_div_of_nonneg_left hNA_nonneg hDA_pos hD_bounds.right
  · calc
      NA / DA ≤ (a ^ (r - 1) * Np) / DA := div_le_div_of_nonneg_right hN_bounds.right hDA_pos.le
      _ ≤ (a ^ (r - 1) * Np) / ((a ^ r)⁻¹ * Dp) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ha_pos.le _) hNp_nonneg)
          (mul_pos (inv_pos.mpr (pow_pos ha_pos _)) hDp_pos) hD_bounds.left
      _ = a ^ (2 * r - 1) * (Np / Dp) := by rw [hsplit, pow_add]; field_simp

end WeightStability

/-! ### Uniform Finiteness and Partitioned Markov Chain Bounds -/

section PartitionedMarkovBounds

variable {E L : Type*} [MeasurableSpace E] [Fintype L] [DecidableEq L]

lemma meanSetHittingTime_partition_le_inv_min (κ : Kernel E E) [IsMarkovKernel κ]
    (part : OrderedPartition E L) (hne : ∀ i : L, (part.parts i).Nonempty)
    {Q : Finset L} (hQ : Q.Nonempty) (hU : Qᶜ.Nonempty)
    {p : Matrix L L ℝ} (hp : ∀ i ∉ Q, ∀ j ≠ i, 0 < p i j)
    {a : ℝ} (ha : 1 ≤ a)
    (hbound : ∀ i ∉ Q, ∀ j ≠ i, ∀ x ∈ part.parts i,
      a⁻¹ * p i j ≤ (κ x).real (part.parts j) ∧ (κ x).real (part.parts j) ≤ a * p i j) :
    0 < (Qᶜ.inf' hU fun i ↦ a⁻¹ * ∑ j ∈ Q, p i j) ∧
      (Qᶜ.inf' hU fun i ↦ a⁻¹ * ∑ j ∈ Q, p i j) ≤ 1 ∧
      ∀ x : E, κ.meanSetHittingTime (partitionTargetSet part Q) x ≤
        ENNReal.ofReal (Qᶜ.inf' hU fun i ↦ a⁻¹ * ∑ j ∈ Q, p i j)⁻¹ := by
  classical
  set δ := Qᶜ.inf' hU fun i ↦ a⁻¹ * ∑ j ∈ Q, p i j
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro i hi
    have hiQ : i ∉ Q := Finset.mem_compl.mp hi
    exact mul_pos (inv_pos.mpr ha_pos)
      (Finset.sum_pos (fun j hj ↦ hp i hiQ j (fun hEq ↦ hiQ (hEq ▸ hj))) hQ)
  have hAQ_meas_eq (x : E) : κ x (partitionTargetSet part Q) = ∑ j ∈ Q, κ x (part.parts j) := by
    rw [partitionTargetSet_def]
    exact MeasureTheory.measure_biUnion_finset (fun j _ k _ hjk ↦ part.disjoint hjk)
      (fun j _ ↦ part.measurable j)
  have hAQ_real_eq (x : E) :
      (κ x).real (partitionTargetSet part Q) = ∑ j ∈ Q, (κ x).real (part.parts j) := by
    rw [Measure.real_def, hAQ_meas_eq, ENNReal.toReal_sum fun j _ ↦ measure_ne_top (κ x) _]; rfl
  have hδ_le_one : δ ≤ 1 := by
    rcases hU with ⟨i₀, hi₀⟩
    have hi₀Q : i₀ ∉ Q := Finset.mem_compl.mp hi₀
    rcases hne i₀ with ⟨x₀, hx₀⟩
    calc
      δ ≤ a⁻¹ * ∑ j ∈ Q, p i₀ j := Finset.inf'_le _ hi₀
      _ = ∑ j ∈ Q, a⁻¹ * p i₀ j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Q, (κ x₀).real (part.parts j) := Finset.sum_le_sum fun j hj ↦
        (hbound i₀ hi₀Q j (fun hEq ↦ hi₀Q (hEq ▸ hj)) x₀ hx₀).left
      _ = (κ x₀).real (partitionTargetSet part Q) := (hAQ_real_eq x₀).symm
      _ ≤ 1 := by
        have hle := MeasureTheory.measure_mono (Set.subset_univ (partitionTargetSet part Q))
          (μ := κ x₀)
        rw [measure_univ] at hle
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hAQ_meas : MeasurableSet (partitionTargetSet part Q) :=
    measurableSet_partitionTargetSet part Q
  let h : E → ℝ≥0∞ := fun x ↦ if x ∈ partitionTargetSet part Q then 0 else ENNReal.ofReal δ⁻¹
  have hh_meas : Measurable h := Measurable.ite hAQ_meas measurable_const measurable_const
  have hh_step : ∀ x ∉ partitionTargetSet part Q, 1 + ∫⁻ y, h y ∂(κ x) ≤ h x := by
    intro x hx
    have hx_part : x ∈ part.parts (part.partOf x) := part.mem_parts_partOf x
    have hiQ : part.partOf x ∉ Q :=
      fun hmem ↦ hx (subset_partitionTargetSet_of_mem part hmem hx_part)
    have hlow_real : δ ≤ (κ x).real (partitionTargetSet part Q) := by
      calc
        δ ≤ a⁻¹ * ∑ j ∈ Q, p (part.partOf x) j := Finset.inf'_le _ (Finset.mem_compl.mpr hiQ)
        _ = ∑ j ∈ Q, a⁻¹ * p (part.partOf x) j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Q, (κ x).real (part.parts j) := Finset.sum_le_sum fun j hj ↦
          (hbound (part.partOf x) hiQ j (fun hEq ↦ hiQ (hEq ▸ hj)) x hx_part).left
        _ = (κ x).real (partitionTargetSet part Q) := (hAQ_real_eq x).symm
    have hlow : ENNReal.ofReal δ ≤ κ x (partitionTargetSet part Q) := by
      rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hlow_real
    have hint : ∫⁻ y, h y ∂(κ x) = ENNReal.ofReal δ⁻¹ * κ x (partitionTargetSet part Q)ᶜ := by
      have h_eq : h = (partitionTargetSet part Q)ᶜ.indicator (fun _ ↦ ENNReal.ofReal δ⁻¹) := by
        ext y; simp only [h, Set.indicator_apply, Set.mem_compl_iff]; split_ifs <;> rfl
      rw [h_eq, MeasureTheory.lintegral_indicator hAQ_meas.compl, MeasureTheory.setLIntegral_const]
    have hcompl : κ x (partitionTargetSet part Q)ᶜ = 1 - κ x (partitionTargetSet part Q) :=
      MeasureTheory.prob_compl_eq_one_sub hAQ_meas
    have hx_val : h x = ENNReal.ofReal δ⁻¹ :=
      ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx hmem)
    rw [hint, hcompl, hx_val]
    have hsub : 1 - κ x (partitionTargetSet part Q) ≤ ENNReal.ofReal (1 - δ) := by
      calc
        1 - κ x (partitionTargetSet part Q) ≤ 1 - ENNReal.ofReal δ := tsub_le_tsub_left hlow 1
        _ = ENNReal.ofReal (1 - δ) := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ_pos.le]
    calc
      1 + ENNReal.ofReal δ⁻¹ * (1 - κ x (partitionTargetSet part Q))
          ≤ 1 + ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (1 - δ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub bot_le)
      _ = ENNReal.ofReal (1 + δ⁻¹ * (1 - δ)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (sub_nonneg.mpr hδ_le_one))]
      _ = ENNReal.ofReal δ⁻¹ := by
        congr 1; have hδ_ne : δ ≠ 0 := hδ_pos.ne'; field_simp; ring
  refine ⟨hδ_pos, hδ_le_one, fun x ↦ ?_⟩
  calc
    κ.meanSetHittingTime (partitionTargetSet part Q) x ≤ h x :=
      Kernel.meanSetHittingTime_le_of_superharmonic κ hAQ_meas hh_meas hh_step x
    _ ≤ ENNReal.ofReal δ⁻¹ := by dsimp only [h]; split_ifs <;> simp

private lemma directedLaplacian_submatrix_mulVec_apply (A : Matrix L L ℝ) (Q : Finset L)
    (v : L → ℝ) {i : L} (hi : i ∉ Q) :
    ((directedLaplacian A).submatrix
      (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ
        (fun u : {u : L // u ∉ Q} ↦ v u.val)) ⟨i, hi⟩ =
      (∑ j ∈ Q, A i j) * v i + ∑ j ∈ Qᶜ.erase i, A i j * (v i - v j) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum_split :
      ∑ j : {u : L // u ∉ Q}, (directedLaplacian A) i j.val * v j.val =
        (directedLaplacian A) i i * v i +
          ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : {u : L // u ∉ Q}),
            (directedLaplacian A) i j.val * v j.val :=
    (Finset.add_sum_erase Finset.univ
      (fun j : {u : L // u ∉ Q} ↦ (directedLaplacian A) i j.val * v j.val)
      (Finset.mem_univ ⟨i, hi⟩)).symm
  change ∑ j : {u : L // u ∉ Q}, (directedLaplacian A) i j.val * v j.val = _
  rw [hsum_split, directedLaplacian_apply_same]
  have hcompl_sub :
      ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : {u : L // u ∉ Q}),
          (directedLaplacian A) i j.val * v j.val =
        - ∑ j ∈ Qᶜ.erase i, A i j * v j := by
    have h1 :
        ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : {u : L // u ∉ Q}),
            (directedLaplacian A) i j.val * v j.val =
          ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : {u : L // u ∉ Q}), -(A i j.val * v j.val) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [directedLaplacian_apply_ne A (fun hEq ↦ (Finset.mem_erase.mp hj).left
          (Subtype.ext hEq.symm)), neg_mul]
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ (Finset.mem_erase.mp hj).left (Subtype.ext hEq),
          Finset.mem_compl.mpr j.property⟩)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq) (fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_compl] at hj
        exact ⟨⟨j, hj.right⟩, Finset.mem_erase.mpr
          ⟨fun hEq ↦ hj.left (congrArg Subtype.val hEq), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have huniv_erase : Finset.univ.erase i = Q ∪ Qᶜ.erase i := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
    constructor
    · intro hki; by_cases hkQ : k ∈ Q <;> [exact Or.inl hkQ; exact Or.inr ⟨hki, hkQ⟩]
    · rintro (hkQ | ⟨hki, _⟩)
      · exact fun hEq ↦ hi (hEq ▸ hkQ)
      · exact hki
  have hdisj : Disjoint Q (Qᶜ.erase i) := Finset.disjoint_left.mpr fun _ hkQ hk' ↦
    (Finset.mem_compl.mp (Finset.mem_erase.mp hk').right) hkQ
  rw [hcompl_sub, huniv_erase, Finset.sum_union hdisj, add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring

/-- **Sharp $W$-Graph Hitting-Time Bounds for Partitioned Markov Chains** (with exponent $2r - 1$,
where $r = |L \setminus Q|$, attained at $r = 1$). -/
theorem toReal_meanSetHittingTime_partition_bounds (κ : Kernel E E) [IsMarkovKernel κ]
    (part : OrderedPartition E L) (hne : ∀ i : L, (part.parts i).Nonempty)
    {Q : Finset L} (hQ : Q.Nonempty)
    {p : Matrix L L ℝ} (hp : ∀ i ∉ Q, ∀ j ≠ i, 0 < p i j)
    {a : ℝ} (ha : 1 ≤ a)
    (hbound : ∀ i ∉ Q, ∀ j ≠ i, ∀ x ∈ part.parts i,
      a⁻¹ * p i j ≤ (κ x).real (part.parts j) ∧ (κ x).real (part.parts j) ≤ a * p i j)
    {i : L} (hi : i ∉ Q) {x : E} (hx : x ∈ part.parts i) :
    κ.meanSetHittingTime (partitionTargetSet part Q) x ≠ ⊤ ∧
      a ^ (-(2 * (Qᶜ.card : ℤ) - 1)) *
          ((∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
            (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g)) ≤
        (κ.meanSetHittingTime (partitionTargetSet part Q) x).toReal ∧
      (κ.meanSetHittingTime (partitionTargetSet part Q) x).toReal ≤
        a ^ (2 * (Qᶜ.card : ℤ) - 1) *
          ((∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
            (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g)) := by
  have hU : Qᶜ.Nonempty := ⟨i, Finset.mem_compl.mpr hi⟩
  have hfin := meanSetHittingTime_partition_le_inv_min κ part hne hQ hU hp ha hbound
  rcases hfin with ⟨hδ_pos, _, hm_le⟩
  set A_Q := partitionTargetSet part Q
  have hm_ne_top : ∀ y : E, κ.meanSetHittingTime A_Q y ≠ ⊤ :=
    fun y ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm_le y)
  let mReal : E → ℝ := fun y ↦ (κ.meanSetHittingTime A_Q y).toReal
  have hmReal_nonneg : ∀ y : E, 0 ≤ mReal y := fun _ ↦ ENNReal.toReal_nonneg
  have hmReal_le : ∀ y : E, mReal y ≤ (Qᶜ.inf' hU fun u ↦ a⁻¹ * ∑ j ∈ Q, p u j)⁻¹ :=
    fun y ↦ ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr hδ_pos.le) (hm_le y)
  let M_sup : L → ℝ := fun u ↦ sSup (mReal '' part.parts u)
  let M_inf : L → ℝ := fun u ↦ sInf (mReal '' part.parts u)
  have hle_M_sup : ∀ u : L, ∀ y ∈ part.parts u, mReal y ≤ M_sup u := fun u y hy ↦
    le_csSup ⟨_, Set.forall_mem_image.mpr fun z _ ↦ hmReal_le z⟩ ⟨y, hy, rfl⟩
  have hM_inf_le : ∀ u : L, ∀ y ∈ part.parts u, M_inf u ≤ mReal y := fun u y hy ↦
    csInf_le ⟨0, Set.forall_mem_image.mpr fun z _ ↦ hmReal_nonneg z⟩ ⟨y, hy, rfl⟩
  have hM_sup_nonneg : ∀ u : L, 0 ≤ M_sup u := fun u ↦
    let ⟨y, hy⟩ := hne u; (hmReal_nonneg y).trans (hle_M_sup u y hy)
  have hM_inf_nonneg : ∀ u : L, 0 ≤ M_inf u := fun u ↦
    le_csInf ((hne u).image mReal) (Set.forall_mem_image.mpr fun y _ ↦ hmReal_nonneg y)
  have hAQ_meas : MeasurableSet A_Q := measurableSet_partitionTargetSet part Q
  have hstep_bounds : ∀ u ∉ Q, ∀ y ∈ part.parts u,
      1 + ∑ j ∈ Qᶜ, (κ y).real (part.parts j) * M_inf j ≤ mReal y ∧
        mReal y ≤ 1 + ∑ j ∈ Qᶜ, (κ y).real (part.parts j) * M_sup j := by
    intro u hu y hy
    have hpoiss := Kernel.meanSetHittingTime_eq_one_add_lintegral κ hAQ_meas
      (notMem_partitionTargetSet_of_mem hu hy)
    rw [part.lintegral_eq_sum (κ y)] at hpoiss
    have hQ_zero : ∀ j ∈ Q, ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) = 0 := by
      intro j hj
      rw [MeasureTheory.setLIntegral_congr_fun (part.measurable j) fun z hz ↦
        Kernel.meanSetHittingTime_eq_zero_of_mem κ hAQ_meas
          (subset_partitionTargetSet_of_mem part hj hz)]
      simp
    have hsplit_sum :
        ∑ j : L, ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) =
          ∑ j ∈ Qᶜ, ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) := by
      rw [← Finset.sum_compl_add_sum Q
        (fun j ↦ ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y)),
        Finset.sum_eq_zero hQ_zero, add_zero]
    rw [hsplit_sum] at hpoiss
    have hterm_le (j : L) :
        ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) ≤
          ENNReal.ofReal (M_sup j) * κ y (part.parts j) := by
      calc
        ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y)
            ≤ ∫⁻ _ in part.parts j, ENNReal.ofReal (M_sup j) ∂(κ y) :=
              MeasureTheory.setLIntegral_mono' (part.measurable j) fun z hz ↦ by
                rw [← ENNReal.ofReal_toReal (hm_ne_top z)]
                exact ENNReal.ofReal_le_ofReal (hle_M_sup j z hz)
        _ = ENNReal.ofReal (M_sup j) * κ y (part.parts j) := MeasureTheory.setLIntegral_const _ _
    have hle_term (j : L) :
        ENNReal.ofReal (M_inf j) * κ y (part.parts j) ≤
          ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) := by
      calc
        ENNReal.ofReal (M_inf j) * κ y (part.parts j)
            = ∫⁻ _ in part.parts j, ENNReal.ofReal (M_inf j) ∂(κ y) :=
              (MeasureTheory.setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in part.parts j, κ.meanSetHittingTime A_Q z ∂(κ y) :=
              MeasureTheory.setLIntegral_mono' (part.measurable j) fun z hz ↦ by
                rw [← ENNReal.ofReal_toReal (hm_ne_top z)]
                exact ENNReal.ofReal_le_ofReal (hM_inf_le j z hz)
    have hfin_sup (j : L) : ENNReal.ofReal (M_sup j) * κ y (part.parts j) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hfin_inf (j : L) : ENNReal.ofReal (M_inf j) * κ y (part.parts j) ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top (hfin_sup j) (hterm_le j)) (hle_term j)
    have htoReal_le : mReal y ≤ 1 + ∑ j ∈ Qᶜ, (κ y).real (part.parts j) * M_sup j := by
      have h1 : κ.meanSetHittingTime A_Q y ≤
          1 + ∑ j ∈ Qᶜ, ENNReal.ofReal (M_sup j) * κ y (part.parts j) :=
        hpoiss ▸ add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hterm_le j)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr fun j _ ↦ hfin_sup j⟩) h1
      rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin_sup j),
        ENNReal.toReal_one, ENNReal.toReal_sum fun j _ ↦ hfin_sup j] at h2
      refine h2.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM_sup_nonneg j), mul_comm]; rfl
    have hle_toReal : 1 + ∑ j ∈ Qᶜ, (κ y).real (part.parts j) * M_inf j ≤ mReal y := by
      have h1 : 1 + ∑ j ∈ Qᶜ, ENNReal.ofReal (M_inf j) * κ y (part.parts j) ≤
          κ.meanSetHittingTime A_Q y :=
        hpoiss ▸ add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hle_term j)
      have h2 := ENNReal.toReal_mono (hm_ne_top y) h1
      rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin_inf j),
        ENNReal.toReal_one, ENNReal.toReal_sum fun j _ ↦ hfin_inf j] at h2
      refine le_of_eq_of_le ?_ h2
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM_inf_nonneg j), mul_comm]; rfl
    exact ⟨hle_toReal, htoReal_le⟩
  have hsum_real_one (y : E) : ∑ j : L, (κ y).real (part.parts j) = 1 := by
    have h1 := congrArg ENNReal.toReal (part.sum_measure_eq_one (κ y))
    rwa [ENNReal.toReal_sum fun j _ ↦ measure_ne_top (κ y) _, ENNReal.toReal_one] at h1
  have hrewrite (y : E) {u : L} (hu : u ∉ Q) (v : L → ℝ) :
      1 + ∑ j ∈ Qᶜ, (κ y).real (part.parts j) * v j =
        1 + v u - (∑ j ∈ Q, (κ y).real (part.parts j)) * v u +
          ∑ j ∈ Qᶜ.erase u, (κ y).real (part.parts j) * (v j - v u) := by
    have hsplit1 := (Finset.sum_compl_add_sum Q fun j ↦ (κ y).real (part.parts j)).symm
    rw [hsum_real_one y] at hsplit1
    have hsplit2 := (Finset.add_sum_erase Qᶜ (fun j ↦ (κ y).real (part.parts j))
      (Finset.mem_compl.mpr hu)).symm
    have hself : (κ y).real (part.parts u) =
        1 - ∑ j ∈ Q, (κ y).real (part.parts j) -
          ∑ j ∈ Qᶜ.erase u, (κ y).real (part.parts j) := by linarith
    rw [← Finset.add_sum_erase Qᶜ (fun j ↦ (κ y).real (part.parts j) * v j)
      (Finset.mem_compl.mpr hu), hself]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  let A_hi : Matrix L L ℝ := Matrix.of fun u v ↦
    if u ∉ Q ∧ v ≠ u then if v ∉ Q ∧ M_sup u ≤ M_sup v then a * p u v else a⁻¹ * p u v else 0
  let A_lo : Matrix L L ℝ := Matrix.of fun u v ↦
    if u ∉ Q ∧ v ≠ u then if v ∉ Q ∧ M_inf u ≤ M_inf v then a⁻¹ * p u v else a * p u v else 0
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hinv_le_a : a⁻¹ ≤ a := (inv_le_one_of_one_le₀ ha).trans ha
  have hA_hi_stab : ∀ u ∉ Q, ∀ v ≠ u, a⁻¹ * p u v ≤ A_hi u v ∧ A_hi u v ≤ a * p u v := by
    intro u hu v hv
    simp only [A_hi, Matrix.of_apply, hu, hv, not_false_eq_true, ne_eq, and_self, ↓reduceIte]
    split_ifs
    · exact ⟨mul_le_mul_of_nonneg_right hinv_le_a (hp u hu v hv).le, le_rfl⟩
    · exact ⟨le_rfl, mul_le_mul_of_nonneg_right hinv_le_a (hp u hu v hv).le⟩
  have hA_lo_stab : ∀ u ∉ Q, ∀ v ≠ u, a⁻¹ * p u v ≤ A_lo u v ∧ A_lo u v ≤ a * p u v := by
    intro u hu v hv
    simp only [A_lo, Matrix.of_apply, hu, hv, not_false_eq_true, ne_eq, and_self, ↓reduceIte]
    split_ifs
    · exact ⟨le_rfl, mul_le_mul_of_nonneg_right hinv_le_a (hp u hu v hv).le⟩
    · exact ⟨mul_le_mul_of_nonneg_right hinv_le_a (hp u hu v hv).le, le_rfl⟩
  have hA_hi_pos : ∀ u ∉ Q, ∀ v ≠ u, 0 < A_hi u v := fun u hu v hv ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (hp u hu v hv)) (hA_hi_stab u hu v hv).left
  have hA_lo_pos : ∀ u ∉ Q, ∀ v ≠ u, 0 < A_lo u v := fun u hu v hv ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr ha_pos) (hp u hu v hv)) (hA_lo_stab u hu v hv).left
  have hM_sup_mulVec : ∀ u : {u : L // u ∉ Q},
      ((directedLaplacian A_hi).submatrix
        (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ
        (fun w : {u : L // u ∉ Q} ↦ M_sup w.val)) u ≤ 1 := by
    intro ⟨u, huQ⟩
    have hmul := directedLaplacian_submatrix_mulVec_apply A_hi Q M_sup huQ
    have hy_le : ∀ y ∈ part.parts u, mReal y ≤ 1 + M_sup u -
        ((directedLaplacian A_hi).submatrix
          (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ
          (fun w : {u : L // u ∉ Q} ↦ M_sup w.val)) ⟨u, huQ⟩ := by
      intro y hy
      have h1 := (hstep_bounds u huQ y hy).right
      rw [hrewrite y huQ M_sup] at h1
      refine h1.trans ?_
      rw [hmul]
      have hQ_term : (∑ j ∈ Q, A_hi u j) * M_sup u ≤
          (∑ j ∈ Q, (κ y).real (part.parts j)) * M_sup u := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_) (hM_sup_nonneg u)
        have hju : j ≠ u := fun hEq ↦ huQ (hEq ▸ hj)
        have hval : A_hi u j = a⁻¹ * p u j := by simp [A_hi, huQ, hju, hj]
        exact hval ▸ (hbound u huQ j hju y hy).left
      have hU_term : ∑ j ∈ Qᶜ.erase u, (κ y).real (part.parts j) * (M_sup j - M_sup u) ≤
          ∑ j ∈ Qᶜ.erase u, A_hi u j * (M_sup j - M_sup u) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hju : j ≠ u := (Finset.mem_erase.mp hj).left
        have hjQ : j ∉ Q := Finset.mem_compl.mp (Finset.mem_erase.mp hj).right
        by_cases hle : M_sup u ≤ M_sup j
        · have hval : A_hi u j = a * p u j := by simp [A_hi, huQ, hju, hjQ, hle]
          exact hval ▸ mul_le_mul_of_nonneg_right
            (hbound u huQ j hju y hy).right (sub_nonneg.mpr hle)
        · have hval : A_hi u j = a⁻¹ * p u j := by simp [A_hi, huQ, hju, hle]
          exact hval ▸ mul_le_mul_of_nonpos_right (hbound u huQ j hju y hy).left
            (sub_neg.mpr (lt_of_not_ge hle)).le
      have hneg : -∑ j ∈ Qᶜ.erase u, A_hi u j * (M_sup u - M_sup j) =
          ∑ j ∈ Qᶜ.erase u, A_hi u j * (M_sup j - M_sup u) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hsup_le := csSup_le ((hne u).image mReal) (Set.forall_mem_image.mpr hy_le)
    linarith
  have hM_inf_mulVec : ∀ u : {u : L // u ∉ Q},
      1 ≤ ((directedLaplacian A_lo).submatrix
        (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ
        (fun w : {u : L // u ∉ Q} ↦ M_inf w.val)) u := by
    intro ⟨u, huQ⟩
    have hmul := directedLaplacian_submatrix_mulVec_apply A_lo Q M_inf huQ
    have hle_y : ∀ y ∈ part.parts u, 1 + M_inf u -
        ((directedLaplacian A_lo).submatrix
          (Subtype.val : {u : L // u ∉ Q} → L) (Subtype.val : {u : L // u ∉ Q} → L) *ᵥ
          (fun w : {u : L // u ∉ Q} ↦ M_inf w.val)) ⟨u, huQ⟩ ≤ mReal y := by
      intro y hy
      have h1 := (hstep_bounds u huQ y hy).left
      rw [hrewrite y huQ M_inf] at h1
      refine le_trans ?_ h1
      rw [hmul]
      have hQ_term : (∑ j ∈ Q, (κ y).real (part.parts j)) * M_inf u ≤
          (∑ j ∈ Q, A_lo u j) * M_inf u := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_) (hM_inf_nonneg u)
        have hju : j ≠ u := fun hEq ↦ huQ (hEq ▸ hj)
        have hval : A_lo u j = a * p u j := by simp [A_lo, huQ, hju, hj]
        exact hval ▸ (hbound u huQ j hju y hy).right
      have hU_term : ∑ j ∈ Qᶜ.erase u, A_lo u j * (M_inf j - M_inf u) ≤
          ∑ j ∈ Qᶜ.erase u, (κ y).real (part.parts j) * (M_inf j - M_inf u) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hju : j ≠ u := (Finset.mem_erase.mp hj).left
        have hjQ : j ∉ Q := Finset.mem_compl.mp (Finset.mem_erase.mp hj).right
        by_cases hle : M_inf u ≤ M_inf j
        · have hval : A_lo u j = a⁻¹ * p u j := by simp [A_lo, huQ, hju, hjQ, hle]
          exact hval ▸ mul_le_mul_of_nonneg_right
            (hbound u huQ j hju y hy).left (sub_nonneg.mpr hle)
        · have hval : A_lo u j = a * p u j := by simp [A_lo, huQ, hju, hle]
          exact hval ▸ mul_le_mul_of_nonpos_right (hbound u huQ j hju y hy).right
            (sub_neg.mpr (lt_of_not_ge hle)).le
      have hneg : -∑ j ∈ Qᶜ.erase u, A_lo u j * (M_inf u - M_inf j) =
          ∑ j ∈ Qᶜ.erase u, A_lo u j * (M_inf j - M_inf u) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hle_inf := le_csInf ((hne u).image mReal) (Set.forall_mem_image.mpr hle_y)
    linarith
  have hcomp_hi := le_wGraphExpectedHitTime_of_directedLaplacian_mulVec_le hQ hA_hi_pos
    hM_sup_mulVec ⟨i, hi⟩
  have hcomp_lo := wGraphExpectedHitTime_le_of_le_directedLaplacian_mulVec hQ hA_lo_pos
    hM_inf_mulVec ⟨i, hi⟩
  have hstab_hi := (wGraphExpectedHitTime_stability hQ ha hp hA_hi_stab hi).right
  have hstab_lo := (wGraphExpectedHitTime_stability hQ ha hp hA_lo_stab hi).left
  rw [div_sum_wGraphWeight_eq_wGraphExpectedHitTime p Q hi]
  exact ⟨hm_ne_top x, hstab_lo.trans (hcomp_lo.trans (hM_inf_le i x hx)),
    (hle_M_sup i x hx).trans (hcomp_hi.trans hstab_hi)⟩

/-- **Freidlin–Wentzell (1998, Chapter 6, §3, Lemma 3.4)**: Expected hitting-time bounds via
$W$-graphs for partitioned Markov chains, with exponent $3 \cdot 4^r$ where
$r = |L \setminus Q| \ge 1$. -/
theorem freidlinWentzell_partitioned_hittingTime_bounds (κ : Kernel E E) [IsMarkovKernel κ]
    (part : OrderedPartition E L) (hne : ∀ i : L, (part.parts i).Nonempty)
    {Q : Finset L} (hQ : Q.Nonempty)
    {p : Matrix L L ℝ} (hp : ∀ i ∉ Q, ∀ j ≠ i, 0 < p i j)
    {a : ℝ} (ha : 1 ≤ a)
    (hbound : ∀ i ∉ Q, ∀ j ≠ i, ∀ x ∈ part.parts i,
      a⁻¹ * p i j ≤ (κ x).real (part.parts j) ∧ (κ x).real (part.parts j) ≤ a * p i j)
    {i : L} (hi : i ∉ Q) {x : E} (hx : x ∈ part.parts i) :
    κ.meanSetHittingTime (partitionTargetSet part Q) x ≠ ⊤ ∧
      a ^ (-(3 * (4 ^ Qᶜ.card : ℤ))) *
          ((∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
            (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g)) ≤
        (κ.meanSetHittingTime (partitionTargetSet part Q) x).toReal ∧
      (κ.meanSetHittingTime (partitionTargetSet part Q) x).toReal ≤
        a ^ (3 * 4 ^ Qᶜ.card) *
          ((∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
            (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g)) := by
  rcases toReal_meanSetHittingTime_partition_bounds κ part hne hQ hp ha hbound hi hx with
    ⟨hsharp_fin, hsharp_lo, hsharp_hi⟩
  have hr : 1 ≤ Qᶜ.card := Finset.card_pos.mpr ⟨i, Finset.mem_compl.mpr hi⟩
  have hpow_nat : 2 * Qᶜ.card - 1 ≤ 3 * 4 ^ Qᶜ.card := by
    have h4 : ∀ n : ℕ, 1 ≤ n → 2 * n - 1 ≤ 4 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        rw [pow_succ]; omega
    exact (h4 Qᶜ.card hr).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hpow_int : 2 * (Qᶜ.card : ℤ) - 1 ≤ 3 * (4 ^ Qᶜ.card : ℤ) := by
    have := Int.ofNat_le.mpr hpow_nat; push_cast at this; omega
  have hratio_nonneg : 0 ≤ (∑ g ∈ nonhittingGraphFinset Q i, edgeGraphWeight p g) /
      (∑ g ∈ wGraphFinset Q, wGraphWeight p Q g) := by
    rw [div_sum_wGraphWeight_eq_wGraphExpectedHitTime p Q hi]
    exact (wGraphExpectedHitTime_pos hQ hp hi).le
  have hz_hi : a ^ (2 * (Qᶜ.card : ℤ) - 1) ≤ a ^ (3 * 4 ^ Qᶜ.card) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ ha (by push_cast; exact hpow_int)
  have hz_lo : a ^ (-(3 * (4 ^ Qᶜ.card : ℤ))) ≤ a ^ (-(2 * (Qᶜ.card : ℤ) - 1)) :=
    zpow_le_zpow_right₀ ha (neg_le_neg hpow_int)
  exact ⟨hsharp_fin, (mul_le_mul_of_nonneg_right hz_lo hratio_nonneg).trans hsharp_lo,
    hsharp_hi.trans (mul_le_mul_of_nonneg_right hz_hi hratio_nonneg)⟩

/-- Exact recovery at $a = 1$: when the cell-to-cell transition probabilities are constant on
each transient cell `part.parts i`, the expected hitting time equals `wGraphExpectedHitTime p Q i`.
-/
theorem toReal_meanSetHittingTime_partition_eq_of_one (κ : Kernel E E) [IsMarkovKernel κ]
    (part : OrderedPartition E L) (hne : ∀ i : L, (part.parts i).Nonempty)
    {Q : Finset L} (hQ : Q.Nonempty)
    {p : Matrix L L ℝ} (hp : ∀ i ∉ Q, ∀ j ≠ i, 0 < p i j)
    (hbound : ∀ i ∉ Q, ∀ j ≠ i, ∀ x ∈ part.parts i, (κ x).real (part.parts j) = p i j)
    {i : L} (hi : i ∉ Q) {x : E} (hx : x ∈ part.parts i) :
    κ.meanSetHittingTime (partitionTargetSet part Q) x ≠ ⊤ ∧
      (κ.meanSetHittingTime (partitionTargetSet part Q) x).toReal =
        wGraphExpectedHitTime p Q i := by
  have hbound' : ∀ u ∉ Q, ∀ v ≠ u, ∀ y ∈ part.parts u,
      (1 : ℝ)⁻¹ * p u v ≤ (κ y).real (part.parts v) ∧
        (κ y).real (part.parts v) ≤ (1 : ℝ) * p u v := fun u hu v hv y hy ↦ by
    rw [hbound u hu v hv y hy, inv_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
  have h := toReal_meanSetHittingTime_partition_bounds κ part hne hQ hp le_rfl hbound' hi hx
  simp only [div_sum_wGraphWeight_eq_wGraphExpectedHitTime p Q hi, _root_.one_zpow, one_mul] at h
  exact ⟨h.left, le_antisymm h.right.right h.right.left⟩

end PartitionedMarkovBounds

/-! ### Three-State Sharpness Witness at $r = 1$ -/

section SharpnessWitness

private noncomputable def threePointSharpnessMatrix (a p01 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 - a⁻¹ * p01 else if j = 2 then a⁻¹ * p01 else 0
    else if i = 1 then if j = 1 then 1 - a * p01 else if j = 2 then a * p01 else 0
    else if j = 2 then 1 else 0

private lemma threePointSharpnessMatrix_nonneg {a p01 : ℝ} (ha : 1 ≤ a) (hp : 0 < p01)
    (hap : a * p01 ≤ 1) (i j : Fin 3) : 0 ≤ threePointSharpnessMatrix a p01 i j := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hinv_le : a⁻¹ * p01 ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ ha).trans ha) hp.le).trans hap
  have hinv_pos : 0 ≤ a⁻¹ * p01 := mul_nonneg (inv_nonneg.mpr ha_pos.le) hp.le
  have hmul_pos : 0 ≤ a * p01 := mul_nonneg ha_pos.le hp.le
  dsimp only [threePointSharpnessMatrix, Matrix.of_apply]; split_ifs <;> linarith

private lemma threePointSharpnessMatrix_row_sum (a p01 : ℝ) (i : Fin 3) :
    ∑ j : Fin 3, threePointSharpnessMatrix a p01 i j = 1 := by
  fin_cases i <;> simp [threePointSharpnessMatrix, Fin.sum_univ_three]

private noncomputable def threePointSharpnessRowStochastic {a p01 : ℝ} (ha : 1 ≤ a)
    (hp : 0 < p01) (hap : a * p01 ≤ 1) : Matrix.rowStochastic NNReal (Fin 3) :=
  ⟨Matrix.of fun i j ↦ ⟨threePointSharpnessMatrix a p01 i j,
      threePointSharpnessMatrix_nonneg ha hp hap i j⟩,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ bot_le, fun i ↦ by
      ext; push_cast; exact threePointSharpnessMatrix_row_sum a p01 i⟩⟩

private noncomputable def threePointSharpnessKernel {a p01 : ℝ} (ha : 1 ≤ a) (hp : 0 < p01)
    (hap : a * p01 ≤ 1) : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel (threePointSharpnessRowStochastic ha hp hap)

private instance instIsMarkovKernelThreePointSharpnessKernel {a p01 : ℝ} (ha : 1 ≤ a)
    (hp : 0 < p01) (hap : a * p01 ≤ 1) :
    IsMarkovKernel (threePointSharpnessKernel ha hp hap) := by
  dsimp only [threePointSharpnessKernel]; infer_instance

private lemma threePointSharpnessKernel_apply_singleton {a p01 : ℝ} (ha : 1 ≤ a) (hp : 0 < p01)
    (hap : a * p01 ≤ 1) (u v : Fin 3) :
    threePointSharpnessKernel ha hp hap u {v} =
      ENNReal.ofReal (threePointSharpnessMatrix a p01 u v) := by
  dsimp only [threePointSharpnessKernel]
  rw [Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (threePointSharpnessMatrix_nonneg ha hp hap u v)]
  rfl

private def threePointSharpnessPartition : OrderedPartition (Fin 3) (Fin 2) where
  parts i := if i = 0 then {0, 1} else {2}
  measurable _ := MeasurableSet.of_discrete
  pairwiseDisjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by fin_cases x <;> simp at hx1 hx2
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by fin_cases x <;> simp at hx1 hx2
    · exact absurd rfl hij
  iUnion_eq := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x <;> [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

private lemma threePointSharpnessPartition_nonempty (i : Fin 2) :
    (threePointSharpnessPartition.parts i).Nonempty := by
  fin_cases i
  · exact ⟨0, by simp [threePointSharpnessPartition]⟩
  · exact ⟨2, by simp [threePointSharpnessPartition]⟩

private lemma threePoint_diag_meanSetHittingTime {a p01 : ℝ} (ha : 1 ≤ a) (hp : 0 < p01)
    (hap : a * p01 ≤ 1) (x : Fin 3) (hx2 : x ≠ 2)
    (hfin0 : (threePointSharpnessKernel ha hp hap).meanSetHittingTime ({2} : Set (Fin 3)) 0 ≠ ⊤)
    (hfin1 : (threePointSharpnessKernel ha hp hap).meanSetHittingTime ({2} : Set (Fin 3)) 1 ≠ ⊤)
    (hdiag : ∀ y : Fin 3, y ≠ x → y ≠ 2 → threePointSharpnessMatrix a p01 x y = 0)
    (hpos : 0 < threePointSharpnessMatrix a p01 x 2) :
    ((threePointSharpnessKernel ha hp hap).meanSetHittingTime ({2} : Set (Fin 3)) x).toReal =
      (threePointSharpnessMatrix a p01 x 2)⁻¹ := by
  let κ := threePointSharpnessKernel ha hp hap
  have hAQ_meas : MeasurableSet ({2} : Set (Fin 3)) := MeasurableSet.of_discrete
  have hm2 : κ.meanSetHittingTime {2} 2 = 0 :=
    Kernel.meanSetHittingTime_eq_zero_of_mem κ hAQ_meas rfl
  have hpoiss := Kernel.meanSetHittingTime_eq_one_add_lintegral κ hAQ_meas hx2
  rw [lintegral_fintype] at hpoiss
  have hfin (y : Fin 3) : κ.meanSetHittingTime {2} y * κ x {y} ≠ ⊤ := by
    fin_cases y
    · exact ENNReal.mul_ne_top hfin0 (measure_ne_top _ _)
    · exact ENNReal.mul_ne_top hfin1 (measure_ne_top _ _)
    · simp [hm2]
  have hsum_fin : ∑ y : Fin 3, κ.meanSetHittingTime {2} y * κ x {y} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦ hfin y
  have hreal := congrArg ENNReal.toReal hpoiss
  rw [ENNReal.toReal_add ENNReal.one_ne_top hsum_fin, ENNReal.toReal_one,
    ENNReal.toReal_sum fun y _ ↦ hfin y] at hreal
  have hsum_eq :
      ∑ y : Fin 3, (κ.meanSetHittingTime {2} y * κ x {y}).toReal =
        (κ.meanSetHittingTime {2} x).toReal * threePointSharpnessMatrix a p01 x x := by
    have hsingle :
        ∀ y ∈ (Finset.univ : Finset (Fin 3)), y ≠ x →
          (κ.meanSetHittingTime {2} y * κ x {y}).toReal = 0 := by
      intro y _ hyx
      by_cases hy2 : y = 2
      · subst hy2; simp [hm2]
      · rw [ENNReal.toReal_mul, threePointSharpnessKernel_apply_singleton ha hp hap x y,
          hdiag y hyx hy2, ENNReal.ofReal_zero, ENNReal.toReal_zero, mul_zero]
    rw [Finset.sum_eq_single x hsingle (fun h ↦ False.elim (h (Finset.mem_univ x))),
      ENNReal.toReal_mul, threePointSharpnessKernel_apply_singleton ha hp hap x x,
      ENNReal.toReal_ofReal (threePointSharpnessMatrix_nonneg ha hp hap x x)]
  rw [hsum_eq] at hreal
  have hrow : threePointSharpnessMatrix a p01 x x + threePointSharpnessMatrix a p01 x 2 = 1 := by
    have hsum1 := threePointSharpnessMatrix_row_sum a p01 x
    rw [Fin.sum_univ_three] at hsum1
    match x with
    | 0 => have h01 := hdiag 1 (by decide) (by decide); linarith
    | 1 => have h10 := hdiag 0 (by decide) (by decide); linarith
    | 2 => exact absurd rfl hx2
  exact eq_inv_of_mul_eq_one_right (by nlinarith)

private lemma threePointSharpness_wGraphExpectedHitTime (p : Matrix (Fin 2) (Fin 2) ℝ) :
    wGraphExpectedHitTime p ({1} : Finset (Fin 2)) 0 = (p 0 1)⁻¹ := by
  let Q : Finset (Fin 2) := {1}
  have hcard : Qᶜ = ({0} : Finset (Fin 2)) := by ext k; fin_cases k <;> simp [Q]
  have hstar : wGraphFinset Q = {starWGraph Q 1} := by
    ext g; rw [mem_wGraphFinset, Finset.mem_singleton]
    constructor
    · intro hg; funext u
      match u with
      | 0 =>
        have hne0 : g 0 ≠ 0 := hg.apply_ne_self (by simp [Q])
        match h0 : g 0 with
        | 0 => exact absurd h0 hne0
        | 1 => rw [starWGraph_apply]; simp [Q]
      | 1 => rw [hg.apply_eq_of_mem (by simp [Q]), starWGraph_apply]; simp [Q]
    · rintro rfl; exact isWGraph_starWGraph (Finset.mem_singleton_self 1)
  have hinsert_univ : insert (0 : Fin 2) Q = Finset.univ := by ext k; fin_cases k <;> simp [Q]
  have hpath_univ : wGraphPathFinset (Finset.univ : Finset (Fin 2)) 0 0 = {id} := by
    ext g; rw [mem_wGraphPathFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, _⟩; funext u; exact hg.apply_eq_of_mem (Finset.mem_univ u)
    · rintro rfl
      exact ⟨IsWGraph.id_of_univ, IsWGraph.id_of_univ.wGraphSink_eq_of_mem (Finset.mem_univ 0)⟩
  rw [wGraphExpectedHitTime_def, hcard, Finset.sum_singleton, hinsert_univ, hpath_univ, hstar,
    Finset.sum_singleton, Finset.sum_singleton]
  have hw1 : wGraphWeight p Finset.univ id = 1 := by simp [wGraphWeight_def]
  have hw2 : wGraphWeight p Q (starWGraph Q 1) = p 0 1 := by
    rw [wGraphWeight_def, hcard, Finset.prod_singleton, starWGraph_apply]; simp [Q]
  rw [hw1, hw2, one_div]

/-- Attainment of both sharp bounds $a^{\pm(2r - 1)}$ at $r = 1$: for any $a \ge 1$ and
$p_{01} > 0$ with $a p_{01} \le 1$, there exists a three-state Markov kernel partitioned into two
nonempty cells (with target $Q = \{1\}$) whose expected hitting times from two states in cell `0`
attain both $a^{2r - 1} m_p(Q; 0)$ and $a^{-(2r - 1)} m_p(Q; 0)$. -/
theorem threePointSharpness_attainment {a p01 : ℝ} (ha : 1 ≤ a) (hp : 0 < p01)
    (hap : a * p01 ≤ 1) :
    ∃ (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ)
      (part : OrderedPartition (Fin 3) (Fin 2)) (p : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ x₁ : Fin 3),
      p 0 1 = p01 ∧
        (∀ i : Fin 2, (part.parts i).Nonempty) ∧
        (∀ i ∉ ({1} : Finset (Fin 2)), ∀ j ≠ i, 0 < p i j) ∧
        (∀ i ∉ ({1} : Finset (Fin 2)), ∀ j ≠ i, ∀ x ∈ part.parts i,
          a⁻¹ * p i j ≤ (κ x).real (part.parts j) ∧ (κ x).real (part.parts j) ≤ a * p i j) ∧
        x₀ ∈ part.parts 0 ∧ x₁ ∈ part.parts 0 ∧
        (κ.meanSetHittingTime (partitionTargetSet part {1}) x₀).toReal =
          a ^ (2 * (({1} : Finset (Fin 2))ᶜ.card : ℤ) - 1) * wGraphExpectedHitTime p {1} 0 ∧
        (κ.meanSetHittingTime (partitionTargetSet part {1}) x₁).toReal =
          a ^ (-(2 * (({1} : Finset (Fin 2))ᶜ.card : ℤ) - 1)) *
            wGraphExpectedHitTime p {1} 0 := by
  let κ := threePointSharpnessKernel ha hp hap
  let Q : Finset (Fin 2) := {1}
  let p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then p01 else 0
  let A_Q := partitionTargetSet threePointSharpnessPartition Q
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hp_pos : ∀ i ∉ Q, ∀ j ≠ i, 0 < p i j := by
    intro i hi j hj; fin_cases i <;> fin_cases j <;> simp_all [Q, p]
  have hκ_part1 (x : Fin 3) :
      (κ x).real (threePointSharpnessPartition.parts 1) = threePointSharpnessMatrix a p01 x 2 := by
    have hset : threePointSharpnessPartition.parts 1 = ({2} : Set (Fin 3)) := by
      simp [threePointSharpnessPartition]
    rw [hset, Measure.real_def, threePointSharpnessKernel_apply_singleton,
      ENNReal.toReal_ofReal (threePointSharpnessMatrix_nonneg ha hp hap x 2)]
  have hbound : ∀ i ∉ Q, ∀ j ≠ i, ∀ x ∈ threePointSharpnessPartition.parts i,
      a⁻¹ * p i j ≤ (κ x).real (threePointSharpnessPartition.parts j) ∧
        (κ x).real (threePointSharpnessPartition.parts j) ≤ a * p i j := by
    intro i hi j hj x hx
    have hi0 : i = 0 := by
      match i with
      | 0 => rfl
      | 1 => exact False.elim (hi (by simp [Q]))
    subst hi0
    have hj1 : j = 1 := by
      match j with
      | 0 => exact absurd rfl hj
      | 1 => rfl
    subst hj1
    rw [hκ_part1]
    have hx01 : x = 0 ∨ x = 1 := by simpa [threePointSharpnessPartition] using hx
    have hpval : p 0 1 = p01 := by simp [p]
    rw [hpval]
    rcases hx01 with rfl | rfl
    · refine ⟨by simp [threePointSharpnessMatrix], ?_⟩
      simp only [threePointSharpnessMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ ha).trans ha) hp.le
    · refine ⟨?_, by simp [threePointSharpnessMatrix]⟩
      simp only [threePointSharpnessMatrix, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ ha).trans ha) hp.le
  have hQ_ne : Q.Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hfin0 := (toReal_meanSetHittingTime_partition_bounds κ threePointSharpnessPartition
    threePointSharpnessPartition_nonempty hQ_ne hp_pos ha hbound (i := 0) (by simp [Q])
    (x := 0) (by simp [threePointSharpnessPartition])).left
  have hfin1 := (toReal_meanSetHittingTime_partition_bounds κ threePointSharpnessPartition
    threePointSharpnessPartition_nonempty hQ_ne hp_pos ha hbound (i := 0) (by simp [Q])
    (x := 1) (by simp [threePointSharpnessPartition])).left
  have hAQ_eq : A_Q = ({2} : Set (Fin 3)) := by
    ext z; simp [A_Q, Q, threePointSharpnessPartition]
  change κ.meanSetHittingTime A_Q 0 ≠ ⊤ at hfin0
  change κ.meanSetHittingTime A_Q 1 ≠ ⊤ at hfin1
  rw [hAQ_eq] at hfin0 hfin1
  have hm0_eq : (κ.meanSetHittingTime A_Q 0).toReal = a * p01⁻¹ := by
    rw [hAQ_eq, threePoint_diag_meanSetHittingTime ha hp hap 0 (by decide) hfin0 hfin1
      (fun y hy0 hy2 ↦ by fin_cases y <;> simp_all [threePointSharpnessMatrix])
      (by simp [threePointSharpnessMatrix, inv_pos.mpr ha_pos, hp])]
    have h02 : threePointSharpnessMatrix a p01 0 2 = a⁻¹ * p01 := by
      simp [threePointSharpnessMatrix]
    rw [h02, mul_inv, inv_inv]
  have hm1_eq : (κ.meanSetHittingTime A_Q 1).toReal = a⁻¹ * p01⁻¹ := by
    rw [hAQ_eq, threePoint_diag_meanSetHittingTime ha hp hap 1 (by decide) hfin0 hfin1
      (fun y hy1 hy2 ↦ by fin_cases y <;> simp_all [threePointSharpnessMatrix])
      (by simp [threePointSharpnessMatrix, ha_pos, hp])]
    have h12 : threePointSharpnessMatrix a p01 1 2 = a * p01 := by
      simp [threePointSharpnessMatrix]
    rw [h12, mul_inv]
  have hmp : wGraphExpectedHitTime p Q 0 = p01⁻¹ := by
    rw [threePointSharpness_wGraphExpectedHitTime]; simp [p]
  have hQcard : Qᶜ.card = 1 := by decide
  refine ⟨κ, instIsMarkovKernelThreePointSharpnessKernel ha hp hap, threePointSharpnessPartition,
    p, 0, 1, by simp [p], threePointSharpnessPartition_nonempty, hp_pos, hbound,
    by simp [threePointSharpnessPartition], by simp [threePointSharpnessPartition], ?_, ?_⟩
  · change (κ.meanSetHittingTime A_Q 0).toReal =
      a ^ (2 * (Qᶜ.card : ℤ) - 1) * wGraphExpectedHitTime p Q 0
    rw [hm0_eq, hmp, hQcard]; norm_num
  · change (κ.meanSetHittingTime A_Q 1).toReal =
      a ^ (-(2 * (Qᶜ.card : ℤ) - 1)) * wGraphExpectedHitTime p Q 0
    rw [hm1_eq, hmp, hQcard]; norm_num

/-- Unconditional non-vacuity witness for `toReal_meanSetHittingTime_partition_bounds` and
`threePointSharpness_attainment` with `a = 2`, `p01 = 1 / 4`. -/
example :
    ∃ (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ)
      (part : OrderedPartition (Fin 3) (Fin 2)) (x₀ x₁ : Fin 3),
      x₀ ∈ part.parts 0 ∧ x₁ ∈ part.parts 0 ∧
        (κ.meanSetHittingTime (partitionTargetSet part {1}) x₀).toReal = 8 ∧
        (κ.meanSetHittingTime (partitionTargetSet part {1}) x₁).toReal = 2 := by
  rcases threePointSharpness_attainment (a := 2) (p01 := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) with
    ⟨κ, hκ, part, p, x₀, x₁, hp01, _, _, _, hx₀, hx₁, h0, h1⟩
  have hcard : ({1} : Finset (Fin 2))ᶜ.card = 1 := by decide
  have hmp : wGraphExpectedHitTime p {1} 0 = 4 := by
    rw [threePointSharpness_wGraphExpectedHitTime, hp01]; norm_num
  refine ⟨κ, hκ, part, x₀, x₁, hx₀, hx₁, ?_, ?_⟩
  · rw [h0, hcard, hmp]; norm_num
  · rw [h1, hcard, hmp]; norm_num

end SharpnessWitness

end PaperLib.ProbabilityTheory
