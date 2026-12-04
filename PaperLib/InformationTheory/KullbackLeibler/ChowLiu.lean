/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Markov-Chain Data Processing and the Chow–Liu Spanning Tree Theorem

This module establishes the Markov-chain data-processing inequality for mutual information,
the exact Kullback–Leibler divergence decomposition for tree-Markov probability mass functions,
and the optimality and unique-tree recovery of Kruskal's greedy maximum-weight spanning tree
algorithm for Chow–Liu graphical model learning. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.treeMargMass`: univariate marginal mass $p_v(a)$ of a joint weight function
  $p$ on a finite product alphabet.
* `InformationTheory.treePairMass`: bivariate marginal mass $p_{u, v}(a, b)$ of a joint weight
  function $p$ on a finite product alphabet.
* `InformationTheory.treeMarkovMass`: tree-Markov factorization $q_{r, \mathrm{pa}}(x)$ of a joint
  weight function $p$ along a rooted parent map $(r, \mathrm{pa})$.

## Main results

* `InformationTheory.mutualInfoRV_le_of_condMutualInfoRV_eq_zero'`,
  `InformationTheory.mutualInfoRV_le_of_condMutualInfoRV_eq_zero_symm`: Markov-chain
  data-processing inequalities $I_P(X; Z) \le I_P(X; Y)$ and $I_P(X; Z) \le I_P(Y; Z)$ when
  $I_P(X; Z \mid Y) = 0$.
* `InformationTheory.klDiv_treeMarkovMass_eq`,
  `InformationTheory.klDiv_treeMarkovMass_le_iff`: exact KL-divergence decomposition for
  tree-Markov factorizations into marginal entropy terms minus pairwise mutual informations along
  tree edges, and equivalence between KL minimization and edge-weight maximization.
* `InformationTheory.chowLiu_kruskal_optimal`,
  `InformationTheory.chowLiu_kruskal_eq_unique_tree`: global weight optimality and unique-tree
  recovery of Kruskal's greedy maximum-weight spanning tree algorithm under path dominance.

## References

* C. K. Chow and C. N. Liu, *Approximating discrete probability distributions with dependence
  trees*, IEEE Trans. Inform. Theory **14** (1968), no. 3, 462–467,
  doi:10.1109/TIT.1968.1054142.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882X, ISBN 978-0-471-24195-9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph

namespace InformationTheory

section MarkovDPI

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace Ω]

/-- **Markov-Chain Data-Processing Inequality**: if $I_P(X; Z \mid Y) = 0$, then
$I_P(X; Z) \le I_P(X; Y)$. -/
theorem mutualInfoRV_le_of_condMutualInfoRV_eq_zero'
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hmarkov : condMutualInfoRV X Z Y P = 0) :
    mutualInfoRV X Z P ≤ mutualInfoRV X Y P := by
  have h1 : mutualInfoRV X Z P ≤ mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
    rw [mutualInfoRV_prod_right_eq_add hX hY hZ]
    exact le_self_add
  have h2 : mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P ≤
      mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P := by
    have hcomp : (fun ω ↦ (Y ω, Z ω)) = Prod.swap ∘ (fun ω ↦ (Z ω, Y ω)) := rfl
    rw [hcomp]
    exact mutualInfoRV_comp_le hX (hZ.prodMk hY) measurable_id measurable_swap
  have h3 : mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P = mutualInfoRV X Y P := by
    rw [mutualInfoRV_prod_right_eq_add hX hZ hY, hmarkov, add_zero]
  exact h1.trans (h2.trans_eq h3)

/-- Symmetric form of the Markov-chain data-processing inequality: if $I_P(X; Z \mid Y) = 0$,
then $I_P(X; Z) \le I_P(Y; Z)$. -/
theorem mutualInfoRV_le_of_condMutualInfoRV_eq_zero_symm
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hmarkov : condMutualInfoRV X Z Y P = 0) :
    mutualInfoRV X Z P ≤ mutualInfoRV Y Z P := by
  have hcomm : condMutualInfoRV Z X Y P = 0 := by
    rw [condMutualInfoRV_comm hZ hX hY, hmarkov]
  have hle := mutualInfoRV_le_of_condMutualInfoRV_eq_zero' hZ hY hX hcomm
  rwa [mutualInfoRV_comm hZ hX, mutualInfoRV_comm hZ hY] at hle

end MarkovDPI

section TreeFactorization

variable {V : Type*} [Fintype V] [DecidableEq V]
  {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- Univariate marginal probability mass at vertex `v` of a joint mass function `p`. -/
def treeMargMass (p : (∀ v, α v) → ℝ) (v : V) (a : α v) : ℝ :=
  ∑ x : ∀ w, α w, if x v = a then p x else 0

/-- Evaluation of `treeMargMass` as a filtered sum over configurations matching coordinate `v`. -/
@[simp]
theorem treeMargMass_apply (p : (∀ v, α v) → ℝ) (v : V) (a : α v) :
    treeMargMass p v a = ∑ x : ∀ w, α w, if x v = a then p x else 0 := by
  unfold treeMargMass; rfl

/-- Bivariate marginal probability mass at vertices `(u, v)` of a joint mass function `p`. -/
def treePairMass (p : (∀ v, α v) → ℝ) (u v : V) (a : α u) (b : α v) : ℝ :=
  ∑ x : ∀ w, α w, if x u = a ∧ x v = b then p x else 0

/-- Evaluation of `treePairMass` as a filtered sum over configurations matching coordinates
`(u, v)`. -/
@[simp]
theorem treePairMass_apply (p : (∀ v, α v) → ℝ) (u v : V) (a : α u) (b : α v) :
    treePairMass p u v a b = ∑ x : ∀ w, α w, if x u = a ∧ x v = b then p x else 0 := by
  unfold treePairMass; rfl

/-- Tree-Markov factorization $q_{r,\mathrm{pa}}(x)$ of a joint mass function `p` along a rooted
tree with root `r` and parent map `pa`. -/
def treeMarkovMass (p : (∀ v, α v) → ℝ) (r : V) (pa : V → V) (x : ∀ v, α v) : ℝ :=
  treeMargMass p r (x r) *
    ∏ v ∈ Finset.univ.erase r,
      treePairMass p v (pa v) (x v) (x (pa v)) / treeMargMass p (pa v) (x (pa v))

/-- Evaluation of `treeMarkovMass` as the product of the root marginal and parent-conditional
ratios. -/
@[simp]
theorem treeMarkovMass_apply (p : (∀ v, α v) → ℝ) (r : V) (pa : V → V) (x : ∀ v, α v) :
    treeMarkovMass p r pa x =
      treeMargMass p r (x r) *
        ∏ v ∈ Finset.univ.erase r,
          treePairMass p v (pa v) (x v) (x (pa v)) / treeMargMass p (pa v) (x (pa v)) := by
  unfold treeMarkovMass; rfl

private lemma treeMargMass_pos [∀ v, Nonempty (α v)] {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 < p x)
    (v : V) (a : α v) : 0 < treeMargMass p v a := by
  let x₀ : ∀ w, α w := fun w ↦ if hw : w = v then hw ▸ a else Classical.arbitrary (α w)
  have hx₀ : x₀ v = a := by simp [x₀]
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact le_of_lt (hp x)
    · exact le_rfl
  · simp [hx₀, hp x₀]

private lemma treePairMass_pos [∀ v, Nonempty (α v)] {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 < p x)
    {u v : V} (huv : u ≠ v) (a : α u) (b : α v) : 0 < treePairMass p u v a b := by
  let x₀ : ∀ w, α w := fun w ↦
    if hw : w = u then hw ▸ a
    else if hw' : w = v then hw' ▸ b
    else Classical.arbitrary (α w)
  have hxu : x₀ u = a := by simp [x₀]
  have hxv : x₀ v = b := by simp [x₀, huv.symm]
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact le_of_lt (hp x)
    · exact le_rfl
  · simp [hxu, hxv, hp x₀]

private lemma sum_mul_log_treeMargMass (p : (∀ v, α v) → ℝ) (v : V) :
    ∑ x : ∀ w, α w, p x * Real.log (treeMargMass p v (x v)) =
      ∑ a : α v, treeMargMass p v a * Real.log (treeMargMass p v a) := by
  have hsplit : ∀ x : ∀ w, α w,
      p x * Real.log (treeMargMass p v (x v)) =
        ∑ a : α v, if x v = a then p x * Real.log (treeMargMass p v a) else 0 :=
    fun x ↦ by simp
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [treeMargMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

private lemma sum_mul_log_treePairMass (p : (∀ v, α v) → ℝ) (u v : V) :
    ∑ x : ∀ w, α w, p x * Real.log (treePairMass p u v (x u) (x v) /
      (treeMargMass p u (x u) * treeMargMass p v (x v))) =
      ∑ a : α u, ∑ b : α v, treePairMass p u v a b *
        Real.log (treePairMass p u v a b / (treeMargMass p u a * treeMargMass p v b)) := by
  have hsplit : ∀ x : ∀ w, α w,
      p x * Real.log (treePairMass p u v (x u) (x v) /
        (treeMargMass p u (x u) * treeMargMass p v (x v))) =
        ∑ a : α u, ∑ b : α v,
          if x u = a ∧ x v = b then
            p x * Real.log (treePairMass p u v a b / (treeMargMass p u a * treeMargMass p v b))
          else 0 :=
    fun x ↦ by simp [ite_and]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [treePairMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- **Chow–Liu KL-Divergence Decomposition**: for a strictly positive joint mass function `p`
and a parent map `pa` with `pa v ≠ v` for `v ≠ r`, `discreteKLDiv p (treeMarkovMass p r pa)`
decomposes as $\sum_x p(x)\log p(x) - \sum_v \sum_a p_v(a)\log p_v(a) -
\sum_{v \ne r} D_{\mathrm{disc}}(p_{v,\mathrm{pa}(v)} \Vert p_v \otimes p_{\mathrm{pa}(v)})$. -/
theorem klDiv_treeMarkovMass_eq [∀ v, Nonempty (α v)]
    {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 < p x)
    (r : V) {pa : V → V} (hpa : ∀ v, v ≠ r → pa v ≠ v) :
    discreteKLDiv p (treeMarkovMass p r pa) =
      (∑ x : ∀ w, α w, p x * Real.log (p x)) -
      (∑ v : V, ∑ a : α v, treeMargMass p v a * Real.log (treeMargMass p v a)) -
      ∑ v ∈ Finset.univ.erase r,
        discreteKLDiv (Function.uncurry (treePairMass p v (pa v)))
          (fun z : α v × α (pa v) ↦ treeMargMass p v z.1 * treeMargMass p (pa v) z.2) := by
  -- Step 1: Pointwise log decomposition of `p x / treeMarkovMass p r pa x`.
  have hlog_x : ∀ x : ∀ w, α w,
      Real.log (p x / treeMarkovMass p r pa x) =
        Real.log (p x) - (∑ v : V, Real.log (treeMargMass p v (x v))) -
        ∑ v ∈ Finset.univ.erase r,
          Real.log (treePairMass p v (pa v) (x v) (x (pa v)) /
            (treeMargMass p v (x v) * treeMargMass p (pa v) (x (pa v)))) := by
    intro x
    have hpr : 0 < treeMargMass p r (x r) := treeMargMass_pos hp r (x r)
    have hterm_pos : ∀ v ∈ Finset.univ.erase r,
        0 < treePairMass p v (pa v) (x v) (x (pa v)) / treeMargMass p (pa v) (x (pa v)) := by
      intro v hv
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      exact div_pos (treePairMass_pos hp (hpa v hvr).symm _ _) (treeMargMass_pos hp _ _)
    have hprod_pos : 0 < ∏ v ∈ Finset.univ.erase r,
        treePairMass p v (pa v) (x v) (x (pa v)) / treeMargMass p (pa v) (x (pa v)) :=
      Finset.prod_pos hterm_pos
    rw [treeMarkovMass, Real.log_div (ne_of_gt (hp x)) (ne_of_gt (mul_pos hpr hprod_pos)),
      Real.log_mul (ne_of_gt hpr) (ne_of_gt hprod_pos),
      Real.log_prod (fun v hv ↦ ne_of_gt (hterm_pos v hv))]
    have hsum_v : ∑ v : V, Real.log (treeMargMass p v (x v)) =
        Real.log (treeMargMass p r (x r)) +
          ∑ v ∈ Finset.univ.erase r, Real.log (treeMargMass p v (x v)) :=
      (Finset.add_sum_erase Finset.univ (fun v ↦ Real.log (treeMargMass p v (x v)))
        (Finset.mem_univ r)).symm
    have hlog_pair : ∀ v ∈ Finset.univ.erase r,
        Real.log (treePairMass p v (pa v) (x v) (x (pa v)) / treeMargMass p (pa v) (x (pa v))) =
          Real.log (treePairMass p v (pa v) (x v) (x (pa v)) /
            (treeMargMass p v (x v) * treeMargMass p (pa v) (x (pa v)))) +
            Real.log (treeMargMass p v (x v)) := by
      intro v hv
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      have hp1 : 0 < treePairMass p v (pa v) (x v) (x (pa v)) :=
        treePairMass_pos hp (hpa v hvr).symm _ _
      have hm1 : 0 < treeMargMass p v (x v) := treeMargMass_pos hp v (x v)
      have hm2 : 0 < treeMargMass p (pa v) (x (pa v)) := treeMargMass_pos hp (pa v) (x (pa v))
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hm2),
        Real.log_div (ne_of_gt hp1) (ne_of_gt (mul_pos hm1 hm2)),
        Real.log_mul (ne_of_gt hm1) (ne_of_gt hm2)]
      ring
    rw [Finset.sum_congr rfl hlog_pair, Finset.sum_add_distrib, hsum_v]
    ring
  -- Step 2: Weight by `p x`, sum over all configurations, and marginalize each term.
  rw [discreteKLDiv_eq_sum]
  simp_rw [hlog_x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ sum_mul_log_treeMargMass p v
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sum_mul_log_treePairMass p v (pa v), discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    rfl

/-- Minimizing KL divergence over rooted parent maps is equivalent to maximizing the sum of
pairwise mutual informations along tree edges. -/
theorem klDiv_treeMarkovMass_le_iff [∀ v, Nonempty (α v)]
    {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 < p x)
    (r : V) {pa₁ pa₂ : V → V}
    (hpa₁ : ∀ v, v ≠ r → pa₁ v ≠ v) (hpa₂ : ∀ v, v ≠ r → pa₂ v ≠ v) :
    discreteKLDiv p (treeMarkovMass p r pa₁) ≤ discreteKLDiv p (treeMarkovMass p r pa₂) ↔
      (∑ v ∈ Finset.univ.erase r,
          discreteKLDiv (Function.uncurry (treePairMass p v (pa₂ v)))
            (fun z : α v × α (pa₂ v) ↦ treeMargMass p v z.1 * treeMargMass p (pa₂ v) z.2)) ≤
        (∑ v ∈ Finset.univ.erase r,
          discreteKLDiv (Function.uncurry (treePairMass p v (pa₁ v)))
            (fun z : α v × α (pa₁ v) ↦ treeMargMass p v z.1 * treeMargMass p (pa₁ v) z.2)) := by
  rw [klDiv_treeMarkovMass_eq hp r hpa₁, klDiv_treeMarkovMass_eq hp r hpa₂]
  constructor <;> intro h <;> linarith

end TreeFactorization

section ChowLiuKruskal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Chow–Liu Kruskal Optimality Theorem**: for any non-increasing edge weight ordering `σ` of
the complete graph on `V`, Kruskal's greedy algorithm produces a spanning tree maximizing total
weight, and matching the weight of any path-dominant spanning tree `T*`. -/
theorem chowLiu_kruskal_optimal [Nontrivial V]
    {m : ℕ} (w : Sym2 V → ℝ) (σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset)
    (hwσ : Antitone fun i ↦ w (σ i)) :
    (⊤ : SimpleGraph V).IsSpanningTree ((⊤ : SimpleGraph V).kruskalFinset σ) ∧
      (∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
        ∑ e ∈ T', w e ≤ ∑ e ∈ (⊤ : SimpleGraph V).kruskalFinset σ, w e) ∧
      (∀ T_star : Finset (Sym2 V),
        (⊤ : SimpleGraph V).IsSpanningTree T_star →
        (∀ ⦃u v : V⦄, s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet \ (T_star : Set (Sym2 V)) →
          ∀ p : (fromEdgeSet (T_star : Set (Sym2 V))).Walk u v, p.IsPath →
            ∀ e ∈ p.edges, w s(u, v) ≤ w e) →
        ∑ e ∈ (⊤ : SimpleGraph V).kruskalFinset σ, w e = ∑ e ∈ T_star, w e) := by
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  refine ⟨hconn.isSpanningTree_kruskalFinset σ, ?_, ?_⟩
  · intro T' hT'
    exact (⊤ : SimpleGraph V).sum_le_sum_kruskalFinset_of_isSpanningForest hwσ hT'.isSpanningForest
  · intro T_star hT_star hdom
    have hle1 : ∑ e ∈ T_star, w e ≤ ∑ e ∈ (⊤ : SimpleGraph V).kruskalFinset σ, w e :=
      (⊤ : SimpleGraph V).sum_le_sum_kruskalFinset_of_isSpanningForest hwσ
        hT_star.isSpanningForest
    have hmin_neg : ∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
        ∑ e ∈ T_star, (-w e) ≤ ∑ e ∈ T', (-w e) := by
      refine ((⊤ : SimpleGraph V).spanning_tree_min_cost_iff_cycle_optimality
        (fun e ↦ -w e) hT_star.1 hT_star.2).mpr ?_
      intro u v huv p hp e he
      exact neg_le_neg (hdom huv p hp e he)
    have hle2 : ∑ e ∈ (⊤ : SimpleGraph V).kruskalFinset σ, w e ≤ ∑ e ∈ T_star, w e := by
      have := hmin_neg ((⊤ : SimpleGraph V).kruskalFinset σ) (hconn.isSpanningTree_kruskalFinset σ)
      simpa [Finset.sum_neg_distrib] using this
    exact le_antisymm hle2 hle1

omit [Fintype V] [DecidableEq V] in
private lemma exists_edge_crosses_of_walk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S → ∃ e ∈ p.edges, e.Crosses S
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) _ p', hu, hv => by
    by_cases hw : w ∈ S
    · obtain ⟨e, he, hcr⟩ := exists_edge_crosses_of_walk p' hw hv
      exact ⟨e, List.mem_cons_of_mem _ he, hcr⟩
    · exact ⟨s(u, w), List.mem_cons_self, Sym2.crosses_mk_iff.mpr (.inl ⟨hu, hw⟩)⟩

/-- **Unique Chow–Liu Tree Recovery**: if `T_star` is a spanning tree of the complete graph on `V`
strictly dominating every non-tree edge along its unique tree path (`w s(u, v) < w e`), then
Kruskal's greedy algorithm with any non-increasing weight ordering `σ` recovers `T_star`
identically. -/
theorem chowLiu_kruskal_eq_unique_tree
    {m : ℕ} (w : Sym2 V → ℝ) (σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset)
    (hwσ : Antitone fun i ↦ w (σ i))
    {T_star : Finset (Sym2 V)} (hT_star : (⊤ : SimpleGraph V).IsSpanningTree T_star)
    (hstrict : ∀ ⦃u v : V⦄, s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet \ (T_star : Set (Sym2 V)) →
      ∀ p : (fromEdgeSet (T_star : Set (Sym2 V))).Walk u v, p.IsPath →
        ∀ e ∈ p.edges, w s(u, v) < w e) :
    (⊤ : SimpleGraph V).kruskalFinset σ = T_star := by
  classical
  set T_cl := (⊤ : SimpleGraph V).kruskalFinset σ
  by_contra hne
  -- Step 1: Pick an edge `s(u, v) ∈ T_cl \ T_star` and its unique path `p` in `T_star`.
  have hnonempty : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (Subsingleton.elim _ _)
  have hT_cl : (⊤ : SimpleGraph V).IsSpanningTree T_cl :=
    SimpleGraph.connected_top.isSpanningTree_kruskalFinset σ
  have hcard : T_cl.card = T_star.card := by
    rw [hT_cl.card_eq, hT_star.card_eq]
  have hnot_sub : ¬ T_cl ⊆ T_star := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
  obtain ⟨f, hf_cl, hf_not_star⟩ := Finset.not_subset.mp hnot_sub
  induction f using Sym2.ind with
  | _ u v =>
    have huv_top : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet := hT_cl.1 hf_cl
    have huv_ne : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj huv_top
    have huv_diff : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet \ (T_star : Set (Sym2 V)) :=
      ⟨huv_top, by simpa using hf_not_star⟩
    obtain ⟨p, hp⟩ := hT_star.2.connected.exists_isPath u v
    -- Step 2: Find an edge `e ∈ p.edges \ T_cl` crossing the fundamental cut of `s(u, v)`.
    set H_cl := fromEdgeSet (T_cl : Set (Sym2 V))
    have hadj_cl : H_cl.Adj u v := by
      rw [fromEdgeSet_adj]
      exact ⟨hf_cl, huv_ne⟩
    have hbr : H_cl.IsBridge s(u, v) :=
      isAcyclic_iff_forall_adj_isBridge.mp hT_cl.2.isAcyclic hadj_cl
    have hu_side : u ∈ (H_cl.edgeSide u v : Set V) :=
      Finset.mem_coe.mpr (self_mem_edgeSide H_cl u v)
    have hv_not_side : v ∉ (H_cl.edgeSide u v : Set V) := by
      intro hv
      have hmem : v ∈ (H_cl.edgeSide u v)ᶜ := by
        rw [hbr.compl_edgeSide hT_cl.2.connected.preconnected]
        exact self_mem_edgeSide H_cl v u
      exact Finset.mem_compl.mp hmem hv
    obtain ⟨e, he_p, hcr⟩ := exists_edge_crosses_of_walk p hu_side hv_not_side
    have he_star : e ∈ T_star := by
      have hadj_e := Walk.edges_subset_edgeSet p he_p
      rw [edgeSet_fromEdgeSet] at hadj_e
      exact hadj_e.1
    have he_top : e ∈ (⊤ : SimpleGraph V).edgeSet := hT_star.1 he_star
    have he_not_cl : e ∉ T_cl := by
      intro he_cl
      have he_edge_H : e ∈ H_cl.edgeSet := by
        rw [edgeSet_fromEdgeSet]
        exact ⟨he_cl, (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he_top⟩
      have heq : e = s(u, v) := (hT_cl.2.mem_and_crosses_edgeSide_iff_eq hadj_cl he_edge_H).mp hcr
      exact hf_not_star (heq ▸ he_star)
    -- Step 3: Exchange `s(u, v)` for `e` to obtain a strictly heavier spanning tree.
    have hT' : (⊤ : SimpleGraph V).IsSpanningTree
        (((T_cl \ {s(u, v)}) ∪ {e} : Finset (Sym2 V)) : Set (Sym2 V)) :=
      hT_cl.sdiff_singleton_union_singleton_of_crosses_edgeSide hf_cl he_top he_not_cl hcr
    have hle_opt : ∑ g ∈ (T_cl \ {s(u, v)}) ∪ {e}, w g ≤ ∑ g ∈ T_cl, w g :=
      (⊤ : SimpleGraph V).sum_le_sum_kruskalFinset_of_isSpanningForest hwσ hT'.isSpanningForest
    have heq_set : (T_cl \ {s(u, v)}) ∪ {e} = insert e (T_cl.erase s(u, v)) := by
      ext g
      simp [and_comm]
    rw [heq_set] at hle_opt
    have he_not_erase : e ∉ T_cl.erase s(u, v) := fun h ↦ he_not_cl (Finset.mem_of_mem_erase h)
    have hsum_T' : ∑ g ∈ insert e (T_cl.erase s(u, v)), w g =
        w e + ∑ g ∈ T_cl.erase s(u, v), w g :=
      Finset.sum_insert he_not_erase
    have hsum_cl : ∑ g ∈ T_cl, w g = w s(u, v) + ∑ g ∈ T_cl.erase s(u, v), w g :=
      (Finset.add_sum_erase T_cl w hf_cl).symm
    have hlt : w s(u, v) < w e := hstrict huv_diff p hp e he_p
    linarith

end ChowLiuKruskal

end InformationTheory
