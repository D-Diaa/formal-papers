/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Combinatorics.SimpleGraph.Measurable
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Uniform Key-Ring Laws and Random Key Graphs

This module develops the measure-theoretic and combinatorial foundations of **uniform random key
graphs** (also known as uniform random intersection graphs) $\mathbb{K}(V, W, K)$ on a finite
vertex type $V$ over a finite key pool $W$ with deterministic key-ring size $K$:

1. **Uniform key-ring and assignment measures** (`ProbabilityTheory.keyRingLaw`,
   `ProbabilityTheory.keyRingAssignmentMeasure`): each vertex independently draws a uniformly
   distributed $K$-element subset of $W$ without replacement (`powersetCard K Finset.univ`),
   equipped with exact singleton, disjointness, and subset-containment probabilities.
2. **Key-ring intersection graph and canonical law** (`SimpleGraph.keyRingGraph`,
   `SimpleGraph.randomKeyGraphMeasure`, `SimpleGraph.keyRingDisjointProb`): builds on
   `PaperLib.SimpleGraph.intersectionGraph`, proving exact marginal edge non-adjacency probability
   $q(K, |W|) = \binom{|W| - K}{K} / \binom{|W|}{K}$, complete-graph collapse when $|W| < 2 K$,
   exact $\mathrm{Binomial}(|V| - 1, 1 - q(K, |W|))$ vertex degree law, and exact single-key
   ($K = 1$) connectivity probability $|W|^{-(|V| - 1)}$.
3. **Permutation symmetry and monotone key-ring coupling**
   (`SimpleGraph.map_equiv_randomKeyGraphMeasure`,
   `SimpleGraph.randomKeyGraphMeasure_real_mono_of_isUpperSet`): vertex-relabelling invariance and
   coupled uniform-permutation realization proving stochastic monotonicity of upward-closed graph
   properties (such as `SimpleGraph.Connected`) in the key-ring size $K$.

## Main declarations

* `ProbabilityTheory.keyRingLaw`, `ProbabilityTheory.keyRingAssignmentMeasure`,
  `ProbabilityTheory.keyRingLaw_real_disjoint`, `ProbabilityTheory.keyRingLaw_real_disjoint_ite`,
  `ProbabilityTheory.keyRingLaw_real_subset`.
* `SimpleGraph.keyRingGraph`, `SimpleGraph.randomKeyGraphMeasure`,
  `SimpleGraph.keyRingDisjointProb`, `SimpleGraph.keyRingEdgeUnitProb`,
  `SimpleGraph.randomKeyGraphMeasure_real_adj_of_ne`,
  `SimpleGraph.randomKeyGraphMeasure_real_top_of_lt`.
* `SimpleGraph.hasLaw_vertexDegree_randomKeyGraphMeasure`: exact binomial degree distribution.
* `SimpleGraph.randomKeyGraphMeasure_real_connected_one`: exact connectivity probability at $K = 1$.
* `SimpleGraph.map_equiv_randomKeyGraphMeasure`,
  `SimpleGraph.randomKeyGraphMeasure_real_mono_of_isUpperSet`: symmetry and monotone coupling.
* `SimpleGraph.randomKeyGraph_nontrivial_witness`: concrete `[Nontrivial]` separation witness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset ProbabilityTheory

namespace ProbabilityTheory

section KeyRingLaw

/-- Measurable singletons on `Finset W` for any countable key pool `W`. -/
instance instMeasurableSingletonClassFinsetOfCountable (W : Type*) [Countable W] :
    MeasurableSingletonClass (Finset W) where
  measurableSet_singleton A := by
    have hpre : ({A} : Set (Finset W)) = ((↑) : Finset W → Set W) ⁻¹' {(A : Set W)} := by
      ext B
      simp
    rw [hpre]
    exact (measurable_finset_iff_measurable_set.mp measurable_id)
      (measurableSet_singleton (A : Set W))

/-- Uniform probability law on $K$-element subsets (`powersetCard K Finset.univ`) of a finite key
pool `W`. -/
noncomputable def keyRingLaw (W : Type*) [Fintype W] (K : ℕ) : Measure (Finset W) :=
  uniformOn ((Finset.univ : Finset W).powersetCard K : Set (Finset W))

/-- Definitional unfolding of `ProbabilityTheory.keyRingLaw`. -/
theorem keyRingLaw_def (W : Type*) [Fintype W] (K : ℕ) :
    keyRingLaw W K = uniformOn ((Finset.univ : Finset W).powersetCard K : Set (Finset W)) := rfl

/-- When `K ≤ Fintype.card W`, `keyRingLaw W K` is a probability measure. -/
theorem isProbabilityMeasure_keyRingLaw {W : Type*} [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) : IsProbabilityMeasure (keyRingLaw W K) := by
  rw [keyRingLaw_def]
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_pos hK

/-- Product key-ring assignment law on `V → Finset W` under which vertices independently draw
uniform $K$-element key rings from `W`. -/
noncomputable def keyRingAssignmentMeasure (V W : Type*) [Fintype V] [Fintype W] (K : ℕ) :
    Measure (V → Finset W) :=
  Measure.pi fun _ : V ↦ keyRingLaw W K

/-- Definitional unfolding of `ProbabilityTheory.keyRingAssignmentMeasure`. -/
theorem keyRingAssignmentMeasure_def (V W : Type*) [Fintype V] [Fintype W] (K : ℕ) :
    keyRingAssignmentMeasure V W K = Measure.pi fun _ : V ↦ keyRingLaw W K := rfl

/-- When `K ≤ Fintype.card W`, `keyRingAssignmentMeasure V W K` is a probability measure. -/
theorem isProbabilityMeasure_keyRingAssignmentMeasure (V : Type*) [Fintype V]
    {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) :
    IsProbabilityMeasure (keyRingAssignmentMeasure V W K) := by
  let _ := isProbabilityMeasure_keyRingLaw hK
  rw [keyRingAssignmentMeasure_def]
  infer_instance

/-- Exact real singleton mass of `keyRingLaw W K` at `A : Finset W`. -/
theorem keyRingLaw_real_singleton {W : Type*} [Fintype W] (K : ℕ) (A : Finset W) :
    (keyRingLaw W K).real {A} =
      if A.card = K then ((Fintype.card W).choose K : ℝ)⁻¹ else 0 := by
  classical
  rw [measureReal_def, keyRingLaw_def, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_powersetCard,
    Finset.card_univ]
  split_ifs with hA
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- Almost surely under `keyRingLaw W K` (`K ≤ |W|`), the sampled key ring has cardinality `K`. -/
theorem keyRingLaw_real_card_eq {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) :
    (keyRingLaw W K).real {S : Finset W | S.card = K} = 1 := by
  let _ := isProbabilityMeasure_keyRingLaw hK
  have hsup : ((Finset.univ : Finset W).powersetCard K : Set (Finset W)) ⊆
      {S : Finset W | S.card = K} := fun S hS ↦ (Finset.mem_powersetCard.mp hS).2
  have h1 : (keyRingLaw W K).real ((Finset.univ : Finset W).powersetCard K : Set (Finset W)) =
      1 := by
    rw [keyRingLaw_def, measureReal_def,
      uniformOn_self (Finset.finite_toSet _) (by
        rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
        exact Nat.choose_pos hK)]
    simp
  have hle : (keyRingLaw W K).real {S : Finset W | S.card = K} ≤ 1 := by
    rw [← probReal_univ (μ := keyRingLaw W K)]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  exact le_antisymm hle (h1 ▸ measureReal_mono hsup (measure_ne_top _ _))

/-- Exact probability that a uniform $K$-subset of `W` (`K ≤ |W|`) is disjoint from a fixed subset
`A : Finset W`: `(|W| - |A|).choose K / |W|.choose K`. -/
theorem keyRingLaw_real_disjoint {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W)
    (A : Finset W) :
    (keyRingLaw W K).real {S : Finset W | Disjoint A S} =
      ((Fintype.card W - A.card).choose K : ℝ) / ((Fintype.card W).choose K : ℝ) := by
  classical
  let _ := isProbabilityMeasure_keyRingLaw hK
  have heq : ((Finset.univ : Finset W).powersetCard K : Set (Finset W)) ∩
      {S : Finset W | Disjoint A S} =
      (((Finset.univ \ A).powersetCard K : Finset (Finset W)) : Set (Finset W)) := by
    ext S
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq, Finset.subset_sdiff, and_comm, disjoint_comm]
  rw [keyRingLaw_def, measureReal_def,
    ← uniformOn_inter_self ((Finset.univ : Finset W).powersetCard K).finite_toSet, heq,
    uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.powersetCard_mono (Finset.subset_univ _)),
    Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Piecewise form of `keyRingLaw_real_disjoint` for `1 ≤ K ≤ |W|`: `0` if `|W| - K < |A|`, and
`(|W| - |A|).choose K / |W|.choose K` otherwise. -/
theorem keyRingLaw_real_disjoint_ite {W : Type*} [Fintype W] {K : ℕ} (hK1 : 1 ≤ K)
    (hK : K ≤ Fintype.card W) (A : Finset W) :
    (keyRingLaw W K).real {S : Finset W | Disjoint A S} =
      if Fintype.card W - K < A.card then 0
      else ((Fintype.card W - A.card).choose K : ℝ) / ((Fintype.card W).choose K : ℝ) := by
  rw [keyRingLaw_real_disjoint hK A]
  split_ifs with hlt
  · have hltK : Fintype.card W - A.card < K := by omega
    simp [Nat.choose_eq_zero_of_lt hltK]
  · rfl

/-- Exact probability that a uniform $K$-subset of `W` (`K ≤ |W|`) is contained in a fixed subset
`A : Finset W`: `|A|.choose K / |W|.choose K`. -/
theorem keyRingLaw_real_subset {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W)
    (A : Finset W) :
    (keyRingLaw W K).real {S : Finset W | S ⊆ A} =
      (A.card.choose K : ℝ) / ((Fintype.card W).choose K : ℝ) := by
  classical
  let _ := isProbabilityMeasure_keyRingLaw hK
  have heq : ((Finset.univ : Finset W).powersetCard K : Set (Finset W)) ∩
      {S : Finset W | S ⊆ A} = ((A.powersetCard K : Finset (Finset W)) : Set (Finset W)) := by
    ext S
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq, and_comm]
  rw [keyRingLaw_def, measureReal_def,
    ← uniformOn_inter_self ((Finset.univ : Finset W).powersetCard K).finite_toSet, heq,
    uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.powersetCard_mono (Finset.subset_univ A)),
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Finite-product evaluation of `keyRingAssignmentMeasure` on coordinate cylinders. -/
theorem keyRingAssignmentMeasure_real_pi {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) (E : V → Set (Finset W)) :
    (keyRingAssignmentMeasure V W K).real (Set.univ.pi E) =
      ∏ v : V, (keyRingLaw W K).real (E v) := by
  let _ := isProbabilityMeasure_keyRingLaw hK
  rw [keyRingAssignmentMeasure_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Sum of `(keyRingLaw W K).real {A}` over `A ∈ powersetCard K Finset.univ` equals `1`. -/
theorem sum_keyRingLaw_real_powersetCard {W : Type*} [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) :
    ∑ A ∈ (Finset.univ : Finset W).powersetCard K, (keyRingLaw W K).real {A} = 1 := by
  have h1 : ∀ A ∈ (Finset.univ : Finset W).powersetCard K,
      (keyRingLaw W K).real {A} = ((Fintype.card W).choose K : ℝ)⁻¹ := fun A hA ↦ by
    have hc : A.card = K := (Finset.mem_powersetCard.mp hA).2
    simp [keyRingLaw_real_singleton, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hK).ne')]

end KeyRingLaw

end ProbabilityTheory

namespace SimpleGraph

section RandomKeyGraph

open PaperLib.SimpleGraph (intersectionGraph vertexDegree
  vertexDegree_eq_degree measurable_vertexDegree)

/-- Key-ring intersection graph on vertex set `V` induced by key-ring assignment `S : V → Finset W`:
distinct vertices `u ≠ v` are adjacent iff `¬ Disjoint (S u) (S v)`. -/
def keyRingGraph {V W : Type*} (S : V → Finset W) : SimpleGraph V :=
  intersectionGraph fun v ↦ (S v : Set W)

/-- Definitional unfolding of `SimpleGraph.keyRingGraph`. -/
theorem keyRingGraph_def {V W : Type*} (S : V → Finset W) :
    keyRingGraph S = intersectionGraph fun v ↦ (S v : Set W) := rfl

/-- Adjacency characterization of `SimpleGraph.keyRingGraph`. -/
@[simp, grind =]
theorem keyRingGraph_adj {V W : Type*} (S : V → Finset W) (u v : V) :
    (keyRingGraph S).Adj u v ↔ u ≠ v ∧ ¬ Disjoint (S u) (S v) := by
  classical
  simp [keyRingGraph, ← Finset.coe_inter, Finset.not_disjoint_iff_nonempty_inter]

/-- Pointwise key-ring inclusion `S₁ v ⊆ S₂ v` induces graph inclusion
`keyRingGraph S₁ ≤ keyRingGraph S₂`. -/
theorem keyRingGraph_mono {V W : Type*} {S₁ S₂ : V → Finset W} (h : ∀ v, S₁ v ⊆ S₂ v) :
    keyRingGraph S₁ ≤ keyRingGraph S₂ := by
  intro u v hadj
  rw [keyRingGraph_adj] at hadj ⊢
  exact ⟨hadj.1, fun hdisj ↦ hadj.2 (hdisj.mono (h u) (h v))⟩

/-- Measurability of `keyRingGraph : (V → Finset W) → SimpleGraph V` on countable key pools. -/
@[fun_prop]
theorem measurable_keyRingGraph {V W : Type*} [Countable W] :
    Measurable (keyRingGraph (V := V) (W := W)) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  simp only [keyRingGraph_adj]
  refine measurable_const.and (measurable_to_prop ?_)
  have hpre : (fun S : V → Finset W ↦ ¬ Disjoint (S u) (S v)) ⁻¹' {True} =
      ⋃ w : W, ({S : V → Finset W | w ∈ S u} ∩ {S : V → Finset W | w ∈ S v}) := by
    ext S
    simp [Finset.not_disjoint_iff]
  rw [hpre]
  refine MeasurableSet.iUnion fun w ↦ MeasurableSet.inter ?_ ?_
  · exact (measurableSet_mem_finset w).preimage (measurable_pi_apply u)
  · exact (measurableSet_mem_finset w).preimage (measurable_pi_apply v)

/-- Law of the uniform random key graph $\mathbb{K}(V, W, K)$ on `SimpleGraph V`. -/
noncomputable def randomKeyGraphMeasure (V W : Type*) [Fintype V] [Fintype W] (K : ℕ) :
    Measure (SimpleGraph V) :=
  (keyRingAssignmentMeasure V W K).map keyRingGraph

/-- Definitional unfolding of `SimpleGraph.randomKeyGraphMeasure`. -/
theorem randomKeyGraphMeasure_def (V W : Type*) [Fintype V] [Fintype W] (K : ℕ) :
    randomKeyGraphMeasure V W K = (keyRingAssignmentMeasure V W K).map keyRingGraph := rfl

/-- When `K ≤ Fintype.card W`, `randomKeyGraphMeasure V W K` is a probability measure. -/
theorem isProbabilityMeasure_randomKeyGraphMeasure (V : Type*) [Fintype V]
    {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) :
    IsProbabilityMeasure (randomKeyGraphMeasure V W K) := by
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  refine ⟨?_⟩
  rw [randomKeyGraphMeasure_def, Measure.map_apply measurable_keyRingGraph MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Real-measure pushforward evaluation for `randomKeyGraphMeasure`. -/
theorem randomKeyGraphMeasure_real_apply {V W : Type*} [Fintype V] [Fintype W] (K : ℕ)
    {E : Set (SimpleGraph V)} (hE : MeasurableSet E) :
    (randomKeyGraphMeasure V W K).real E =
      (keyRingAssignmentMeasure V W K).real (keyRingGraph ⁻¹' E) := by
  rw [randomKeyGraphMeasure_def, map_measureReal_apply measurable_keyRingGraph hE]

/-- Pairwise key-ring disjointness probability $q(K, P) = \binom{P - K}{K} / \binom{P}{K}$
(automatically equal to `0` when `P < 2 * K`). -/
noncomputable def keyRingDisjointProb (K P : ℕ) : ℝ :=
  ((P - K).choose K : ℝ) / (P.choose K : ℝ)

/-- Definitional unfolding of `SimpleGraph.keyRingDisjointProb`. -/
theorem keyRingDisjointProb_def (K P : ℕ) :
    keyRingDisjointProb K P = ((P - K).choose K : ℝ) / (P.choose K : ℝ) := rfl

/-- When `P < 2 * K`, `keyRingDisjointProb K P = 0`. -/
theorem keyRingDisjointProb_eq_zero_of_lt {K P : ℕ} (hP : P < 2 * K) :
    keyRingDisjointProb K P = 0 := by
  rw [keyRingDisjointProb_def, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Piecewise characterization of `keyRingDisjointProb K P`. -/
theorem keyRingDisjointProb_eq_ite (K P : ℕ) :
    keyRingDisjointProb K P =
      if P < 2 * K then 0 else ((P - K).choose K : ℝ) / (P.choose K : ℝ) := by
  split_ifs with hP
  · exact keyRingDisjointProb_eq_zero_of_lt hP
  · rfl

/-- Nonnegativity of `keyRingDisjointProb K P`. -/
theorem keyRingDisjointProb_nonneg (K P : ℕ) : 0 ≤ keyRingDisjointProb K P := by
  rw [keyRingDisjointProb_def]
  positivity

/-- Upper bound `keyRingDisjointProb K P ≤ 1` for all `K, P : ℕ`. -/
theorem keyRingDisjointProb_le_one (K P : ℕ) :
    keyRingDisjointProb K P ≤ 1 := by
  rw [keyRingDisjointProb_def]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose K (Nat.sub_le P K))
    (by positivity)

/-- For `1 ≤ K ≤ P`, `keyRingDisjointProb K P < 1`. -/
theorem keyRingDisjointProb_lt_one {K P : ℕ} (hK1 : 1 ≤ K) (hKP : K ≤ P) :
    keyRingDisjointProb K P < 1 := by
  rw [keyRingDisjointProb_def, div_lt_one (Nat.cast_pos.mpr (Nat.choose_pos hKP))]
  have h1 : (P - K).choose K ≤ (P - 1).choose K := Nat.choose_le_choose K (by omega)
  have h2 := Nat.choose_succ_succ (P - 1) (K - 1)
  simp only [Nat.succ_eq_add_one, show P - 1 + 1 = P by omega, show K - 1 + 1 = K by omega] at h2
  have h3 : 0 < (P - 1).choose (K - 1) := Nat.choose_pos (by omega)
  exact_mod_cast (show (P - K).choose K < P.choose K by omega)

/-- Positivity characterization: for `K ≤ P`, `0 < keyRingDisjointProb K P ↔ 2 * K ≤ P`. -/
theorem keyRingDisjointProb_pos_iff {K P : ℕ} (hKP : K ≤ P) :
    0 < keyRingDisjointProb K P ↔ 2 * K ≤ P := by
  refine ⟨fun hpos ↦ ?_, fun h2K ↦ ?_⟩
  · by_contra hlt
    have hz := keyRingDisjointProb_eq_zero_of_lt (lt_of_not_ge hlt)
    linarith
  · rw [keyRingDisjointProb_def]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos hKP))

/-- Marginal edge occurrence probability `1 - keyRingDisjointProb K P` packaged in `unitInterval`.
-/
noncomputable def keyRingEdgeUnitProb (K P : ℕ) : unitInterval :=
  ⟨1 - keyRingDisjointProb K P,
    ⟨sub_nonneg.mpr (keyRingDisjointProb_le_one K P),
      sub_le_self 1 (keyRingDisjointProb_nonneg K P)⟩⟩

/-- Coercion of `SimpleGraph.keyRingEdgeUnitProb`. -/
@[simp]
theorem coe_keyRingEdgeUnitProb (K P : ℕ) :
    (keyRingEdgeUnitProb K P : ℝ) = 1 - keyRingDisjointProb K P := rfl

/-- Almost surely under `keyRingAssignmentMeasure V W K` (`K ≤ |W|`), every vertex holds a key ring
of cardinality `K`. -/
theorem keyRingAssignmentMeasure_real_forall_card_eq {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) :
    (keyRingAssignmentMeasure V W K).real {S : V → Finset W | ∀ v : V, (S v).card = K} = 1 := by
  have heq : {S : V → Finset W | ∀ v : V, (S v).card = K} =
      Set.univ.pi fun _ : V ↦ {A : Finset W | A.card = K} := by ext S; simp
  rw [heq, keyRingAssignmentMeasure_real_pi hK]
  simp [keyRingLaw_real_card_eq hK]

private lemma measureReal_inter_forall_card_eq {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) (E : Set (V → Finset W)) :
    (keyRingAssignmentMeasure V W K).real E =
      (keyRingAssignmentMeasure V W K).real (E ∩ {S : V → Finset W | ∀ v : V, (S v).card = K}) := by
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let C : Set (V → Finset W) := {S | ∀ v : V, (S v).card = K}
  have hC0 : (keyRingAssignmentMeasure V W K).real Cᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      keyRingAssignmentMeasure_real_forall_card_eq hK, sub_self]
  have hd0 : (keyRingAssignmentMeasure V W K).real (E \ C) = 0 :=
    le_antisymm
      ((measureReal_mono (fun _ (h : _ ∈ E \ C) ↦ h.2) (measure_ne_top _ _)).trans hC0.le)
      measureReal_nonneg
  have hun : (E ∩ C) ∪ (E \ C) = E := Set.inter_union_sdiff E C
  have hdisj : (E ∩ C) ∩ (E \ C) = ∅ := by ext S; exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ ↦ h2 h1, False.elim⟩
  have hadd := measureReal_union_add_inter (μ := keyRingAssignmentMeasure V W K)
    (s := E ∩ C) (t := E \ C) (Set.toFinite _).measurableSet
  rw [hun, hdisj, measureReal_empty, add_zero, hd0, add_zero] at hadd
  exact hadd

private lemma keyRingAssignmentMeasure_real_disjoint_of_ne {V W : Type*} [Fintype V] [Fintype W]
    {K : ℕ} (hK : K ≤ Fintype.card W) {u v : V} (huv : u ≠ v) :
    (keyRingAssignmentMeasure V W K).real {S : V → Finset W | Disjoint (S u) (S v)} =
      keyRingDisjointProb K (Fintype.card W) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  let Pcards := (Finset.univ : Finset W).powersetCard K
  let cyl : Finset W → Set (V → Finset W) := fun A ↦
    Set.univ.pi fun x : V ↦
      if x = u then {A} else if x = v then {B : Finset W | Disjoint A B} else Set.univ
  rw [measureReal_inter_forall_card_eq hK]
  have hpart : {S : V → Finset W | Disjoint (S u) (S v)} ∩
      {S : V → Finset W | ∀ x : V, (S x).card = K} ⊆ ⋃ A ∈ Pcards, cyl A ∧
      ⋃ A ∈ Pcards, cyl A ⊆ {S : V → Finset W | Disjoint (S u) (S v)} := by
    refine ⟨fun S ⟨hd, hall⟩ ↦ Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hall u⟩) fun x _ ↦ ?_,
      fun S hS ↦ ?_⟩
    · dsimp only
      split_ifs with hxu hxv
      · subst hxu; rfl
      · subst hxv; exact hd
      · trivial
    · obtain ⟨A, _, hx⟩ := Set.mem_iUnion₂.mp hS
      have huA : S u = A := by simpa [cyl] using hx u (Set.mem_univ u)
      have hvA : Disjoint A (S v) := by simpa [cyl, huv.symm] using hx v (Set.mem_univ v)
      change Disjoint (S u) (S v)
      rwa [huA]
  have heq : (keyRingAssignmentMeasure V W K).real (⋃ A ∈ Pcards, cyl A) =
      (keyRingAssignmentMeasure V W K).real {S : V → Finset W | Disjoint (S u) (S v)} := by
    refine le_antisymm (measureReal_mono hpart.2 (measure_ne_top _ _)) ?_
    rw [measureReal_inter_forall_card_eq hK {S | Disjoint (S u) (S v)}]
    exact measureReal_mono hpart.1 (measure_ne_top _ _)
  rw [← measureReal_inter_forall_card_eq hK, ← heq]
  have hdisj : Set.PairwiseDisjoint (Pcards : Set (Finset W)) cyl := by
    intro A₁ _ A₂ _ hne
    refine Set.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
    have hu1 : S u = A₁ := by simpa [cyl] using h₁ u (Set.mem_univ u)
    have hu2 : S u = A₂ := by simpa [cyl] using h₂ u (Set.mem_univ u)
    exact hu1.symm.trans hu2
  rw [measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ A ∈ Pcards,
      (keyRingAssignmentMeasure V W K).real (cyl A) =
        (keyRingLaw W K).real {A} * keyRingDisjointProb K (Fintype.card W) := by
    intro A hA
    have hAc : A.card = K := (Finset.mem_powersetCard.mp hA).2
    rw [keyRingAssignmentMeasure_real_pi hK,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [ite_true]
    congr 1
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase _ _ hv_mem]
    simp only [huv.symm, ite_false, ite_true, keyRingLaw_real_disjoint hK A, hAc,
      keyRingDisjointProb_def]
    have hrest : (∏ x ∈ (Finset.univ.erase u).erase v,
        (keyRingLaw W K).real
          (if x = u then {A} else if x = v then {B | Disjoint A B} else Set.univ)) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hxv : x ≠ v := Finset.ne_of_mem_erase hx
      have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [hxu, hxv, probReal_univ]
    rw [hrest, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_keyRingLaw_real_powersetCard hK, one_mul]

/-- Exact marginal edge occurrence probability in $\mathbb{K}(V, W, K)$ (`K ≤ |W|`): for any
distinct vertices `u ≠ v`, `(randomKeyGraphMeasure V W K).real {G | G.Adj u v} =
1 - keyRingDisjointProb K |W|`. -/
theorem randomKeyGraphMeasure_real_adj_of_ne {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) {u v : V} (huv : u ≠ v) :
    (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.Adj u v} =
      1 - keyRingDisjointProb K (Fintype.card W) := by
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  rw [randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
  have hpre : (keyRingGraph (V := V) (W := W)) ⁻¹' {G : SimpleGraph V | G.Adj u v} =
      {S : V → Finset W | Disjoint (S u) (S v)}ᶜ := by
    ext S
    simp [huv]
  rw [hpre, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    keyRingAssignmentMeasure_real_disjoint_of_ne hK huv]

/-- When `K ≤ |W|` and `|W| < 2 * K`, any two `K`-subsets of `W` overlap by pigeonhole, so
`randomKeyGraphMeasure V W K` concentrates at the complete graph `⊤` with probability `1`. -/
theorem randomKeyGraphMeasure_real_top_of_lt {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) (h2K : Fintype.card W < 2 * K) :
    (randomKeyGraphMeasure V W K).real {(⊤ : SimpleGraph V)} = 1 := by
  classical
  let _ := isProbabilityMeasure_randomKeyGraphMeasure V hK
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  rw [randomKeyGraphMeasure_real_apply K (measurableSet_singleton _)]
  have hsup : {S : V → Finset W | ∀ v : V, (S v).card = K} ⊆
      (keyRingGraph (V := V) (W := W)) ⁻¹' {(⊤ : SimpleGraph V)} := by
    intro S hS
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    ext u v
    simp only [keyRingGraph_adj, top_adj, and_iff_left_iff_imp]
    intro _ hdisj
    have hcard : (S u ∪ S v).card ≤ Fintype.card W := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hS u, hS v] at hcard
    omega
  have hle : (keyRingAssignmentMeasure V W K).real
      ((keyRingGraph (V := V) (W := W)) ⁻¹' {(⊤ : SimpleGraph V)}) ≤ 1 := by
    rw [← probReal_univ (μ := keyRingAssignmentMeasure V W K)]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hge : 1 ≤ (keyRingAssignmentMeasure V W K).real
      ((keyRingGraph (V := V) (W := W)) ⁻¹' {(⊤ : SimpleGraph V)}) := by
    rw [← keyRingAssignmentMeasure_real_forall_card_eq (V := V) hK]
    exact measureReal_mono hsup (measure_ne_top _ _)
  exact le_antisymm hle hge

private lemma degree_cell_measureReal_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) (v : V) {A : Finset W} (hAK : A.card = K)
    {k : ℕ} {s : Finset V} (hs : s ∈ (Finset.univ.erase v).powersetCard k) :
    (keyRingAssignmentMeasure V W K).real
        (Set.univ.pi fun x : V ↦
          if x = v then {A}
          else if x ∈ s then {B : Finset W | ¬ Disjoint A B}
          else {B : Finset W | Disjoint A B}) =
      (keyRingLaw W K).real {A} *
        ((1 - keyRingDisjointProb K (Fintype.card W)) ^ k *
          (keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card V - 1 - k)) := by
  classical
  let _ := isProbabilityMeasure_keyRingLaw hK
  let U : Finset V := Finset.univ.erase v
  let q := keyRingDisjointProb K (Fintype.card W)
  obtain ⟨hsU, hsc⟩ := Finset.mem_powersetCard.mp hs
  rw [keyRingAssignmentMeasure_real_pi hK,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [ite_true]
  congr 1
  have hcongr : ∀ x ∈ U,
      (keyRingLaw W K).real
        (if x = v then {A} else if x ∈ s then {B | ¬ Disjoint A B} else {B | Disjoint A B}) =
      if x ∈ s then 1 - q else q := by
    intro x hx
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    simp only [hxv, ite_false]
    split_ifs with hxs
    · have hc : {B : Finset W | ¬ Disjoint A B} = {B : Finset W | Disjoint A B}ᶜ := by ext B; simp
      dsimp only [q]
      rw [hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
        keyRingLaw_real_disjoint hK A, hAK, keyRingDisjointProb_def]
    · dsimp only [q]
      rw [keyRingLaw_real_disjoint hK A, hAK, keyRingDisjointProb_def]
  change (∏ x ∈ U, _) = _
  rw [Finset.prod_congr rfl hcongr, ← Finset.prod_filter_mul_prod_filter_not U (· ∈ s)]
  have hf1 : U.filter (· ∈ s) = s :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsU)
  have hf2 : (U.filter (· ∉ s)).card = Fintype.card V - 1 - k := by
    have : U.filter (· ∉ s) = U \ s := by ext x; simp [Finset.mem_sdiff]
    rw [this, Finset.card_sdiff_of_subset hsU, hsc]
    simp
  have hp1 : (∏ x ∈ s, if x ∈ s then 1 - q else q) = (1 - q) ^ k := by
    rw [Finset.prod_congr rfl fun x hx ↦ (by simp [hx] : (if x ∈ s then 1 - q else q) = 1 - q),
      Finset.prod_const, hsc]
  have hp2 : (∏ x ∈ U.filter (· ∉ s), if x ∈ s then 1 - q else q) =
      q ^ (Fintype.card V - 1 - k) := by
    rw [Finset.prod_congr rfl fun x hx ↦
      (by simp [(Finset.mem_filter.mp hx).2] : (if x ∈ s then 1 - q else q) = q),
      Finset.prod_const, hf2]
  rw [hf1, hp1, hp2]

/-- Exact **Binomial vertex-degree law** in $\mathbb{K}(V, W, K)$ (`K ≤ |W|`): for every vertex
`v : V`, `SimpleGraph.vertexDegree · v` has exact distribution
`Bin(|V| - 1, keyRingEdgeUnitProb K |W|)`. -/
theorem hasLaw_vertexDegree_randomKeyGraphMeasure {V W : Type*} [Fintype V] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) (v : V) :
    HasLaw (fun G : SimpleGraph V ↦ vertexDegree G v)
      Bin(Fintype.card V - 1, keyRingEdgeUnitProb K (Fintype.card W))
      (randomKeyGraphMeasure V W K) := by
  classical
  let _ := isProbabilityMeasure_randomKeyGraphMeasure V hK
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  refine ⟨(measurable_vertexDegree v).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (measurable_vertexDegree v) (measurableSet_singleton k),
    binomial_real_singleton, coe_keyRingEdgeUnitProb,
    randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
  let U : Finset V := Finset.univ.erase v
  let Pcards := (Finset.univ : Finset W).powersetCard K
  let q := keyRingDisjointProb K (Fintype.card W)
  rw [show 1 - (1 - q) = q by ring, measureReal_inter_forall_card_eq hK]
  let E : Set (V → Finset W) :=
    (keyRingGraph (V := V) (W := W)) ⁻¹' ((fun G : SimpleGraph V ↦ vertexDegree G v) ⁻¹' {k})
  let cell : Finset W × Finset V → Set (V → Finset W) := fun p ↦
    Set.univ.pi fun x : V ↦
      if x = v then {p.1}
      else if x ∈ p.2 then {B : Finset W | ¬ Disjoint p.1 B}
      else {B : Finset W | Disjoint p.1 B}
  have hsub1 : E ∩ {S : V → Finset W | ∀ x : V, (S x).card = K} ⊆
      ⋃ p ∈ Pcards ×ˢ U.powersetCard k, cell p := by
    rintro S ⟨hdeg, hall⟩
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff, vertexDegree_eq_degree,
      ← card_neighborFinset_eq_degree] at hdeg
    have hNv : (keyRingGraph S).neighborFinset v ∈ U.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨((keyRingGraph S).ne_of_adj (((keyRingGraph S).mem_neighborFinset v x).mp hx)).symm,
          Finset.mem_univ x⟩, hdeg⟩
    refine Set.mem_biUnion (x := (S v, (keyRingGraph S).neighborFinset v))
      (Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hall v⟩, hNv⟩) fun x _ ↦ ?_
    dsimp only [cell]
    split_ifs with hxv hxs
    · subst hxv; rfl
    · exact ((keyRingGraph_adj S v x).mp (((keyRingGraph S).mem_neighborFinset v x).mp hxs)).2
    · by_contra hnd
      exact hxs (((keyRingGraph S).mem_neighborFinset v x).mpr
        ((keyRingGraph_adj S v x).mpr ⟨Ne.symm hxv, hnd⟩))
  have hsub2 : ⋃ p ∈ Pcards ×ˢ U.powersetCard k, cell p ⊆ E := by
    intro S hS
    obtain ⟨⟨A, s⟩, hp, hx⟩ := Set.mem_iUnion₂.mp hS
    obtain ⟨_, hs⟩ := Finset.mem_product.mp hp
    obtain ⟨hsU, hsc⟩ := Finset.mem_powersetCard.mp hs
    have hvA : S v = A := by simpa [cell] using hx v (Set.mem_univ v)
    have hns : (keyRingGraph S).neighborFinset v = s := by
      ext x
      rw [mem_neighborFinset, keyRingGraph_adj, hvA]
      by_cases hxv : x = v
      · subst hxv
        exact ⟨fun h ↦ (h.1 rfl).elim, fun hxs ↦ ((Finset.mem_erase.mp (hsU hxs)).1 rfl).elim⟩
      · refine ⟨fun ⟨_, hnd⟩ ↦ by_contra fun hxs ↦ hnd ?_, fun hxs ↦ ⟨Ne.symm hxv, ?_⟩⟩
        · simpa [cell, hxv, hxs] using hx x (Set.mem_univ x)
        · simpa [cell, hxv, hxs] using hx x (Set.mem_univ x)
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff, vertexDegree_eq_degree,
      ← card_neighborFinset_eq_degree, hns, hsc]
  have heq : (keyRingAssignmentMeasure V W K).real (E ∩ {S | ∀ x : V, (S x).card = K}) =
      (keyRingAssignmentMeasure V W K).real (⋃ p ∈ Pcards ×ˢ U.powersetCard k, cell p) := by
    refine le_antisymm (measureReal_mono hsub1 (measure_ne_top _ _)) ?_
    rw [← measureReal_inter_forall_card_eq hK E]
    exact measureReal_mono hsub2 (measure_ne_top _ _)
  change (keyRingAssignmentMeasure V W K).real (E ∩ _) = _
  rw [heq]
  have hdisj : Set.PairwiseDisjoint ((Pcards ×ˢ U.powersetCard k : Finset _) : Set _) cell := by
    rintro ⟨A₁, s₁⟩ hp₁ ⟨A₂, s₂⟩ hp₂ hne
    refine Set.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
    have hv1 : S v = A₁ := by simpa [cell] using h₁ v (Set.mem_univ v)
    have hv2 : S v = A₂ := by simpa [cell] using h₂ v (Set.mem_univ v)
    have hA : A₁ = A₂ := hv1.symm.trans hv2
    subst hA
    refine Prod.ext rfl (Finset.ext fun x ↦ ?_)
    have hs1U := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).1
    have hs2U := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).1
    by_cases hxv : x = v
    · subst hxv
      exact ⟨fun h ↦ ((Finset.mem_erase.mp (hs1U h)).1 rfl).elim,
        fun h ↦ ((Finset.mem_erase.mp (hs2U h)).1 rfl).elim⟩
    · have hx1 := h₁ x (Set.mem_univ x)
      have hx2 := h₂ x (Set.mem_univ x)
      dsimp only [cell] at hx1 hx2
      simp only [hxv, ite_false] at hx1 hx2
      by_cases hm1 : x ∈ s₁ <;> by_cases hm2 : x ∈ s₂ <;> simp_all
  rw [measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
    Finset.sum_product]
  have hsumA : ∀ A ∈ Pcards,
      (∑ s ∈ U.powersetCard k, (keyRingAssignmentMeasure V W K).real (cell (A, s))) =
        (keyRingLaw W K).real {A} *
          (((Fintype.card V - 1).choose k : ℝ) * ((1 - q) ^ k * q ^ (Fintype.card V - 1 - k))) := by
    intro A hA
    have hAK : A.card = K := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_congr rfl (fun s hs ↦ degree_cell_measureReal_eq hK v hAK hs),
      Finset.sum_const, Finset.card_powersetCard,
      show U.card = Fintype.card V - 1 by simp [U], nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hsumA, ← Finset.sum_mul, sum_keyRingLaw_real_powersetCard hK]
  by_cases hkv : k ≤ Fintype.card V - 1
  · simp; ring
  · have hzero : (Fintype.card V - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

/-- **Exact Single-Key Connectivity Formula (`K = 1`)**: when `[Nonempty V]` and `1 ≤ |W|`, a
single-key random key graph $\mathbb{K}(V, W, 1)$ is connected iff all vertices draw the same key,
occurring with exact probability `1 / |W| ^ (|V| - 1)`. -/
theorem randomKeyGraphMeasure_real_connected_one {V W : Type*} [Fintype V] [Nonempty V]
    [Fintype W] (hW : 1 ≤ Fintype.card W) :
    (randomKeyGraphMeasure V W 1).real {G : SimpleGraph V | G.Connected} =
      1 / (Fintype.card W : ℝ) ^ (Fintype.card V - 1) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hW
  let _ := isProbabilityMeasure_keyRingLaw hW
  rw [randomKeyGraphMeasure_real_apply 1 (Set.toFinite _).measurableSet,
    measureReal_inter_forall_card_eq hW]
  let E : Set (V → Finset W) :=
    (keyRingGraph (V := V) (W := W)) ⁻¹' {G : SimpleGraph V | G.Connected}
  have hchar : E ∩ {S : V → Finset W | ∀ x : V, (S x).card = 1} =
      ⋃ w ∈ (Finset.univ : Finset W), Set.univ.pi fun _ : V ↦ ({({w} : Finset W)} : Set _) := by
    ext S
    simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion₂,
      Finset.mem_univ, exists_true_left, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hconn, hcard⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨?_, fun x ↦ by simp [hw x]⟩⟩
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcard v₀)
      refine ⟨w, fun u ↦ ?_⟩
      obtain ⟨p⟩ := hconn v₀ u
      induction p with
      | nil => exact hw
      | @cons a b c hadj _ ih =>
        obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (hcard b)
        have hnd := (keyRingGraph_adj S a b).mp hadj |>.2
        rw [hw, hw', Finset.disjoint_singleton] at hnd
        push Not at hnd
        exact ih (hw'.trans (by rw [hnd]))
    · refine Connected.mk fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; exact Reachable.refl u
      · refine Adj.reachable ((keyRingGraph_adj S u v).mpr ⟨huv, ?_⟩)
        rw [hw u, hw v, Finset.disjoint_singleton]
        exact not_not.mpr rfl
  change (keyRingAssignmentMeasure V W 1).real (E ∩ _) = _
  rw [hchar]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset W) : Set W)
      (fun w ↦ Set.univ.pi fun _ : V ↦ ({({w} : Finset W)} : Set _)) := by
    intro w₁ _ w₂ _ hne
    refine Set.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hs1 : S v₀ = {w₁} := h₁ v₀ (Set.mem_univ v₀)
    have hs2 : S v₀ = {w₂} := h₂ v₀ (Set.mem_univ v₀)
    exact Finset.singleton_injective (hs1.symm.trans hs2)
  rw [measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ w ∈ (Finset.univ : Finset W),
      (keyRingAssignmentMeasure V W 1).real
        (Set.univ.pi fun _ : V ↦ ({({w} : Finset W)} : Set _)) =
        ((Fintype.card W : ℝ)⁻¹) ^ Fintype.card V := by
    intro w _
    rw [keyRingAssignmentMeasure_real_pi hW]
    have hsing : (keyRingLaw W 1).real {({w} : Finset W)} = (Fintype.card W : ℝ)⁻¹ := by
      simp [keyRingLaw_real_singleton, Nat.choose_one_right]
    simp [hsing]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW_ne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega]
  rw [pow_succ, ← mul_assoc, mul_comm (Fintype.card W : ℝ), mul_assoc,
    mul_inv_cancel₀ hW_ne, mul_one, inv_pow, one_div]

/-- Vertex-relabelling invariance of `randomKeyGraphMeasure` along `e : V₁ ≃ V₂`. -/
theorem map_equiv_randomKeyGraphMeasure {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype W] (e : V₁ ≃ V₂) {K : ℕ} (hK : K ≤ Fintype.card W) :
    (randomKeyGraphMeasure V₁ W K).map (SimpleGraph.comap e.symm) =
      randomKeyGraphMeasure V₂ W K := by
  let _ := isProbabilityMeasure_keyRingLaw hK
  rw [randomKeyGraphMeasure_def, randomKeyGraphMeasure_def,
    Measure.map_map (measurable_comap e.symm) measurable_keyRingGraph]
  have hpi : (keyRingAssignmentMeasure V₁ W K).map (fun S v₂ ↦ S (e.symm v₂)) =
      keyRingAssignmentMeasure V₂ W K := by
    rw [keyRingAssignmentMeasure_def, keyRingAssignmentMeasure_def]
    have hmp := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : V₂ ↦ keyRingLaw W K) e).map_eq
    have hfn : (⇑(MeasurableEquiv.piCongrLeft (fun _ : V₂ ↦ Finset W) e)) =
        fun (S : V₁ → Finset W) (v₂ : V₂) ↦ S (e.symm v₂) := by
      ext S v₂
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rwa [hfn] at hmp
  rw [← hpi, Measure.map_map measurable_keyRingGraph (by fun_prop)]
  congr 1
  ext S u v
  simp [keyRingGraph_adj, Equiv.eq_symm_apply]

end RandomKeyGraph

section MonotoneCoupling

private noncomputable def permEquivIndex (W : Type*) [Fintype W] :
    Fin (by classical exact Fintype.card (Equiv.Perm W)) ≃ Equiv.Perm W := by
  classical exact (Fintype.equivFin (Equiv.Perm W)).symm

private noncomputable def permKeyPick {W : Type*} [Fintype W] (K : ℕ)
    (j : Fin (by classical exact Fintype.card (Equiv.Perm W))) : Finset W :=
  let π := permEquivIndex W j
  ((Finset.univ : Finset (Fin (Fintype.card W))).filter fun i ↦ i.1 < K).map
    ((Fintype.equivFin W).symm.toEmbedding.trans π.toEmbedding)

private lemma card_permKeyPick {W : Type*} [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W)
    (j : Fin (by classical exact Fintype.card (Equiv.Perm W))) :
    (permKeyPick K j).card = K := by
  rw [permKeyPick, Finset.card_map]
  have heq : ((Finset.univ : Finset (Fin (Fintype.card W))).filter fun i ↦ i.1 < K).card =
      (Finset.range K).card := by
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    have hmlt : m < K := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmlt hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
  rw [heq, Finset.card_range]

private lemma permKeyPick_mono {W : Type*} [Fintype W] {K₁ K₂ : ℕ} (h12 : K₁ ≤ K₂)
    (j : Fin (by classical exact Fintype.card (Equiv.Perm W))) :
    permKeyPick K₁ j ⊆ permKeyPick K₂ j := by
  intro w hw
  simp only [permKeyPick, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨i, hi, rfl⟩ := hw
  exact ⟨i, lt_of_lt_of_le hi h12, rfl⟩

private lemma permKeyPick_mul {W : Type*} [Fintype W] (K : ℕ) (τ : Equiv.Perm W)
    (j : Fin (by classical exact Fintype.card (Equiv.Perm W))) :
    permKeyPick K ((permEquivIndex W).symm (τ * permEquivIndex W j)) =
      (permKeyPick K j).map τ.toEmbedding := by
  rw [permKeyPick, permKeyPick, Finset.map_map]
  congr 1
  ext x
  simp

private lemma exists_perm_map_eq {W : Type*} [Finite W] {A B : Finset W}
    (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm W, A.map σ.toEmbedding = B := by
  classical
  let _ := Fintype.ofFinite W
  have hc_compl : (Finset.univ \ A).card = (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_sdiff_of_subset (Finset.subset_univ B), hcard]
  let e₁ : {x : W // x ∈ A} ≃ {x : W // x ∈ B} := Finset.equivOfCardEq hcard
  let e₂ : {x : W // x ∉ A} ≃ {x : W // x ∉ B} :=
    (Equiv.subtypeEquivRight (by simp)).trans
      ((Finset.equivOfCardEq hc_compl).trans (Equiv.subtypeEquivRight (by simp)))
  let σ : Equiv.Perm W :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hyB ↦ ?_⟩
  · rintro ⟨x, hxA, rfl⟩
    have hσx : σ x = (e₁ ⟨x, hxA⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hxA]
    rw [hσx]
    exact (e₁ ⟨x, hxA⟩).2
  · refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    have hσy : σ.symm y = (e₁.symm ⟨y, hyB⟩).1 := by
      change ((Equiv.sumCompl (· ∈ B)).symm.trans
        ((Equiv.sumCongr e₁.symm e₂.symm).trans (Equiv.sumCompl (· ∈ A)))) y = _
      simp [Equiv.sumCompl_symm_apply_of_pos hyB]
    rw [hσy]
    exact (e₁.symm ⟨y, hyB⟩).2

private lemma map_permKeyPick_uniformOn {W : Type*} [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) :
    (uniformOn (Set.univ : Set (Fin (by classical exact Fintype.card (Equiv.Perm W))))).map
      (permKeyPick (W := W) K) = keyRingLaw W K := by
  classical
  set N := Fintype.card (Equiv.Perm W)
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨1⟩
  let ν : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hN_pos⟩, Set.mem_univ _⟩
  have hmeas : Measurable (permKeyPick (W := W) K) := Measurable.of_discrete
  let μ : Measure (Finset W) := ν.map (permKeyPick (W := W) K)
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ := isProbabilityMeasure_keyRingLaw hK
  change μ = keyRingLaw W K
  refine Measure.ext_of_measureReal_singleton fun A ↦ ?_
  have hcard_apply : ∀ C : Finset W,
      μ.real {C} =
        (((Finset.univ : Finset (Fin N)).filter fun j ↦ permKeyPick K j = C).card : ℝ) /
          (N : ℝ) := by
    intro C
    have hpre : permKeyPick (W := W) K ⁻¹' {C} =
        (((Finset.univ : Finset (Fin N)).filter fun j ↦ permKeyPick K j = C) : Set (Fin N)) := by
      ext j
      exact ⟨fun h ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩),
        fun h ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2⟩
    rw [show μ.real {C} = ν.real (permKeyPick (W := W) K ⁻¹' {C}) from
        map_measureReal_apply hmeas (measurableSet_singleton C),
      measureReal_def, show ν = uniformOn ((Finset.univ : Finset (Fin N)) : Set (Fin N)) by
        simp [ν],
      hpre, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
  by_cases hAK : A.card = K
  · have hconst : ∀ B : Finset W, B.card = K → μ.real {B} = μ.real {A} := by
      intro B hBK
      obtain ⟨σ, hσ⟩ := exists_perm_map_eq (hAK.trans hBK.symm)
      rw [hcard_apply B, hcard_apply A]
      congr 1
      exact_mod_cast (Finset.card_bij
        (fun j _ ↦ (permEquivIndex W).symm (σ⁻¹ * permEquivIndex W j))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [permKeyPick_mul, hj, ← hσ, Finset.map_map]
          ext w
          simp)
        (fun j₁ _ j₂ _ h ↦ (permEquivIndex W).injective
          (mul_left_cancel ((permEquivIndex W).symm.injective h)))
        fun j hj ↦ ⟨(permEquivIndex W).symm (σ * permEquivIndex W j), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [permKeyPick_mul, hj, hσ], by simp⟩)
    have hzero_out : ∀ B : Finset W, B.card ≠ K → μ.real {B} = 0 := by
      intro B hBK
      rw [hcard_apply B]
      have hemp : ((Finset.univ : Finset (Fin N)).filter fun j ↦ permKeyPick K j = B) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq
        exact hBK (hEq ▸ card_permKeyPick hK j)
      simp [hemp]
    have hsum1 : ∑ B : Finset W, μ.real {B} = 1 := by
      have huniv :
          (⋃ B ∈ (Finset.univ : Finset (Finset W)), ({B} : Set (Finset W))) = Set.univ := by
        ext B; simp
      have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Finset W)) : Set (Finset W))
          (fun B ↦ ({B} : Set (Finset W))) := fun B₁ _ B₂ _ hne ↦ Set.disjoint_singleton.mpr hne
      have hb := measureReal_biUnion_finset (μ := μ) hpd fun _ _ ↦ (Set.toFinite _).measurableSet
      rw [huniv, probReal_univ] at hb
      exact hb.symm
    have hsplit : (∑ B : Finset W, μ.real {B}) =
        ∑ B ∈ (Finset.univ : Finset W).powersetCard K, μ.real {B} := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot ↦ ?_
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hnot
      exact hzero_out B hnot
    rw [hsplit, Finset.sum_congr rfl (fun B hB ↦ hconst B (Finset.mem_powersetCard.mp hB).2),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul] at hsum1
    simp only [keyRingLaw_real_singleton, hAK, ite_true]
    exact eq_inv_of_mul_eq_one_right (by linarith [hsum1])
  · simp only [keyRingLaw_real_singleton, hAK, ite_false]
    rw [hcard_apply A]
    have hemp : ((Finset.univ : Finset (Fin N)).filter fun j ↦ permKeyPick K j = A) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      exact hAK (hEq ▸ card_permKeyPick hK j)
    simp [hemp]

/-- **Monotone Key-Ring Coupling**: for any upward-closed graph property `E` (`IsUpperSet E`,
e.g. `SimpleGraph.Connected` or absence of isolated vertices) on a finite vertex set `V` and
`K₁ ≤ K₂ ≤ |W|`, `(randomKeyGraphMeasure V W K₁).real E ≤ (randomKeyGraphMeasure V W K₂).real E`. -/
theorem randomKeyGraphMeasure_real_mono_of_isUpperSet {V W : Type*} [Fintype V] [Fintype W]
    {K₁ K₂ : ℕ} (h12 : K₁ ≤ K₂) (hK₂ : K₂ ≤ Fintype.card W)
    {E : Set (SimpleGraph V)} (hE : IsUpperSet E) :
    (randomKeyGraphMeasure V W K₁).real E ≤ (randomKeyGraphMeasure V W K₂).real E := by
  classical
  set N := Fintype.card (Equiv.Perm W)
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨1⟩
  let ν : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hN_pos⟩, Set.mem_univ _⟩
  let P : Measure (V → Fin N) := Measure.pi fun _ : V ↦ ν
  have hmap_K : ∀ K ≤ Fintype.card W,
      P.map (fun ω ↦ keyRingGraph fun v ↦ permKeyPick (W := W) K (ω v)) =
      randomKeyGraphMeasure V W K := by
    intro K hK
    let _ := isProbabilityMeasure_keyRingLaw hK
    have hmc : Measurable (permKeyPick (W := W) K) := Measurable.of_discrete
    have hmv : Measurable (fun ω : V → Fin N ↦ fun v ↦ permKeyPick (W := W) K (ω v)) :=
      measurable_pi_iff.mpr fun v ↦ hmc.comp (measurable_pi_apply v)
    have hpi : P.map (fun ω : V → Fin N ↦ fun v ↦ permKeyPick (W := W) K (ω v)) =
        keyRingAssignmentMeasure V W K := by
      rw [keyRingAssignmentMeasure_def]
      exact (MeasureTheory.measurePreserving_pi (fun _ : V ↦ ν) (fun _ : V ↦ keyRingLaw W K)
        fun _ ↦ ⟨hmc, map_permKeyPick_uniformOn hK⟩).map_eq
    rw [randomKeyGraphMeasure_def, ← hpi, Measure.map_map measurable_keyRingGraph hmv]
    rfl
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hm1 : Measurable (fun ω : V → Fin N ↦ keyRingGraph fun v ↦ permKeyPick (W := W) K₁ (ω v)) :=
    measurable_keyRingGraph.comp
      (measurable_pi_iff.mpr fun v ↦
        (Measurable.of_discrete (f := permKeyPick (W := W) K₁)).comp (measurable_pi_apply v))
  have hm2 : Measurable (fun ω : V → Fin N ↦ keyRingGraph fun v ↦ permKeyPick (W := W) K₂ (ω v)) :=
    measurable_keyRingGraph.comp
      (measurable_pi_iff.mpr fun v ↦
        (Measurable.of_discrete (f := permKeyPick (W := W) K₂)).comp (measurable_pi_apply v))
  rw [← hmap_K K₁ (h12.trans hK₂), ← hmap_K K₂ hK₂,
    map_measureReal_apply hm1 hmE, map_measureReal_apply hm2 hmE]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact hE (keyRingGraph_mono fun v ↦ permKeyPick_mono h12 (ω v)) hω

/-- Concrete `[Nontrivial]` separation witness on `Fin 3` over key pool `Fin 3`:
at `K = 1` the connectivity probability is `1 / 9`, whereas at `K = 2` (`3 < 2 * 2`) the graph is
complete (and hence connected) with probability `1`. -/
theorem randomKeyGraph_nontrivial_witness :
    (randomKeyGraphMeasure (Fin 3) (Fin 3) 1).real
        {G : SimpleGraph (Fin 3) | G.Connected} = 1 / 9 ∧
      (randomKeyGraphMeasure (Fin 3) (Fin 3) 2).real
        {G : SimpleGraph (Fin 3) | G.Connected} = 1 := by
  refine ⟨?_, ?_⟩
  · rw [randomKeyGraphMeasure_real_connected_one (by simp)]
    norm_num
  · let _ := isProbabilityMeasure_randomKeyGraphMeasure (Fin 3) (W := Fin 3) (K := 2) (by simp)
    have htop := randomKeyGraphMeasure_real_top_of_lt (V := Fin 3) (W := Fin 3) (K := 2)
      (by simp) (by simp)
    have hsub : ({(⊤ : SimpleGraph (Fin 3))} : Set (SimpleGraph (Fin 3))) ⊆
        {G : SimpleGraph (Fin 3) | G.Connected} := by
      intro G hG
      rw [Set.mem_singleton_iff.mp hG]
      exact Connected.mk fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact Reachable.refl u
        · exact Adj.reachable ((SimpleGraph.top_adj _ _).mpr huv)
    have hle : (randomKeyGraphMeasure (Fin 3) (Fin 3) 2).real
        {G : SimpleGraph (Fin 3) | G.Connected} ≤ 1 := by
      rw [← probReal_univ (μ := randomKeyGraphMeasure (Fin 3) (Fin 3) 2)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
    exact le_antisymm hle (htop ▸ measureReal_mono hsub (measure_ne_top _ _))

end MonotoneCoupling

end SimpleGraph
