module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

/-!
# Vertex Expansion, 1-Lipschitz Variance Bounds, and Shortest-Path Graph Transport

This module develops vertex expansion, $1$-Lipschitz variance bounds, and shortest-path
Kantorovich–Rubinstein transport duality on finite connected simple graphs:

1. **External neighborhood and vertex expansion**: `SimpleGraph.externalNeighborSet`,
   `SimpleGraph.externalNeighborFinset`, and `SimpleGraph.HasVertexExpansion` (expressing strict
   expansion $|N_G(W)| > |W| / \ell$ on all nonempty sets $W$ with $|W| \le |V| / 2$), together
   with membership, disjointness, and cardinality APIs.
2. **1-Lipschitz functions and variance bound under vertex expansion**: equivalence of shortest-path
   and edge $1$-Lipschitzness (`SimpleGraph.abs_sub_le_dist_iff_adj_le_one`), existence of a
   median (`SimpleGraph.exists_median`), geometric tail decay, and the variance bounds
   `SimpleGraph.sum_sq_le_of_hasVertexExpansion` and
   `SimpleGraph.sum_sub_mean_sq_le_of_hasVertexExpansion`.
3. **Shortest-path finite transport distance and Kantorovich–Rubinstein duality**:
   `SimpleGraph.graphTransportDist` defined as the infimum of expected shortest-path cost over
   `MeasureTheory.IsDiscreteCoupling` plans, primal attainment and basic metric properties, weak
   duality, dual attainment via infimal convolution from
   `TauCeti.exists_cost_eq_finiteDualValue`, strong duality
   (`SimpleGraph.graphTransportDist_eq_sSup_lipschitz`), and the expansion transport inequality
   `SimpleGraph.graphTransportDist_le_of_hasVertexExpansion`.
4. **Non-vacuity and exact-evaluation witnesses**: positive expansion witness on $K_3$
   (`SimpleGraph.hasVertexExpansion_top_finThree`), negative expansion witness on the edgeless
   graph on `Fin 2` (`SimpleGraph.not_hasVertexExpansion_bot_finTwo`), and exact transport
   evaluation on $K_2$ (`SimpleGraph.graphTransportDist_top_finTwo_dirac`).

## Main declarations

- `SimpleGraph.externalNeighborSet`, `SimpleGraph.externalNeighborSet_def`,
  `SimpleGraph.mem_externalNeighborSet_iff`, `SimpleGraph.disjoint_externalNeighborSet`,
  `SimpleGraph.externalNeighborFinset`, `SimpleGraph.externalNeighborFinset_def`,
  `SimpleGraph.mem_externalNeighborFinset_iff`, `SimpleGraph.coe_externalNeighborFinset`,
  `SimpleGraph.disjoint_externalNeighborFinset`, `SimpleGraph.card_union_externalNeighborFinset`.
- `SimpleGraph.HasVertexExpansion`, `SimpleGraph.hasVertexExpansion_def`,
  `SimpleGraph.hasVertexExpansion_iff`.
- `SimpleGraph.abs_sub_le_dist_iff_adj_le_one`, `SimpleGraph.exists_median`,
  `SimpleGraph.sum_sq_le_of_hasVertexExpansion`,
  `SimpleGraph.sum_sub_mean_sq_le_of_hasVertexExpansion`.
- `SimpleGraph.graphTransportDist`, `SimpleGraph.graphTransportDist_def`,
  `SimpleGraph.exists_isDiscreteCoupling_graphTransportDist_eq`,
  `SimpleGraph.isLeast_graphTransportDist`,
  `SimpleGraph.graphTransportDist_le_of_isDiscreteCoupling`,
  `SimpleGraph.graphTransportDist_nonneg`, `SimpleGraph.graphTransportDist_comm`,
  `SimpleGraph.graphTransportDist_self`, `SimpleGraph.sum_mul_sub_le_graphTransportDist`,
  `SimpleGraph.exists_lipschitz_sum_mul_sub_eq_graphTransportDist`,
  `SimpleGraph.isGreatest_lipschitz_graphTransportDist`,
  `SimpleGraph.graphTransportDist_eq_sSup_lipschitz`,
  `SimpleGraph.graphTransportDist_le_of_hasVertexExpansion`.
- `SimpleGraph.hasVertexExpansion_top_finThree`,
  `SimpleGraph.not_hasVertexExpansion_bot_finTwo`,
  `SimpleGraph.graphTransportDist_top_finTwo_dirac`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. External Neighborhood and Vertex Expansion -/

section ExternalNeighbor

variable {V : Type*} (G : SimpleGraph V)

/-- The **external neighborhood** of a vertex set `W` in `G`: all vertices outside `W` that are
adjacent in `G` to at least one vertex of `W`. -/
def externalNeighborSet (W : Set V) : Set V :=
  {v | v ∉ W ∧ ∃ u ∈ W, G.Adj u v}

/-- Definitional equation for `SimpleGraph.externalNeighborSet`. -/
theorem externalNeighborSet_def (W : Set V) :
    G.externalNeighborSet W = {v | v ∉ W ∧ ∃ u ∈ W, G.Adj u v} :=
  rfl

/-- Membership characterization for `SimpleGraph.externalNeighborSet`. -/
@[simp, grind =]
theorem mem_externalNeighborSet_iff {W : Set V} {v : V} :
    v ∈ G.externalNeighborSet W ↔ v ∉ W ∧ ∃ u ∈ W, G.Adj u v :=
  Iff.rfl

/-- A set `W` is disjoint from its external neighborhood `G.externalNeighborSet W`. -/
theorem disjoint_externalNeighborSet (W : Set V) : Disjoint W (G.externalNeighborSet W) :=
  Set.disjoint_left.2 fun _ hv hmem ↦ hmem.1 hv

/-- The external neighborhood of the empty set is empty. -/
@[simp]
theorem externalNeighborSet_empty : G.externalNeighborSet ∅ = ∅ := by
  ext v
  simp

/-- The external neighborhood of `Set.univ` is empty. -/
@[simp]
theorem externalNeighborSet_univ : G.externalNeighborSet Set.univ = ∅ := by
  ext v
  simp

/-- The union `W ∪ G.externalNeighborSet W` is monotone in `W`. -/
theorem union_externalNeighborSet_mono {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) :
    W₁ ∪ G.externalNeighborSet W₁ ⊆ W₂ ∪ G.externalNeighborSet W₂ := by
  intro v hv
  by_cases hv2 : v ∈ W₂
  · exact Or.inl hv2
  · rcases hv with hv1 | ⟨_, u, hu, huv⟩
    · exact absurd (h hv1) hv2
    · exact Or.inr ⟨hv2, u, h hu, huv⟩

/-- If every vertex in `W₁` has all its neighbors inside `W₂`, then the external neighborhood of
`W₁` is contained in `W₂ \ W₁`. -/
theorem externalNeighborSet_subset_diff {W₁ W₂ : Set V}
    (h : ∀ u ∈ W₁, ∀ v, G.Adj u v → v ∈ W₂) :
    G.externalNeighborSet W₁ ⊆ W₂ \ W₁ := by
  rintro v ⟨hv, u, hu, huv⟩
  exact ⟨h u hu v huv, hv⟩

end ExternalNeighbor

section ExternalNeighborFinset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The **external neighborhood finset** of a finite vertex set `W` in a finite graph `G`: all
vertices outside `W` that have a neighbor in `W`. Defined via `classical` so callers need not
supply `DecidableEq V` or `DecidableRel G.Adj`. -/
noncomputable def externalNeighborFinset (W : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ W ∧ ∃ u ∈ W, G.Adj u v) (Classical.decPred _) Finset.univ

/-- Definitional equation for `SimpleGraph.externalNeighborFinset`. -/
theorem externalNeighborFinset_def (W : Finset V) :
    G.externalNeighborFinset W =
      @Finset.filter V (fun v ↦ v ∉ W ∧ ∃ u ∈ W, G.Adj u v) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `SimpleGraph.externalNeighborFinset`. -/
@[simp, grind =]
theorem mem_externalNeighborFinset_iff {W : Finset V} {v : V} :
    v ∈ G.externalNeighborFinset W ↔ v ∉ W ∧ ∃ u ∈ W, G.Adj u v := by
  simp [externalNeighborFinset_def]

/-- Coercion of `SimpleGraph.externalNeighborFinset` to `Set V` agrees with
`SimpleGraph.externalNeighborSet`. -/
@[simp, grind =]
theorem coe_externalNeighborFinset (W : Finset V) :
    (G.externalNeighborFinset W : Set V) = G.externalNeighborSet (W : Set V) := by
  ext v
  simp

/-- A finset `W` is disjoint from its external neighborhood `G.externalNeighborFinset W`. -/
theorem disjoint_externalNeighborFinset (W : Finset V) :
    Disjoint W (G.externalNeighborFinset W) :=
  Finset.disjoint_left.2 fun _ hv hmem ↦ ((G.mem_externalNeighborFinset_iff).1 hmem).1 hv

/-- The external neighborhood of `∅` is `∅`. -/
@[simp]
theorem externalNeighborFinset_empty : G.externalNeighborFinset ∅ = ∅ := by
  ext v
  simp

/-- The external neighborhood of `Finset.univ` is `∅`. -/
@[simp]
theorem externalNeighborFinset_univ : G.externalNeighborFinset Finset.univ = ∅ := by
  ext v
  simp

/-- The cardinality of `W ∪ G.externalNeighborFinset W` equals `W.card` plus the cardinality of
the external neighborhood of `W`. -/
theorem card_union_externalNeighborFinset [DecidableEq V] (W : Finset V) :
    (W ∪ G.externalNeighborFinset W).card = W.card + (G.externalNeighborFinset W).card :=
  Finset.card_union_of_disjoint (G.disjoint_externalNeighborFinset W)

/-- If every neighbor of a vertex in `W₁` lies in `W₂`, then
`G.externalNeighborFinset W₁ ⊆ W₂ \ W₁`. -/
theorem externalNeighborFinset_subset_sdiff [DecidableEq V] {W₁ W₂ : Finset V}
    (h : ∀ u ∈ W₁, ∀ v, G.Adj u v → v ∈ W₂) :
    G.externalNeighborFinset W₁ ⊆ W₂ \ W₁ := by
  intro v hv
  obtain ⟨hv1, u, hu, huv⟩ := (G.mem_externalNeighborFinset_iff).1 hv
  exact Finset.mem_sdiff.2 ⟨h u hu v huv, hv1⟩

/-- A finite graph `G` **has vertex expansion with parameter `ℓ`** if every nonempty vertex subset
`W` of size at most `|V| / 2` satisfies `|W| / ℓ < |N_G(W)|`. -/
def HasVertexExpansion (ℓ : ℝ) : Prop :=
  ∀ W : Finset V, W.Nonempty → (W.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    (W.card : ℝ) / ℓ < ((G.externalNeighborFinset W).card : ℝ)

/-- Definitional equation for `SimpleGraph.HasVertexExpansion`. -/
theorem hasVertexExpansion_def (ℓ : ℝ) :
    G.HasVertexExpansion ℓ =
      (∀ W : Finset V, W.Nonempty → (W.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        (W.card : ℝ) / ℓ < ((G.externalNeighborFinset W).card : ℝ)) :=
  rfl

/-- Characterization of `SimpleGraph.HasVertexExpansion`. -/
@[simp, grind =]
theorem hasVertexExpansion_iff (ℓ : ℝ) :
    G.HasVertexExpansion ℓ ↔
      ∀ W : Finset V, W.Nonempty → (W.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        (W.card : ℝ) / ℓ < ((G.externalNeighborFinset W).card : ℝ) :=
  Iff.rfl

end ExternalNeighborFinset

/-! ### 2. 1-Lipschitz Functions, Medians, and Variance Bound -/

section LipschitzVariance

variable {V : Type*} (G : SimpleGraph V)

private lemma abs_sub_le_walk_length {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h := (abs_add_le (f a - f b) (f b - f c)).trans (add_le_add (hf a b hab) ih)
    simp only [sub_add_sub_cancel] at h
    simpa [add_comm] using h

/-- On a connected graph `G`, a real function `f : V → ℝ` is `1`-Lipschitz with respect to the
shortest-path distance `G.dist` if and only if `|f x - f y| ≤ 1` on every edge `G.Adj x y`. -/
theorem abs_sub_le_dist_iff_adj_le_one (hconn : G.Connected) {f : V → ℝ} :
    (∀ x y : V, |f x - f y| ≤ (G.dist x y : ℝ)) ↔
      (∀ x y : V, G.Adj x y → |f x - f y| ≤ 1) := by
  constructor
  · intro hf x y hxy
    simpa [SimpleGraph.dist_eq_one_iff_adj.2 hxy] using hf x y
  · intro hf x y
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    rw [← hp]
    exact G.abs_sub_le_walk_length hf p

/-- Every real-valued function `f` on a nonempty finite type `V` admits a median `m : ℝ` such that
at most `|V| / 2` vertices satisfy `m < f v` and at most `|V| / 2` vertices satisfy `f v < m`. -/
theorem exists_median [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ m : ℝ,
      (({v : V | m < f v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) ∧
      (({v : V | f v < m}.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs_ne : s.Nonempty := Finset.univ_nonempty.image f
  let A : Finset ℝ := s.filter fun x ↦
    ((Finset.univ.filter fun v ↦ f v < x).card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  have hmin_mem : s.min' hs_ne ∈ A := by
    refine Finset.mem_filter.2 ⟨Finset.min'_mem s hs_ne, ?_⟩
    have hemp : (Finset.univ.filter fun v ↦ f v < s.min' hs_ne) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v _ ↦ not_lt.2 ?_
      exact Finset.min'_le s (f v) (Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  have hA_ne : A.Nonempty := ⟨s.min' hs_ne, hmin_mem⟩
  let m : ℝ := A.max' hA_ne
  have hm_mem : m ∈ A := Finset.max'_mem A hA_ne
  have hm_low_fin : ((Finset.univ.filter fun v ↦ f v < m).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
    (Finset.mem_filter.1 hm_mem).2
  have hm_high_fin :
      ((Finset.univ.filter fun v ↦ m < f v).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    let B : Finset ℝ := s.filter fun x ↦ m < x
    by_cases hB : B.Nonempty
    · let m' : ℝ := B.min' hB
      have hm'_mem : m' ∈ B := Finset.min'_mem B hB
      have hm'_s : m' ∈ s := (Finset.mem_filter.1 hm'_mem).1
      have hm_lt_m' : m < m' := (Finset.mem_filter.1 hm'_mem).2
      have hm'_notA : m' ∉ A := fun h ↦ not_lt_of_ge (Finset.le_max' A m' h) hm_lt_m'
      have hm'_gt : (Fintype.card V : ℝ) / 2 <
          ((Finset.univ.filter fun v ↦ f v < m').card : ℝ) := by
        by_contra hle
        exact hm'_notA (Finset.mem_filter.2 ⟨hm'_s, not_lt.1 hle⟩)
      have hdisj : Disjoint (Finset.univ.filter fun v ↦ f v < m')
          (Finset.univ.filter fun v ↦ m < f v) := by
        refine Finset.disjoint_filter.2 fun v _ hlt hgt ↦ ?_
        have hfv_B : f v ∈ B := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hgt⟩
        exact not_lt_of_ge (Finset.min'_le B (f v) hfv_B) hlt
      have hcard_le : (Finset.univ.filter fun v ↦ f v < m').card +
          (Finset.univ.filter fun v ↦ m < f v).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hcard_leR : ((Finset.univ.filter fun v ↦ f v < m').card : ℝ) +
          ((Finset.univ.filter fun v ↦ m < f v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    · have hemp : (Finset.univ.filter fun v ↦ m < f v) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun v _ hgt ↦ hB ⟨f v, Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hgt⟩⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  refine ⟨m, ?_, ?_⟩
  · have hEq : ({v : V | m < f v} : Set V) =
        ((Finset.univ.filter fun v ↦ m < f v : Finset V) : Set V) := by
      ext v; simp
    rw [hEq, Set.ncard_coe_finset]
    exact hm_high_fin
  · have hEq : ({v : V | f v < m} : Set V) =
        ((Finset.univ.filter fun v ↦ f v < m : Finset V) : Set V) := by
      ext v; simp
    rw [hEq, Set.ncard_coe_finset]
    exact hm_low_fin

private lemma upper_tail_bound [Fintype V] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) {m : ℝ}
    (hm : ({v : V | m < f v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    ∀ j : ℕ, ({v : V | m + (j : ℝ) < f v}.ncard : ℝ) ≤
      ((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ j := by
  classical
  have hncard : ∀ c : ℝ, ({v : V | c < f v}.ncard : ℝ) =
      ((Finset.univ.filter fun v ↦ c < f v).card : ℝ) := fun c ↦ by
    have hEq : ({v : V | c < f v} : Set V) =
        ((Finset.univ.filter fun v ↦ c < f v : Finset V) : Set V) := by ext v; simp
    rw [hEq, Set.ncard_coe_finset]
  intro j
  rw [hncard]
  induction j with
  | zero =>
    simpa [hncard] using hm
  | succ j ih =>
    let Uj : Finset V := Finset.univ.filter fun v ↦ m + (j : ℝ) < f v
    let Uj1 : Finset V := Finset.univ.filter fun v ↦ m + ((j + 1 : ℕ) : ℝ) < f v
    have hstep : (Uj1.card : ℝ) ≤ (ℓ / (ℓ + 1)) * (Uj.card : ℝ) := by
      by_cases hne : Uj1.Nonempty
      · have hsub : Uj1 ⊆ Uj := by
          intro v hv
          simp only [Uj1, Uj, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add,
            Nat.cast_one] at hv ⊢
          linarith
        have hsub0 : Uj1 ⊆ Finset.univ.filter fun v ↦ m < f v := by
          intro v hv
          simp only [Uj1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hle_half : (Uj1.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
          (Nat.cast_le.2 (Finset.card_le_card hsub0)).trans (by rwa [hncard] at hm)
        have hnbr : G.externalNeighborFinset Uj1 ⊆ Uj \ Uj1 := by
          refine G.externalNeighborFinset_subset_sdiff fun u hu v huv ↦ ?_
          simp only [Uj1, Uj, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add,
            Nat.cast_one] at hu ⊢
          have habs := abs_le.1 (hf u v huv)
          linarith
        have hunion : Uj1 ∪ G.externalNeighborFinset Uj1 ⊆ Uj :=
          Finset.union_subset hsub (hnbr.trans Finset.sdiff_subset)
        have hcard_union : (Uj1.card : ℝ) + ((G.externalNeighborFinset Uj1).card : ℝ) ≤
            (Uj.card : ℝ) := by
          have hc : Uj1.card + (G.externalNeighborFinset Uj1).card ≤ Uj.card := by
            rw [← G.card_union_externalNeighborFinset Uj1]
            exact Finset.card_le_card hunion
          exact_mod_cast hc
        have hexp' : (Uj1.card : ℝ) / ℓ < ((G.externalNeighborFinset Uj1).card : ℝ) :=
          hexp Uj1 hne hle_half
        have hℓ1 : 0 < ℓ + 1 := by linarith
        have h1 : (Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ ≤ (Uj.card : ℝ) := by linarith
        have hmul : (Uj1.card : ℝ) * (ℓ + 1) ≤ (Uj.card : ℝ) * ℓ := by
          have h2 : ((Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ) * ℓ ≤ (Uj.card : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right h1 hℓ.le
          have h3 : ((Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ) * ℓ = (Uj1.card : ℝ) * (ℓ + 1) := by
            field_simp [hℓ.ne']
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓ1]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
        positivity
    calc (Uj1.card : ℝ) ≤ (ℓ / (ℓ + 1)) * (Uj.card : ℝ) := hstep
      _ ≤ (ℓ / (ℓ + 1)) * (((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ j) := by
          gcongr
      _ = ((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ (j + 1) := by
          rw [pow_succ']
          ring

private lemma sum_sq_sub_median_le [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∃ m : ℝ, ∑ v : V, (f v - m) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨m, hm_high, hm_low⟩ := exists_median f
    have hℓpos : 0 < ℓ := by linarith
    have hℓ1pos : 0 < ℓ + 1 := by linarith
    have hupper := G.upper_tail_bound hℓpos hexp hf hm_high
    have hneg_lip : ∀ x y, G.Adj x y → |(-f x) - (-f y)| ≤ 1 := fun x y hxy ↦ by
      have : (-f x) - (-f y) = -(f x - f y) := by ring
      rw [this, abs_neg]
      exact hf x y hxy
    have hneg_med : ({v : V | -m < -f v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hset : ({v : V | -m < -f v} : Set V) = {v : V | f v < m} := by
        ext v; simp [neg_lt_neg_iff]
      rwa [hset]
    have hlower_raw := G.upper_tail_bound hℓpos hexp hneg_lip hneg_med
    have htail : ∀ j : ℕ, ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) ≤
        (Fintype.card V : ℝ) * (ℓ / (ℓ + 1)) ^ j := by
      intro j
      have hsub : (Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|) ⊆
          (Finset.univ.filter fun v ↦ m + (j : ℝ) < f v) ∪
            (Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        rcases lt_abs.1 hv with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hcard : ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) ≤
          ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card : ℝ) +
            ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card : ℝ) := by
        have hc : (Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card ≤
            (Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card +
              (Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact_mod_cast hc
      have hu_eq : ({v : V | m + (j : ℝ) < f v}.ncard : ℝ) =
          ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card : ℝ) := by
        have hEq : ({v : V | m + (j : ℝ) < f v} : Set V) =
            ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v : Finset V) : Set V) := by ext v; simp
        rw [hEq, Set.ncard_coe_finset]
      have hl_eq : ({v : V | -m + (j : ℝ) < -f v}.ncard : ℝ) =
          ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card : ℝ) := by
        have hEq : ({v : V | -m + (j : ℝ) < -f v} : Set V) =
            ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v : Finset V) : Set V) := by ext v; simp
        rw [hEq, Set.ncard_coe_finset]
      linarith [hu_eq ▸ hupper j, hl_eq ▸ hlower_raw j]
    let r : V → ℕ := fun v ↦ Nat.ceil |f v - m|
    let M : ℕ := Finset.univ.sup r
    have hr_le : ∀ v : V, r v ≤ M := fun v ↦ Finset.le_sup (Finset.mem_univ v)
    have hsq_id : ∀ n : ℕ, ((n : ℝ) ^ 2) = ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        ring
    have hr_lt_iff : ∀ (v : V) (j : ℕ), j < r v ↔ (j : ℝ) < |f v - m| := fun v j ↦ by
      simp only [r, Nat.lt_ceil]
    have hsum_sq_le_r : ∑ v : V, (f v - m) ^ 2 ≤ ∑ v : V, (r v : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have habs : |f v - m| ≤ (r v : ℝ) := Nat.le_ceil |f v - m|
      calc (f v - m) ^ 2 = |f v - m| ^ 2 := (sq_abs _).symm
        _ ≤ (r v : ℝ) ^ 2 := by gcongr
    have hdouble : ∑ v : V, (r v : ℝ) ^ 2 =
        ∑ j ∈ Finset.range M,
          (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) := by
      calc ∑ v : V, (r v : ℝ) ^ 2
          = ∑ v : V, ∑ j ∈ Finset.range (r v), (2 * (j : ℝ) + 1) :=
            Finset.sum_congr rfl fun v _ ↦ hsq_id (r v)
        _ = ∑ v : V, ∑ j ∈ Finset.range M,
              if (j : ℝ) < |f v - m| then (2 * (j : ℝ) + 1) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_range, Finset.mem_filter]
            exact ⟨fun hj ↦ ⟨lt_of_lt_of_le hj (hr_le v), (hr_lt_iff v j).1 hj⟩,
              fun h ↦ (hr_lt_iff v j).2 h.2⟩
        _ = ∑ j ∈ Finset.range M, ∑ v : V,
              if (j : ℝ) < |f v - m| then (2 * (j : ℝ) + 1) else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range M,
              (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    let t : ℝ := ℓ / (ℓ + 1)
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_lt_one : t < 1 := (div_lt_one hℓ1pos).2 (by linarith)
    have ht_abs : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    have hsum1 : HasSum (fun j : ℕ ↦ t ^ j) (1 - t)⁻¹ :=
      hasSum_geometric_of_lt_one ht_nonneg ht_lt_one
    have hsum2 : HasSum (fun j : ℕ ↦ (j : ℝ) * t ^ j) (t / (1 - t) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one ht_abs
    have hsum_comb : HasSum (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * t ^ j)
        (2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) := by
      have h2 := hsum2.mul_left 2
      have hadd := h2.add hsum1
      convert hadd using 1
      ext j
      ring
    have hfin_le : ∑ j ∈ Finset.range M, (2 * (j : ℝ) + 1) * t ^ j ≤
        2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹ :=
      sum_le_hasSum (Finset.range M) (fun j _ ↦ by positivity) hsum_comb
    have h1mt : 1 - t = 1 / (ℓ + 1) := by
      dsimp only [t]
      field_simp [hℓ1pos.ne']
      ring
    have hval : 2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹ = (2 * ℓ + 1) * (ℓ + 1) := by
      rw [h1mt]
      dsimp only [t]
      field_simp [hℓ1pos.ne']
    have hpoly : (2 * ℓ + 1) * (ℓ + 1) ≤ 6 * ℓ ^ 2 := by nlinarith
    refine ⟨m, ?_⟩
    calc ∑ v : V, (f v - m) ^ 2
        ≤ ∑ v : V, (r v : ℝ) ^ 2 := hsum_sq_le_r
      _ = ∑ j ∈ Finset.range M,
            (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) :=
          hdouble
      _ ≤ ∑ j ∈ Finset.range M,
            (2 * (j : ℝ) + 1) * ((Fintype.card V : ℝ) * t ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (htail j) (by positivity)
      _ = (Fintype.card V : ℝ) * ∑ j ∈ Finset.range M, (2 * (j : ℝ) + 1) * t ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (Fintype.card V : ℝ) * (2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) := by
          gcongr
      _ = (Fintype.card V : ℝ) * ((2 * ℓ + 1) * (ℓ + 1)) := by rw [hval]
      _ ≤ (Fintype.card V : ℝ) * (6 * ℓ ^ 2) := by gcongr
      _ = 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by ring
  · rw [not_nonempty_iff] at hne
    exact ⟨0, by simp⟩

/-- **1-Lipschitz variance bound under vertex expansion.** If `G` is a finite graph with
`G.HasVertexExpansion ℓ` (`1 ≤ ℓ`) and `f : V → ℝ` is `1`-Lipschitz along edges with zero sum,
then `∑ v, (f v) ^ 2 ≤ 6 * |V| * ℓ ^ 2`. -/
theorem sum_sq_le_of_hasVertexExpansion [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) (hsum : ∑ v, f v = 0) :
    ∑ v, (f v) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  obtain ⟨m, hm⟩ := G.sum_sq_sub_median_le hℓ hexp hf
  have hexpand : ∑ v : V, (f v - m) ^ 2 = ∑ v : V, (f v) ^ 2 + (Fintype.card V : ℝ) * m ^ 2 := by
    have hterm : ∀ v : V, (f v - m) ^ 2 = (f v) ^ 2 - 2 * m * f v + m ^ 2 := fun v ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * m ^ 2 := by positivity
  linarith

/-- **Centered 1-Lipschitz variance bound under vertex expansion.** For any edge-`1`-Lipschitz
function `f : V → ℝ` on a finite graph `G` with `G.HasVertexExpansion ℓ` (`1 ≤ ℓ`), subtracting
the mean `μ = (∑ y, f y) / |V|` satisfies `∑ v, (f v - μ) ^ 2 ≤ 6 * |V| * ℓ ^ 2`. -/
theorem sum_sub_mean_sq_le_of_hasVertexExpansion [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∑ v, (f v - (∑ y, f y) / (Fintype.card V : ℝ)) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  by_cases hne : Nonempty V
  · let μ : ℝ := (∑ y, f y) / (Fintype.card V : ℝ)
    let g : V → ℝ := fun v ↦ f v - μ
    have hg_lip : ∀ x y, G.Adj x y → |g x - g y| ≤ 1 := fun x y hxy ↦ by
      have : g x - g y = f x - f y := by dsimp only [g]; ring
      rw [this]
      exact hf x y hxy
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hg_sum : ∑ v, g v = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      field_simp [hcard_ne]
      ring
    exact G.sum_sq_le_of_hasVertexExpansion hℓ hexp hg_lip hg_sum
  · rw [not_nonempty_iff] at hne
    simp

end LipschitzVariance

/-! ### 3. Shortest-Path Transport Distance and Kantorovich–Rubinstein Duality -/

section GraphTransport

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The **shortest-path finite transport distance** `D_G(a, b)` between two real weight vectors
`a, b : V → ℝ` on a finite graph `G`, defined as the infimum of expected shortest-path cost
`∑ x, ∑ y, G.dist x y * P x y` over all discrete couplings `P` of `a` and `b`. -/
noncomputable def graphTransportDist (a b : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
    r = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y}

/-- Definitional equation for `SimpleGraph.graphTransportDist`. -/
theorem graphTransportDist_def (a b : V → ℝ) :
    G.graphTransportDist a b =
      sInf {r : ℝ | ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
        r = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y} :=
  rfl

private noncomputable def weightVecToPMF {w : V → ℝ} (hw : MeasureTheory.IsWeightVec w) : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (w v)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hw.nonneg v), hw.sum_eq_one, ENNReal.ofReal_one]

private lemma weightVecToPMF_toReal {w : V → ℝ} (hw : MeasureTheory.IsWeightVec w) (v : V) :
    (weightVecToPMF hw v).toReal = w v := by
  simp [weightVecToPMF, ENNReal.toReal_ofReal (hw.nonneg v)]

private lemma coupling_to_transportMatrix {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b)
    {P : V → V → ℝ} (hP : MeasureTheory.IsDiscreteCoupling a b P) :
    ∃ A : TauCeti.TransportMatrix (weightVecToPMF ha) (weightVecToPMF hb),
      A.cost (fun p ↦ (G.dist p.1 p.2 : ℝ)) = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y := by
  have hmem : (fun p : V × V ↦ P p.1 p.2) ∈
      TauCeti.RealPlans (weightVecToPMF ha) (weightVecToPMF hb) := by
    refine ⟨fun q ↦ hP.nonneg q.1 q.2, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [weightVecToPMF_toReal]; exact hP.sum_snd x
    · rw [weightVecToPMF_toReal]; exact hP.sum_fst y
  refine ⟨TauCeti.TransportMatrix.ofRealFun hmem, ?_⟩
  rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]

private lemma transportMatrix_to_coupling {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b)
    (A : TauCeti.TransportMatrix (weightVecToPMF ha) (weightVecToPMF hb)) :
    ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
      ∑ x, ∑ y, (G.dist x y : ℝ) * P x y = A.cost (fun p ↦ (G.dist p.1 p.2 : ℝ)) := by
  refine ⟨fun x y ↦ A.toRealFun (x, y), ⟨fun x y ↦ A.toRealFun_nonneg (x, y), ?_, ?_⟩, ?_⟩
  · intro x; simpa [weightVecToPMF_toReal] using A.sum_toRealFun_row x
  · intro y; simpa [weightVecToPMF_toReal] using A.sum_toRealFun_col y
  · rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]

/-- **Primal attainment** for `SimpleGraph.graphTransportDist`: for any two weight vectors `a` and
`b`, there is a discrete coupling `P` whose shortest-path transport cost attains
`G.graphTransportDist a b`. -/
theorem exists_isDiscreteCoupling_graphTransportDist_eq {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
      ∑ x, ∑ y, (G.dist x y : ℝ) * P x y = G.graphTransportDist a b := by
  let c : V × V → ℝ := fun p ↦ (G.dist p.1 p.2 : ℝ)
  obtain ⟨A, hAmin⟩ := TauCeti.TransportMatrix.exists_forall_cost_le c
    (weightVecToPMF ha) (weightVecToPMF hb)
  obtain ⟨P, hP, hPcost⟩ := G.transportMatrix_to_coupling ha hb A
  have hleast : IsLeast {r : ℝ | ∃ Q : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b Q ∧
      r = ∑ x, ∑ y, (G.dist x y : ℝ) * Q x y} (A.cost c) := by
    refine ⟨⟨P, hP, hPcost.symm⟩, ?_⟩
    rintro r ⟨Q, hQ, rfl⟩
    obtain ⟨B, hBcost⟩ := G.coupling_to_transportMatrix ha hb hQ
    rw [← hBcost]
    exact hAmin B
  refine ⟨P, hP, ?_⟩
  rw [graphTransportDist_def, hleast.csInf_eq, hPcost]

/-- `G.graphTransportDist a b` is the least element of the set of discrete-coupling transport
costs between weight vectors `a` and `b`. -/
theorem isLeast_graphTransportDist {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    IsLeast {r : ℝ | ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
      r = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y} (G.graphTransportDist a b) := by
  obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq ha hb
  refine ⟨⟨P, hP, hPeq.symm⟩, ?_⟩
  rintro r ⟨Q, hQ, rfl⟩
  rw [graphTransportDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro s ⟨R, hR, rfl⟩
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hR.nonneg x y)

/-- The shortest-path transport distance is bounded above by the cost of any discrete coupling. -/
theorem graphTransportDist_le_of_isDiscreteCoupling {a b : V → ℝ} {P : V → V → ℝ}
    (hP : MeasureTheory.IsDiscreteCoupling a b P) :
    G.graphTransportDist a b ≤ ∑ x, ∑ y, (G.dist x y : ℝ) * P x y := by
  rw [graphTransportDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro s ⟨R, hR, rfl⟩
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hR.nonneg x y)

/-- `G.graphTransportDist a b` is nonnegative for any weight vectors `a` and `b`. -/
theorem graphTransportDist_nonneg {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    0 ≤ G.graphTransportDist a b := by
  obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq ha hb
  rw [← hPeq]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hP.nonneg x y)

/-- `SimpleGraph.graphTransportDist` is symmetric in the two weight vectors. -/
theorem graphTransportDist_comm (a b : V → ℝ) :
    G.graphTransportDist a b = G.graphTransportDist b a := by
  simp only [graphTransportDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun y x ↦ P x y, MeasureTheory.isDiscreteCoupling_symm hP, ?_⟩
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [SimpleGraph.dist_comm]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun y x ↦ P x y, MeasureTheory.isDiscreteCoupling_symm hP, ?_⟩
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [SimpleGraph.dist_comm]

/-- The shortest-path transport distance from a weight vector `a` to itself is `0`. -/
theorem graphTransportDist_self {a : V → ℝ} (ha : MeasureTheory.IsWeightVec a) :
    G.graphTransportDist a a = 0 := by
  classical
  refine le_antisymm ?_ (G.graphTransportDist_nonneg ha ha)
  have hle := G.graphTransportDist_le_of_isDiscreteCoupling
    (MeasureTheory.isDiscreteCoupling_diag ha.nonneg)
  refine hle.trans_eq ?_
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- **Weak Kantorovich–Rubinstein duality** on a connected finite graph: for every
edge-`1`-Lipschitz function `f : V → ℝ` and weight vectors `a, b`,
`∑ x, f x * (a x - b x) ≤ G.graphTransportDist a b`. -/
theorem sum_mul_sub_le_graphTransportDist (hconn : G.Connected) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∑ x, f x * (a x - b x) ≤ G.graphTransportDist a b := by
  have hdist := (G.abs_sub_le_dist_iff_adj_le_one hconn).2 hf
  obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq ha hb
  rw [← hPeq]
  have hdiff : ∑ x, f x * (a x - b x) = ∑ x, ∑ y, (f x - f y) * P x y := by
    calc ∑ x, f x * (a x - b x)
        = (∑ x, f x * a x) - (∑ y, f y * b y) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ x, f x * ∑ y, P x y) - (∑ y, f y * ∑ x, P x y) := by
          congr 1
          · exact Finset.sum_congr rfl fun x _ ↦ by rw [hP.sum_snd x]
          · exact Finset.sum_congr rfl fun y _ ↦ by rw [hP.sum_fst y]
      _ = (∑ x, ∑ y, f x * P x y) - (∑ x, ∑ y, f y * P x y) := by
          simp only [Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
      _ = ∑ x, ∑ y, (f x - f y) * P x y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hdiff]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hdist x y)) (hP.nonneg x y)

/-- **Dual attainment for Kantorovich–Rubinstein duality** on a connected finite graph: for any two
weight vectors `a` and `b`, there exists an edge-`1`-Lipschitz function `f : V → ℝ` attaining
`∑ x, f x * (a x - b x) = G.graphTransportDist a b`. -/
theorem exists_lipschitz_sum_mul_sub_eq_graphTransportDist (hconn : G.Connected) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
      ∑ x, f x * (a x - b x) = G.graphTransportDist a b := by
  have : Nonempty V := ha.nonempty
  let c : V × V → ℝ := fun p ↦ (G.dist p.1 p.2 : ℝ)
  obtain ⟨A, φ, ψ, hAmin, hfeas, heq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue c (weightVecToPMF ha) (weightVecToPMF hb)
  have hcost_eq : A.cost c = G.graphTransportDist a b := by
    obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq ha hb
    obtain ⟨B, hBcost⟩ := G.coupling_to_transportMatrix ha hb hP
    obtain ⟨Q, hQ, hQcost⟩ := G.transportMatrix_to_coupling ha hb A
    refine le_antisymm ?_ ?_
    · rw [← hPeq, ← hBcost]
      exact hAmin B
    · rw [← hQcost]
      exact G.graphTransportDist_le_of_isDiscreteCoupling hQ
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  let f : V → ℝ := fun x ↦ Finset.univ.inf' hne fun y ↦ (G.dist x y : ℝ) - ψ y
  have hf_lip : ∀ x y, G.Adj x y → |f x - f y| ≤ 1 := by
    have hsub : ∀ p q : V, G.Adj p q → f p - f q ≤ 1 := fun p q hpq ↦ by
      rw [sub_le_iff_le_add]
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun y : V ↦ (G.dist q y : ℝ) - ψ y)
      dsimp only [f]
      rw [hy₀]
      refine (Finset.inf'_le (fun y : V ↦ (G.dist p y : ℝ) - ψ y) (Finset.mem_univ y₀)).trans ?_
      have htri : G.dist p y₀ ≤ G.dist p q + G.dist q y₀ := hconn.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hpq] at htri
      have htriR : (G.dist p y₀ : ℝ) ≤ 1 + (G.dist q y₀ : ℝ) := by exact_mod_cast htri
      linarith
    intro x y hxy
    exact abs_le.2 ⟨by linarith [hsub y x hxy.symm], hsub x y hxy⟩
  have hφ_le : ∀ x : V, φ x ≤ f x := fun x ↦
    Finset.le_inf' hne _ fun y _ ↦ by
      have hxy : φ x + ψ y ≤ (G.dist x y : ℝ) := hfeas x y
      linarith
  have hf_le_negψ : ∀ y : V, f y ≤ -ψ y := fun y ↦ by
    have hle := Finset.inf'_le (fun z : V ↦ (G.dist y z : ℝ) - ψ z) (Finset.mem_univ y)
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle
    exact hle
  refine ⟨f, hf_lip, le_antisymm (G.sum_mul_sub_le_graphTransportDist hconn ha hb hf_lip) ?_⟩
  rw [← hcost_eq, heq, TauCeti.finiteDualValue_def]
  have h1 : ∑ x : V, (weightVecToPMF ha x).toReal * φ x ≤ ∑ x : V, f x * a x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [weightVecToPMF_toReal, mul_comm (f x)]
    exact mul_le_mul_of_nonneg_left (hφ_le x) (ha.nonneg x)
  have h2 : ∑ y : V, (weightVecToPMF hb y).toReal * ψ y ≤ -(∑ y : V, f y * b y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [weightVecToPMF_toReal, mul_comm (f y), ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hf_le_negψ y]) (hb.nonneg y)
  have hsplit : ∑ x : V, f x * (a x - b x) = (∑ x : V, f x * a x) - ∑ y : V, f y * b y := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- `G.graphTransportDist a b` is the greatest value of `∑ x, f x * (a x - b x)` over all
edge-`1`-Lipschitz functions `f : V → ℝ`. -/
theorem isGreatest_lipschitz_graphTransportDist (hconn : G.Connected) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    IsGreatest
      {r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
        r = ∑ x, f x * (a x - b x)}
      (G.graphTransportDist a b) := by
  obtain ⟨f, hlip, hf⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn ha hb
  refine ⟨⟨f, hlip, hf.symm⟩, ?_⟩
  rintro r ⟨g, hglip, rfl⟩
  exact G.sum_mul_sub_le_graphTransportDist hconn ha hb hglip

/-- **Strong Kantorovich–Rubinstein duality** on a connected finite graph:
`G.graphTransportDist a b` equals the supremum of `∑ x, f x * (a x - b x)` over all
edge-`1`-Lipschitz functions `f : V → ℝ`. -/
theorem graphTransportDist_eq_sSup_lipschitz (hconn : G.Connected) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    G.graphTransportDist a b =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
        r = ∑ x, f x * (a x - b x)} :=
  (G.isGreatest_lipschitz_graphTransportDist hconn ha hb).csSup_eq.symm

/-- **Transport distance bound under vertex expansion.** If `G` is a finite connected graph with
`G.HasVertexExpansion ℓ` (`1 ≤ ℓ`), then for any two weight vectors `a` and `b`,
`G.graphTransportDist a b ≤ √(6 * |V|) * ℓ * √(∑ x, (a x - b x) ^ 2)`. -/
theorem graphTransportDist_le_of_hasVertexExpansion (hconn : G.Connected) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    G.graphTransportDist a b ≤
      Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ * Real.sqrt (∑ x, (a x - b x) ^ 2) := by
  obtain ⟨f, hf_lip, hf_eq⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn ha hb
  rw [← hf_eq]
  let μ : ℝ := (∑ y, f y) / (Fintype.card V : ℝ)
  have hdiff_sum : ∑ x, (a x - b x) = 0 := by
    rw [Finset.sum_sub_distrib, ha.sum_eq_one, hb.sum_eq_one, sub_self]
  have hshift : ∑ x, f x * (a x - b x) = ∑ x, (f x - μ) * (a x - b x) := by
    have hterm : ∀ x, (f x - μ) * (a x - b x) = f x * (a x - b x) - μ * (a x - b x) :=
      fun x ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff_sum, mul_zero, sub_zero]
  rw [hshift]
  have hcs : (∑ x, (f x - μ) * (a x - b x)) ^ 2 ≤
      (∑ x, (f x - μ) ^ 2) * (∑ x, (a x - b x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ f x - μ) (fun x ↦ a x - b x)
  have hvar : ∑ x, (f x - μ) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 :=
    G.sum_sub_mean_sq_le_of_hasVertexExpansion hℓ hexp hf_lip
  have hsq_nonneg : 0 ≤ ∑ x, (a x - b x) ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hprod : (∑ x, (f x - μ) * (a x - b x)) ^ 2 ≤
      (Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ * Real.sqrt (∑ x, (a x - b x) ^ 2)) ^ 2 := by
    calc (∑ x, (f x - μ) * (a x - b x)) ^ 2
        ≤ (∑ x, (f x - μ) ^ 2) * (∑ x, (a x - b x) ^ 2) := hcs
      _ ≤ (6 * (Fintype.card V : ℝ) * ℓ ^ 2) * (∑ x, (a x - b x) ^ 2) :=
          mul_le_mul_of_nonneg_right hvar hsq_nonneg
      _ = (Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ * Real.sqrt (∑ x, (a x - b x) ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsq_nonneg]
  have hrhs_nonneg :
      0 ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ * Real.sqrt (∑ x, (a x - b x) ^ 2) := by
    positivity
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hprod hrhs_nonneg)

end GraphTransport

/-! ### 4. Concrete Non-Vacuity and Exact-Evaluation Witnesses -/

section Witnesses

/-- Positive expansion witness: the complete graph `K_3` on `Fin 3` satisfies
`HasVertexExpansion 1`. -/
theorem hasVertexExpansion_top_finThree : (⊤ : SimpleGraph (Fin 3)).HasVertexExpansion 1 := by
  intro W hW hcard
  have hcard1 : W.card = 1 := by
    have h1 : 1 ≤ W.card := Finset.card_pos.2 hW
    have h2 : (W.card : ℝ) ≤ (3 : ℝ) / 2 := by simpa using hcard
    have h3 : W.card ≤ 1 := by
      by_contra hgt
      have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (show 2 ≤ W.card by omega)
      linarith
    omega
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hcard1
  have hnbr : (⊤ : SimpleGraph (Fin 3)).externalNeighborFinset {u} = Finset.univ.erase u := by
    ext v
    simp only [mem_externalNeighborFinset_iff, Finset.mem_singleton, exists_eq_left,
      top_adj, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩
  rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ u)]
  norm_num

/-- Negative expansion witness: the edgeless graph `⊥` on `Fin 2` fails `HasVertexExpansion 1`. -/
theorem not_hasVertexExpansion_bot_finTwo : ¬ (⊥ : SimpleGraph (Fin 2)).HasVertexExpansion 1 := by
  intro hexp
  have h := hexp {0} (Finset.singleton_nonempty 0) (by norm_num)
  have hemp : (⊥ : SimpleGraph (Fin 2)).externalNeighborFinset {0} = ∅ := by
    ext v
    simp
  rw [hemp] at h
  norm_num at h

/-- Exact transport-distance witness: on the complete graph `K_2` on `Fin 2`, the shortest-path
transport distance between the Dirac weight vectors at `0` and `1` equals `1`. -/
theorem graphTransportDist_top_finTwo_dirac :
    (⊤ : SimpleGraph (Fin 2)).graphTransportDist
      (fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else 0)
      (fun x : Fin 2 ↦ if x = 1 then (1 : ℝ) else 0) = 1 := by
  let a : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun x ↦ if x = 1 then 1 else 0
  have ha : MeasureTheory.IsWeightVec a := by
    refine ⟨fun x ↦ by fin_cases x <;> norm_num [a], ?_⟩
    simp [a]
  have hb : MeasureTheory.IsWeightVec b := by
    refine ⟨fun x ↦ by fin_cases x <;> norm_num [b], ?_⟩
    simp [b]
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    SimpleGraph.connected_top
  refine le_antisymm ?_ ?_
  · have hP : MeasureTheory.IsDiscreteCoupling a b (fun x y ↦ a x * b y) :=
      MeasureTheory.isDiscreteCoupling_mul ha hb
    have hle := (⊤ : SimpleGraph (Fin 2)).graphTransportDist_le_of_isDiscreteCoupling hP
    refine hle.trans_eq ?_
    simp [a, b, SimpleGraph.dist_top_of_ne]
  · have hlip : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y → |a x - a y| ≤ 1 := by
      intro x y _
      fin_cases x <;> fin_cases y <;> norm_num [a]
    have hge := (⊤ : SimpleGraph (Fin 2)).sum_mul_sub_le_graphTransportDist hconn ha hb hlip
    simpa [Fin.sum_univ_two, a, b] using hge

end Witnesses

end SimpleGraph
