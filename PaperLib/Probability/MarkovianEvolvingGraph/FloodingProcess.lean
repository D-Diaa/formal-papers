/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Synchronous Flooding Dynamics and Deterministic Propagation Lower Bounds

This module defines synchronous information-flooding dynamics on evolving simple graph sequences
`G : ℕ → SimpleGraph V` over a finite vertex type `V`, together with completion times in `ℕ∞` and
deterministic degree-growth and metric-propagation lower bounds:

1. **Flooding process and `ℕ∞` completion times (`SimpleGraph.floodingInformed`,
   `SimpleGraph.floodingUninformed`, `SimpleGraph.sourceFloodingTime`,
   `SimpleGraph.floodingTime`)**: starting from a source vertex `s : V`, step `t` updates the
   informed set via `I_{t+1} = I_t ∪ (G t).externalNeighborFinset I_t`. Completion times are
   valued in `ℕ∞` so disconnected graph sequences evaluate to `⊤` rather than defaulting to `0`.
2. **Maximum-degree and metric-propagation lower bounds**: bounded maximum degree
   `(G t).maxDegree ≤ D` caps `|I_t| ≤ (1 + D)^t`, while bounded vertex displacement `≤ r` and
   transmission range `≤ R` in a pseudometric space cap
   `Dist.dist (pos 0 s) (pos t w) ≤ (R + r) * t` for all `w ∈ I_t`.

## Main declarations

* `SimpleGraph.floodingInformed`, `SimpleGraph.floodingUninformed`,
  `SimpleGraph.sourceFloodingTime`, `SimpleGraph.floodingTime`.
* `SimpleGraph.floodingTime_bot_of_nontrivial`, `SimpleGraph.floodingTime_top_of_nontrivial`:
  concrete divergent and unit-time `[Nontrivial]` witnesses.
* `SimpleGraph.card_externalNeighborFinset_le_mul_maxDegree`,
  `SimpleGraph.card_floodingInformed_le_pow_maxDegree`,
  `SimpleGraph.lt_floodingTime_of_maxDegree_le`.
* `SimpleGraph.dist_floodingInformed_le`, `SimpleGraph.lt_floodingTime_of_dist_gt`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Flooding process and `ℕ∞` completion times -/

section FloodingProcess

variable {V : Type*} [Fintype V]

/-- The finset of vertices informed by step `t` of the synchronous flooding process started from
source `s` on an evolving graph sequence `G : ℕ → SimpleGraph V`. -/
noncomputable def floodingInformed (G : ℕ → SimpleGraph V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | t + 1 =>
    by classical exact
      floodingInformed G s t ∪ (G t).externalNeighborFinset (floodingInformed G s t)

/-- Initial condition `floodingInformed G s 0 = {s}`. -/
@[simp]
theorem floodingInformed_zero (G : ℕ → SimpleGraph V) (s : V) :
    floodingInformed G s 0 = {s} := rfl

/-- Step recursion of `SimpleGraph.floodingInformed` under `[DecidableEq V]`. -/
theorem floodingInformed_succ [DecidableEq V] (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    floodingInformed G s (t + 1) =
      floodingInformed G s t ∪ (G t).externalNeighborFinset (floodingInformed G s t) := by
  simp only [floodingInformed]
  ext v
  classical
  simp

/-- Membership characterization for `floodingInformed G s (t + 1)`. -/
@[simp, grind =]
theorem mem_floodingInformed_succ_iff {G : ℕ → SimpleGraph V} {s v : V} {t : ℕ} :
    v ∈ floodingInformed G s (t + 1) ↔
      v ∈ floodingInformed G s t ∨
        v ∈ (G t).externalNeighborFinset (floodingInformed G s t) := by
  classical
  change v ∈ floodingInformed G s t ∪ (G t).externalNeighborFinset (floodingInformed G s t) ↔ _
  exact Finset.mem_union

/-- Cardinality step identity `|I_{t+1}| = |I_t| + |N_{G_t}(I_t)|`. -/
theorem card_floodingInformed_succ (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    (floodingInformed G s (t + 1)).card =
      (floodingInformed G s t).card +
        ((G t).externalNeighborFinset (floodingInformed G s t)).card := by
  classical
  exact (G t).card_union_externalNeighborFinset (floodingInformed G s t)

/-- The source `s` is informed at every step `t`. -/
theorem source_mem_floodingInformed (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    s ∈ floodingInformed G s t := by
  induction t with
  | zero => simp
  | succ t ih => exact mem_floodingInformed_succ_iff.mpr (Or.inl ih)

/-- The informed set `floodingInformed G s t` is nonempty at every step `t`. -/
theorem floodingInformed_nonempty (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    (floodingInformed G s t).Nonempty :=
  ⟨s, source_mem_floodingInformed G s t⟩

/-- `floodingInformed G s t` is monotone with respect to time `t`. -/
theorem floodingInformed_mono (G : ℕ → SimpleGraph V) (s : V) :
    Monotone (floodingInformed G s) := by
  refine monotone_nat_of_le_succ fun t v hv ↦ ?_
  exact mem_floodingInformed_succ_iff.mpr (Or.inl hv)

/-- Once all vertices are informed at step `t₁`, they remain informed at every step `t₂ ≥ t₁`. -/
theorem floodingInformed_eq_univ_of_le {G : ℕ → SimpleGraph V} {s : V} {t₁ t₂ : ℕ}
    (h : floodingInformed G s t₁ = Finset.univ) (hle : t₁ ≤ t₂) :
    floodingInformed G s t₂ = Finset.univ :=
  Finset.eq_univ_of_forall fun v ↦
    floodingInformed_mono G s hle (h ▸ Finset.mem_univ v)

/-- `floodingInformed G s T` depends on the graph sequence only at indices `t < T`. -/
theorem floodingInformed_congr {G₁ G₂ : ℕ → SimpleGraph V} (s : V) {T : ℕ}
    (hG : ∀ t < T, G₁ t = G₂ t) :
    floodingInformed G₁ s T = floodingInformed G₂ s T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have ih' := ih fun t ht ↦ hG t (Nat.lt_succ_of_lt ht)
    ext v
    rw [mem_floodingInformed_succ_iff, mem_floodingInformed_succ_iff, ih',
      hG T (Nat.lt_succ_self T)]

/-- The finset of vertices still uninformed at step `t` when flooding starts from `s`. -/
noncomputable def floodingUninformed (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) : Finset V :=
  by classical exact Finset.univ \ floodingInformed G s t

/-- Definitional unfolding of `SimpleGraph.floodingUninformed`. -/
theorem floodingUninformed_def (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    floodingUninformed G s t = by classical exact Finset.univ \ floodingInformed G s t := rfl

/-- Membership characterization for `floodingUninformed G s t`. -/
@[simp, grind =]
theorem mem_floodingUninformed_iff {G : ℕ → SimpleGraph V} {s v : V} {t : ℕ} :
    v ∈ floodingUninformed G s t ↔ v ∉ floodingInformed G s t := by
  classical
  simp [floodingUninformed_def]

/-- Partition of `V` into informed and uninformed vertices at step `t`. -/
theorem card_floodingInformed_add_uninformed (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    (floodingInformed G s t).card + (floodingUninformed G s t).card = Fintype.card V := by
  classical
  rw [floodingUninformed_def, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]

/-- The uninformed set is empty iff all vertices are informed. -/
@[simp]
theorem floodingUninformed_eq_empty_iff {G : ℕ → SimpleGraph V} {s : V} {t : ℕ} :
    floodingUninformed G s t = ∅ ↔ floodingInformed G s t = Finset.univ := by
  constructor
  · intro h
    refine Finset.eq_univ_of_forall fun v ↦ ?_
    by_contra hv
    have hmem : v ∈ floodingUninformed G s t := mem_floodingUninformed_iff.mpr hv
    rw [h] at hmem
    exact Finset.notMem_empty v hmem
  · intro h
    ext v
    simp [h]

/-- Backward uninformed growth inequality: every vertex in `floodingUninformed G s (t + 1)` and
every external `G t`-neighbor of `floodingUninformed G s (t + 1)` was uninformed at step `t`. -/
theorem card_floodingUninformed_add_externalNeighbor_le
    (G : ℕ → SimpleGraph V) (s : V) (t : ℕ) :
    (floodingUninformed G s (t + 1)).card +
        ((G t).externalNeighborFinset (floodingUninformed G s (t + 1))).card ≤
      (floodingUninformed G s t).card := by
  classical
  rw [← (G t).card_union_externalNeighborFinset (floodingUninformed G s (t + 1))]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [mem_floodingUninformed_iff]
  rcases Finset.mem_union.mp hw with hw_un | hw_nb
  · intro hw_in
    exact (mem_floodingUninformed_iff.mp hw_un)
      (mem_floodingInformed_succ_iff.mpr (Or.inl hw_in))
  · obtain ⟨_, u, hu_un, hwu⟩ := (G t).mem_externalNeighborFinset_iff.mp hw_nb
    intro hw_in
    have hu_not_t : u ∉ floodingInformed G s t := fun hu_in ↦
      (mem_floodingUninformed_iff.mp hu_un)
        (mem_floodingInformed_succ_iff.mpr (Or.inl hu_in))
    have hu_ext : u ∈ (G t).externalNeighborFinset (floodingInformed G s t) :=
      (G t).mem_externalNeighborFinset_iff.mpr ⟨hu_not_t, w, hw_in, hwu.symm⟩
    exact (mem_floodingUninformed_iff.mp hu_un)
      (mem_floodingInformed_succ_iff.mpr (Or.inr hu_ext))

/-- Completion time in `ℕ∞` of flooding from a fixed source `s : V` (`⊤` if all vertices are
never simultaneously informed). -/
noncomputable def sourceFloodingTime (G : ℕ → SimpleGraph V) (s : V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | floodingInformed G s t = Finset.univ})

/-- Definitional unfolding of `SimpleGraph.sourceFloodingTime`. -/
theorem sourceFloodingTime_def (G : ℕ → SimpleGraph V) (s : V) :
    sourceFloodingTime G s =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | floodingInformed G s t = Finset.univ}) := rfl

/-- Worst-case completion time in `ℕ∞` of flooding maximized over all sources `s : V`. -/
noncomputable def floodingTime (G : ℕ → SimpleGraph V) : ℕ∞ :=
  sSup (Set.range (sourceFloodingTime G))

/-- Definitional unfolding of `SimpleGraph.floodingTime`. -/
theorem floodingTime_def (G : ℕ → SimpleGraph V) :
    floodingTime G = sSup (Set.range (sourceFloodingTime G)) := rfl

/-- `sourceFloodingTime G s ≤ T` holds if and only if all vertices are informed at step `T`. -/
@[simp]
theorem sourceFloodingTime_le_coe_iff {G : ℕ → SimpleGraph V} {s : V} {T : ℕ} :
    sourceFloodingTime G s ≤ (T : ℕ∞) ↔ floodingInformed G s T = Finset.univ := by
  rw [sourceFloodingTime_def]
  constructor
  · intro hle
    by_contra hne
    have hall : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {t : ℕ | floodingInformed G s t = Finset.univ},
        ((T + 1 : ℕ) : ℕ∞) ≤ x := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Nat.cast_le]
      by_contra hlt
      exact hne (floodingInformed_eq_univ_of_le ht (by omega))
    have hge : ((T + 1 : ℕ) : ℕ∞) ≤
        sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | floodingInformed G s t = Finset.univ}) :=
      le_sInf hall
    have hcontra := hge.trans hle
    norm_cast at hcontra
    omega
  · intro hT
    exact sInf_le ⟨T, hT, rfl⟩

/-- `(T : ℕ∞) < sourceFloodingTime G s` iff `floodingInformed G s T ≠ Finset.univ`. -/
theorem lt_sourceFloodingTime_coe_iff {G : ℕ → SimpleGraph V} {s : V} {T : ℕ} :
    (T : ℕ∞) < sourceFloodingTime G s ↔ floodingInformed G s T ≠ Finset.univ := by
  rw [← not_le, sourceFloodingTime_le_coe_iff]

/-- `sourceFloodingTime G s ≤ floodingTime G` for every source `s : V`. -/
theorem sourceFloodingTime_le_floodingTime (G : ℕ → SimpleGraph V) (s : V) :
    sourceFloodingTime G s ≤ floodingTime G :=
  le_sSup ⟨s, rfl⟩

/-- `floodingTime G ≤ T` holds iff flooding from every source `s : V` finishes by step `T`. -/
@[simp]
theorem floodingTime_le_coe_iff {G : ℕ → SimpleGraph V} {T : ℕ} :
    floodingTime G ≤ (T : ℕ∞) ↔ ∀ s : V, floodingInformed G s T = Finset.univ := by
  rw [floodingTime_def, sSup_le_iff]
  constructor
  · intro h s
    exact sourceFloodingTime_le_coe_iff.mp (h _ ⟨s, rfl⟩)
  · rintro h _ ⟨s, rfl⟩
    exact sourceFloodingTime_le_coe_iff.mpr (h s)

/-- On a nonempty vertex set `V`, `(T : ℕ∞) < floodingTime G` iff some source `s : V` has not yet
informed all vertices at step `T`. -/
theorem lt_floodingTime_coe_iff {G : ℕ → SimpleGraph V} {T : ℕ} :
    (T : ℕ∞) < floodingTime G ↔ ∃ s : V, floodingInformed G s T ≠ Finset.univ := by
  rw [← not_le, floodingTime_le_coe_iff]
  push Not
  rfl

/-- Whether `floodingTime G ≤ T` depends only on `G t` for `t < T`. -/
theorem floodingTime_le_coe_congr {G₁ G₂ : ℕ → SimpleGraph V} {T : ℕ}
    (hG : ∀ t < T, G₁ t = G₂ t) :
    (floodingTime G₁ ≤ (T : ℕ∞)) ↔ (floodingTime G₂ ≤ (T : ℕ∞)) := by
  simp only [floodingTime_le_coe_iff]
  exact forall_congr' fun s ↦ by rw [floodingInformed_congr s hG]

/-- On a subsingleton vertex type `V`, `floodingTime G = 0`. -/
theorem floodingTime_of_subsingleton [Subsingleton V] (G : ℕ → SimpleGraph V) :
    floodingTime G = 0 := by
  rw [← nonpos_iff_eq_zero, floodingTime_def, sSup_le_iff]
  rintro _ ⟨s, rfl⟩
  change sourceFloodingTime G s ≤ ((0 : ℕ) : ℕ∞)
  rw [sourceFloodingTime_le_coe_iff]
  ext v
  simp [Subsingleton.elim v s]

/-- On a nontrivial vertex type `V` (`|V| ≥ 2`), `1 ≤ floodingTime G` for every evolving graph
`G`. -/
theorem one_le_floodingTime_of_nontrivial [Nontrivial V] (G : ℕ → SimpleGraph V) :
    (1 : ℕ∞) ≤ floodingTime G := by
  obtain ⟨s, u, hne⟩ := exists_pair_ne V
  have hlt : ((0 : ℕ) : ℕ∞) < sourceFloodingTime G s := by
    rw [lt_sourceFloodingTime_coe_iff]
    intro huniv
    have hu : u ∈ floodingInformed G s 0 := huniv ▸ Finset.mem_univ u
    simp [hne.symm] at hu
  have h1 : (1 : ℕ∞) ≤ sourceFloodingTime G s := Order.one_le_iff_pos.mpr hlt
  exact h1.trans (sourceFloodingTime_le_floodingTime G s)

/-- Concrete divergent witness: on a nontrivial vertex type `V`, the constant edgeless evolving
graph `fun _ ↦ ⊥` has `floodingTime = ⊤`. -/
theorem floodingTime_bot_of_nontrivial [Nontrivial V] :
    floodingTime (fun _ ↦ (⊥ : SimpleGraph V)) = ⊤ := by
  obtain ⟨s, u, hne⟩ := exists_pair_ne V
  have hstay : ∀ t : ℕ, floodingInformed (fun _ ↦ (⊥ : SimpleGraph V)) s t = {s} := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      ext v
      rw [mem_floodingInformed_succ_iff, ih]
      simp
  have htop : sourceFloodingTime (fun _ ↦ (⊥ : SimpleGraph V)) s = ⊤ := by
    rw [sourceFloodingTime_def]
    have hempty :
        {t : ℕ | floodingInformed (fun _ ↦ (⊥ : SimpleGraph V)) s t = Finset.univ} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hstay t]
      intro huniv
      have hu : u ∈ ({s} : Finset V) := huniv ▸ Finset.mem_univ u
      exact hne.symm (Finset.mem_singleton.mp hu)
    simp [hempty]
  exact top_unique (htop ▸ sourceFloodingTime_le_floodingTime _ s)

/-- Concrete positive witness: on a nontrivial vertex type `V`, the constant complete evolving
graph `fun _ ↦ ⊤` finishes flooding in exact time `floodingTime = 1`. -/
theorem floodingTime_top_of_nontrivial [Nontrivial V] :
    floodingTime (fun _ ↦ (⊤ : SimpleGraph V)) = 1 := by
  refine le_antisymm ?_ (one_le_floodingTime_of_nontrivial _)
  change floodingTime (fun _ ↦ (⊤ : SimpleGraph V)) ≤ ((1 : ℕ) : ℕ∞)
  rw [floodingTime_le_coe_iff]
  intro s
  ext v
  simp only [mem_floodingInformed_succ_iff, floodingInformed_zero, Finset.mem_singleton,
    mem_externalNeighborFinset_iff, top_adj, Finset.mem_univ, iff_true]
  by_cases hvs : v = s
  · exact Or.inl hvs
  · exact Or.inr ⟨hvs, s, rfl, Ne.symm hvs⟩

end FloodingProcess

/-! ### 2. Maximum-degree and metric-propagation lower bounds on flooding time -/

section DeterministicLowerBounds

variable {V : Type*} [Fintype V]

/-- For any finite simple graph `G` and vertex subset `I`, the external neighborhood size is at
most `|I| * Δ(G)`. -/
theorem card_externalNeighborFinset_le_mul_maxDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    (G.externalNeighborFinset I).card ≤ I.card * G.maxDegree := by
  classical
  have hsub : G.externalNeighborFinset I ⊆ I.biUnion fun u ↦ G.neighborFinset u := by
    intro v hv
    obtain ⟨_, u, hu, huv⟩ := G.mem_externalNeighborFinset_iff.mp hv
    exact Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr huv⟩
  calc (G.externalNeighborFinset I).card
      ≤ (I.biUnion fun u ↦ G.neighborFinset u).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ I, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ I, G.degree u := by simp only [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ ∑ _u ∈ I, G.maxDegree := Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u
    _ = I.card * G.maxDegree := by simp

/-- If `(G t).maxDegree ≤ D` for all `t < T`, then at most `(1 + D) ^ T` vertices are informed by
step `T`. -/
theorem card_floodingInformed_le_pow_maxDegree
    {G : ℕ → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (s : V) {T D : ℕ}
    (hdeg : ∀ t < T, (G t).maxDegree ≤ D) :
    (floodingInformed G s T).card ≤ (1 + D) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih fun t ht ↦ hdeg t (Nat.lt_succ_of_lt ht)
    have hD := hdeg T (Nat.lt_succ_self T)
    calc (floodingInformed G s (T + 1)).card
        = (floodingInformed G s T).card +
            ((G T).externalNeighborFinset (floodingInformed G s T)).card :=
          card_floodingInformed_succ G s T
      _ ≤ (floodingInformed G s T).card +
            (floodingInformed G s T).card * (G T).maxDegree :=
          Nat.add_le_add_left (card_externalNeighborFinset_le_mul_maxDegree (G T) _) _
      _ ≤ (floodingInformed G s T).card + (floodingInformed G s T).card * D :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _
      _ = (floodingInformed G s T).card * (1 + D) := by ring
      _ ≤ (1 + D) ^ T * (1 + D) := Nat.mul_le_mul_right _ ih'
      _ = (1 + D) ^ (T + 1) := (pow_succ (1 + D) T).symm

/-- Maximum-degree lower bound on `floodingTime`: if `(G t).maxDegree ≤ D` for all `t < T` and
`(1 + D) ^ T < |V|`, then `(T : ℕ∞) < floodingTime G`. -/
theorem lt_floodingTime_of_maxDegree_le [Nonempty V]
    {G : ℕ → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] {T D : ℕ}
    (hdeg : ∀ t < T, (G t).maxDegree ≤ D) (hlt : (1 + D) ^ T < Fintype.card V) :
    (T : ℕ∞) < floodingTime G := by
  rw [lt_floodingTime_coe_iff]
  obtain ⟨s⟩ := ‹Nonempty V›
  refine ⟨s, fun huniv ↦ ?_⟩
  have hcard := card_floodingInformed_le_pow_maxDegree s hdeg
  rw [huniv, Finset.card_univ] at hcard
  omega

/-- Metric-propagation speed bound: if vertices move by at most `r` per step and edges only join
vertices at distance at most `R`, then every vertex `w` informed at step `t ≤ T` lies within
distance `(R + r) * t` of the initial source position `pos 0 s`. -/
theorem dist_floodingInformed_le {X : Type*} [PseudoMetricSpace X]
    {G : ℕ → SimpleGraph V} {pos : ℕ → V → X} {R r : ℝ} (hR : 0 ≤ R)
    (s : V) {T : ℕ}
    (hmove : ∀ t < T, ∀ w : V, Dist.dist (pos t w) (pos (t + 1) w) ≤ r)
    (hedge : ∀ t < T, ∀ u w : V, (G t).Adj u w → Dist.dist (pos t u) (pos t w) ≤ R) :
    ∀ t ≤ T, ∀ w ∈ floodingInformed G s t,
      Dist.dist (pos 0 s) (pos t w) ≤ (R + r) * (t : ℝ) := by
  intro t htT
  induction t with
  | zero =>
    intro w hw
    rw [floodingInformed_zero, Finset.mem_singleton] at hw
    subst hw
    simp
  | succ t ih =>
    intro w hw
    have ht_lt : t < T := Nat.lt_of_succ_le htT
    have ih' := ih (Nat.le_of_succ_le htT)
    rcases mem_floodingInformed_succ_iff.mp hw with hw_old | hw_new
    · calc Dist.dist (pos 0 s) (pos (t + 1) w)
          ≤ Dist.dist (pos 0 s) (pos t w) + Dist.dist (pos t w) (pos (t + 1) w) :=
            _root_.dist_triangle _ _ _
        _ ≤ (R + r) * (t : ℝ) + r := add_le_add (ih' w hw_old) (hmove t ht_lt w)
        _ ≤ (R + r) * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
    · obtain ⟨_, u, hu_old, huw⟩ := (G t).mem_externalNeighborFinset_iff.mp hw_new
      calc Dist.dist (pos 0 s) (pos (t + 1) w)
          ≤ Dist.dist (pos 0 s) (pos t u) + Dist.dist (pos t u) (pos (t + 1) w) :=
            _root_.dist_triangle _ _ _
        _ ≤ Dist.dist (pos 0 s) (pos t u) +
              (Dist.dist (pos t u) (pos t w) + Dist.dist (pos t w) (pos (t + 1) w)) :=
            add_le_add le_rfl (_root_.dist_triangle _ _ _)
        _ ≤ (R + r) * (t : ℝ) + (R + r) :=
            add_le_add (ih' u hu_old) (add_le_add (hedge t ht_lt u w huw) (hmove t ht_lt w))
        _ = (R + r) * ((t + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Metric-propagation lower bound on `floodingTime`: if two vertices `s, u : V` start at distance
`Dist.dist (pos 0 s) (pos 0 u) > (R + 2 * r) * T`, vertices move by at most `r` per step, and
edges at step `t < T` join only vertices at distance `≤ R`, then `(T : ℕ∞) < floodingTime G`. -/
theorem lt_floodingTime_of_dist_gt {X : Type*} [PseudoMetricSpace X]
    {G : ℕ → SimpleGraph V} {pos : ℕ → V → X} {R r : ℝ} (hR : 0 ≤ R)
    {s u : V} {T : ℕ}
    (hmove : ∀ t < T, ∀ w : V, Dist.dist (pos t w) (pos (t + 1) w) ≤ r)
    (hedge : ∀ t < T, ∀ v w : V, (G t).Adj v w → Dist.dist (pos t v) (pos t w) ≤ R)
    (hdist : (R + 2 * r) * (T : ℝ) < Dist.dist (pos 0 s) (pos 0 u)) :
    (T : ℕ∞) < floodingTime G := by
  have hu_drift : ∀ t ≤ T,
      Dist.dist (pos 0 s) (pos 0 u) - r * (t : ℝ) ≤ Dist.dist (pos 0 s) (pos t u) := by
    intro t htT
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le htT
      have htri : Dist.dist (pos 0 s) (pos t u) ≤
          Dist.dist (pos 0 s) (pos (t + 1) u) + Dist.dist (pos t u) (pos (t + 1) u) := by
        simpa [_root_.dist_comm (pos (t + 1) u) (pos t u)] using
          _root_.dist_triangle (pos 0 s) (pos (t + 1) u) (pos t u)
      have hstep := hmove t ht_lt u
      have ih' := ih (Nat.le_of_succ_le htT)
      push_cast
      linarith
  rw [lt_floodingTime_coe_iff]
  refine ⟨s, fun huniv ↦ ?_⟩
  have hreach := dist_floodingInformed_le hR s hmove hedge T le_rfl u
    (huniv ▸ Finset.mem_univ u)
  have hdr := hu_drift T le_rfl
  linarith

end DeterministicLowerBounds

end SimpleGraph
