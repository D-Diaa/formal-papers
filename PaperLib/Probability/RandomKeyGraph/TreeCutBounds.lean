/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Probability.RandomKeyGraph.IsolatedNodes

/-!
# Spanning-Tree Probabilities, Cut-Isolation Conditioning, and Union Bounds in Random Key Graphs

This module develops the combinatorial and probabilistic cut machinery controlling disconnected
configurations without isolated vertices in a uniform random key graph $\mathbb{K}(V, W, K)$:

1. **Key-ring unions and isolated-component events**:
   - `SimpleGraph.keyUnion s ω`: union $\bigcup_{u \in s} S_u(\omega)$ of key rings across `s`;
   - `SimpleGraph.inducedConnectedEvent s`: induced connectivity of `(keyRingGraph ω).induce s`;
   - `SimpleGraph.cutIsolatedEvent s`: key disjointness between `s` and `V \ s`;
   - `SimpleGraph.isolatedComponentEvent s`: `inducedConnectedEvent s ∩ cutIsolatedEvent s`;
   - `SimpleGraph.prefixVertFinset n r`: canonical `r`-element prefix `{0, …, r - 1}` of `Fin n`.
2. **Component extraction and symmetric cut union bound**:
   every disconnected graph without isolated vertices on `n ≥ 2` vertices possesses a connected
   isolated vertex subset `s` with `2 ≤ |s| ≤ n / 2`, yielding a binomial-weighted cut union bound
   over `2 ≤ r ≤ n / 2`.
3. **Exact spanning-tree probability and Cayley union bound**:
   leaf-deletion induction proves `(randomKeyGraphMeasure U W K).real {G | T ≤ G} =
   (1 - q(K, |W|))^{|U| - 1}` for every tree `T`, and summing over Cayley's `|U|^{|U| - 2}` labeled
   spanning trees gives `(randomKeyGraphMeasure U W K).real {G | G.Connected} ≤
   |U|^{|U| - 2} (1 - q(K, |W|))^{|U| - 1}`.
4. **Conditional cut-isolation and two-piece key-union decomposition**:
   conditioning on `(ω u)_{u ∈ s}` bounds both `ℙ[|⋃_{u ∈ s} ω u| ≤ x] ≤
   |W|.choose x * (x / |W|)^{|s| * K}` and the two-piece threshold estimate splitting at `x`.

## Main declarations

* `SimpleGraph.keyUnion`, `SimpleGraph.inducedConnectedEvent`, `SimpleGraph.cutIsolatedEvent`,
  `SimpleGraph.isolatedComponentEvent`, `SimpleGraph.prefixVertFinset`.
* `SimpleGraph.randomKeyGraphMeasure_real_not_connected_inter_hasNoIsolatedVertices_le`.
* `SimpleGraph.randomKeyGraphMeasure_real_tree_le`,
  `SimpleGraph.randomKeyGraphMeasure_real_connected_le_cayley`,
  `SimpleGraph.keyRingAssignmentMeasure_real_inducedConnectedEvent_le_cayley`.
* `SimpleGraph.keyRingAssignmentMeasure_real_isolatedComponentEvent_inter_le`,
  `SimpleGraph.keyRingAssignmentMeasure_real_card_keyUnion_le`,
  `SimpleGraph.keyRingAssignmentMeasure_real_isolatedComponentEvent_le_two_piece`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Finset

namespace SimpleGraph

/-! ### 1. Key-Ring Unions, Cut Events, and Prefix Subsets -/

section CutEvents

/-- Union $\bigcup_{u \in s} \omega(u)$ of the key rings held by a vertex subset `s : Finset V`. -/
def keyUnion {V W : Type*} [DecidableEq W] (s : Finset V) (ω : V → Finset W) : Finset W :=
  s.biUnion ω

/-- Definitional unfolding of `SimpleGraph.keyUnion`. -/
theorem keyUnion_def {V W : Type*} [DecidableEq W] (s : Finset V) (ω : V → Finset W) :
    keyUnion s ω = s.biUnion ω := rfl

@[simp, grind =]
theorem mem_keyUnion {V W : Type*} [DecidableEq W] {s : Finset V} {ω : V → Finset W} {w : W} :
    w ∈ keyUnion s ω ↔ ∃ u ∈ s, w ∈ ω u :=
  Finset.mem_biUnion

/-- Upper bound `|keyUnion s ω| ≤ |s| * K` whenever every vertex in `s` holds at most `K` keys. -/
theorem card_keyUnion_le_mul {V W : Type*} [DecidableEq W] {s : Finset V} {ω : V → Finset W}
    {K : ℕ} (h : ∀ u ∈ s, (ω u).card ≤ K) :
    (keyUnion s ω).card ≤ s.card * K := by
  rw [keyUnion_def]
  calc (s.biUnion ω).card
      ≤ ∑ u ∈ s, (ω u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s, K := Finset.sum_le_sum h
    _ = s.card * K := by simp

/-- Lower bound `K ≤ |keyUnion s ω|` whenever `s` is nonempty and every `u ∈ s` holds at least
`K` keys. -/
theorem le_card_keyUnion_of_nonempty {V W : Type*} [DecidableEq W] {s : Finset V}
    (hs : s.Nonempty) {ω : V → Finset W} {K : ℕ} (h : ∀ u ∈ s, K ≤ (ω u).card) :
    K ≤ (keyUnion s ω).card := by
  obtain ⟨u₀, hu₀⟩ := hs
  exact (h u₀ hu₀).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem ω hu₀))

/-- Event on `(V → Finset W)` that the subgraph of `keyRingGraph ω` induced by `s` is connected. -/
def inducedConnectedEvent {V : Type*} (W : Type*) (s : Finset V) : Set (V → Finset W) :=
  {ω : V → Finset W | ((keyRingGraph ω).induce (s : Set V)).Connected}

/-- Definitional unfolding of `SimpleGraph.inducedConnectedEvent`. -/
theorem inducedConnectedEvent_def {V : Type*} (W : Type*) (s : Finset V) :
    inducedConnectedEvent W s =
      {ω : V → Finset W | ((keyRingGraph ω).induce (s : Set V)).Connected} := rfl

@[simp]
theorem mem_inducedConnectedEvent {V W : Type*} {s : Finset V} {ω : V → Finset W} :
    ω ∈ inducedConnectedEvent W s ↔ ((keyRingGraph ω).induce (s : Set V)).Connected := Iff.rfl

/-- Event on `(V → Finset W)` that every vertex in `s` has key ring disjoint from every vertex
outside `s`. -/
def cutIsolatedEvent {V : Type*} (W : Type*) (s : Finset V) : Set (V → Finset W) :=
  {ω : V → Finset W | ∀ u ∈ s, ∀ v ∉ s, Disjoint (ω u) (ω v)}

/-- Definitional unfolding of `SimpleGraph.cutIsolatedEvent`. -/
theorem cutIsolatedEvent_def {V : Type*} (W : Type*) (s : Finset V) :
    cutIsolatedEvent W s = {ω : V → Finset W | ∀ u ∈ s, ∀ v ∉ s, Disjoint (ω u) (ω v)} := rfl

@[simp]
theorem mem_cutIsolatedEvent {V W : Type*} {s : Finset V} {ω : V → Finset W} :
    ω ∈ cutIsolatedEvent W s ↔ ∀ u ∈ s, ∀ v ∉ s, Disjoint (ω u) (ω v) := Iff.rfl

/-- Cut isolation of `s` is equivalent to disjointness of `keyUnion s ω` from `ω v` for every
`v ∉ s`. -/
theorem mem_cutIsolatedEvent_iff_disjoint_keyUnion {V W : Type*} [DecidableEq W] {s : Finset V}
    {ω : V → Finset W} :
    ω ∈ cutIsolatedEvent W s ↔ ∀ v ∉ s, Disjoint (keyUnion s ω) (ω v) := by
  rw [mem_cutIsolatedEvent, keyUnion_def]
  refine ⟨fun h v hv ↦ Finset.disjoint_left.mpr fun w hw hwv ↦ ?_,
    fun h u hu v hv ↦ Finset.disjoint_left.mpr fun w hwu hwv ↦ ?_⟩
  · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (h u hu v hv) hwu hwv
  · exact Finset.disjoint_left.mp (h v hv) (Finset.mem_biUnion.mpr ⟨u, hu, hwu⟩) hwv

/-- Event `A(s) = C(s) ∩ B(s)` that `s` induces a connected isolated component in `keyRingGraph ω`.
-/
def isolatedComponentEvent {V : Type*} (W : Type*) (s : Finset V) : Set (V → Finset W) :=
  inducedConnectedEvent W s ∩ cutIsolatedEvent W s

/-- Definitional unfolding of `SimpleGraph.isolatedComponentEvent`. -/
theorem isolatedComponentEvent_def {V : Type*} (W : Type*) (s : Finset V) :
    isolatedComponentEvent W s = inducedConnectedEvent W s ∩ cutIsolatedEvent W s := rfl

@[simp]
theorem mem_isolatedComponentEvent {V W : Type*} {s : Finset V} {ω : V → Finset W} :
    ω ∈ isolatedComponentEvent W s ↔
      ((keyRingGraph ω).induce (s : Set V)).Connected ∧
        ∀ u ∈ s, ∀ v ∉ s, Disjoint (ω u) (ω v) := Iff.rfl

/-- Canonical `r`-element prefix `{i : Fin n | i.1 < r}` of `Fin n`. -/
def prefixVertFinset (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < r

/-- Definitional unfolding of `SimpleGraph.prefixVertFinset`. -/
theorem prefixVertFinset_def (n r : ℕ) :
    prefixVertFinset n r = Finset.univ.filter fun i : Fin n ↦ i.1 < r := rfl

@[simp, grind =]
theorem mem_prefixVertFinset {n r : ℕ} {i : Fin n} :
    i ∈ prefixVertFinset n r ↔ i.1 < r := by
  simp [prefixVertFinset]

/-- When `r ≤ n`, `prefixVertFinset n r` has exact cardinality `r`. -/
@[simp]
theorem card_prefixVertFinset {n r : ℕ} (hr : r ≤ n) :
    (prefixVertFinset n r).card = r := by
  rw [prefixVertFinset_def]
  have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = (Finset.range r).card := by
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    have hmr : m < r := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmr hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr⟩, rfl⟩
  rw [heq, Finset.card_range]

/-- Canonical equivalence between `↥(prefixVertFinset n r : Set (Fin n))` (`r ≤ n`) and `Fin r`. -/
def prefixVertEquiv {n r : ℕ} (hr : r ≤ n) :
    ↥(prefixVertFinset n r : Set (Fin n)) ≃ Fin r where
  toFun x := ⟨x.1.1, mem_prefixVertFinset.mp (Finset.mem_coe.mp x.2)⟩
  invFun j := ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, Finset.mem_coe.mpr (mem_prefixVertFinset.mpr j.2)⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- Definitional unfolding of `SimpleGraph.prefixVertEquiv`. -/
theorem prefixVertEquiv_def {n r : ℕ} (hr : r ≤ n)
    (x : ↥(prefixVertFinset n r : Set (Fin n))) :
    (prefixVertEquiv hr x).1 = x.1.1 := rfl

end CutEvents

/-! ### 2. Finite Coordinate-Cylinder Conditional Decomposition -/

section CylinderDecomposition

private lemma sum_measureReal_singleton_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (E : Set α)
    [DecidablePred (· ∈ E)] :
    (∑ x ∈ (Finset.univ : Finset α).filter (· ∈ E), μ.real {x}) = μ.real E := by
  let S₀ : Finset α := Finset.univ.filter (· ∈ E)
  have hun : (⋃ x ∈ S₀, ({x} : Set α)) = E := by
    ext x
    simp [S₀]
  have hpd : Set.PairwiseDisjoint (S₀ : Set α) (fun x ↦ ({x} : Set α)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [← measureReal_biUnion_finset hpd fun _ _ ↦ (Set.toFinite _).measurableSet, hun]

private lemma measureReal_inter_forall_card_eq_aux {U W : Type*} [Fintype U] [Fintype W] {K : ℕ}
    (hK : K ≤ Fintype.card W) (E : Set (U → Finset W)) :
    (keyRingAssignmentMeasure U W K).real E =
      (keyRingAssignmentMeasure U W K).real (E ∩ {ω : U → Finset W | ∀ u : U, (ω u).card = K}) := by
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure U hK
  let Call : Set (U → Finset W) := {ω | ∀ u : U, (ω u).card = K}
  have hc0 : (keyRingAssignmentMeasure U W K).real Callᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      keyRingAssignmentMeasure_real_forall_card_eq hK, sub_self]
  have hd0 : (keyRingAssignmentMeasure U W K).real (E \ Call) = 0 :=
    le_antisymm
      ((measureReal_mono (fun _ (h : _ ∈ E \ Call) ↦ h.2) (measure_ne_top _ _)).trans hc0.le)
      measureReal_nonneg
  have hadd := measureReal_union_add_inter (μ := keyRingAssignmentMeasure U W K)
    (s := E ∩ Call) (t := E \ Call) (Set.toFinite _).measurableSet
  have hdis : (E ∩ Call) ∩ (E \ Call) = ∅ := by
    ext ω; exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ ↦ h2 h1, False.elim⟩
  rw [Set.inter_union_sdiff E Call, hdis, measureReal_empty, add_zero, hd0, add_zero] at hadd
  exact hadd

/-- Exact finite-product cylinder decomposition of `keyRingAssignmentMeasure V W K` conditioned on
the restriction `ω ↦ fun i : s ↦ ω i.1` over `E₀ : Set (↥(s : Set V) → Finset W)` and per-fiber
events `F ω_s v` on `v ∉ s`. -/
private lemma keyRingAssignmentMeasure_real_cylinder_sum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) (s : Finset V)
    (E₀ : Set (↥(s : Set V) → Finset W)) [DecidablePred (· ∈ E₀)]
    (F : (↥(s : Set V) → Finset W) → V → Set (Finset W)) :
    (keyRingAssignmentMeasure V W K).real
        {ω : V → Finset W |
          (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀ ∧
            ∀ v ∉ s, ω v ∈ F (fun i : ↥(s : Set V) ↦ ω i.1) v} =
      ∑ ω_s ∈ (Finset.univ : Finset (↥(s : Set V) → Finset W)) with ω_s ∈ E₀,
        (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s} *
          ∏ v ∈ Finset.univ \ s, (keyRingLaw W K).real (F ω_s v) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure ↥(s : Set V) hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  let S₀ : Finset (↥(s : Set V) → Finset W) := Finset.univ.filter (· ∈ E₀)
  let cyl : (↥(s : Set V) → Finset W) → Set (V → Finset W) := fun ω_s ↦
    Set.univ.pi fun v : V ↦
      if hv : v ∈ s then {ω_s ⟨v, Finset.mem_coe.mpr hv⟩} else F ω_s v
  have hchar : {ω : V → Finset W |
        (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀ ∧
          ∀ v ∉ s, ω v ∈ F (fun i : ↥(s : Set V) ↦ ω i.1) v} =
      ⋃ ω_s ∈ S₀, cyl ω_s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂]
    refine ⟨fun ⟨hE, hF⟩ ↦ ⟨fun i ↦ ω i.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, fun v _ ↦ ?_⟩,
      fun ⟨ω_s, hmem, hcyl⟩ ↦ ?_⟩
    · dsimp only [cyl]
      split_ifs with hv
      · rfl
      · exact hF v hv
    · have hres : (fun i : ↥(s : Set V) ↦ ω i.1) = ω_s :=
        funext fun ⟨v, hv⟩ ↦ by
          have hv' : v ∈ s := Finset.mem_coe.mp hv
          have := hcyl v (Set.mem_univ v)
          simpa [cyl, hv'] using this
      rw [hres]
      refine ⟨(Finset.mem_filter.mp hmem).2, fun v hv ↦ ?_⟩
      have := hcyl v (Set.mem_univ v)
      simpa [cyl, hv] using this
  have hdisj : Set.PairwiseDisjoint (S₀ : Set (↥(s : Set V) → Finset W)) cyl := by
    intro ω₁ _ ω₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (funext fun ⟨v, hv⟩ ↦ ?_)
    have hv' : v ∈ s := Finset.mem_coe.mp hv
    have e1 : ω v = ω₁ ⟨v, hv⟩ := by simpa [cyl, hv'] using h₁ v (Set.mem_univ v)
    have e2 : ω v = ω₂ ⟨v, hv⟩ := by simpa [cyl, hv'] using h₂ v (Set.mem_univ v)
    exact e1.symm.trans e2
  rw [hchar, measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  refine Finset.sum_congr rfl fun ω_s _ ↦ ?_
  rw [keyRingAssignmentMeasure_real_pi hK]
  have hsplit := (Finset.prod_sdiff (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ s)
    (f := fun v : V ↦ (keyRingLaw W K).real
      (if hv : v ∈ s then {ω_s ⟨v, Finset.mem_coe.mpr hv⟩} else F ω_s v))).symm
  change (∏ v ∈ Finset.univ, _) = _
  rw [hsplit, mul_comm]
  congr 1
  · have hsingle : ({ω_s} : Set (↥(s : Set V) → Finset W)) =
        Set.univ.pi fun i : ↥(s : Set V) ↦ ({ω_s i} : Set (Finset W)) := by
      ext τ
      simp [funext_iff]
    rw [hsingle, keyRingAssignmentMeasure_real_pi hK]
    have hatt : (∏ v ∈ s, (keyRingLaw W K).real
          (if hv : v ∈ s then {ω_s ⟨v, Finset.mem_coe.mpr hv⟩} else F ω_s v)) =
        ∏ x ∈ s.attach, (keyRingLaw W K).real {ω_s ⟨x.1, Finset.mem_coe.mpr x.2⟩} := by
      rw [← s.prod_attach]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [x.2]
    rw [hatt]
    have huniv_att : (Finset.univ : Finset ↥(s : Set V)) =
        s.attach.map ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ := by
      ext ⟨v, hv⟩
      simp
    rw [huniv_att, Finset.prod_map]
    rfl
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hnot : v ∉ s := (Finset.mem_sdiff.mp hv).2
    simp [hnot]

/-- Marginalization of `keyRingAssignmentMeasure V W K` onto a coordinate subset `s : Finset V`. -/
theorem keyRingAssignmentMeasure_real_restrict_preimage {V W : Type*} [Fintype V] [Fintype W]
    {K : ℕ} (hK : K ≤ Fintype.card W) (s : Finset V)
    (E₀ : Set (↥(s : Set V) → Finset W)) :
    (keyRingAssignmentMeasure V W K).real
        {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀} =
      (keyRingAssignmentMeasure ↥(s : Set V) W K).real E₀ := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure ↥(s : Set V) hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  have heq : {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀} =
      {ω : V → Finset W |
        (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀ ∧ ∀ v ∉ s, ω v ∈ (Set.univ : Set (Finset W))} := by
    ext ω; simp
  rw [heq, keyRingAssignmentMeasure_real_cylinder_sum hK s E₀ (fun _ _ ↦ Set.univ)]
  simp only [probReal_univ, Finset.prod_const_one, mul_one]
  exact sum_measureReal_singleton_filter _ E₀

/-- Marginal identity: `ℙ[inducedConnectedEvent W s]` equals the connectivity probability of
`randomKeyGraphMeasure ↥(s : Set V) W K` (and via `SimpleGraph.comap` of
`randomKeyGraphMeasure U W K`
for any `e : ↥(s : Set V) ≃ U`). -/
theorem keyRingAssignmentMeasure_real_inducedConnectedEvent {V W : Type*} [Fintype V] [Fintype W]
    {K : ℕ} (hK : K ≤ Fintype.card W) (s : Finset V) :
    (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s) =
      (randomKeyGraphMeasure ↥(s : Set V) W K).real
        {G : SimpleGraph ↥(s : Set V) | G.Connected} := by
  have hind : ∀ ω : V → Finset W,
      (keyRingGraph ω).induce (s : Set V) = keyRingGraph (fun i : ↥(s : Set V) ↦ ω i.1) := by
    intro ω
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp [keyRingGraph_adj, Subtype.ext_iff]
  have hev : inducedConnectedEvent W s =
      {ω : V → Finset W |
        (fun i : ↥(s : Set V) ↦ ω i.1) ∈
          {ω_s : ↥(s : Set V) → Finset W | (keyRingGraph ω_s).Connected}} := by
    ext ω
    simp [inducedConnectedEvent_def, hind ω]
  rw [hev, keyRingAssignmentMeasure_real_restrict_preimage hK s,
    randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
  rfl

end CylinderDecomposition

/-! ### 3. Component Extraction and Symmetric Cut Union Bound -/

section CutUnionBound

/-- Every disconnected finite graph without isolated vertices on `2 ≤ |V|` vertices admits an
induced-connected vertex subset `s` of cardinality `2 ≤ |s| ≤ |V| / 2` with no edges crossing
between `s` and `V \ s`. -/
theorem exists_connected_isolated_finset_of_not_connected {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    (hnc : ¬ G.Connected) (hni : G.HasNoIsolatedVertices) :
    ∃ s : Finset V, 2 ≤ s.card ∧ s.card ≤ Fintype.card V / 2 ∧
      (G.induce (s : Set V)).Connected ∧ ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have hc₀_ne : c₀.supp ≠ Set.univ := by
    intro huniv
    refine hnc ⟨fun u v ↦ ?_⟩
    have hu : u ∈ c₀.supp := by rw [huniv]; trivial
    have hv : v ∈ c₀.supp := by rw [huniv]; trivial
    have ru : G.Reachable u v₀ := ConnectedComponent.exact hu
    have rv : G.Reachable v v₀ := ConnectedComponent.exact hv
    exact ru.trans rv.symm
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ ∉ c₀.supp := Set.nonempty_compl.mpr hc₀_ne
  let c₁ : G.ConnectedComponent := G.connectedComponentMk v₁
  have hdisj_supp : Disjoint c₀.supp c₁.supp := by
    refine Set.disjoint_left.mpr fun z hz₀ hz₁ ↦ hv₁ ?_
    have e0 : G.connectedComponentMk z = c₀ := hz₀
    have e1 : G.connectedComponentMk z = c₁ := hz₁
    exact e1.symm.trans e0
  have hcomp_props : ∀ c : G.ConnectedComponent,
      2 ≤ c.supp.toFinset.card ∧
        (G.induce (c.supp.toFinset : Set V)).Connected ∧
        ∀ u ∈ c.supp.toFinset, ∀ v ∉ c.supp.toFinset, ¬ G.Adj u v := by
    intro c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    have hdeg_pos : 0 < G.degree x := by
      rw [← PaperLib.SimpleGraph.vertexDegree_eq_degree]
      exact hni x
    obtain ⟨y, hy_nb⟩ := Finset.card_pos.mp
      (by rwa [card_neighborFinset_eq_degree] : 0 < (G.neighborFinset x).card)
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy_nb
    have hx_mem : x ∈ (G.connectedComponentMk x).supp.toFinset :=
      Set.mem_toFinset.mpr ConnectedComponent.connectedComponentMk_mem
    have hy_mem : y ∈ (G.connectedComponentMk x).supp.toFinset :=
      Set.mem_toFinset.mpr ((G.connectedComponentMk x).mem_supp_of_adj_mem_supp
        ConnectedComponent.connectedComponentMk_mem hxy)
    refine ⟨Finset.one_lt_card.mpr ⟨x, hx_mem, y, hy_mem, hxy.ne⟩, ?_, ?_⟩
    · rw [Set.coe_toFinset]
      exact (G.connectedComponentMk x).connected_toSimpleGraph
    · intro u hu v hv hadj
      exact hv (Set.mem_toFinset.mpr
        ((G.connectedComponentMk x).mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hu) hadj))
  have hsum_le : c₀.supp.toFinset.card + c₁.supp.toFinset.card ≤ Fintype.card V := by
    have hd : Disjoint c₀.supp.toFinset c₁.supp.toFinset :=
      Finset.disjoint_left.mpr fun z hz0 hz1 ↦
        Set.disjoint_left.mp hdisj_supp (Set.mem_toFinset.mp hz0) (Set.mem_toFinset.mp hz1)
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  by_cases hc₀_half : c₀.supp.toFinset.card ≤ Fintype.card V / 2
  · obtain ⟨h2, hconn, hcut⟩ := hcomp_props c₀
    exact ⟨c₀.supp.toFinset, h2, hc₀_half, hconn, hcut⟩
  · obtain ⟨h2, hconn, hcut⟩ := hcomp_props c₁
    exact ⟨c₁.supp.toFinset, h2, by omega, hconn, hcut⟩

private lemma exists_perm_finset_eq {V : Type*} [Finite V] {s t : Finset V}
    (hc : s.card = t.card) :
    ∃ e : Equiv.Perm V, s.map e.toEmbedding = t := by
  classical
  let _ := Fintype.ofFinite V
  have hc_compl : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_sdiff_of_subset (Finset.subset_univ t), hc]
  let e₁ : {x : V // x ∈ s} ≃ {x : V // x ∈ t} := Finset.equivOfCardEq hc
  let e₂ : {x : V // x ∉ s} ≃ {x : V // x ∉ t} :=
    (Equiv.subtypeEquivRight (by simp)).trans
      ((Finset.equivOfCardEq hc_compl).trans (Equiv.subtypeEquivRight (by simp)))
  let e : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨e, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hyt ↦ ?_⟩
  · rintro ⟨x, hxs, rfl⟩
    have hex : e x = (e₁ ⟨x, hxs⟩).1 := by simp [e, Equiv.sumCompl_symm_apply_of_pos hxs]
    rw [hex]
    exact (e₁ ⟨x, hxs⟩).2
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hey : e.symm y = (e₁.symm ⟨y, hyt⟩).1 := by
      change ((Equiv.sumCompl (· ∈ t)).symm.trans
        ((Equiv.sumCongr e₁.symm e₂.symm).trans (Equiv.sumCompl (· ∈ s)))) y = _
      simp [Equiv.sumCompl_symm_apply_of_pos hyt]
    rw [hey]
    exact (e₁.symm ⟨y, hyt⟩).2

/-- Exchangeability of `isolatedComponentEvent W s`: two subsets `s, t : Finset V` of equal
cardinality have identical `isolatedComponentEvent` probability under
`keyRingAssignmentMeasure V W K`. -/
theorem keyRingAssignmentMeasure_real_isolatedComponentEvent_eq_of_card_eq {V W : Type*}
    [Fintype V] [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) {s t : Finset V}
    (hc : s.card = t.card) :
    (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W s) =
      (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W t) := by
  classical
  let _ := isProbabilityMeasure_keyRingLaw hK
  obtain ⟨e, he⟩ := exists_perm_finset_eq hc
  have hmp : (keyRingAssignmentMeasure V W K).map
      (MeasurableEquiv.piCongrLeft (fun _ : V ↦ Finset W) e) = keyRingAssignmentMeasure V W K := by
    rw [keyRingAssignmentMeasure_def]
    exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : V ↦ keyRingLaw W K) e).map_eq
  let φ : (V → Finset W) ≃ᵐ (V → Finset W) :=
    MeasurableEquiv.piCongrLeft (fun _ : V ↦ Finset W) e
  have hφ_apply : ∀ (ω : V → Finset W) (v : V), φ ω v = ω (e.symm v) := fun ω v ↦ by
    simp [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hmem_iff : ∀ v : V, e.symm v ∈ s ↔ v ∈ t := fun v ↦ by
    rw [← he, Finset.mem_map]
    refine ⟨fun hs ↦ ⟨e.symm v, hs, e.apply_symm_apply v⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    simpa using hx
  have hmem_e : ∀ u : V, u ∈ s ↔ e u ∈ t := fun u ↦ by
    have := hmem_iff (e u)
    rwa [e.symm_apply_apply] at this
  let iso : ∀ ω : V → Finset W,
      (keyRingGraph ω).induce (s : Set V) ≃g (keyRingGraph (φ ω)).induce (t : Set V) := fun ω ↦
    { toFun := fun ⟨u, hu⟩ ↦ ⟨e u, Finset.mem_coe.mpr ((hmem_e u).mp (Finset.mem_coe.mp hu))⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e.symm v, Finset.mem_coe.mpr
        ((hmem_iff v).mpr (Finset.mem_coe.mp hv))⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.symm_apply_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.apply_symm_apply v)
      map_rel_iff' := fun {x y} ↦ by
        change (keyRingGraph (φ ω)).Adj (e x.1) (e y.1) ↔ (keyRingGraph ω).Adj x.1 y.1
        rw [keyRingGraph_adj, keyRingGraph_adj, hφ_apply ω (e x.1), hφ_apply ω (e y.1),
          e.symm_apply_apply, e.symm_apply_apply, e.injective.ne_iff] }
  have hpre : φ ⁻¹' isolatedComponentEvent W t = isolatedComponentEvent W s := by
    ext ω
    simp only [Set.mem_preimage, mem_isolatedComponentEvent]
    refine ⟨fun ⟨hconn, hcut⟩ ↦ ⟨(iso ω).connected_iff.mpr hconn, ?_⟩,
      fun ⟨hconn, hcut⟩ ↦ ⟨(iso ω).connected_iff.mp hconn, ?_⟩⟩
    · intro u hu v hv
      have hd := hcut (e u) ((hmem_e u).mp hu) (e v) (mt (hmem_e v).mpr hv)
      simpa [hφ_apply] using hd
    · intro u hu v hv
      have hd := hcut (e.symm u) ((hmem_iff u).mpr hu) (e.symm v) (mt (hmem_iff v).mp hv)
      simpa [hφ_apply] using hd
  conv_rhs => rw [← hmp]
  rw [map_measureReal_apply φ.measurable (Set.toFinite _).measurableSet, hpre]

/-- **Symmetric Cut Union Bound**: for `2 ≤ n` and `K ≤ |W|`, the probability under
`randomKeyGraphMeasure (Fin n) W K` that the graph is disconnected yet has no isolated vertices is
bounded by
`∑ r ∈ Finset.Icc 2 (n / 2), n.choose r * ℙ[isolatedComponentEvent W (prefixVertFinset n r)]`.
-/
theorem randomKeyGraphMeasure_real_not_connected_inter_hasNoIsolatedVertices_le {W : Type*}
    [Fintype W] {n K : ℕ} (hn : 2 ≤ n) (hK : K ≤ Fintype.card W) :
    (randomKeyGraphMeasure (Fin n) W K).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected ∧ G.HasNoIsolatedVertices} ≤
      ∑ r ∈ Finset.Icc 2 (n / 2), (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) W K).real
          (isolatedComponentEvent W (prefixVertFinset n r)) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure (Fin n) hK
  rw [randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
  let idxSet : Finset (Finset (Fin n)) :=
    (Finset.Icc 2 (n / 2)).biUnion fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r
  have hcov : (keyRingGraph (V := Fin n) (W := W)) ⁻¹'
        {G : SimpleGraph (Fin n) | ¬ G.Connected ∧ G.HasNoIsolatedVertices} ⊆
      ⋃ s ∈ idxSet, isolatedComponentEvent W s := by
    rintro ω ⟨hnc, hni⟩
    obtain ⟨s, hs2, hshalf, hconn, hcut⟩ := exists_connected_isolated_finset_of_not_connected
      (by simpa using hn) hnc hni
    have hs_mem : s ∈ idxSet := Finset.mem_biUnion.mpr
      ⟨s.card, Finset.mem_Icc.mpr ⟨hs2, by simpa using hshalf⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩⟩
    refine Set.mem_biUnion hs_mem ⟨hconn, fun u hu v hv ↦ ?_⟩
    have hadj_not := hcut u hu v hv
    have hne : u ≠ v := fun heq ↦ hv (heq ▸ hu)
    by_contra hnd
    exact hadj_not ((keyRingGraph_adj ω u v).mpr ⟨hne, hnd⟩)
  have hdisj_idx : (Finset.Icc 2 (n / 2) : Set ℕ).PairwiseDisjoint
      (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun s h₁ h₂ ↦ hne ?_
    exact (Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2
  calc (keyRingAssignmentMeasure (Fin n) W K).real
          ((keyRingGraph (V := Fin n) (W := W)) ⁻¹'
            {G | ¬ G.Connected ∧ G.HasNoIsolatedVertices})
      ≤ (keyRingAssignmentMeasure (Fin n) W K).real
          (⋃ s ∈ idxSet, isolatedComponentEvent W s) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ s ∈ idxSet,
          (keyRingAssignmentMeasure (Fin n) W K).real (isolatedComponentEvent W s) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ r ∈ Finset.Icc 2 (n / 2),
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (keyRingAssignmentMeasure (Fin n) W K).real (isolatedComponentEvent W s) :=
        Finset.sum_biUnion hdisj_idx
    _ = ∑ r ∈ Finset.Icc 2 (n / 2), (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) W K).real
            (isolatedComponentEvent W (prefixVertFinset n r)) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_self n 2)
        have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (keyRingAssignmentMeasure (Fin n) W K).real (isolatedComponentEvent W s) =
              (keyRingAssignmentMeasure (Fin n) W K).real
                (isolatedComponentEvent W (prefixVertFinset n r)) := fun s hs ↦
          keyRingAssignmentMeasure_real_isolatedComponentEvent_eq_of_card_eq hK
            ((Finset.mem_powersetCard.mp hs).2.trans (card_prefixVertFinset hr_le).symm)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end CutUnionBound

/-! ### 4. Exact Spanning-Tree Probability and Cayley Bound -/

section TreeAndCayleyBounds

private lemma randomKeyGraphMeasure_real_tree_le_aux :
    ∀ (m : ℕ) {U W : Type*} [Fintype U] [Nonempty U] [Fintype W] {K : ℕ},
      K ≤ Fintype.card W → Fintype.card U = m + 1 →
      ∀ {T : SimpleGraph U}, T.IsTree →
      (randomKeyGraphMeasure U W K).real {G : SimpleGraph U | T ≤ G} =
        (1 - keyRingDisjointProb K (Fintype.card W)) ^ m
  | 0, U, W, _, _, _, K, hK, hcard, T, _ => by
      let _ := isProbabilityMeasure_randomKeyGraphMeasure U hK
      have _ : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have huniv : {G : SimpleGraph U | T ≤ G} = Set.univ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro u v hadj
        exact (hadj.ne (Subsingleton.elim u v)).elim
      rw [huniv, probReal_univ, pow_zero]
  | m + 1, U, W, _, _, _, K, hK, hcard, T, hT => by
      classical
      let _ := isProbabilityMeasure_keyRingAssignmentMeasure U hK
      let _ := isProbabilityMeasure_keyRingLaw hK
      have _ : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u₀, hdeg1⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hadj_uw, huniq_w⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdeg1
      have hwu : w ≠ u₀ := hadj_uw.ne'
      have hN_eq : T.neighborSet u₀ = {w} := by
        ext y
        exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (huniq_w y hy),
          fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hadj_uw⟩
      let s : Finset U := Finset.univ.erase u₀
      have hs_coe : (s : Set U) = {u₀}ᶜ := by
        ext x
        simp [s]
      let eSub : ↥(s : Set U) ≃ {x : U // x ≠ u₀} :=
        Equiv.subtypeEquivRight fun x ↦ by simp [s]
      let T' : SimpleGraph {x : U // x ≠ u₀} := T.induce {u₀}ᶜ
      have hT' : T'.IsTree := hT.induce_compl_singleton_of_neighborSet_eq_singleton hN_eq
      have hT_att : attachLeaf u₀ w T' = T := attachLeaf_induce_compl_singleton hN_eq
      have hcard_sub : Fintype.card {x : U // x ≠ u₀} = m + 1 := by
        have hc := Fintype.card_compl_set ({u₀} : Set U)
        have h1 : Fintype.card ({u₀} : Set U) = 1 := Fintype.card_unique
        have heq_c : Fintype.card {x : U // x ≠ u₀} = Fintype.card (({u₀} : Set U)ᶜ : Set U) :=
          Fintype.card_congr (Equiv.refl _)
        omega
      have _ : Nonempty {x : U // x ≠ u₀} := ⟨⟨w, hwu⟩⟩
      have ih := randomKeyGraphMeasure_real_tree_le_aux m hK hcard_sub hT'
      let Ts : SimpleGraph ↥(s : Set U) := T'.comap eSub
      let ws : ↥(s : Set U) :=
        ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)⟩
      let E₀ : Set (↥(s : Set U) → Finset W) :=
        {ω_s | Ts ≤ keyRingGraph ω_s ∧ ∀ i : ↥(s : Set U), (ω_s i).card = K}
      let Ev : Set (U → Finset W) :=
        (keyRingGraph (V := U) (W := W)) ⁻¹' {G : SimpleGraph U | T ≤ G}
      let Call : Set (U → Finset W) := {ω | ∀ u : U, (ω u).card = K}
      have hEv_split : (keyRingAssignmentMeasure U W K).real Ev =
          (keyRingAssignmentMeasure U W K).real (Ev ∩ Call) :=
        measureReal_inter_forall_card_eq_aux hK Ev
      let Target : Set (U → Finset W) :=
        {ω : U → Finset W |
          (fun i : ↥(s : Set U) ↦ ω i.1) ∈ E₀ ∧
            ∀ v ∉ s, ¬ Disjoint (ω ws.1) (ω v)}
      have hTarget_sub1 : Ev ∩ Call ⊆ Target := by
        rintro ω ⟨hTle, hall⟩
        simp only [Ev, Set.mem_preimage, Set.mem_ofPred_eq, ← hT_att] at hTle
        refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ hall i.1⟩, fun v hv ↦ ?_⟩
        · have hadjU : (attachLeaf u₀ w T').Adj i.1 j.1 :=
            (attachLeaf_adj_coe u₀ w T' (eSub i) (eSub j)).mpr hij
          have hk := hTle hadjU
          exact (keyRingGraph_adj (fun a : ↥(s : Set U) ↦ ω a.1) i j).mpr
            ⟨Subtype.coe_ne_coe.mp hk.ne, ((keyRingGraph_adj ω i.1 j.1).mp hk).2⟩
        · have hvu₀ : v = u₀ := by
            by_contra hne
            exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
          subst hvu₀
          have hadj_att : (attachLeaf v w T').Adj v w :=
            (attachLeaf_adj_left v w T' w).mpr ⟨rfl, hwu.symm⟩
          exact fun hd ↦ ((keyRingGraph_adj ω v w).mp (hTle hadj_att)).2 hd.symm
      have hTarget_sub2 : Target ⊆ Ev := by
        rintro ω ⟨⟨hTs, _⟩, hcut⟩
        simp only [Ev, Set.mem_preimage, Set.mem_ofPred_eq, ← hT_att]
        intro x y hxy
        rcases (attachLeaf_adj u₀ w T' x y).mp hxy with ⟨hx, hy, hT'xy⟩ | ⟨hsym, hne⟩
        · let ix : ↥(s : Set U) :=
            ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)⟩
          let iy : ↥(s : Set U) :=
            ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)⟩
          have hk := @hTs ix iy hT'xy
          exact (keyRingGraph_adj ω x y).mpr
            ⟨Subtype.coe_ne_coe.mpr hk.ne, ((keyRingGraph_adj _ ix iy).mp hk).2⟩
        · have hu₀_not : u₀ ∉ s := Finset.notMem_erase u₀ Finset.univ
          have hnd_wu₀ : ¬ Disjoint (ω w) (ω u₀) := hcut u₀ hu₀_not
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (keyRingGraph_adj ω x y).mpr ⟨hne, fun hd ↦ hnd_wu₀ hd.symm⟩
          · exact (keyRingGraph_adj ω x y).mpr ⟨hne, hnd_wu₀⟩
      have hEv_eq : (keyRingAssignmentMeasure U W K).real Ev =
          (keyRingAssignmentMeasure U W K).real Target := by
        refine le_antisymm ?_ (measureReal_mono hTarget_sub2 (measure_ne_top _ _))
        rw [hEv_split]
        exact measureReal_mono hTarget_sub1 (measure_ne_top _ _)
      rw [randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet, hEv_eq]
      have hcyl := keyRingAssignmentMeasure_real_cylinder_sum hK s E₀
        (fun ω_s _ ↦ {B : Finset W | ¬ Disjoint (ω_s ws) B})
      change (keyRingAssignmentMeasure U W K).real Target = _
      dsimp only [Target]
      have hws_eq : ∀ ω : U → Finset W,
          (∀ v ∉ s, ¬ Disjoint (ω ws.1) (ω v)) ↔
            ∀ v ∉ s, ω v ∈ {B : Finset W | ¬ Disjoint ((fun i : ↥(s : Set U) ↦ ω i.1) ws) B} :=
        fun _ ↦ Iff.rfl
      simp_rw [hws_eq]
      rw [hcyl]
      have hsdiff_eq : Finset.univ \ s = {u₀} := by
        ext x
        simp [s]
      have hterm : ∀ ω_s ∈ (Finset.univ : Finset (↥(s : Set U) → Finset W)).filter (· ∈ E₀),
          (keyRingAssignmentMeasure ↥(s : Set U) W K).real {ω_s} *
              (∏ v ∈ Finset.univ \ s, (keyRingLaw W K).real {B | ¬ Disjoint (ω_s ws) B}) =
            (keyRingAssignmentMeasure ↥(s : Set U) W K).real {ω_s} *
              (1 - keyRingDisjointProb K (Fintype.card W)) := by
        intro ω_s hmem
        have hKws : (ω_s ws).card = K := (Finset.mem_filter.mp hmem).2.2 ws
        rw [hsdiff_eq, Finset.prod_singleton]
        congr 1
        have hc : {B : Finset W | ¬ Disjoint (ω_s ws) B} = {B : Finset W | Disjoint (ω_s ws) B}ᶜ :=
          by ext B; simp
        rw [hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
          keyRingLaw_real_disjoint hK (ω_s ws), hKws, keyRingDisjointProb_def]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_E0 : (∑ ω_s ∈ (Finset.univ : Finset (↥(s : Set U) → Finset W)).filter (· ∈ E₀),
            (keyRingAssignmentMeasure ↥(s : Set U) W K).real {ω_s}) =
          (randomKeyGraphMeasure {x : U // x ≠ u₀} W K).real {G' | T' ≤ G'} := by
        let _ := isProbabilityMeasure_keyRingAssignmentMeasure ↥(s : Set U) hK
        rw [sum_measureReal_singleton_filter _ E₀]
        let Es : Set (↥(s : Set U) → Finset W) := {ω_s | Ts ≤ keyRingGraph ω_s}
        change (keyRingAssignmentMeasure ↥(s : Set U) W K).real
          (Es ∩ {ω_s | ∀ i : ↥(s : Set U), (ω_s i).card = K}) = _
        rw [← measureReal_inter_forall_card_eq_aux hK Es]
        have hmap := map_equiv_randomKeyGraphMeasure eSub (W := W) hK
        rw [← hmap, map_measureReal_apply (measurable_comap eSub.symm)
          (Set.toFinite _).measurableSet,
          randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
        congr 1
        ext ω_s
        simp only [Es, Set.mem_ofPred_eq, Set.mem_preimage]
        refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
        · have h1 : Ts.Adj (eSub.symm x) (eSub.symm y) := by
            change T'.Adj (eSub (eSub.symm x)) (eSub (eSub.symm y))
            simpa using hxy
          exact @h (eSub.symm x) (eSub.symm y) h1
        · have h1 := @h (eSub x) (eSub y) hxy
          change (keyRingGraph ω_s).Adj (eSub.symm (eSub x)) (eSub.symm (eSub y)) at h1
          simpa using h1
      rw [hsum_E0, ih, pow_succ]

/-- **Exact Spanning-Tree Containment Probability**: for any tree `T : SimpleGraph U` on a finite
nonempty vertex set `U` and `K ≤ |W|`,
`(randomKeyGraphMeasure U W K).real {G | T ≤ G} = (1 - keyRingDisjointProb K |W|) ^ (|U| - 1)`. -/
theorem randomKeyGraphMeasure_real_tree_le {U W : Type*} [Fintype U] [Nonempty U] [Fintype W]
    {K : ℕ} (hK : K ≤ Fintype.card W) {T : SimpleGraph U} (hT : T.IsTree) :
    (randomKeyGraphMeasure U W K).real {G : SimpleGraph U | T ≤ G} =
      (1 - keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card U - 1) := by
  have hpos : 1 ≤ Fintype.card U := Fintype.card_pos
  exact randomKeyGraphMeasure_real_tree_le_aux (Fintype.card U - 1) hK (by omega) hT

/-- **Cayley Spanning-Tree Connectivity Upper Bound**: on any finite nonempty vertex set `U` with
`K ≤ |W|`, summing the exact spanning-tree containment formula over all `|U|^{|U| - 2}` labeled
trees on `U` yields
`(randomKeyGraphMeasure U W K).real {G | G.Connected}` by
`|U| ^ (|U| - 2) * (1 - q(K, |W|)) ^ (|U| - 1)`.
-/
theorem randomKeyGraphMeasure_real_connected_le_cayley {U W : Type*} [Fintype U] [Nonempty U]
    [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) :
    (randomKeyGraphMeasure U W K).real {G : SimpleGraph U | G.Connected} ≤
      ((Fintype.card U : ℝ) ^ (Fintype.card U - 2)) *
        (1 - keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card U - 1) := by
  classical
  let _ := isProbabilityMeasure_randomKeyGraphMeasure U hK
  let trees : Finset (SimpleGraph U) := Finset.univ.filter fun T : SimpleGraph U ↦ T.IsTree
  have hcov : {G : SimpleGraph U | G.Connected} ⊆ ⋃ T ∈ trees, {G : SimpleGraph U | T ≤ G} := by
    intro G hG
    obtain ⟨T, hTle, hT⟩ := hG.exists_isTree_le
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩) hTle
  have htrees_card : trees.card = (Fintype.card U) ^ (Fintype.card U - 2) := by
    have heq : Fintype.card {T : SimpleGraph U // T.IsTree} = trees.card :=
      Fintype.card_of_subtype trees fun T ↦
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ T))
    rw [← heq, fintypeCard_isTree U]
  calc (randomKeyGraphMeasure U W K).real {G : SimpleGraph U | G.Connected}
      ≤ (randomKeyGraphMeasure U W K).real (⋃ T ∈ trees, {G : SimpleGraph U | T ≤ G}) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ T ∈ trees, (randomKeyGraphMeasure U W K).real {G : SimpleGraph U | T ≤ G} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _T ∈ trees, (1 - keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card U - 1) :=
        Finset.sum_congr rfl fun T hT ↦
          randomKeyGraphMeasure_real_tree_le hK (Finset.mem_filter.mp hT).2
    _ = ((Fintype.card U : ℝ) ^ (Fintype.card U - 2)) *
          (1 - keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card U - 1) := by
        rw [Finset.sum_const, htrees_card, nsmul_eq_mul, Nat.cast_pow]

/-- Cayley upper bound specialized to `inducedConnectedEvent W s` for any nonempty `s : Finset V`.
-/
theorem keyRingAssignmentMeasure_real_inducedConnectedEvent_le_cayley {V W : Type*} [Fintype V]
    [Fintype W] {K : ℕ} (hK : K ≤ Fintype.card W) {s : Finset V} (hs : s.Nonempty) :
    (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s) ≤
      ((s.card : ℝ) ^ (s.card - 2)) *
        (1 - keyRingDisjointProb K (Fintype.card W)) ^ (s.card - 1) := by
  obtain ⟨u₀, hu₀⟩ := hs
  let _ : Nonempty ↥(s : Set V) := ⟨⟨u₀, Finset.mem_coe.mpr hu₀⟩⟩
  rw [keyRingAssignmentMeasure_real_inducedConnectedEvent hK s]
  simpa [Fintype.card_coe] using
    randomKeyGraphMeasure_real_connected_le_cayley (U := ↥(s : Set V)) hK

end TreeAndCayleyBounds

/-! ### 5. Conditional Cut-Isolation Bound, Key-Union Tail, and Two-Piece Decomposition -/

section ConditionalCutAndUnionBounds

/-- **Conditional Cut-Isolation Bound**: for `1 ≤ |W|`, `K ≤ |W|`, `s : Finset V`, and any event
`E₀ : Set (↥(s : Set V) → Finset W)` on which every key-ring tuple `(ω u)_{u ∈ s}` with uniform
size `K` has union cardinality `L ≤ |⋃_{u ∈ s} ω u|`,
`ℙ[isolatedComponentEvent W s ∩ {ω | (ω|_s) ∈ E₀}]` is bounded by
`ℙ[inducedConnectedEvent W s ∩ {ω | (ω|_s) ∈ E₀}] * exp (-(|V| - |s|) * K * L / |W|)`. -/
theorem keyRingAssignmentMeasure_real_isolatedComponentEvent_inter_le {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] {K L : ℕ} (hW : 1 ≤ Fintype.card W) (hK : K ≤ Fintype.card W)
    (s : Finset V) {E₀ : Set (↥(s : Set V) → Finset W)}
    (hL : ∀ ω_s ∈ E₀, (∀ i : ↥(s : Set V), (ω_s i).card = K) →
      L ≤ (Finset.univ.biUnion ω_s).card) :
    (keyRingAssignmentMeasure V W K).real
        (isolatedComponentEvent W s ∩
          {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀}) ≤
      (keyRingAssignmentMeasure V W K).real
          (inducedConnectedEvent W s ∩
            {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀}) *
        Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
          ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure ↥(s : Set V) hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  let E₁ : Set (↥(s : Set V) → Finset W) :=
    {ω_s | (keyRingGraph ω_s).Connected ∧ ω_s ∈ E₀ ∧ ∀ i : ↥(s : Set V), (ω_s i).card = K}
  let LHS : Set (V → Finset W) :=
    isolatedComponentEvent W s ∩ {ω | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀}
  have hLHS_le : (keyRingAssignmentMeasure V W K).real LHS ≤
      (keyRingAssignmentMeasure V W K).real
        {ω : V → Finset W |
          (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₁ ∧
            ∀ v ∉ s, ω v ∈ {B : Finset W |
              Disjoint (Finset.univ.biUnion fun i : ↥(s : Set V) ↦ ω i.1) B}} := by
    rw [measureReal_inter_forall_card_eq_aux hK LHS]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨⟨⟨hconn, hcut⟩, hE₀⟩, hall⟩
    have hind : (keyRingGraph ω).induce (s : Set V) =
        keyRingGraph (fun i : ↥(s : Set V) ↦ ω i.1) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; simp [keyRingGraph_adj, Subtype.ext_iff]
    refine ⟨⟨hind ▸ hconn, hE₀, fun i ↦ hall i.1⟩, fun v hv ↦ ?_⟩
    refine Finset.disjoint_left.mpr fun w hw hwv ↦ ?_
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (hcut i.1 i.2 v hv) hwi hwv
  have hcyl := keyRingAssignmentMeasure_real_cylinder_sum hK s E₁
    (fun ω_s _ ↦ {B : Finset W | Disjoint (Finset.univ.biUnion ω_s) B})
  refine hLHS_le.trans (hcyl.trans_le ?_)
  have hterm : ∀ ω_s ∈ (Finset.univ : Finset (↥(s : Set V) → Finset W)).filter (· ∈ E₁),
      (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s} *
          (∏ _v ∈ Finset.univ \ s,
            (keyRingLaw W K).real {B | Disjoint (Finset.univ.biUnion ω_s) B}) ≤
        (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s} *
          Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) := by
    intro ω_s hmem
    obtain ⟨_, hE₀, hcard⟩ := (Finset.mem_filter.mp hmem).2
    have hL_le : L ≤ (Finset.univ.biUnion ω_s).card := hL ω_s hE₀ hcard
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
      keyRingLaw_real_disjoint hK]
    have h1 : (((Fintype.card W - (Finset.univ.biUnion ω_s).card).choose K : ℝ) /
          ((Fintype.card W).choose K : ℝ)) ≤
        (((Fintype.card W - L).choose K : ℝ) / ((Fintype.card W).choose K : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Nat.choose_le_choose K (by omega)
    have h2 := choose_sub_div_choose_le_exp (K := K) (L := L) hW hK
    calc (((Fintype.card W - (Finset.univ.biUnion ω_s).card).choose K : ℝ) /
            ((Fintype.card W).choose K : ℝ)) ^ (Fintype.card V - s.card)
        ≤ (Real.exp (-(K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) ^
            (Fintype.card V - s.card) :=
          pow_le_pow_left₀ (by positivity) (h1.trans h2) _
      _ = Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  calc (∑ ω_s ∈ (Finset.univ : Finset (↥(s : Set V) → Finset W)).filter (· ∈ E₁),
          (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s} *
            ∏ _v ∈ Finset.univ \ s,
              (keyRingLaw W K).real {B | Disjoint (Finset.univ.biUnion ω_s) B})
      ≤ ∑ ω_s ∈ (Finset.univ : Finset (↥(s : Set V) → Finset W)).filter (· ∈ E₁),
          (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s} *
            Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
              ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (∑ ω_s ∈ (Finset.univ : Finset (↥(s : Set V) → Finset W)).filter (· ∈ E₁),
          (keyRingAssignmentMeasure ↥(s : Set V) W K).real {ω_s}) *
          Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (keyRingAssignmentMeasure V W K).real
          (inducedConnectedEvent W s ∩
            {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E₀}) *
          Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) * ((L : ℝ) / (Fintype.card W : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [sum_measureReal_singleton_filter _ E₁,
          ← keyRingAssignmentMeasure_real_restrict_preimage hK s E₁]
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨hconn, hE₀, _⟩
        have hind : (keyRingGraph ω).induce (s : Set V) =
            keyRingGraph (fun i : ↥(s : Set V) ↦ ω i.1) := by
          ext ⟨u, hu⟩ ⟨v, hv⟩; simp [keyRingGraph_adj, Subtype.ext_iff]
        exact ⟨mem_inducedConnectedEvent.mpr (hind.symm ▸ hconn), hE₀⟩

/-- When `x < K` and `s` is nonempty (`K ≤ |W|`), `(keyUnion s ω).card ≤ x` has probability `0`. -/
theorem keyRingAssignmentMeasure_real_card_keyUnion_le_eq_zero_of_lt {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] {K x : ℕ} (hK : K ≤ Fintype.card W) {s : Finset V}
    (hs : s.Nonempty) (hx : x < K) :
    (keyRingAssignmentMeasure V W K).real {ω : V → Finset W | (keyUnion s ω).card ≤ x} = 0 := by
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  have hsub : {ω : V → Finset W | (keyUnion s ω).card ≤ x} ⊆
      {ω : V → Finset W | ∀ v : V, (ω v).card = K}ᶜ := by
    intro ω hle hall
    change (keyUnion s ω).card ≤ x at hle
    have hge : K ≤ (keyUnion s ω).card := le_card_keyUnion_of_nonempty hs fun u _ ↦ (hall u).ge
    omega
  have hc0 : (keyRingAssignmentMeasure V W K).real
      {ω : V → Finset W | ∀ v : V, (ω v).card = K}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      keyRingAssignmentMeasure_real_forall_card_eq hK, sub_self]
  exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans hc0.le) measureReal_nonneg

/-- **Key-Union Cardinality Tail Bound**: for `1 ≤ |W|`, `K ≤ |W|`, `s : Finset V`, and `x ≤ |W|`,
`ℙ[(keyUnion s ω).card ≤ x] ≤ |W|.choose x * (x / |W|) ^ (|s| * K)`. -/
theorem keyRingAssignmentMeasure_real_card_keyUnion_le {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {K x : ℕ} (hW : 1 ≤ Fintype.card W) (hK : K ≤ Fintype.card W)
    (s : Finset V) (hx : x ≤ Fintype.card W) :
    (keyRingAssignmentMeasure V W K).real {ω : V → Finset W | (keyUnion s ω).card ≤ x} ≤
      ((Fintype.card W).choose x : ℝ) * ((x : ℝ) / (Fintype.card W : ℝ)) ^ (s.card * K) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  let Pset := (Finset.univ : Finset W).powersetCard x
  let cyl : Finset W → Set (V → Finset W) := fun A ↦
    Set.univ.pi fun v : V ↦ if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ
  have hcov : {ω : V → Finset W | (keyUnion s ω).card ≤ x} ⊆ ⋃ A ∈ Pset, cyl A := by
    intro ω hle
    obtain ⟨A, hsubA, _, hAcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (keyUnion s ω)) hle (by simpa using hx)
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩)
      fun v _ ↦ ?_
    dsimp only [cyl]
    split_ifs with hvs
    · exact (Finset.subset_biUnion_of_mem ω hvs).trans hsubA
    · trivial
  have hterm : ∀ A ∈ Pset,
      (keyRingAssignmentMeasure V W K).real (cyl A) ≤
        ((x : ℝ) / (Fintype.card W : ℝ)) ^ (s.card * K) := by
    intro A hA
    have hAcard : A.card = x := (Finset.mem_powersetCard.mp hA).2
    rw [keyRingAssignmentMeasure_real_pi hK]
    have hsplit := (Finset.prod_sdiff (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ s)
      (f := fun v : V ↦ (keyRingLaw W K).real
        (if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ))).symm
    change (∏ v ∈ Finset.univ, _) = _ at hsplit
    rw [hsplit]
    have hp1 : (∏ v ∈ Finset.univ \ s,
        (keyRingLaw W K).real (if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ)) = 1 := by
      rw [Finset.prod_congr rfl fun v hv ↦ (by
        simp [(Finset.mem_sdiff.mp hv).2, probReal_univ] :
          (keyRingLaw W K).real (if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ) = 1)]
      exact Finset.prod_const_one
    have hp2 : (∏ v ∈ s,
        (keyRingLaw W K).real (if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ)) =
        ((x.choose K : ℝ) / ((Fintype.card W).choose K : ℝ)) ^ s.card := by
      rw [Finset.prod_congr rfl fun v hv ↦ (by
        simp [hv, keyRingLaw_real_subset hK A, hAcard] :
          (keyRingLaw W K).real (if v ∈ s then {B : Finset W | B ⊆ A} else Set.univ) =
            (x.choose K : ℝ) / ((Fintype.card W).choose K : ℝ)), Finset.prod_const]
    rw [hp1, hp2, one_mul, pow_mul']
    exact pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow hW hx) s.card
  calc (keyRingAssignmentMeasure V W K).real {ω | (keyUnion s ω).card ≤ x}
      ≤ (keyRingAssignmentMeasure V W K).real (⋃ A ∈ Pset, cyl A) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ A ∈ Pset, (keyRingAssignmentMeasure V W K).real (cyl A) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ Pset, ((x : ℝ) / (Fintype.card W : ℝ)) ^ (s.card * K) :=
        Finset.sum_le_sum hterm
    _ = ((Fintype.card W).choose x : ℝ) * ((x : ℝ) / (Fintype.card W : ℝ)) ^ (s.card * K) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- **Two-Piece Key-Union Threshold Bound**: for `1 ≤ |W|`, `K ≤ |W|`, nonempty `s : Finset V`, and
any threshold `x : ℕ`,
`ℙ[isolatedComponentEvent W s]` is at most
`ℙ[|keyUnion s ω| ≤ x] * exp (-(|V| - |s|) * K^2 / |W|) +
ℙ[inducedConnectedEvent W s] * exp (-(|V| - |s|) * (K / |W|) * (x + 1))`. -/
theorem keyRingAssignmentMeasure_real_isolatedComponentEvent_le_two_piece {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq W] {K : ℕ} (hW : 1 ≤ Fintype.card W)
    (hK : K ≤ Fintype.card W) {s : Finset V} (hs : s.Nonempty) (x : ℕ) :
    (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W s) ≤
      (keyRingAssignmentMeasure V W K).real {ω : V → Finset W | (keyUnion s ω).card ≤ x} *
          Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) ^ (2 : ℕ) / (Fintype.card W : ℝ))) +
        (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s) *
          Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
            ((K : ℝ) / (Fintype.card W : ℝ)) * ((x : ℝ) + 1)) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  have hbu : ∀ ω : V → Finset W,
      (Finset.univ.biUnion fun i : ↥(s : Set V) ↦ ω i.1) = keyUnion s ω := by
    intro ω
    ext w
    simp [keyUnion_def]
  let E_le : Set (↥(s : Set V) → Finset W) :=
    {ω_s | (Finset.univ.biUnion ω_s).card ≤ x}
  let E_gt : Set (↥(s : Set V) → Finset W) :=
    {ω_s | x + 1 ≤ (Finset.univ.biUnion ω_s).card}
  let S_le : Set (V → Finset W) :=
    {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E_le}
  let S_gt : Set (V → Finset W) :=
    {ω : V → Finset W | (fun i : ↥(s : Set V) ↦ ω i.1) ∈ E_gt}
  have hpart : isolatedComponentEvent W s ⊆
      (isolatedComponentEvent W s ∩ S_le) ∪ (isolatedComponentEvent W s ∩ S_gt) := by
    intro ω hω
    by_cases hle : (keyUnion s ω).card ≤ x
    · refine Or.inl ⟨hω, ?_⟩
      change (Finset.univ.biUnion fun i : ↥(s : Set V) ↦ ω i.1).card ≤ x
      rwa [hbu ω]
    · refine Or.inr ⟨hω, ?_⟩
      change x + 1 ≤ (Finset.univ.biUnion fun i : ↥(s : Set V) ↦ ω i.1).card
      rw [hbu ω]
      omega
  obtain ⟨u₀, hu₀⟩ := hs
  have hb1 := keyRingAssignmentMeasure_real_isolatedComponentEvent_inter_le (L := K) hW hK s
    (E₀ := E_le) fun ω_s _ hcard ↦ by
      have hi : (⟨u₀, Finset.mem_coe.mpr hu₀⟩ : ↥(s : Set V)) ∈ Finset.univ := Finset.mem_univ _
      exact (hcard ⟨u₀, Finset.mem_coe.mpr hu₀⟩).symm.le.trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem ω_s hi))
  have hb2 := keyRingAssignmentMeasure_real_isolatedComponentEvent_inter_le (L := x + 1) hW hK s
    (E₀ := E_gt) fun _ (hgt : x + 1 ≤ _) _ ↦ hgt
  have hm1 : (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s ∩ S_le) ≤
      (keyRingAssignmentMeasure V W K).real {ω | (keyUnion s ω).card ≤ x} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨_, hle⟩
    change (Finset.univ.biUnion fun i : ↥(s : Set V) ↦ ω i.1).card ≤ x at hle
    change (keyUnion s ω).card ≤ x
    rwa [← hbu ω]
  have hm2 : (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s ∩ S_gt) ≤
      (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s) :=
    measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  have hexp1 : -((Fintype.card V - s.card : ℕ) : ℝ) *
        ((K : ℝ) * ((K : ℝ) / (Fintype.card W : ℝ))) =
      -((Fintype.card V - s.card : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (Fintype.card W : ℝ)) := by ring
  have hexp2 : -((Fintype.card V - s.card : ℕ) : ℝ) *
        ((K : ℝ) * (((x + 1 : ℕ) : ℝ) / (Fintype.card W : ℝ))) =
      -((Fintype.card V - s.card : ℕ) : ℝ) * ((K : ℝ) / (Fintype.card W : ℝ)) *
        ((x : ℝ) + 1) := by
    push_cast
    ring
  calc (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W s)
      ≤ (keyRingAssignmentMeasure V W K).real
          ((isolatedComponentEvent W s ∩ S_le) ∪ (isolatedComponentEvent W s ∩ S_gt)) :=
        measureReal_mono hpart (measure_ne_top _ _)
    _ ≤ (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W s ∩ S_le) +
          (keyRingAssignmentMeasure V W K).real (isolatedComponentEvent W s ∩ S_gt) :=
        measureReal_union_le _ _
    _ ≤ (keyRingAssignmentMeasure V W K).real {ω | (keyUnion s ω).card ≤ x} *
            Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
              ((K : ℝ) ^ (2 : ℕ) / (Fintype.card W : ℝ))) +
          (keyRingAssignmentMeasure V W K).real (inducedConnectedEvent W s) *
            Real.exp (-((Fintype.card V - s.card : ℕ) : ℝ) *
              ((K : ℝ) / (Fintype.card W : ℝ)) * ((x : ℝ) + 1)) := by
        rw [hexp1] at hb1
        rw [hexp2] at hb2
        exact add_le_add
          (hb1.trans (mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le))
          (hb2.trans (mul_le_mul_of_nonneg_right hm2 (Real.exp_pos _).le))

end ConditionalCutAndUnionBounds

end SimpleGraph
