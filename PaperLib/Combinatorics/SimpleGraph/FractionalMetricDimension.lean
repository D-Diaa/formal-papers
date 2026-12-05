module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Truncated and Fractional Metric Dimension of Simple Graphs

This module develops $k$-truncated graph distances, resolving and $k$-truncated resolving pair sets,
twin characterizations via resolving pair sets, $k$-truncated metric generators and dimension,
vertex-set weight sums, resolving functions, fractional metric dimension, and fractional
$k$-truncated metric dimension on canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.truncEDist`, `SimpleGraph.truncDist`, `SimpleGraph.resolvingPairSet`,
  `SimpleGraph.truncResolvingPairSet`, `SimpleGraph.truncResolvingPairSet_eq_metricBall_sdiff`.
* `SimpleGraph.IsTwin.edist_eq_of_ne`, `SimpleGraph.IsTwin.resolvingPairSet_eq_pair`,
  `SimpleGraph.IsTwin.truncResolvingPairSet_eq_pair`,
  `SimpleGraph.isTwin_of_truncResolvingPairSet_one_subset_pair`,
  `SimpleGraph.isTwin_iff_ncard_truncResolvingPairSet_eq_two`,
  `SimpleGraph.three_le_ncard_truncResolvingPairSet_of_not_isTwin`.
* `SimpleGraph.IsTruncMetricGenerator`, `SimpleGraph.truncMetricDim`,
  `SimpleGraph.isTruncMetricGenerator_compl_singleton`, `SimpleGraph.metricDim_le_truncMetricDim`,
  `SimpleGraph.truncMetricDim_anti`, `SimpleGraph.truncMetricDim_le_card_sub_one`,
  `SimpleGraph.Connected.truncMetricDim_eq_metricDim_of_diam_le`.
* `SimpleGraph.setWeight`, `SimpleGraph.IsResolvingFunction`,
  `SimpleGraph.IsTruncResolvingFunction`, `SimpleGraph.fracMetricDim`,
  `SimpleGraph.fracTruncMetricDim`, `SimpleGraph.exists_isResolvingFunction_setWeight_univ_eq`,
  `SimpleGraph.exists_isTruncResolvingFunction_setWeight_univ_eq`.
* `SimpleGraph.one_le_fracMetricDim`, `SimpleGraph.fracTruncMetricDim_le_card_div_two`,
  `SimpleGraph.fracMetricDim_le_metricDim`, `SimpleGraph.fracTruncMetricDim_le_truncMetricDim`,
  `SimpleGraph.fracMetricDim_le_fracTruncMetricDim`, `SimpleGraph.fracTruncMetricDim_anti`,
  `SimpleGraph.Connected.fracTruncMetricDim_eq_fracMetricDim_of_diam_le`,
  `SimpleGraph.fracMetricDim_top_fin_three`, `SimpleGraph.truncMetricDim_top_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Truncated distances and resolving pair sets -/

section TruncatedDistances

variable {V W : Type*}

/-- The extended `k`-truncated shortest-path distance `min (G.edist x y) (k + 1)` in `ℕ∞`. -/
noncomputable def truncEDist (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ∞ :=
  min (G.edist x y) ((k + 1 : ℕ) : ℕ∞)

theorem truncEDist_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncEDist k x y = min (G.edist x y) ((k + 1 : ℕ) : ℕ∞) := by rfl

@[simp] theorem truncEDist_self (G : SimpleGraph V) (k : ℕ) (x : V) :
    G.truncEDist k x x = 0 := by simp [truncEDist]

/-- Symmetry of `SimpleGraph.truncEDist`. -/
theorem truncEDist_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncEDist k x y = G.truncEDist k y x := by simp only [truncEDist, edist_comm]

/-- `G.truncEDist k x y = 0` holds if and only if `x = y`. -/
theorem truncEDist_eq_zero_iff (G : SimpleGraph V) (k : ℕ) {x y : V} :
    G.truncEDist k x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases le_total (G.edist x y) ((k + 1 : ℕ) : ℕ∞) with hle | hle
  · exact edist_eq_zero_iff.mp ((min_eq_left hle).symm.trans h)
  · exact (Nat.succ_ne_zero k (Nat.cast_eq_zero.mp ((min_eq_right hle).symm.trans h))).elim

@[simp] theorem Iso.truncEDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (x y : V) : H.truncEDist k (f x) (f y) = G.truncEDist k x y := by simp [truncEDist]

/-- The natural-number `k`-truncated shortest-path distance `min (G.dist x y) (k + 1)`. -/
noncomputable def truncDist (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ :=
  min (G.dist x y) (k + 1)

theorem truncDist_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncDist k x y = min (G.dist x y) (k + 1) := by rfl

@[simp] theorem truncDist_self (G : SimpleGraph V) (k : ℕ) (x : V) :
    G.truncDist k x x = 0 := by simp [truncDist]

/-- Symmetry of `SimpleGraph.truncDist`. -/
theorem truncDist_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncDist k x y = G.truncDist k y x := by simp only [truncDist, dist_comm]

/-- On a connected graph, casting `G.truncDist k x y` to `ℕ∞` agrees with `G.truncEDist k x y`. -/
theorem Connected.coe_truncDist_eq_truncEDist {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (x y : V) : (G.truncDist k x y : ℕ∞) = G.truncEDist k x y := by
  simp only [truncDist, truncEDist, ← (hG x y).coe_dist_eq_edist]
  rcases le_total (G.dist x y) (k + 1) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- On a connected graph, `G.truncDist k x y = 0` holds if and only if `x = y`. -/
theorem Connected.truncDist_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) {x y : V} : G.truncDist k x y = 0 ↔ x = y := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, hG.coe_truncDist_eq_truncEDist,
    truncEDist_eq_zero_iff]

@[simp] theorem Iso.truncDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (x y : V) : H.truncDist k (f x) (f y) = G.truncDist k x y := by simp [truncDist]

/-- The resolving pair set `{z : V | G.edist x z ≠ G.edist y z}` of `x` and `y` in `G`. -/
def resolvingPairSet (G : SimpleGraph V) (x y : V) : Set V := {z : V | G.edist x z ≠ G.edist y z}

theorem resolvingPairSet_def (G : SimpleGraph V) (x y : V) :
    G.resolvingPairSet x y = {z : V | G.edist x z ≠ G.edist y z} := by rfl

@[simp, grind =] theorem mem_resolvingPairSet_iff {G : SimpleGraph V} {x y z : V} :
    z ∈ G.resolvingPairSet x y ↔ G.edist x z ≠ G.edist y z := by rfl

/-- Symmetry of `SimpleGraph.resolvingPairSet`. -/
theorem resolvingPairSet_comm (G : SimpleGraph V) (x y : V) :
    G.resolvingPairSet x y = G.resolvingPairSet y x := by ext z; simp [ne_comm]

@[simp] theorem resolvingPairSet_self (G : SimpleGraph V) (x : V) :
    G.resolvingPairSet x x = ∅ := by ext z; simp

/-- Whenever `x ≠ y`, `x` belongs to `G.resolvingPairSet x y`. -/
theorem left_mem_resolvingPairSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    x ∈ G.resolvingPairSet x y := by simp [(edist_pos_of_ne hxy.symm).ne]

/-- Whenever `x ≠ y`, `y` belongs to `G.resolvingPairSet x y`. -/
theorem right_mem_resolvingPairSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    y ∈ G.resolvingPairSet x y := resolvingPairSet_comm G y x ▸ left_mem_resolvingPairSet hxy.symm

/-- Whenever `x ≠ y`, `{x, y} ⊆ G.resolvingPairSet x y`. -/
theorem pair_subset_resolvingPairSet {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    ({x, y} : Set V) ⊆ G.resolvingPairSet x y :=
  Set.insert_subset (left_mem_resolvingPairSet hxy)
    (Set.singleton_subset_iff.mpr (right_mem_resolvingPairSet hxy))

/-- On a connected graph, membership in `G.resolvingPairSet x y` can be checked via `G.dist`. -/
theorem Connected.mem_resolvingPairSet_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {x y z : V} : z ∈ G.resolvingPairSet x y ↔ G.dist x z ≠ G.dist y z := by
  rw [mem_resolvingPairSet_iff, ← (hG x z).coe_dist_eq_edist, ← (hG y z).coe_dist_eq_edist,
    Nat.cast_injective.ne_iff]

/-- Graph isomorphisms map resolving pair sets to resolving pair sets. -/
theorem Iso.image_resolvingPairSet {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (x y : V) : f '' G.resolvingPairSet x y = H.resolvingPairSet (f x) (f y) := by
  ext w; refine ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ by simpa using hz,
    fun hw ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩⟩
  have hx := f.edist_eq x (f.symm w); have hy := f.edist_eq y (f.symm w)
  rw [f.apply_symm_apply] at hx hy; exact mem_resolvingPairSet_iff.mpr (hx ▸ hy ▸ hw)

/-- The `k`-truncated resolving pair set `{z : V | G.truncEDist k x z ≠ G.truncEDist k y z}`. -/
def truncResolvingPairSet (G : SimpleGraph V) (k : ℕ) (x y : V) : Set V :=
  {z : V | G.truncEDist k x z ≠ G.truncEDist k y z}

theorem truncResolvingPairSet_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncResolvingPairSet k x y = {z : V | G.truncEDist k x z ≠ G.truncEDist k y z} := by rfl

@[simp, grind =] theorem mem_truncResolvingPairSet_iff {G : SimpleGraph V} {k : ℕ} {x y z : V} :
    z ∈ G.truncResolvingPairSet k x y ↔ G.truncEDist k x z ≠ G.truncEDist k y z := by rfl

/-- Symmetry of `SimpleGraph.truncResolvingPairSet`. -/
theorem truncResolvingPairSet_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncResolvingPairSet k x y = G.truncResolvingPairSet k y x := by ext z; simp [ne_comm]

@[simp] theorem truncResolvingPairSet_self (G : SimpleGraph V) (k : ℕ) (x : V) :
    G.truncResolvingPairSet k x x = ∅ := by ext z; simp

/-- Whenever `x ≠ y`, `x` belongs to `G.truncResolvingPairSet k x y`. -/
theorem left_mem_truncResolvingPairSet {G : SimpleGraph V} {k : ℕ} {x y : V} (hxy : x ≠ y) :
    x ∈ G.truncResolvingPairSet k x y := by
  rw [mem_truncResolvingPairSet_iff, truncEDist_self]
  exact fun h0 ↦ hxy.symm ((G.truncEDist_eq_zero_iff k).mp h0.symm)

/-- Whenever `x ≠ y`, `y` belongs to `G.truncResolvingPairSet k x y`. -/
theorem right_mem_truncResolvingPairSet {G : SimpleGraph V} {k : ℕ} {x y : V} (hxy : x ≠ y) :
    y ∈ G.truncResolvingPairSet k x y :=
  truncResolvingPairSet_comm G k y x ▸ left_mem_truncResolvingPairSet hxy.symm

/-- Whenever `x ≠ y`, `{x, y} ⊆ G.truncResolvingPairSet k x y`. -/
theorem pair_subset_truncResolvingPairSet {G : SimpleGraph V} {k : ℕ} {x y : V} (hxy : x ≠ y) :
    ({x, y} : Set V) ⊆ G.truncResolvingPairSet k x y :=
  Set.insert_subset (left_mem_truncResolvingPairSet hxy)
    (Set.singleton_subset_iff.mpr (right_mem_truncResolvingPairSet hxy))

/-- Monotonicity of `G.truncResolvingPairSet k x y` in the truncation radius `k`. -/
theorem truncResolvingPairSet_mono {G : SimpleGraph V} {k k' : ℕ} (h : k' ≤ k) (x y : V) :
    G.truncResolvingPairSet k' x y ⊆ G.truncResolvingPairSet k x y := by
  intro z hz heq
  have hle : ((k' + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.add_le_add_right h 1)
  have hmin : ∀ u : V, min (G.truncEDist k u z) ((k' + 1 : ℕ) : ℕ∞) = G.truncEDist k' u z :=
    fun u ↦ by rw [truncEDist_def, truncEDist_def, min_assoc, min_eq_right hle]
  exact hz (by rw [← hmin x, ← hmin y, heq])

/-- Every `k`-truncated resolving pair set is contained in `G.resolvingPairSet x y`. -/
theorem truncResolvingPairSet_subset_resolvingPairSet (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.truncResolvingPairSet k x y ⊆ G.resolvingPairSet x y :=
  fun _ hz heq ↦ hz (by simp only [truncEDist, heq])

/-- On a connected graph, `G.truncResolvingPairSet k x y` is characterized via `G.truncDist`. -/
theorem Connected.mem_truncResolvingPairSet_iff_truncDist {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} {x y z : V} :
    z ∈ G.truncResolvingPairSet k x y ↔ G.truncDist k x z ≠ G.truncDist k y z := by
  rw [mem_truncResolvingPairSet_iff, ← hG.coe_truncDist_eq_truncEDist,
    ← hG.coe_truncDist_eq_truncEDist, Nat.cast_injective.ne_iff]

private lemma truncEDist_eq_edist_of_ediam_le {G : SimpleGraph V} {k : ℕ}
    (hd : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) (u v : V) :
    G.truncEDist k u v = G.edist u v := min_eq_left (edist_le_ediam.trans hd)

private lemma ediam_le_of_connected_of_diam_le [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k + 1) : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞) := by
  have : Nonempty V := hG.nonempty
  rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)]
  exact Nat.cast_le.mpr hd

/-- When `G.ediam ≤ k + 1`, `G.truncResolvingPairSet k x y = G.resolvingPairSet x y`. -/
theorem truncResolvingPairSet_eq_resolvingPairSet_of_ediam_le {G : SimpleGraph V} {k : ℕ}
    (hd : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) (x y : V) :
    G.truncResolvingPairSet k x y = G.resolvingPairSet x y := by
  ext z; simp [truncEDist_eq_edist_of_ediam_le hd]

/-- On a finite connected graph with `G.diam ≤ k + 1`, `truncResolvingPairSet` stabilizes. -/
theorem Connected.truncResolvingPairSet_eq_resolvingPairSet_of_diam_le [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k + 1) (x y : V) :
    G.truncResolvingPairSet k x y = G.resolvingPairSet x y :=
  truncResolvingPairSet_eq_resolvingPairSet_of_ediam_le (ediam_le_of_connected_of_diam_le hG hd) x y

/-- Graph isomorphisms preserve `k`-truncated resolving pair sets. -/
theorem Iso.image_truncResolvingPairSet {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (x y : V) :
    f '' G.truncResolvingPairSet k x y = H.truncResolvingPairSet k (f x) (f y) := by
  ext w; refine ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ by simpa using hz,
    fun hw ↦ ⟨f.symm w, ?_, f.apply_symm_apply w⟩⟩
  have hx := f.truncEDist_map k x (f.symm w); have hy := f.truncEDist_map k y (f.symm w)
  rw [f.apply_symm_apply] at hx hy; exact mem_truncResolvingPairSet_iff.mpr (hx ▸ hy ▸ hw)

/-- Decomposition of `G.truncResolvingPairSet k x y` (`x ≠ y`) into closed `k`-balls minus
equal-distance sphere intersections for `1 ≤ i ≤ k`. -/
theorem truncResolvingPairSet_eq_metricBall_sdiff (G : SimpleGraph V) (k : ℕ) {x y : V}
    (hxy : x ≠ y) :
    G.truncResolvingPairSet k x y =
      (G.metricBall x k ∪ G.metricBall y k) \
        ⋃ i ∈ Finset.Icc 1 k, (G.metricSphere x i ∩ G.metricSphere y i) := by
  ext z
  simp only [mem_truncResolvingPairSet_iff, Set.mem_sdiff, Set.mem_union, mem_metricBall_iff,
    Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff, mem_metricSphere_iff]
  refine ⟨fun hz ↦ ⟨?_, fun ⟨i, _, hxi, hyi⟩ ↦
      hz (by rw [truncEDist_def, truncEDist_def, hxi, hyi])⟩, ?_⟩
  · by_contra hball; push Not at hball
    have hx_ge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x z := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr hball.1
    have hy_ge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist y z := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr hball.2
    exact hz (by rw [truncEDist_def, truncEDist_def, min_eq_right hx_ge, min_eq_right hy_ge])
  · rintro ⟨hball, hnsphere⟩ heq
    have hlt_succ : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    have hside : ∀ {a b : V}, G.edist a z ≤ (k : ℕ∞) →
        G.truncEDist k a z = G.truncEDist k b z → G.edist a z = G.edist b z :=
      fun {a b} ha hab ↦ by
        have hta : G.truncEDist k a z = G.edist a z := min_eq_left (ha.trans hlt_succ.le)
        have htb_lt : G.truncEDist k b z < ((k + 1 : ℕ) : ℕ∞) := hab ▸ hta ▸ ha.trans_lt hlt_succ
        have hb_lt : G.edist b z < ((k + 1 : ℕ) : ℕ∞) := by
          by_contra hge
          rw [truncEDist_def, min_eq_right (le_of_not_gt hge)] at htb_lt
          exact lt_irrefl _ htb_lt
        rwa [hta, truncEDist_def, min_eq_left hb_lt.le] at hab
    have hed_eq : G.edist x z = G.edist y z ∧ G.edist x z ≤ (k : ℕ∞) :=
      hball.elim (fun hx ↦ ⟨hside hx heq, hx⟩)
        (fun hy ↦ let heq' := (hside hy heq.symm).symm; ⟨heq', heq' ▸ hy⟩)
    have hntop : G.edist x z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed_eq.2
    lift G.edist x z to ℕ using hntop with i hi
    have hik : i ≤ k := Nat.cast_le.mp hed_eq.2
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.cast_zero] at hi hed_eq
      exact hxy ((edist_eq_zero_iff.mp hi.symm).trans (edist_eq_zero_iff.mp hed_eq.1.symm).symm)
    · exact hnsphere ⟨i, ⟨hipos, hik⟩, rfl, hed_eq.1.symm⟩

end TruncatedDistances

/-! ### 2. Twin characterizations via resolving pair sets -/

section TwinResolving

variable {V : Type*}

/-- Twins in `G` have identical extended distances to every third vertex `z ∉ {x, y}`. -/
theorem IsTwin.edist_eq_of_ne {G : SimpleGraph V} {x y z : V} (h : G.IsTwin x y)
    (hzx : z ≠ x) (hzy : z ≠ y) : G.edist x z = G.edist y z := by
  let ψ : G ≃g G := twinSwapIso (Or.inr h); simpa [ψ, hzx, hzy] using (ψ.edist_eq x z).symm

/-- For any twin pair `x, y` in `G`, `G.resolvingPairSet x y = {x, y}`. -/
theorem IsTwin.resolvingPairSet_eq_pair {G : SimpleGraph V} {x y : V} (h : G.IsTwin x y) :
    G.resolvingPairSet x y = {x, y} := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (pair_subset_resolvingPairSet h.ne)
  by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hz (h.edist_eq_of_ne hnot.1 hnot.2)

/-- For any twin pair `x, y` in `G` and any `k : ℕ`, `G.truncResolvingPairSet k x y = {x, y}`. -/
theorem IsTwin.truncResolvingPairSet_eq_pair {G : SimpleGraph V} (k : ℕ) {x y : V}
    (h : G.IsTwin x y) : G.truncResolvingPairSet k x y = {x, y} :=
  Set.Subset.antisymm
    ((G.truncResolvingPairSet_subset_resolvingPairSet k x y).trans_eq h.resolvingPairSet_eq_pair)
    (pair_subset_truncResolvingPairSet h.ne)

/-- If `x ≠ y` and `G.truncResolvingPairSet 1 x y ⊆ {x, y}`, then `x` and `y` are twins in `G`. -/
theorem isTwin_of_truncResolvingPairSet_one_subset_pair {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (h : G.truncResolvingPairSet 1 x y ⊆ {x, y}) : G.IsTwin x y := by
  rw [isTwin_iff_forall_adj_of_ne]; refine ⟨hxy, fun z hzx hzy ↦ ?_⟩
  have hz_not : z ∉ G.truncResolvingPairSet 1 x y := fun hz ↦ by
    rcases h hz with rfl | rfl <;> contradiction
  have heq : min (G.edist x z) (2 : ℕ∞) = min (G.edist y z) (2 : ℕ∞) := by
    simpa [truncEDist] using not_ne_iff.mp hz_not
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  have h2ne1 : (2 : ℕ∞) ≠ 1 := by decide
  constructor <;> intro hadj
  · rw [edist_eq_one_iff_adj.mpr hadj, min_eq_left h12] at heq
    rcases le_total (G.edist y z) 2 with hle | hle
    · rw [min_eq_left hle] at heq; exact edist_eq_one_iff_adj.mp heq.symm
    · rw [min_eq_right hle] at heq; exact (h2ne1 heq.symm).elim
  · rw [edist_eq_one_iff_adj.mpr hadj, min_eq_left h12] at heq
    rcases le_total (G.edist x z) 2 with hle | hle
    · rw [min_eq_left hle] at heq; exact edist_eq_one_iff_adj.mp heq
    · rw [min_eq_right hle] at heq; exact (h2ne1 heq).elim

/-- If `x ≠ y` and `G.resolvingPairSet x y ⊆ {x, y}`, then `x` and `y` are twins in `G`. -/
theorem isTwin_of_resolvingPairSet_subset_pair {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (h : G.resolvingPairSet x y ⊆ {x, y}) : G.IsTwin x y :=
  isTwin_of_truncResolvingPairSet_one_subset_pair hxy
    ((G.truncResolvingPairSet_subset_resolvingPairSet 1 x y).trans h)

/-- Distinct vertices `x ≠ y` are twins in `G` iff `G.resolvingPairSet x y = {x, y}`. -/
theorem isTwin_iff_resolvingPairSet_eq_pair {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    G.IsTwin x y ↔ G.resolvingPairSet x y = {x, y} :=
  ⟨IsTwin.resolvingPairSet_eq_pair, fun h ↦ isTwin_of_resolvingPairSet_subset_pair hxy h.le⟩

/-- For `1 ≤ k` and `x ≠ y`, `G.IsTwin x y ↔ G.truncResolvingPairSet k x y = {x, y}`. -/
theorem isTwin_iff_truncResolvingPairSet_eq_pair {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {x y : V} (hxy : x ≠ y) : G.IsTwin x y ↔ G.truncResolvingPairSet k x y = {x, y} :=
  ⟨IsTwin.truncResolvingPairSet_eq_pair k, fun h ↦
    isTwin_of_truncResolvingPairSet_one_subset_pair hxy
      ((truncResolvingPairSet_mono hk x y).trans h.le)⟩

/-- On a finite graph and `x ≠ y`, `G.IsTwin x y ↔ (G.resolvingPairSet x y).ncard = 2`. -/
theorem isTwin_iff_ncard_resolvingPairSet_eq_two [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) : G.IsTwin x y ↔ (G.resolvingPairSet x y).ncard = 2 := by
  rw [isTwin_iff_resolvingPairSet_eq_pair hxy]
  refine ⟨fun h ↦ by rw [h, Set.ncard_pair hxy], fun hcard ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le (pair_subset_resolvingPairSet hxy)
    (by rw [hcard, Set.ncard_pair hxy]) (Set.toFinite _)).symm

/-- Finite-graph characterization `G.IsTwin x y ↔ (truncResolvingPairSet k x y).ncard = 2`. -/
theorem isTwin_iff_ncard_truncResolvingPairSet_eq_two [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {x y : V} (hxy : x ≠ y) :
    G.IsTwin x y ↔ (G.truncResolvingPairSet k x y).ncard = 2 := by
  rw [isTwin_iff_truncResolvingPairSet_eq_pair hk hxy]
  refine ⟨fun h ↦ by rw [h, Set.ncard_pair hxy], fun hcard ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le (pair_subset_truncResolvingPairSet hxy)
    (by rw [hcard, Set.ncard_pair hxy]) (Set.toFinite _)).symm

/-- Non-twins `x ≠ y` (`1 ≤ k`, `[Finite V]`) satisfy `3 ≤ (truncResolvingPairSet k x y).ncard`. -/
theorem three_le_ncard_truncResolvingPairSet_of_not_isTwin [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {x y : V} (hxy : x ≠ y) (hn : ¬ G.IsTwin x y) :
    3 ≤ (G.truncResolvingPairSet k x y).ncard := by
  have h2 : 2 ≤ (G.truncResolvingPairSet k x y).ncard := by
    simpa [Set.ncard_pair hxy] using
      Set.ncard_le_ncard (pair_subset_truncResolvingPairSet (G := G) (k := k) hxy) (Set.toFinite _)
  have hne := mt (isTwin_iff_ncard_truncResolvingPairSet_eq_two hk hxy).mpr hn; omega

/-- On a finite graph, non-twin `x ≠ y` satisfy `3 ≤ (G.resolvingPairSet x y).ncard`. -/
theorem three_le_ncard_resolvingPairSet_of_not_isTwin [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (hn : ¬ G.IsTwin x y) : 3 ≤ (G.resolvingPairSet x y).ncard :=
  (three_le_ncard_truncResolvingPairSet_of_not_isTwin le_rfl hxy hn).trans
    (Set.ncard_le_ncard (G.truncResolvingPairSet_subset_resolvingPairSet 1 x y) (Set.toFinite _))

end TwinResolving

/-! ### 3. $k$-truncated metric generators and dimension -/

section TruncMetricDimension

variable {V W : Type*}

/-- A subset `S : Set V` is a `k`-truncated metric generator of `G` if every pair of distinct
vertices `x ≠ y` is separated by `G.truncEDist k · z` for some `z ∈ S`. -/
def IsTruncMetricGenerator (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃ z ∈ S, G.truncEDist k x z ≠ G.truncEDist k y z

theorem isTruncMetricGenerator_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsTruncMetricGenerator k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ z ∈ S, G.truncEDist k x z ≠ G.truncEDist k y z := by rfl

/-- Contrapositive characterization of `SimpleGraph.IsTruncMetricGenerator`. -/
theorem isTruncMetricGenerator_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsTruncMetricGenerator k S ↔
      ∀ ⦃x y : V⦄, (∀ z ∈ S, G.truncEDist k x z = G.truncEDist k y z) → x = y := by
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨z, hz, hd⟩ := h hne; hd (hxy z hz),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- Intersection characterization of `SimpleGraph.IsMetricGenerator` via `G.resolvingPairSet`. -/
theorem isMetricGenerator_iff_inter_nonempty (G : SimpleGraph V) (S : Set V) :
    G.IsMetricGenerator S ↔ ∀ ⦃x y : V⦄, x ≠ y → (S ∩ G.resolvingPairSet x y).Nonempty := by
  rw [isMetricGenerator_def]
  refine forall₃_congr fun x y _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [mem_resolvingPairSet_iff, edist_comm (u := z) (v := x), edist_comm (u := z) (v := y)]

/-- Intersection characterization of `IsTruncMetricGenerator` via `truncResolvingPairSet`. -/
theorem isTruncMetricGenerator_iff_inter_nonempty (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsTruncMetricGenerator k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → (S ∩ G.truncResolvingPairSet k x y).Nonempty := by rfl

/-- On a connected graph, `IsTruncMetricGenerator` can be checked via `G.truncDist`. -/
theorem Connected.isTruncMetricGenerator_iff_truncDist {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (S : Set V) :
    G.IsTruncMetricGenerator k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ z ∈ S, G.truncDist k x z ≠ G.truncDist k y z :=
  forall₃_congr fun _ _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    hG.mem_truncResolvingPairSet_iff_truncDist

/-- Any superset of a `k`-truncated metric generator is a `k`-truncated metric generator. -/
theorem IsTruncMetricGenerator.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsTruncMetricGenerator k S) : G.IsTruncMetricGenerator k T :=
  fun _ _ hxy ↦ let ⟨z, hz, hd⟩ := hS hxy; ⟨z, hST hz, hd⟩

/-- Monotonicity of `IsTruncMetricGenerator` in `k` (`k' ≤ k`). -/
theorem IsTruncMetricGenerator.of_le {G : SimpleGraph V} {k k' : ℕ} (h : k' ≤ k) {S : Set V}
    (hS : G.IsTruncMetricGenerator k' S) : G.IsTruncMetricGenerator k S :=
  fun x y hxy ↦ let ⟨z, hz, hd⟩ := hS hxy; ⟨z, hz, truncResolvingPairSet_mono h x y hd⟩

/-- Every `k`-truncated metric generator is a metric generator of `G`. -/
theorem IsTruncMetricGenerator.isMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsTruncMetricGenerator k S) : G.IsMetricGenerator S := by
  rw [isMetricGenerator_iff_inter_nonempty]; intro x y hxy; obtain ⟨z, hzS, hzR⟩ := hS hxy
  exact ⟨z, hzS, G.truncResolvingPairSet_subset_resolvingPairSet k x y hzR⟩

/-- For any `v₀ : V` and `k : ℕ`, `{v₀}ᶜ` is a `k`-truncated metric generator of `G`. -/
theorem isTruncMetricGenerator_compl_singleton (G : SimpleGraph V) (k : ℕ) (v₀ : V) :
    G.IsTruncMetricGenerator k ({v₀}ᶜ : Set V) := by
  intro x y hxy; by_cases hxv : x = v₀
  · subst hxv; exact ⟨y, hxy.symm, right_mem_truncResolvingPairSet hxy⟩
  · exact ⟨x, hxv, left_mem_truncResolvingPairSet hxy⟩

/-- The full vertex set `Set.univ` is always a `k`-truncated metric generator of `G`. -/
theorem isTruncMetricGenerator_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsTruncMetricGenerator k (Set.univ : Set V) :=
  fun x _ hxy ↦ ⟨x, Set.mem_univ x, left_mem_truncResolvingPairSet hxy⟩

/-- The `k`-truncated metric dimension `G.truncMetricDim k` of a simple graph `G`. -/
noncomputable def truncMetricDim (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsTruncMetricGenerator k (S : Set V)}

theorem truncMetricDim_def (G : SimpleGraph V) (k : ℕ) :
    G.truncMetricDim k =
      sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsTruncMetricGenerator k (S : Set V)} := by rfl

/-- Any finite `k`-truncated metric generator `S` yields `G.truncMetricDim k ≤ S.card`. -/
theorem truncMetricDim_le_of_isTruncMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : G.IsTruncMetricGenerator k (S : Set V)) : G.truncMetricDim k ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Every finite graph admits an optimal finite `k`-truncated metric generator. -/
theorem exists_finset_card_eq_truncMetricDim [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset V, S.card = G.truncMetricDim k ∧ G.IsTruncMetricGenerator k (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsTruncMetricGenerator k (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isTruncMetricGenerator_univ k⟩

/-- Lower-bound principle for `G.truncMetricDim k` on a finite graph. -/
theorem le_truncMetricDim_of_forall [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ S : Finset V, G.IsTruncMetricGenerator k (S : Set V) → m ≤ S.card) :
    m ≤ G.truncMetricDim k := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_truncMetricDim k; exact hcard ▸ h S hS

/-- On any finite graph, `G.metricDim ≤ G.truncMetricDim k`. -/
theorem metricDim_le_truncMetricDim [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.metricDim ≤ G.truncMetricDim k := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_truncMetricDim k
  exact (metricDim_le_of_isMetricGenerator hS.isMetricGenerator).trans_eq hcard

/-- Antitonicity of `G.truncMetricDim k` in `k` on finite graphs (`k' ≤ k`). -/
theorem truncMetricDim_anti [Finite V] {G : SimpleGraph V} {k k' : ℕ} (h : k' ≤ k) :
    G.truncMetricDim k ≤ G.truncMetricDim k' := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_truncMetricDim k'
  exact (truncMetricDim_le_of_isTruncMetricGenerator (hS.of_le h)).trans_eq hcard

/-- Every finite nontrivial graph satisfies `1 ≤ G.truncMetricDim k`. -/
theorem one_le_truncMetricDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (k : ℕ) : 1 ≤ G.truncMetricDim k :=
  (one_le_metricDim_of_nontrivial G).trans (G.metricDim_le_truncMetricDim k)

/-- On any finite nontrivial graph, `G.truncMetricDim k ≤ Fintype.card V - 1`. -/
theorem truncMetricDim_le_card_sub_one [Fintype V] [Nontrivial V] (G : SimpleGraph V) (k : ℕ) :
    G.truncMetricDim k ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀, -, -⟩ := exists_pair_ne V
  have hcoe : ((Finset.univ.erase v₀ : Finset V) : Set V) = ({v₀}ᶜ : Set V) := by ext v; simp
  have hgen : G.IsTruncMetricGenerator k ((Finset.univ.erase v₀ : Finset V) : Set V) :=
    hcoe ▸ G.isTruncMetricGenerator_compl_singleton k v₀
  simpa [Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
    truncMetricDim_le_of_isTruncMetricGenerator hgen

/-- When `G.ediam ≤ k + 1`, `G.truncMetricDim k = G.metricDim`. -/
theorem truncMetricDim_eq_metricDim_of_ediam_le {G : SimpleGraph V} {k : ℕ}
    (hd : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) : G.truncMetricDim k = G.metricDim := by
  rw [truncMetricDim_def, metricDim_def]
  refine congrArg sInf (Set.ext fun m ↦ exists_congr fun S ↦ and_congr_right fun _ ↦ ?_)
  rw [isTruncMetricGenerator_iff_inter_nonempty, isMetricGenerator_iff_inter_nonempty]
  exact forall₃_congr fun x y _ ↦ by rw [truncResolvingPairSet_eq_resolvingPairSet_of_ediam_le hd]

/-- On a finite connected graph with `G.diam ≤ k + 1`, `G.truncMetricDim k = G.metricDim`. -/
theorem Connected.truncMetricDim_eq_metricDim_of_diam_le [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k + 1) : G.truncMetricDim k = G.metricDim :=
  truncMetricDim_eq_metricDim_of_ediam_le (ediam_le_of_connected_of_diam_le hG hd)

/-- Graph isomorphisms preserve `k`-truncated metric generators. -/
theorem Iso.isTruncMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {S : Set V} : H.IsTruncMetricGenerator k (f '' S) ↔ G.IsTruncMetricGenerator k S := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, ⟨z, hz, rfl⟩, hd⟩ := h (f.injective.ne hxy); exact ⟨z, hz, by simpa using hd⟩
  · obtain ⟨z, hz, hd⟩ := h (f.symm.injective.ne hxy)
    refine ⟨f z, Set.mem_image_of_mem f hz, ?_⟩
    rwa [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.truncEDist_map, f.truncEDist_map]

/-- Graph isomorphisms preserve `k`-truncated metric dimension. -/
theorem Iso.truncMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    G.truncMetricDim k = H.truncMetricDim k := by
  classical
  refine congrArg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isTruncMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isTruncMetricGenerator_iff.mpr hT⟩

end TruncMetricDimension

/-! ### 4. Vertex-set weight sums, resolving functions, and fractional metric dimensions -/

section FractionalMetricDimension

variable {V W : Type*}

/-- The total weight `g(U) = ∑ s ∈ U, g s` assigned by `g : V → ℝ` to `U : Set V`. -/
noncomputable def setWeight [Fintype V] (g : V → ℝ) (U : Set V) : ℝ := by
  classical exact ∑ s ∈ U.toFinset, g s

theorem setWeight_def [Fintype V] (g : V → ℝ) (U : Set V) :
    setWeight g U = ∑ s ∈ (Set.toFinite U).toFinset, g s := by
  classical
  simp only [setWeight]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext s; simp

/-- Expansion of `SimpleGraph.setWeight` for any `[Fintype U]` instance. -/
theorem setWeight_toFinset [Fintype V] (g : V → ℝ) (U : Set V) [Fintype U] :
    setWeight g U = ∑ s ∈ U.toFinset, g s := by
  rw [setWeight_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext s; simp

@[simp] theorem setWeight_empty [Fintype V] (g : V → ℝ) :
    setWeight g (∅ : Set V) = 0 := by classical simp [setWeight]

@[simp] theorem setWeight_univ [Fintype V] (g : V → ℝ) :
    setWeight g (Set.univ : Set V) = ∑ v : V, g v := by classical simp [setWeight]

@[simp] theorem setWeight_singleton [Fintype V] (g : V → ℝ) (v : V) :
    setWeight g ({v} : Set V) = g v := by classical simp [setWeight]

/-- Evaluation of `SimpleGraph.setWeight` on a two-element set `{x, y}` (`x ≠ y`). -/
theorem setWeight_pair [Fintype V] (g : V → ℝ) {x y : V} (hxy : x ≠ y) :
    setWeight g ({x, y} : Set V) = g x + g y := by classical simp [setWeight, hxy]

@[simp] theorem setWeight_coe_finset [Fintype V] (g : V → ℝ) (S : Finset V) :
    setWeight g (S : Set V) = ∑ s ∈ S, g s := by classical simp [setWeight]

/-- Nonnegativity of `setWeight g U` when `g` is nonnegative on `U`. -/
theorem setWeight_nonneg [Fintype V] {g : V → ℝ} {U : Set V} (hg : ∀ v ∈ U, 0 ≤ g v) :
    0 ≤ setWeight g U := by
  rw [setWeight_def]
  exact Finset.sum_nonneg fun s hs ↦ hg s ((Set.Finite.mem_toFinset _).mp hs)

/-- Subset monotonicity of `setWeight g` when `0 ≤ g`. -/
theorem setWeight_mono [Fintype V] {g : V → ℝ} (hg : 0 ≤ g) {A B : Set V} (hAB : A ⊆ B) :
    setWeight g A ≤ setWeight g B := by
  classical
  rw [setWeight_toFinset, setWeight_toFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hAB)
    fun v _ _ ↦ hg v

/-- Additivity of `setWeight g` over disjoint subsets. -/
theorem setWeight_union_disjoint [Fintype V] (g : V → ℝ) {A B : Set V} (h : Disjoint A B) :
    setWeight g (A ∪ B) = setWeight g A + setWeight g B := by
  classical
  rw [setWeight_toFinset, setWeight_toFinset, setWeight_toFinset, Set.toFinset_union,
    Finset.sum_union (Set.disjoint_toFinset.mpr h)]

/-- Subtraction rule `setWeight g (B \ A) = setWeight g B - setWeight g A` when `A ⊆ B`. -/
theorem setWeight_sdiff [Fintype V] (g : V → ℝ) {A B : Set V} (h : A ⊆ B) :
    setWeight g (B \ A) = setWeight g B - setWeight g A := by
  have hdisj : Disjoint (B \ A) A := disjoint_sdiff_self_left
  have hsum := setWeight_union_disjoint g hdisj
  rw [Set.sdiff_union_of_subset h] at hsum; linarith

/-- Evaluation of `setWeight` for a constant weight `c` gives `c * U.ncard`. -/
theorem setWeight_const [Fintype V] (c : ℝ) (U : Set V) :
    setWeight (fun _ : V ↦ c) U = c * (U.ncard : ℝ) := by
  classical
  rw [setWeight_toFinset, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset U.toFinset, Set.coe_toFinset]

/-- Evaluation of `setWeight` for the `{0, 1}`-indicator of `S : Set V` gives `(S ∩ U).ncard`. -/
theorem setWeight_indicator_one [Fintype V] (S U : Set V) :
    setWeight (S.indicator fun _ : V ↦ (1 : ℝ)) U = ((S ∩ U).ncard : ℝ) := by
  classical
  rw [setWeight_toFinset]
  have hsum : (∑ s ∈ U.toFinset, S.indicator (fun _ : V ↦ (1 : ℝ)) s) =
      ∑ s ∈ (S ∩ U).toFinset, (1 : ℝ) := by
    trans ∑ s ∈ (S ∩ U).toFinset, S.indicator (fun _ : V ↦ (1 : ℝ)) s
    · rw [Set.toFinset_inter]
      exact (Finset.sum_subset Finset.inter_subset_right fun s hs hnot ↦ by
        have hsS : s ∉ S := fun h ↦ hnot (Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr h, hs⟩)
        simp [hsS]).symm
    · exact Finset.sum_congr rfl fun s hs ↦ by simp [(Set.mem_toFinset.mp hs).1]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset (S ∩ U).toFinset,
    Set.coe_toFinset]

/-- Change-of-variables formula for `setWeight` under an equivalence `e : V ≃ W`. -/
theorem setWeight_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (g : W → ℝ) (U : Set V) :
    setWeight (g ∘ e) U = setWeight g (e '' U) := by
  classical
  rw [setWeight_toFinset, setWeight_toFinset, Set.toFinset_image,
    Finset.sum_image fun _ _ _ _ h ↦ e.injective h]; rfl

private lemma iso_setWeight_comp [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (g : W → ℝ) (U : Set V) : setWeight (g ∘ f) U = setWeight g (f '' U) :=
  setWeight_comp_equiv f.toEquiv g U

private lemma iso_setWeight_comp_univ [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (g : W → ℝ) :
    setWeight (g ∘ f) Set.univ = setWeight g Set.univ := by
  change setWeight (g ∘ f.toEquiv) Set.univ = setWeight g Set.univ
  rw [setWeight_comp_equiv, Set.image_univ, Equiv.range_eq_univ]

/-- A function `g : V → ℝ` is a *resolving function* of `G` if `g v ∈ [0, 1]` for all `v : V` and
`1 ≤ setWeight g (G.resolvingPairSet x y)` for all distinct `x, y : V`. -/
def IsResolvingFunction [Fintype V] (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.resolvingPairSet x y)

theorem isResolvingFunction_def [Fintype V] (G : SimpleGraph V) (g : V → ℝ) :
    G.IsResolvingFunction g ↔
      (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.resolvingPairSet x y) := by rfl

@[grind =] theorem isResolvingFunction_iff [Fintype V] {G : SimpleGraph V} {g : V → ℝ} :
    G.IsResolvingFunction g ↔
      (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.resolvingPairSet x y) := by rfl

theorem IsResolvingFunction.mem_Icc [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFunction g) (v : V) : g v ∈ Set.Icc (0 : ℝ) 1 := hg.1 v

/-- Every resolving function is pointwise nonnegative (`0 ≤ g`). -/
theorem IsResolvingFunction.nonneg [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFunction g) : 0 ≤ g := fun v ↦ (hg.1 v).1

/-- Every resolving function is pointwise bounded above by `1`. -/
theorem IsResolvingFunction.le_one [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFunction g) (v : V) : g v ≤ 1 := (hg.1 v).2

/-- Resolving pair-set weight bound `1 ≤ setWeight g (G.resolvingPairSet x y)` for `x ≠ y`. -/
theorem IsResolvingFunction.one_le_resolvingPairSet [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFunction g) {x y : V} (hxy : x ≠ y) :
    1 ≤ setWeight g (G.resolvingPairSet x y) := hg.2 hxy

/-- A function `g : V → ℝ` is a *`k`-truncated resolving function* of `G` if `g v ∈ [0, 1]` for
all `v : V` and `1 ≤ setWeight g (G.truncResolvingPairSet k x y)` for all distinct `x, y : V`. -/
def IsTruncResolvingFunction [Fintype V] (G : SimpleGraph V) (k : ℕ) (g : V → ℝ) : Prop :=
  (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.truncResolvingPairSet k x y)

theorem isTruncResolvingFunction_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (g : V → ℝ) :
    G.IsTruncResolvingFunction k g ↔
      (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.truncResolvingPairSet k x y) := by rfl

@[grind =] theorem isTruncResolvingFunction_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {g : V → ℝ} :
    G.IsTruncResolvingFunction k g ↔
      (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (G.truncResolvingPairSet k x y) := by rfl

theorem IsTruncResolvingFunction.mem_Icc [Fintype V] {G : SimpleGraph V} {k : ℕ} {g : V → ℝ}
    (hg : G.IsTruncResolvingFunction k g) (v : V) : g v ∈ Set.Icc (0 : ℝ) 1 := hg.1 v

/-- Every `k`-truncated resolving function is pointwise nonnegative (`0 ≤ g`). -/
theorem IsTruncResolvingFunction.nonneg [Fintype V] {G : SimpleGraph V} {k : ℕ} {g : V → ℝ}
    (hg : G.IsTruncResolvingFunction k g) : 0 ≤ g := fun v ↦ (hg.1 v).1

/-- Every `k`-truncated resolving function is pointwise bounded above by `1`. -/
theorem IsTruncResolvingFunction.le_one [Fintype V] {G : SimpleGraph V} {k : ℕ} {g : V → ℝ}
    (hg : G.IsTruncResolvingFunction k g) (v : V) : g v ≤ 1 := (hg.1 v).2

/-- Truncated resolving pair-set weight bound `1 ≤ setWeight g (truncResolvingPairSet k x y)`. -/
theorem IsTruncResolvingFunction.one_le_truncResolvingPairSet [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : V → ℝ} (hg : G.IsTruncResolvingFunction k g) {x y : V} (hxy : x ≠ y) :
    1 ≤ setWeight g (G.truncResolvingPairSet k x y) := hg.2 hxy

/-- Monotonicity of `IsTruncResolvingFunction` in `k` (`k' ≤ k`). -/
theorem IsTruncResolvingFunction.of_le [Fintype V] {G : SimpleGraph V} {k k' : ℕ} (h : k' ≤ k)
    {g : V → ℝ} (hg : G.IsTruncResolvingFunction k' g) : G.IsTruncResolvingFunction k g :=
  ⟨hg.1, fun x y hxy ↦ (hg.2 hxy).trans
    (setWeight_mono hg.nonneg (truncResolvingPairSet_mono h x y))⟩

/-- Every `k`-truncated resolving function is a resolving function of `G`. -/
theorem IsTruncResolvingFunction.isResolvingFunction [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {g : V → ℝ} (hg : G.IsTruncResolvingFunction k g) : G.IsResolvingFunction g :=
  ⟨hg.1, fun x y hxy ↦ (hg.2 hxy).trans
    (setWeight_mono hg.nonneg (G.truncResolvingPairSet_subset_resolvingPairSet k x y))⟩

/-- When `G.ediam ≤ k + 1`, `IsTruncResolvingFunction k g ↔ IsResolvingFunction g`. -/
theorem isTruncResolvingFunction_iff_of_ediam_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hd : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) (g : V → ℝ) :
    G.IsTruncResolvingFunction k g ↔ G.IsResolvingFunction g := by
  simp only [isTruncResolvingFunction_def, isResolvingFunction_def,
    truncResolvingPairSet_eq_resolvingPairSet_of_ediam_le hd]

/-- On a connected finite graph with `G.diam ≤ k + 1`, `IsTruncResolvingFunction` stabilizes. -/
theorem Connected.isTruncResolvingFunction_iff_of_diam_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k + 1) (g : V → ℝ) :
    G.IsTruncResolvingFunction k g ↔ G.IsResolvingFunction g :=
  isTruncResolvingFunction_iff_of_ediam_le (ediam_le_of_connected_of_diam_le hG hd) g

/-- The constant weight `fun _ ↦ 1 / 2` is always a `k`-truncated resolving function of `G`. -/
theorem isTruncResolvingFunction_const_half [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsTruncResolvingFunction k (fun _ : V ↦ (1 / 2 : ℝ)) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x y hxy ↦ ?_⟩
  have hle := setWeight_mono (g := fun _ : V ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    (pair_subset_truncResolvingPairSet (G := G) (k := k) hxy)
  rw [setWeight_pair _ hxy] at hle; linarith

/-- The constant weight `fun _ ↦ 1 / 2` is always a resolving function of `G`. -/
theorem isResolvingFunction_const_half [Fintype V] (G : SimpleGraph V) :
    G.IsResolvingFunction (fun _ : V ↦ (1 / 2 : ℝ)) :=
  (G.isTruncResolvingFunction_const_half 0).isResolvingFunction

/-- The `{0, 1}`-indicator of any metric generator `S : Set V` is a resolving function of `G`. -/
theorem IsMetricGenerator.isResolvingFunction_indicator [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMetricGenerator S) :
    G.IsResolvingFunction (S.indicator fun _ : V ↦ (1 : ℝ)) := by
  refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [hv], fun x y hxy ↦ ?_⟩
  rw [setWeight_indicator_one]
  exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
    ((G.isMetricGenerator_iff_inter_nonempty S).mp hS hxy)

/-- The `{0, 1}`-indicator of any finite metric generator `S : Finset V` is resolving. -/
theorem IsMetricGenerator.isResolvingFunction_coe_finset [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsMetricGenerator (S : Set V)) :
    G.IsResolvingFunction ((S : Set V).indicator fun _ : V ↦ (1 : ℝ)) :=
  hS.isResolvingFunction_indicator

/-- The `{0, 1}`-indicator of any `k`-truncated metric generator `S` is `k`-truncated resolving. -/
theorem IsTruncMetricGenerator.isTruncResolvingFunction_indicator [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {S : Set V} (hS : G.IsTruncMetricGenerator k S) :
    G.IsTruncResolvingFunction k (S.indicator fun _ : V ↦ (1 : ℝ)) := by
  refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [hv], fun x y hxy ↦ ?_⟩
  rw [setWeight_indicator_one]
  exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
    ((G.isTruncMetricGenerator_iff_inter_nonempty k S).mp hS hxy)

/-- The `{0, 1}`-indicator of any finite `k`-truncated metric generator `S : Finset V` is
`k`-truncated resolving. -/
theorem IsTruncMetricGenerator.isTruncResolvingFunction_coe_finset [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {S : Finset V} (hS : G.IsTruncMetricGenerator k (S : Set V)) :
    G.IsTruncResolvingFunction k ((S : Set V).indicator fun _ : V ↦ (1 : ℝ)) :=
  hS.isTruncResolvingFunction_indicator

/-- For any twin pair `x, y` in `G` and any resolving function `g`, `1 ≤ g x + g y`. -/
theorem IsTwin.one_le_add_of_isResolvingFunction [Fintype V] {G : SimpleGraph V} {x y : V}
    (ht : G.IsTwin x y) {g : V → ℝ} (hg : G.IsResolvingFunction g) : 1 ≤ g x + g y := by
  have h1 := hg.one_le_resolvingPairSet ht.ne
  rwa [ht.resolvingPairSet_eq_pair, setWeight_pair g ht.ne] at h1

/-- For twins `x, y` in `G` and any `k`-truncated resolving function `g`, `1 ≤ g x + g y`. -/
theorem IsTwin.one_le_add_of_isTruncResolvingFunction [Fintype V] {G : SimpleGraph V} {x y : V}
    (ht : G.IsTwin x y) {k : ℕ} {g : V → ℝ} (hg : G.IsTruncResolvingFunction k g) :
    1 ≤ g x + g y := ht.one_le_add_of_isResolvingFunction hg.isResolvingFunction

/-- Graph isomorphisms preserve resolving functions under precomposition. -/
theorem Iso.isResolvingFunction_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (g : W → ℝ) :
    G.IsResolvingFunction (g ∘ f) ↔ H.IsResolvingFunction g := by
  refine and_congr ⟨fun h w ↦ by simpa using h (f.symm w), fun h v ↦ h (f v)⟩
    ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h1 := h (f.symm.injective.ne hxy)
    rwa [iso_setWeight_comp f, f.image_resolvingPairSet, f.apply_symm_apply,
      f.apply_symm_apply] at h1
  · rw [iso_setWeight_comp f, f.image_resolvingPairSet]; exact h (f.injective.ne hxy)

/-- Graph isomorphisms preserve `k`-truncated resolving functions under precomposition. -/
theorem Iso.isTruncResolvingFunction_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) (g : W → ℝ) :
    G.IsTruncResolvingFunction k (g ∘ f) ↔ H.IsTruncResolvingFunction k g := by
  refine and_congr ⟨fun h w ↦ by simpa using h (f.symm w), fun h v ↦ h (f v)⟩
    ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h1 := h (f.symm.injective.ne hxy)
    rwa [iso_setWeight_comp f, f.image_truncResolvingPairSet, f.apply_symm_apply,
      f.apply_symm_apply] at h1
  · rw [iso_setWeight_comp f, f.image_truncResolvingPairSet]; exact h (f.injective.ne hxy)

/-- The *fractional metric dimension* `G.fracMetricDim` of a finite simple graph `G`. -/
noncomputable def fracMetricDim [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ g : V → ℝ, G.IsResolvingFunction g ∧ setWeight g Set.univ = w}

theorem fracMetricDim_def [Fintype V] (G : SimpleGraph V) :
    G.fracMetricDim =
      sInf {w : ℝ | ∃ g : V → ℝ, G.IsResolvingFunction g ∧ setWeight g Set.univ = w} := by rfl

/-- The *fractional `k`-truncated metric dimension* `G.fracTruncMetricDim k` of `G`. -/
noncomputable def fracTruncMetricDim [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  sInf {w : ℝ | ∃ g : V → ℝ, G.IsTruncResolvingFunction k g ∧ setWeight g Set.univ = w}

theorem fracTruncMetricDim_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.fracTruncMetricDim k =
      sInf {w : ℝ | ∃ g : V → ℝ, G.IsTruncResolvingFunction k g ∧ setWeight g Set.univ = w} := by
  rfl

private lemma continuous_setWeight [Fintype V] (U : Set V) :
    Continuous (fun g : V → ℝ ↦ setWeight g U) := by
  classical
  have hfun : (fun g : V → ℝ ↦ setWeight g U) = fun g : V → ℝ ↦ ∑ s ∈ U.toFinset, g s := by
    ext g; exact setWeight_toFinset g U
  rw [hfun]
  induction U.toFinset using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_apply a).add ih

private lemma exists_isLeast_setWeight_univ [Fintype V] (R : V → V → Set V)
    (hpair : ∀ ⦃x y : V⦄, x ≠ y → ({x, y} : Set V) ⊆ R x y) :
    ∃ g₀ : V → ℝ,
      ((∀ v : V, g₀ v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g₀ (R x y)) ∧
      IsLeast
        {w : ℝ | ∃ g : V → ℝ,
          ((∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (R x y)) ∧
          setWeight g Set.univ = w}
        (setWeight g₀ Set.univ) := by
  let F : Set (V → ℝ) :=
    {g : V → ℝ | (∀ v : V, g v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ⦃x y : V⦄, x ≠ y → 1 ≤ setWeight g (R x y)}
  have hF_eq : F = (Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ (x : V) (y : V) (_ : x ≠ y), (fun g : V → ℝ ↦ setWeight g (R x y)) ⁻¹' Set.Ici 1 := by
    ext g; simp only [F, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]; rfl
  have hF_compact : IsCompact F := hF_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (continuous_setWeight (R x y)))
  have hF_nonempty : F.Nonempty := by
    refine ⟨fun _ : V ↦ (1 / 2 : ℝ), fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x y hxy ↦ ?_⟩
    have hle := setWeight_mono (g := fun _ : V ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (hpair hxy)
    rw [setWeight_pair _ hxy] at hle; linarith
  obtain ⟨g₀, hg₀F, hmin⟩ :=
    hF_compact.exists_isMinOn hF_nonempty (continuous_setWeight Set.univ).continuousOn
  refine ⟨g₀, hg₀F, ⟨g₀, hg₀F, rfl⟩, ?_⟩; rintro w ⟨g, hgF, rfl⟩; exact hmin hgF

/-- Compactness attainment of `SimpleGraph.fracMetricDim`. -/
theorem exists_isResolvingFunction_setWeight_univ_eq [Fintype V] (G : SimpleGraph V) :
    ∃ g : V → ℝ, G.IsResolvingFunction g ∧ setWeight g Set.univ = G.fracMetricDim := by
  obtain ⟨g₀, hg₀, hleast⟩ :=
    exists_isLeast_setWeight_univ G.resolvingPairSet fun _ _ hxy ↦ pair_subset_resolvingPairSet hxy
  exact ⟨g₀, hg₀, hleast.csInf_eq.symm⟩

/-- Compactness attainment of `SimpleGraph.fracTruncMetricDim`. -/
theorem exists_isTruncResolvingFunction_setWeight_univ_eq [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ g : V → ℝ, G.IsTruncResolvingFunction k g ∧
      setWeight g Set.univ = G.fracTruncMetricDim k := by
  obtain ⟨g₀, hg₀, hleast⟩ :=
    exists_isLeast_setWeight_univ (G.truncResolvingPairSet k)
      fun _ _ hxy ↦ pair_subset_truncResolvingPairSet hxy
  exact ⟨g₀, hg₀, hleast.csInf_eq.symm⟩

/-- Any resolving function `g` yields `G.fracMetricDim ≤ setWeight g Set.univ`. -/
theorem fracMetricDim_le_of_isResolvingFunction [Fintype V] {G : SimpleGraph V} {g : V → ℝ}
    (hg : G.IsResolvingFunction g) : G.fracMetricDim ≤ setWeight g Set.univ := by
  obtain ⟨_, hleast⟩ := (exists_isLeast_setWeight_univ G.resolvingPairSet
    fun _ _ hxy ↦ pair_subset_resolvingPairSet hxy).choose_spec
  exact csInf_le hleast.bddBelow ⟨g, hg, rfl⟩

/-- Lower-bound principle for `G.fracMetricDim`. -/
theorem le_fracMetricDim_of_forall [Fintype V] {G : SimpleGraph V} {c : ℝ}
    (h : ∀ g : V → ℝ, G.IsResolvingFunction g → c ≤ setWeight g Set.univ) :
    c ≤ G.fracMetricDim := by
  obtain ⟨g, hg, hEq⟩ := G.exists_isResolvingFunction_setWeight_univ_eq; exact hEq ▸ h g hg

/-- Any `k`-truncated resolving function `g` yields `fracTruncMetricDim k ≤ setWeight g univ`. -/
theorem fracTruncMetricDim_le_of_isTruncResolvingFunction [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : V → ℝ} (hg : G.IsTruncResolvingFunction k g) :
    G.fracTruncMetricDim k ≤ setWeight g Set.univ := by
  obtain ⟨_, hleast⟩ := (exists_isLeast_setWeight_univ (G.truncResolvingPairSet k)
    fun _ _ hxy ↦ pair_subset_truncResolvingPairSet hxy).choose_spec
  exact csInf_le hleast.bddBelow ⟨g, hg, rfl⟩

/-- Lower-bound principle for `G.fracTruncMetricDim k`. -/
theorem le_fracTruncMetricDim_of_forall [Fintype V] {G : SimpleGraph V} {k : ℕ} {c : ℝ}
    (h : ∀ g : V → ℝ, G.IsTruncResolvingFunction k g → c ≤ setWeight g Set.univ) :
    c ≤ G.fracTruncMetricDim k := by
  obtain ⟨g, hg, hEq⟩ := G.exists_isTruncResolvingFunction_setWeight_univ_eq k
  exact hEq ▸ h g hg

/-- Nonnegativity of `SimpleGraph.fracMetricDim`. -/
theorem fracMetricDim_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.fracMetricDim :=
  le_fracMetricDim_of_forall fun _ hg ↦ setWeight_nonneg fun v _ ↦ hg.nonneg v

/-- Nonnegativity of `SimpleGraph.fracTruncMetricDim`. -/
theorem fracTruncMetricDim_nonneg [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.fracTruncMetricDim k :=
  le_fracTruncMetricDim_of_forall fun _ hg ↦ setWeight_nonneg fun v _ ↦ hg.nonneg v

/-- On a graph with at most one vertex, `G.fracMetricDim = 0`. -/
theorem fracMetricDim_eq_zero_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.fracMetricDim = 0 := by
  refine le_antisymm ?_ G.fracMetricDim_nonneg
  have h0 : G.IsResolvingFunction (fun _ : V ↦ (0 : ℝ)) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
  simpa using fracMetricDim_le_of_isResolvingFunction h0

/-- On a graph with at most one vertex, `G.fracTruncMetricDim k = 0`. -/
theorem fracTruncMetricDim_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (k : ℕ) : G.fracTruncMetricDim k = 0 := by
  refine le_antisymm ?_ (G.fracTruncMetricDim_nonneg k)
  have h0 : G.IsTruncResolvingFunction k (fun _ : V ↦ (0 : ℝ)) :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
  simpa using fracTruncMetricDim_le_of_isTruncResolvingFunction h0

/-- Every finite nontrivial graph satisfies `1 ≤ G.fracMetricDim`. -/
theorem one_le_fracMetricDim [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.fracMetricDim := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact le_fracMetricDim_of_forall fun g hg ↦
    (hg.one_le_resolvingPairSet hxy).trans (setWeight_mono hg.nonneg (Set.subset_univ _))

/-- On any finite graph, `G.fracMetricDim ≤ G.fracTruncMetricDim k`. -/
theorem fracMetricDim_le_fracTruncMetricDim [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.fracMetricDim ≤ G.fracTruncMetricDim k := by
  obtain ⟨g, hg, hEq⟩ := G.exists_isTruncResolvingFunction_setWeight_univ_eq k
  exact (fracMetricDim_le_of_isResolvingFunction hg.isResolvingFunction).trans_eq hEq

/-- Every finite nontrivial graph satisfies `1 ≤ G.fracTruncMetricDim k`. -/
theorem one_le_fracTruncMetricDim [Fintype V] [Nontrivial V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.fracTruncMetricDim k :=
  G.one_le_fracMetricDim.trans (G.fracMetricDim_le_fracTruncMetricDim k)

/-- Universal upper bound `G.fracTruncMetricDim k ≤ Fintype.card V / 2`. -/
theorem fracTruncMetricDim_le_card_div_two [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.fracTruncMetricDim k ≤ (Fintype.card V : ℝ) / 2 := by
  have hle := fracTruncMetricDim_le_of_isTruncResolvingFunction
    (G.isTruncResolvingFunction_const_half k)
  rw [setWeight_const, Set.ncard_univ, Nat.card_eq_fintype_card] at hle; linarith

/-- Universal upper bound `G.fracMetricDim ≤ Fintype.card V / 2`. -/
theorem fracMetricDim_le_card_div_two [Fintype V] (G : SimpleGraph V) :
    G.fracMetricDim ≤ (Fintype.card V : ℝ) / 2 :=
  (G.fracMetricDim_le_fracTruncMetricDim 0).trans (G.fracTruncMetricDim_le_card_div_two 0)

/-- On any finite graph, `G.fracMetricDim ≤ G.metricDim`. -/
theorem fracMetricDim_le_metricDim [Fintype V] (G : SimpleGraph V) :
    G.fracMetricDim ≤ (G.metricDim : ℝ) := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  have hle := fracMetricDim_le_of_isResolvingFunction hS.isResolvingFunction_coe_finset
  rwa [setWeight_indicator_one, Set.inter_univ, Set.ncard_coe_finset, hcard] at hle

/-- On any finite graph, `G.fracTruncMetricDim k ≤ G.truncMetricDim k`. -/
theorem fracTruncMetricDim_le_truncMetricDim [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.fracTruncMetricDim k ≤ (G.truncMetricDim k : ℝ) := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_truncMetricDim k
  have hle := fracTruncMetricDim_le_of_isTruncResolvingFunction
    hS.isTruncResolvingFunction_coe_finset
  rwa [setWeight_indicator_one, Set.inter_univ, Set.ncard_coe_finset, hcard] at hle

/-- Antitonicity of `G.fracTruncMetricDim k` in `k` (`k' ≤ k`). -/
theorem fracTruncMetricDim_anti [Fintype V] {G : SimpleGraph V} {k k' : ℕ} (h : k' ≤ k) :
    G.fracTruncMetricDim k ≤ G.fracTruncMetricDim k' := by
  obtain ⟨g, hg, hEq⟩ := G.exists_isTruncResolvingFunction_setWeight_univ_eq k'
  exact (fracTruncMetricDim_le_of_isTruncResolvingFunction (hg.of_le h)).trans_eq hEq

/-- When `G.ediam ≤ k + 1`, `G.fracTruncMetricDim k = G.fracMetricDim`. -/
theorem fracTruncMetricDim_eq_fracMetricDim_of_ediam_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hd : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) : G.fracTruncMetricDim k = G.fracMetricDim := by
  simp only [fracTruncMetricDim_def, fracMetricDim_def,
    isTruncResolvingFunction_iff_of_ediam_le hd]

/-- On a connected finite graph with `G.diam ≤ k + 1`, `fracTruncMetricDim` stabilizes. -/
theorem Connected.fracTruncMetricDim_eq_fracMetricDim_of_diam_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hd : G.diam ≤ k + 1) :
    G.fracTruncMetricDim k = G.fracMetricDim :=
  fracTruncMetricDim_eq_fracMetricDim_of_ediam_le (ediam_le_of_connected_of_diam_le hG hd)

/-- Graph isomorphisms preserve `SimpleGraph.fracMetricDim`. -/
theorem Iso.fracMetricDim_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.fracMetricDim = H.fracMetricDim := by
  refine congrArg sInf (Set.ext fun w ↦ ⟨?_, ?_⟩)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g ∘ f.symm, (f.symm.isResolvingFunction_comp_iff g).mpr hg,
      iso_setWeight_comp_univ f.symm g⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h ∘ f, (f.isResolvingFunction_comp_iff h).mpr hh, iso_setWeight_comp_univ f h⟩

/-- Graph isomorphisms preserve `SimpleGraph.fracTruncMetricDim`. -/
theorem Iso.fracTruncMetricDim_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : ℕ) : G.fracTruncMetricDim k = H.fracTruncMetricDim k := by
  refine congrArg sInf (Set.ext fun w ↦ ⟨?_, ?_⟩)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g ∘ f.symm, (f.symm.isTruncResolvingFunction_comp_iff k g).mpr hg,
      iso_setWeight_comp_univ f.symm g⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h ∘ f, (f.isTruncResolvingFunction_comp_iff k h).mpr hh, iso_setWeight_comp_univ f h⟩

end FractionalMetricDimension

/-! ### 5. Exact benchmarks and separation witnesses on $K_3$ -/

section Witnesses

private lemma isTwin_top_of_ne {V : Type*} {x y : V} (hxy : x ≠ y) :
    (⊤ : SimpleGraph V).IsTwin x y := by
  refine Or.inr ((isTrueTwin_def ⊤ x y).mpr ⟨hxy, ?_⟩); ext z; simp

/-- Exact fractional metric dimension of `K₃`: `(⊤ : SimpleGraph (Fin 3)).fracMetricDim = 3 / 2`. -/
theorem fracMetricDim_top_fin_three : (⊤ : SimpleGraph (Fin 3)).fracMetricDim = 3 / 2 := by
  refine le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 3)).fracMetricDim_le_card_div_two)
    (le_fracMetricDim_of_forall fun g hg ↦ ?_)
  have h01 := (isTwin_top_of_ne (by decide : (0 : Fin 3) ≠ 1)).one_le_add_of_isResolvingFunction hg
  have h12 := (isTwin_top_of_ne (by decide : (1 : Fin 3) ≠ 2)).one_le_add_of_isResolvingFunction hg
  have h02 := (isTwin_top_of_ne (by decide : (0 : Fin 3) ≠ 2)).one_le_add_of_isResolvingFunction hg
  rw [setWeight_univ, Fin.sum_univ_three]; linarith

/-- Exact fractional `k`-truncated metric dimension of `K₃`. -/
theorem fracTruncMetricDim_top_fin_three (k : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).fracTruncMetricDim k = 3 / 2 :=
  le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 3)).fracTruncMetricDim_le_card_div_two k)
    (fracMetricDim_top_fin_three ▸ (⊤ : SimpleGraph (Fin 3)).fracMetricDim_le_fracTruncMetricDim k)

/-- Exact metric dimension of `K₃`: `(⊤ : SimpleGraph (Fin 3)).metricDim = 2`. -/
theorem metricDim_top_fin_three : (⊤ : SimpleGraph (Fin 3)).metricDim = 2 := by
  have hlt : (3 / 2 : ℝ) ≤ ((⊤ : SimpleGraph (Fin 3)).metricDim : ℝ) :=
    fracMetricDim_top_fin_three ▸ (⊤ : SimpleGraph (Fin 3)).fracMetricDim_le_metricDim
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 3)).metricDim := by
    by_contra h
    have hle1 : (⊤ : SimpleGraph (Fin 3)).metricDim ≤ 1 := by omega
    have hleR : ((⊤ : SimpleGraph (Fin 3)).metricDim : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  have hle : (⊤ : SimpleGraph (Fin 3)).metricDim ≤ 2 := by
    have h1 := (⊤ : SimpleGraph (Fin 3)).metricDim_le_truncMetricDim 0
    have h2 := (⊤ : SimpleGraph (Fin 3)).truncMetricDim_le_card_sub_one 0
    simp only [Fintype.card_fin] at h2; omega
  omega

/-- Exact `k`-truncated metric dimension of `K₃`: `truncMetricDim k = 2`. -/
theorem truncMetricDim_top_fin_three (k : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).truncMetricDim k = 2 := by
  have h1 : 2 ≤ (⊤ : SimpleGraph (Fin 3)).truncMetricDim k :=
    metricDim_top_fin_three ▸ (⊤ : SimpleGraph (Fin 3)).metricDim_le_truncMetricDim k
  have h2 : (⊤ : SimpleGraph (Fin 3)).truncMetricDim k ≤ 2 := by
    simpa using (⊤ : SimpleGraph (Fin 3)).truncMetricDim_le_card_sub_one k
  omega

/-- Strict separation `fracMetricDim < metricDim` on `K₃`. -/
theorem fracMetricDim_lt_metricDim_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).fracMetricDim < ((⊤ : SimpleGraph (Fin 3)).metricDim : ℝ) := by
  rw [fracMetricDim_top_fin_three, metricDim_top_fin_three]; norm_num

/-- Negative witness: the constant weight `1 / 3` is not a resolving function of `K₃`. -/
theorem not_isResolvingFunction_top_fin_three_const_third :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsResolvingFunction (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  intro hg
  have h01 := (isTwin_top_of_ne (by decide : (0 : Fin 3) ≠ 1)).one_le_add_of_isResolvingFunction hg
  norm_num at h01

/-- Negative witness: `fun _ ↦ 1 / 3` is not a `k`-truncated resolving function of `K₃`. -/
theorem not_isTruncResolvingFunction_top_fin_three_const_third (k : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTruncResolvingFunction k (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
  fun hg ↦ not_isResolvingFunction_top_fin_three_const_third hg.isResolvingFunction

end Witnesses

end SimpleGraph
