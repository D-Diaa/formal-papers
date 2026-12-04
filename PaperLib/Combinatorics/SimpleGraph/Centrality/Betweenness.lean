module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Shortest-Path Counting and Betweenness Centrality

This module formalizes geodesic counting (`SimpleGraph.shortestPathCount`,
`SimpleGraph.shortestPathThroughCount`), the geodesic splitting factorization law
(`SimpleGraph.shortestPathThroughCount_eq_mul`), and Freeman betweenness centrality
(`SimpleGraph.betweennessCentrality`) on finite simple graphs.

## Main declarations

* `SimpleGraph.shortestPathCount`, `SimpleGraph.shortestPathCount_def`,
  `SimpleGraph.shortestPathCount_apply`, `SimpleGraph.shortestPathCount_pos_iff`,
  `SimpleGraph.shortestPathCount_bot`, `SimpleGraph.shortestPathCount_top`.
* `SimpleGraph.shortestPathThroughCount`, `SimpleGraph.shortestPathThroughCount_def`,
  `SimpleGraph.shortestPathThroughCount_apply`, `SimpleGraph.shortestPathThroughCount_le`,
  `SimpleGraph.shortestPathThroughCount_eq_mul`,
  `SimpleGraph.shortestPathThroughCount_eq_zero_of_not_geodesic`,
  `SimpleGraph.shortestPathThroughCount_bot`, `SimpleGraph.shortestPathThroughCount_top`.
* `SimpleGraph.betweennessCentrality`, `SimpleGraph.betweennessCentrality_def`,
  `SimpleGraph.betweennessCentrality_apply`, `SimpleGraph.betweennessCentrality_bot`,
  `SimpleGraph.betweennessCentrality_top`, `SimpleGraph.betweennessCentrality_nonneg`.

## References

* L. C. Freeman, *A set of measures of centrality based on betweenness*, Sociometry 40 (1977),
  35–41.
* L. C. Freeman, *Centrality in social networks: Conceptual clarification*, Social Networks 1
  (1978), 215–239.

This formalization relies only on standard Lean axioms.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

section BetweennessCentrality

/-- Number of shortest walks (equivalently shortest simple paths) between `y` and `z` in `G`
(`0` when `y` and `z` lie in distinct connected components). -/
noncomputable def shortestPathCount (G : SimpleGraph V) (y z : V) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
    (G.finsetWalkLength (G.dist y z) y z).card 0

/-- Definitional expansion of `SimpleGraph.shortestPathCount`. -/
theorem shortestPathCount_def (G : SimpleGraph V) (y z : V) :
    G.shortestPathCount y z =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
        (G.finsetWalkLength (G.dist y z) y z).card 0 := by rfl

/-- Evaluation of `SimpleGraph.shortestPathCount` under arbitrary `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem shortestPathCount_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y z : V) :
    G.shortestPathCount y z = (G.finsetWalkLength (G.dist y z) y z).card := by
  classical
  rw [shortestPathCount_def]
  by_cases h : G.Reachable y z
  · simp only [h, ↓reduceIte]
    convert rfl
  · simp only [h, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w _
    exact h w.reachable

/-- `G.shortestPathCount y z` is strictly positive if and only if `G.Reachable y z`. -/
theorem shortestPathCount_pos_iff (G : SimpleGraph V) (y z : V) :
    0 < G.shortestPathCount y z ↔ G.Reachable y z := by
  classical
  rw [shortestPathCount_apply]
  constructor
  · intro hpos
    obtain ⟨p, _⟩ := Finset.card_pos.mp hpos
    exact p.reachable
  · intro hr
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact Finset.card_pos.mpr ⟨p, mem_finsetWalkLength_iff.mpr hp⟩

/-- Shortest-path count on the empty graph `⊥` is `1` when `y = z` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathCount_bot [DecidableEq V] (y z : V) :
    (⊥ : SimpleGraph V).shortestPathCount y z = if y = z then 1 else 0 := by
  classical
  rw [shortestPathCount_apply]
  split_ifs with h
  · subst h
    have hcard : (⊥ : SimpleGraph V).finsetWalkLength ((⊥ : SimpleGraph V).dist y y) y y =
        {Walk.nil} := by
      ext w
      simp [mem_finsetWalkLength_iff, Walk.length_eq_zero_iff]
    rw [hcard, Finset.card_singleton]
  · have hbot : (⊥ : SimpleGraph V).finsetWalkLength ((⊥ : SimpleGraph V).dist y z) y z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w _
      exact h (reachable_bot.mp w.reachable)
    rw [hbot, Finset.card_empty]

/-- Shortest-path count on the complete graph `⊤` is identically `1`. -/
@[simp, grind =]
theorem shortestPathCount_top (y z : V) :
    (⊤ : SimpleGraph V).shortestPathCount y z = 1 := by
  classical
  rw [shortestPathCount_apply]
  by_cases h : y = z
  · subst h
    have hcard : (⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y y) y y =
        {Walk.nil} := by
      ext w
      simp [mem_finsetWalkLength_iff, Walk.length_eq_zero_iff]
    rw [hcard, Finset.card_singleton]
  · have hadj : (⊤ : SimpleGraph V).Adj y z := (top_adj y z).mpr h
    have hcard : (⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y z) y z =
        {hadj.toWalk} := by
      ext w
      rw [mem_finsetWalkLength_iff, Finset.mem_singleton, dist_top_of_ne h]
      constructor
      · intro hlen
        cases w with
        | nil => exact absurd rfl h
        | @cons u v w' huv hw' =>
          cases hw' with
          | nil => rfl
          | cons _ _ => simp [Walk.length_cons] at hlen
      · rintro rfl
        simp
    rw [hcard, Finset.card_singleton]

/-- Number of shortest paths between `y` and `z` whose vertex support contains `i`. -/
noncomputable def shortestPathThroughCount (G : SimpleGraph V) (y z i : V) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
    ((@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
      (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card)
    0

/-- Definitional expansion of `SimpleGraph.shortestPathThroughCount`. -/
theorem shortestPathThroughCount_def (G : SimpleGraph V) (y z i : V) :
    G.shortestPathThroughCount y z i =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
        ((@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
          (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card)
        0 := by rfl

/-- Evaluation of `SimpleGraph.shortestPathThroughCount` under arbitrary `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem shortestPathThroughCount_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y z i : V) :
    G.shortestPathThroughCount y z i =
      ((G.finsetWalkLength (G.dist y z) y z).filter (fun w ↦ i ∈ w.support)).card := by
  classical
  rw [shortestPathThroughCount_def]
  by_cases h : G.Reachable y z
  · simp only [h, ↓reduceIte]
    convert rfl
  · simp only [h, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w _
    exact h w.reachable

/-- `G.shortestPathThroughCount y z i` never exceeds `G.shortestPathCount y z`. -/
theorem shortestPathThroughCount_le (G : SimpleGraph V) (y z i : V) :
    G.shortestPathThroughCount y z i ≤ G.shortestPathCount y z := by
  classical
  rw [shortestPathThroughCount_apply, shortestPathCount_apply]
  exact Finset.card_filter_le _ _

/-- **Shortest-path splitting product identity**: when `i` lies on a geodesic between `y` and `z`
(`G.Reachable y i`, `G.Reachable i z`, and `G.dist y i + G.dist i z = G.dist y z`), concatenating
shortest walks at `i` gives a bijection showing
`G.shortestPathThroughCount y z i = G.shortestPathCount y i * G.shortestPathCount i z`. -/
theorem shortestPathThroughCount_eq_mul {G : SimpleGraph V} {y z i : V}
    (hyi : G.Reachable y i) (hiz : G.Reachable i z)
    (hdist : G.dist y i + G.dist i z = G.dist y z) :
    G.shortestPathThroughCount y z i = G.shortestPathCount y i * G.shortestPathCount i z := by
  classical
  have hyz : G.Reachable y z := hyi.trans hiz
  rw [shortestPathThroughCount_def, shortestPathCount_def, shortestPathCount_def]
  simp only [hyz, hyi, hiz, ↓reduceIte]
  have hlhs : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
        (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card) =
      ((G.finsetWalkLength (G.dist y z) y z).filter (fun w ↦ i ∈ w.support)).card := by
    convert rfl
  have hrhs1 : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (G.finsetWalkLength (G.dist y i) y i).card) =
      (G.finsetWalkLength (G.dist y i) y i).card := by convert rfl
  have hrhs2 : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (G.finsetWalkLength (G.dist i z) i z).card) =
      (G.finsetWalkLength (G.dist i z) i z).card := by convert rfl
  rw [hlhs, hrhs1, hrhs2, ← Finset.card_product]
  refine Finset.card_bij
    (fun w hw ↦ (w.takeUntil i (Finset.mem_filter.mp hw).2,
      w.dropUntil i (Finset.mem_filter.mp hw).2))
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hw_len, hi⟩ := Finset.mem_filter.mp hw
    have hsum : (w.takeUntil i hi).length + (w.dropUntil i hi).length = G.dist y z := by
      rw [← Walk.length_append, w.take_spec hi, mem_finsetWalkLength_iff.mp hw_len]
    have hle₁ := dist_le (w.takeUntil i hi)
    have hle₂ := dist_le (w.dropUntil i hi)
    exact Finset.mem_product.mpr
      ⟨mem_finsetWalkLength_iff.mpr (show (w.takeUntil i hi).length = _ by omega),
        mem_finsetWalkLength_iff.mpr (show (w.dropUntil i hi).length = _ by omega)⟩
  · have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp only at h₁ h₂
    rw [← w₁.take_spec (Finset.mem_filter.mp hw₁).2,
      ← w₂.take_spec (Finset.mem_filter.mp hw₂).2, h₁, h₂]
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have hl₁ := mem_finsetWalkLength_iff.mp hp₁
    have hl₂ := mem_finsetWalkLength_iff.mp hp₂
    let w := p.1.append p.2
    have hw_len : w.length = G.dist y z := by rw [Walk.length_append, hl₁, hl₂, hdist]
    have hi : i ∈ w.support := (p.1.mem_support_append_iff p.2).mpr (Or.inl p.1.end_mem_support)
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hw_len, hi⟩, ?_⟩
    have hsupp := congrArg Walk.support (w.take_spec hi)
    rw [Walk.support_append, Walk.support_append] at hsupp
    have hle₁ := dist_le (w.takeUntil i hi)
    have hle₂ := dist_le (w.dropUntil i hi)
    have hsum : (w.takeUntil i hi).length + (w.dropUntil i hi).length = G.dist y z := by
      rw [← Walk.length_append, w.take_spec hi, hw_len]
    obtain ⟨hs₁, hs₂⟩ :=
      List.append_inj hsupp (by rw [Walk.length_support, Walk.length_support]; omega)
    refine Prod.ext (Walk.ext_support hs₁) (Walk.ext_support ?_)
    rw [← (w.dropUntil i hi).cons_tail_support, ← p.2.cons_tail_support, hs₂]

/-- When `i` does not lie on any geodesic between `y` and `z`,
`G.shortestPathThroughCount y z i = 0`. -/
theorem shortestPathThroughCount_eq_zero_of_not_geodesic {G : SimpleGraph V} {y z i : V}
    (h : ¬ (G.Reachable y i ∧ G.Reachable i z ∧ G.dist y i + G.dist i z = G.dist y z)) :
    G.shortestPathThroughCount y z i = 0 := by
  classical
  rw [shortestPathThroughCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hi
  let w₁ := w.takeUntil i hi
  let w₂ := w.dropUntil i hi
  have hsum : w₁.length + w₂.length = G.dist y z := by
    rw [← Walk.length_append, w.take_spec hi, mem_finsetWalkLength_iff.mp hw]
  have hle₁ := dist_le w₁
  have hle₂ := dist_le w₂
  have htri := w₁.reachable.dist_triangle_left z
  exact h ⟨w₁.reachable, w₂.reachable, by omega⟩

/-- Shortest-path traversal count on `⊥` is `1` when `y = z ∧ i = y` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathThroughCount_bot [DecidableEq V] (y z i : V) :
    (⊥ : SimpleGraph V).shortestPathThroughCount y z i = if y = z ∧ i = y then 1 else 0 := by
  classical
  rw [shortestPathThroughCount_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hflt : ((⊥ : SimpleGraph V).finsetWalkLength ((⊥ : SimpleGraph V).dist i i) i i).filter
        (fun w ↦ i ∈ w.support) = {Walk.nil} := by
      ext w
      simp [mem_finsetWalkLength_iff, Walk.length_eq_zero_iff]
    rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hi
    have hyz : y = z := reachable_bot.mp w.reachable
    subst hyz
    rw [dist_self, mem_finsetWalkLength_iff] at hw
    cases w with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hi
      exact h ⟨rfl, hi⟩
    | cons _ _ => simp [Walk.length_cons] at hw

/-- Shortest-path traversal count on `⊤` is `1` when `i = y ∨ i = z` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathThroughCount_top [DecidableEq V] (y z i : V) :
    (⊤ : SimpleGraph V).shortestPathThroughCount y z i = if i = y ∨ i = z then 1 else 0 := by
  classical
  rw [shortestPathThroughCount_apply]
  split_ifs with h
  · by_cases hyz : y = z
    · subst hyz
      have hflt : ((⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y y) y y).filter
          (fun w ↦ i ∈ w.support) = {Walk.nil} := by
        ext w
        simp only [Finset.mem_filter, mem_finsetWalkLength_iff, dist_self,
          Walk.length_eq_zero_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hw, _⟩ ↦ Walk.eq_nil_iff_nil.mpr hw, fun hw ↦ ?_⟩
        subst hw
        rcases h with rfl | rfl <;> simp
      rw [hflt, Finset.card_singleton]
    · have hadj : (⊤ : SimpleGraph V).Adj y z := (top_adj y z).mpr hyz
      have hflt : ((⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y z) y z).filter
          (fun w ↦ i ∈ w.support) = {hadj.toWalk} := by
        ext w
        rw [Finset.mem_filter, mem_finsetWalkLength_iff, dist_top_of_ne hyz, Finset.mem_singleton]
        constructor
        · rintro ⟨hlen, _⟩
          cases w with
          | nil => exact absurd rfl hyz
          | @cons u v w' huv hw' =>
            cases hw' with
            | nil => rfl
            | cons _ _ => simp [Walk.length_cons] at hlen
        · rintro rfl
          refine ⟨by simp, ?_⟩
          rcases h with rfl | rfl <;> simp
      rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hi
    by_cases hyz : y = z
    · subst hyz
      rw [dist_self, mem_finsetWalkLength_iff] at hw
      cases w with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hi
        exact h (Or.inl hi)
      | cons _ _ => simp [Walk.length_cons] at hw
    · rw [mem_finsetWalkLength_iff, dist_top_of_ne hyz] at hw
      cases w with
      | nil => exact absurd rfl hyz
      | @cons u v w' huv hw' =>
        cases hw' with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          exact h hi
        | cons _ _ => simp [Walk.length_cons] at hw

/-- **Betweenness centrality** (Freeman 1977, 1978): sum over ordered pairs `(y, z)` of distinct
vertices distinct from `i` of the fraction of shortest `(y, z)`-paths passing through `i`. -/
noncomputable def betweennessCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ y : V, ∑ z : V,
    @ite ℝ (y ≠ i ∧ z ≠ i ∧ y ≠ z) (Classical.propDecidable _)
      ((G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ))
      0

/-- Definitional expansion of `SimpleGraph.betweennessCentrality`. -/
theorem betweennessCentrality_def (G : SimpleGraph V) (i : V) :
    G.betweennessCentrality i =
      ∑ y : V, ∑ z : V,
        @ite ℝ (y ≠ i ∧ z ≠ i ∧ y ≠ z) (Classical.propDecidable _)
          ((G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ))
          0 := by rfl

/-- Evaluation of `SimpleGraph.betweennessCentrality` under any `[DecidableEq V]` instance. -/
theorem betweennessCentrality_apply [DecidableEq V] (G : SimpleGraph V) (i : V) :
    G.betweennessCentrality i =
      ∑ y : V, ∑ z : V,
        if y ≠ i ∧ z ≠ i ∧ y ≠ z then
          (G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ)
        else 0 := by
  rw [betweennessCentrality_def]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : y ≠ i ∧ z ≠ i ∧ y ≠ z
  · simp [h]
  · simp [h]

/-- Betweenness centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem betweennessCentrality_bot (i : V) : (⊥ : SimpleGraph V).betweennessCentrality i = 0 := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with h
  · simp [h.2.2]
  · rfl

/-- Betweenness centrality on `⊤` is `0` (all distinct pairs are directly adjacent). -/
@[simp, grind =]
theorem betweennessCentrality_top (i : V) : (⊤ : SimpleGraph V).betweennessCentrality i = 0 := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with h
  · simp [h.1.symm, h.2.1.symm]
  · rfl

/-- Betweenness centrality is nonnegative on every finite simple graph. -/
theorem betweennessCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.betweennessCentrality i := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

end BetweennessCentrality

end SimpleGraph

end
