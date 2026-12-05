module

public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Box-Simplex Weight Uncertainty and Robust Weighted-Sum Scalarization

This module develops box-constrained simplex weight uncertainty sets, empirical order-statistic
nonemptiness via pigeonhole counting, and minimax robust weighted-sum (McRow) scalarization over
a decision space `U`, feasible set `S : Set U`, finite criterion index type `ι`, and objective map
`J : U → ι → ℝ`:

- **Box-constrained simplex weight uncertainty (`boxUncertaintySet`)**: equivalence with
  `BoxProjection.boxSimplexSet` via effective lower bounds `fun i ↦ max 0 (l i)`, explicit
  interpolation witness `boxUncertaintyWitness`, nonemptiness characterization, convexity,
  compactness, closedness, finite polyhedral representation via `TauCeti.polyhedron`, extreme-point
  finiteness via `TauCeti.mem_extremePoints_polyhedron_iff`, and exact Krein–Milman convex-hull
  recovery `convexHull ℝ (Set.extremePoints ℝ (boxUncertaintySet l u)) = boxUncertaintySet l u`.
- **Empirical counting and order-statistic nonemptiness**: pigeonhole bounds showing that whenever
  fewer than `K` samples violate lower (resp. upper) coordinate bounds across all criteria, the
  lower-bound sum is at most `1` (resp. upper-bound sum is at least `1`); order-statistic
  nonemptiness using `TauCeti.orderStatistic` under `∑ i, (lo i : ℕ) < K` and
  `∑ i, (K - 1 - (hi i : ℕ)) < K`; and a sharp `Fin 3` (`K = 3`) counterexample at equality.
- **Robust weighted-sum scalarization (`worstWeightedObj`)**: guarded supremum API, compactness
  attainment, convex-hull vertex reduction and finite vertex attainment, exact epigraph
  reformulation (`robustEpigraph`), and Pareto / weak Pareto efficiency of robust minimizers.
- **Bi-objective interval reduction, break-even switching, and performance metrics**: reduction of
  `worstWeightedObj` on `weightInterval L U` to the maximum of the two endpoints, exact break-even
  switching threshold `Δc / (Δw + Δc) ∈ (0, 1)`, sample-mean linearity of `weightedObj`, and
  guarded nonnegativity of relative mean loss and worst-case gain.
- **Separating witnesses and non-lower-convex-hull selection**: positive and negative witnesses for
  `boxUncertaintySet` and `robustEpigraph` on `Fin 2 → ℝ`, sharpness of the pigeonhole bound at
  `Fin 3`, and an explicit three-point set `{![0, 1], ![1, 0], ![3 / 5, 3 / 5]}` whose midpoint
  minimizes no fixed nonnegative nonzero weighted sum yet is the unique McRow minimizer over the
  full simplex `weightInterval 0 1`.

## Main declarations

- `Multiobjective.boxUncertaintySet`, `Multiobjective.boxUncertaintyWitness`,
  `Multiobjective.boxUncertaintySet_nonempty_iff`, `Multiobjective.convex_boxUncertaintySet`,
  `Multiobjective.isCompact_boxUncertaintySet`, `Multiobjective.boxUncertaintySet_eq_polyhedron`,
  `Multiobjective.finite_extremePoints_boxUncertaintySet`,
  `Multiobjective.convexHull_extremePoints_boxUncertaintySet`.
- `Multiobjective.sum_lower_le_one_of_card_lt`, `Multiobjective.one_le_sum_upper_of_card_lt`,
  `Multiobjective.exists_mem_boxUncertaintySet_of_card_lt`,
  `Multiobjective.boxUncertaintySet_nonempty_of_orderStatistic`,
  `Multiobjective.boxUncertaintySet_nonempty_of_orderStatistic_uniform`.
- `Multiobjective.worstWeightedObj`, `Multiobjective.robustEpigraph`,
  `Multiobjective.worstWeightedObj_eq_of_convexHull_eq`,
  `Multiobjective.exists_mem_vertex_eq_worstWeightedObj`,
  `Multiobjective.exists_extremePoint_eq_worstWeightedObj_boxUncertaintySet`,
  `Multiobjective.isMinOn_worstWeightedObj_iff_epigraph`,
  `Multiobjective.isWeaklyEfficient_of_isMinOn_worstWeightedObj`,
  `Multiobjective.isEfficient_of_unique_isMinOn_worstWeightedObj`.
- `Multiobjective.weightInterval`, `Multiobjective.worstWeightedObj_weightInterval`,
  `Multiobjective.breakEven_mem_Ioo`, `Multiobjective.breakEven_lt_iff`,
  `Multiobjective.mean_weightedObj_eq_weightedObj_mean`,
  `Multiobjective.mean_weightedObj_relativeLoss_nonneg`,
  `Multiobjective.worstWeightedObj_gain_nonneg`.
- `Multiobjective.orderStatistic_sharpness_sum_eq`,
  `Multiobjective.not_isMinOn_weightedObj_nonConvexHullSet_mid`,
  `Multiobjective.isUniqueMinOn_worstWeightedObj_nonConvexHullSet_mid`.
-/

@[expose] public section

open Finset Set

namespace Multiobjective

/-! ### Box-constrained simplex weight uncertainty sets -/

section BoxUncertaintyBound

variable {ι : Type*}

/-- Right-hand side bounds for the `TauCeti.polyhedron` representation of
`boxUncertaintySet l u`. -/
def boxUncertaintyBound (l u : ι → ℝ) : ι ⊕ ι ⊕ Bool → ℝ
  | Sum.inl i => max 0 (l i)
  | Sum.inr (Sum.inl i) => -u i
  | Sum.inr (Sum.inr false) => 1
  | Sum.inr (Sum.inr true) => -1

@[simp, grind =] theorem boxUncertaintyBound_inl (l u : ι → ℝ) (i : ι) :
    boxUncertaintyBound l u (Sum.inl i) = max 0 (l i) := rfl

@[simp, grind =] theorem boxUncertaintyBound_inr_inl (l u : ι → ℝ) (i : ι) :
    boxUncertaintyBound l u (Sum.inr (Sum.inl i)) = -u i := rfl

@[simp, grind =] theorem boxUncertaintyBound_inr_inr_false (l u : ι → ℝ) :
    boxUncertaintyBound l u (Sum.inr (Sum.inr false)) = 1 := rfl

@[simp, grind =] theorem boxUncertaintyBound_inr_inr_true (l u : ι → ℝ) :
    boxUncertaintyBound l u (Sum.inr (Sum.inr true)) = -1 := rfl

end BoxUncertaintyBound

section BoxUncertainty

variable {ι : Type*} [Fintype ι]

/-- Box-constrained simplex weight uncertainty set
`{w : ι → ℝ | (∀ i, 0 ≤ w i ∧ l i ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = 1}`. -/
def boxUncertaintySet (l u : ι → ℝ) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i ∧ l i ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = 1}

theorem boxUncertaintySet_def (l u : ι → ℝ) :
    boxUncertaintySet l u = {w | (∀ i, 0 ≤ w i ∧ l i ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = 1} := rfl

@[simp, grind =] theorem mem_boxUncertaintySet_iff {l u w : ι → ℝ} :
    w ∈ boxUncertaintySet l u ↔ (∀ i, 0 ≤ w i ∧ l i ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Effective lower-bound characterization of `boxUncertaintySet` using `max 0 (l i)`. -/
theorem mem_boxUncertaintySet_iff_max {l u w : ι → ℝ} :
    w ∈ boxUncertaintySet l u ↔ (∀ i, max 0 (l i) ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = 1 := by
  simp only [mem_boxUncertaintySet_iff, max_le_iff, and_assoc]

/-- Every weight vector in `boxUncertaintySet l u` has nonnegative coordinates. -/
theorem boxUncertaintySet_nonneg {l u w : ι → ℝ} (hw : w ∈ boxUncertaintySet l u) (i : ι) :
    0 ≤ w i := ((mem_boxUncertaintySet_iff.mp hw).1 i).1

/-- Every weight vector in `boxUncertaintySet l u` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_boxUncertaintySet {l u w : ι → ℝ} (hw : w ∈ boxUncertaintySet l u) :
    ∃ i, 0 < w i := by
  by_contra h
  push Not at h
  have hsum : ∑ i, w i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (boxUncertaintySet_nonneg hw i)
  linarith [(mem_boxUncertaintySet_iff.mp hw).2]

/-- Pointwise bridge between `boxUncertaintySet l u` and `BoxProjection.IsBoxSimplexFeasible`
with effective lower bounds `fun i ↦ max 0 (l i)`. -/
theorem mem_boxUncertaintySet_iff_isBoxSimplexFeasible {l u w : ι → ℝ} :
    w ∈ boxUncertaintySet l u ↔
      BoxProjection.IsBoxSimplexFeasible (fun i ↦ max 0 (l i)) u 1 (WithLp.toLp 2 w) := by
  simp only [mem_boxUncertaintySet_iff_max, BoxProjection.isBoxSimplexFeasible_iff]

/-- Set-level identification of `boxUncertaintySet l u` with the image of
`BoxProjection.boxSimplexSet` under `WithLp.equiv 2 (ι → ℝ)`. -/
theorem boxUncertaintySet_eq_image_boxSimplexSet (l u : ι → ℝ) :
    boxUncertaintySet l u =
      (WithLp.equiv 2 (ι → ℝ)) '' BoxProjection.boxSimplexSet (fun i ↦ max 0 (l i)) u 1 := by
  ext w
  constructor
  · intro hw
    exact ⟨WithLp.toLp 2 w,
      BoxProjection.mem_boxSimplexSet_iff.mpr
        (mem_boxUncertaintySet_iff_isBoxSimplexFeasible.mp hw), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact mem_boxUncertaintySet_iff_isBoxSimplexFeasible.mpr
      (BoxProjection.mem_boxSimplexSet_iff.mp hg)

/-- Explicit guarded feasibility witness in `boxUncertaintySet l u` transported from
`BoxProjection.boxSimplexWitness`. -/
noncomputable def boxUncertaintyWitness (l u : ι → ℝ) : ι → ℝ :=
  (WithLp.equiv 2 (ι → ℝ)) (BoxProjection.boxSimplexWitness (fun i ↦ max 0 (l i)) u 1)

theorem boxUncertaintyWitness_def (l u : ι → ℝ) :
    boxUncertaintyWitness l u =
      (WithLp.equiv 2 (ι → ℝ)) (BoxProjection.boxSimplexWitness (fun i ↦ max 0 (l i)) u 1) := rfl

@[simp, grind =] theorem boxUncertaintyWitness_apply (l u : ι → ℝ) (i : ι) :
    boxUncertaintyWitness l u i =
      BoxProjection.boxSimplexWitness (fun j ↦ max 0 (l j)) u 1 i := rfl

/-- Membership of `boxUncertaintyWitness l u` in `boxUncertaintySet l u` under compatibility
bounds on `max 0 (l i)` and `u i`. -/
theorem boxUncertaintyWitness_mem {l u : ι → ℝ} (hlu : ∀ i, max 0 (l i) ≤ u i)
    (hl : ∑ i, max 0 (l i) ≤ 1) (hu : 1 ≤ ∑ i, u i) :
    boxUncertaintyWitness l u ∈ boxUncertaintySet l u := by
  rw [boxUncertaintySet_eq_image_boxSimplexSet]
  exact ⟨BoxProjection.boxSimplexWitness (fun i ↦ max 0 (l i)) u 1,
    BoxProjection.mem_boxSimplexSet_iff.mpr
      (BoxProjection.isBoxSimplexFeasible_boxSimplexWitness hlu hl hu), rfl⟩

/-- Necessary and sufficient condition for nonemptiness of `boxUncertaintySet l u`. -/
theorem boxUncertaintySet_nonempty_iff {l u : ι → ℝ} :
    (boxUncertaintySet l u).Nonempty ↔
      (∀ i, max 0 (l i) ≤ u i) ∧ ∑ i, max 0 (l i) ≤ 1 ∧ 1 ≤ ∑ i, u i := by
  rw [boxUncertaintySet_eq_image_boxSimplexSet, Set.image_nonempty,
    BoxProjection.boxSimplexSet_nonempty_iff]

/-- Sufficient nonemptiness criterion for `boxUncertaintySet l u` when all lower bounds are
nonnegative. -/
theorem boxUncertaintySet_nonempty_of_nonneg {l u : ι → ℝ} (hl0 : ∀ i, 0 ≤ l i)
    (hlu : ∀ i, l i ≤ u i) (hl : ∑ i, l i ≤ 1) (hu : 1 ≤ ∑ i, u i) :
    (boxUncertaintySet l u).Nonempty := by
  refine boxUncertaintySet_nonempty_iff.mpr ⟨fun i ↦ ?_, ?_, hu⟩
  · rw [max_eq_right (hl0 i)]; exact hlu i
  · simpa only [max_eq_right (hl0 _)] using hl

/-- Convexity of `boxUncertaintySet l u` in `ι → ℝ`. -/
theorem convex_boxUncertaintySet (l u : ι → ℝ) : Convex ℝ (boxUncertaintySet l u) := by
  rw [boxUncertaintySet_eq_image_boxSimplexSet]
  exact (BoxProjection.convex_boxSimplexSet (fun i ↦ max 0 (l i)) u 1).linear_image
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- Compactness of `boxUncertaintySet l u` in `ι → ℝ`. -/
theorem isCompact_boxUncertaintySet (l u : ι → ℝ) : IsCompact (boxUncertaintySet l u) := by
  rw [boxUncertaintySet_eq_image_boxSimplexSet]
  exact (BoxProjection.isCompact_boxSimplexSet (fun i ↦ max 0 (l i)) u 1).image
    (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)

/-- Closedness of `boxUncertaintySet l u` in `ι → ℝ`. -/
theorem isClosed_boxUncertaintySet (l u : ι → ℝ) : IsClosed (boxUncertaintySet l u) :=
  (isCompact_boxUncertaintySet l u).isClosed

/-- Linear functional family indexing the `2 * |ι| + 2` half-space inequalities defining
`boxUncertaintySet l u` as a `TauCeti.polyhedron`. -/
def boxUncertaintyDual : ι ⊕ ι ⊕ Bool → Module.Dual ℝ (ι → ℝ)
  | Sum.inl i => LinearMap.proj i
  | Sum.inr (Sum.inl i) => -LinearMap.proj i
  | Sum.inr (Sum.inr false) => ∑ i : ι, LinearMap.proj i
  | Sum.inr (Sum.inr true) => -(∑ i : ι, LinearMap.proj i)

@[simp, grind =] theorem boxUncertaintyDual_inl (i : ι) (w : ι → ℝ) :
    boxUncertaintyDual (Sum.inl i) w = w i := rfl

@[simp, grind =] theorem boxUncertaintyDual_inr_inl (i : ι) (w : ι → ℝ) :
    boxUncertaintyDual (Sum.inr (Sum.inl i)) w = -w i := rfl

@[simp, grind =] theorem boxUncertaintyDual_inr_inr_false (w : ι → ℝ) :
    boxUncertaintyDual (Sum.inr (Sum.inr false)) w = ∑ i, w i := by simp [boxUncertaintyDual]

@[simp, grind =] theorem boxUncertaintyDual_inr_inr_true (w : ι → ℝ) :
    boxUncertaintyDual (Sum.inr (Sum.inr true)) w = -∑ i, w i := by simp [boxUncertaintyDual]

/-- Realization of `boxUncertaintySet l u` as `TauCeti.polyhedron`. -/
theorem boxUncertaintySet_eq_polyhedron (l u : ι → ℝ) :
    boxUncertaintySet l u =
      TauCeti.polyhedron (boxUncertaintyDual (ι := ι)) (boxUncertaintyBound l u) := by
  ext w
  simp only [mem_boxUncertaintySet_iff_max, TauCeti.mem_polyhedron, Sum.forall, Bool.forall_bool,
    boxUncertaintyDual_inl, boxUncertaintyDual_inr_inl, boxUncertaintyDual_inr_inr_false,
    boxUncertaintyDual_inr_inr_true, boxUncertaintyBound_inl, boxUncertaintyBound_inr_inl,
    boxUncertaintyBound_inr_inr_false, boxUncertaintyBound_inr_inr_true, neg_le_neg_iff]
  exact ⟨fun ⟨hlu, hsum⟩ ↦ ⟨fun i ↦ (hlu i).1, fun i ↦ (hlu i).2, hsum.ge, hsum.le⟩,
    fun ⟨hlo, hhi, hs1, hs2⟩ ↦ ⟨fun i ↦ ⟨hlo i, hhi i⟩, le_antisymm hs2 hs1⟩⟩

/-- Every box-constrained simplex weight uncertainty set has finitely many extreme points. -/
theorem finite_extremePoints_boxUncertaintySet (l u : ι → ℝ) :
    (Set.extremePoints ℝ (boxUncertaintySet l u)).Finite := by
  rw [boxUncertaintySet_eq_polyhedron]
  let act :
      Set.extremePoints ℝ
        (TauCeti.polyhedron (boxUncertaintyDual (ι := ι)) (boxUncertaintyBound l u)) →
        Set (ι ⊕ ι ⊕ Bool) :=
    fun x ↦ TauCeti.activeSet (boxUncertaintyDual (ι := ι)) (boxUncertaintyBound l u) x.1
  have hinj : Function.Injective act := by
    intro x y hxy
    obtain ⟨-, hx_ker⟩ := TauCeti.mem_extremePoints_polyhedron_iff.mp x.2
    refine Subtype.ext (sub_eq_zero.mp (hx_ker (x.1 - y.1) fun j hj ↦ ?_))
    have hyj : j ∈ TauCeti.activeSet (boxUncertaintyDual (ι := ι))
        (boxUncertaintyBound l u) y.1 := by
      have hmem : j ∈ act x := hj
      rwa [hxy] at hmem
    rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hyj, sub_self]
  have : Finite (Set.extremePoints ℝ
      (TauCeti.polyhedron (boxUncertaintyDual (ι := ι)) (boxUncertaintyBound l u))) :=
    Finite.of_injective act hinj
  exact Set.toFinite _

/-- Any nonempty `boxUncertaintySet l u` possesses at least one extreme point. -/
theorem extremePoints_boxUncertaintySet_nonempty {l u : ι → ℝ}
    (hne : (boxUncertaintySet l u).Nonempty) :
    (Set.extremePoints ℝ (boxUncertaintySet l u)).Nonempty :=
  (isCompact_boxUncertaintySet l u).extremePoints_nonempty hne

/-- Krein–Milman convex-hull recovery for `boxUncertaintySet l u`: the convex hull of its finitely
many extreme points equals the entire uncertainty set. -/
theorem convexHull_extremePoints_boxUncertaintySet (l u : ι → ℝ) :
    convexHull ℝ (Set.extremePoints ℝ (boxUncertaintySet l u)) = boxUncertaintySet l u := by
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (boxUncertaintySet l u))) :=
    (finite_extremePoints_boxUncertaintySet l u).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (isCompact_boxUncertaintySet l u)
    (convex_boxUncertaintySet l u)

end BoxUncertainty

/-! ### Empirical counting and order-statistic box nonemptiness -/

section OrderStatisticBox

variable {ι : Type*} [Fintype ι]

private lemma exists_avoiding_bad {K : ℕ} (P : ι → Fin K → Prop) [∀ i, DecidablePred (P i)]
    (hcard : ∑ i : ι, #{b : Fin K | P i b} < K) :
    ∃ b : Fin K, ∀ i, ¬ P i b := by
  let bad : Finset (Fin K) := Finset.univ.biUnion fun i ↦ Finset.univ.filter (P i)
  have hbad : bad.card < (Finset.univ : Finset (Fin K)).card :=
    calc bad.card ≤ ∑ i : ι, (Finset.univ.filter (P i)).card := Finset.card_biUnion_le
      _ < K := hcard
      _ = (Finset.univ : Finset (Fin K)).card := by simp
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨b, fun i hPi ↦ hb.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hPi⟩⟩

/-- Pigeonhole lower-bound feasibility: if fewer than `K` total sample-coordinate pairs satisfy
`w b i < l i`, then some sample `w b` dominates `l` in every coordinate. -/
theorem exists_le_of_card_lt {K : ℕ} {w : Fin K → ι → ℝ} {l : ι → ℝ}
    (hcard : ∑ i, #{b : Fin K | w b i < l i} < K) :
    ∃ b : Fin K, ∀ i, l i ≤ w b i := by
  classical
  obtain ⟨b, hb⟩ := exists_avoiding_bad (fun i b ↦ w b i < l i) hcard
  exact ⟨b, fun i ↦ not_lt.mp (hb i)⟩

/-- If every sample `w b` sums to `1` and fewer than `K` total sample-coordinate pairs fall below
`l i`, then `∑ i, l i ≤ 1`. -/
theorem sum_lower_le_one_of_card_lt {K : ℕ} {w : Fin K → ι → ℝ}
    (hw : ∀ b, ∑ i, w b i = 1) {l : ι → ℝ}
    (hcard : ∑ i, #{b : Fin K | w b i < l i} < K) :
    ∑ i, l i ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_le_of_card_lt hcard
  calc ∑ i, l i ≤ ∑ i, w b i := Finset.sum_le_sum fun i _ ↦ hb i
    _ = 1 := hw b

/-- Pigeonhole upper-bound feasibility: if fewer than `K` total sample-coordinate pairs satisfy
`u i < w b i`, then some sample `w b` lies below `u` in every coordinate. -/
theorem exists_ge_of_card_lt {K : ℕ} {w : Fin K → ι → ℝ} {u : ι → ℝ}
    (hcard : ∑ i, #{b : Fin K | u i < w b i} < K) :
    ∃ b : Fin K, ∀ i, w b i ≤ u i := by
  classical
  obtain ⟨b, hb⟩ := exists_avoiding_bad (fun i b ↦ u i < w b i) hcard
  exact ⟨b, fun i ↦ not_lt.mp (hb i)⟩

/-- If every sample `w b` sums to `1` and fewer than `K` total sample-coordinate pairs exceed
`u i`, then `1 ≤ ∑ i, u i`. -/
theorem one_le_sum_upper_of_card_lt {K : ℕ} {w : Fin K → ι → ℝ}
    (hw : ∀ b, ∑ i, w b i = 1) {u : ι → ℝ}
    (hcard : ∑ i, #{b : Fin K | u i < w b i} < K) :
    1 ≤ ∑ i, u i := by
  obtain ⟨b, hb⟩ := exists_ge_of_card_lt hcard
  calc (1 : ℝ) = ∑ i, w b i := (hw b).symm
    _ ≤ ∑ i, u i := Finset.sum_le_sum fun i _ ↦ hb i

/-- Joint pigeonhole containment: if every sample `w b` lies on the probability simplex and the
combined count of lower- and upper-bound violations across all criteria is strictly less than `K`,
then some sample `w b` belongs to `boxUncertaintySet l u`. -/
theorem exists_mem_boxUncertaintySet_of_card_lt {K : ℕ} {w : Fin K → ι → ℝ}
    (hw : ∀ b, (∀ i, 0 ≤ w b i) ∧ ∑ i, w b i = 1) {l u : ι → ℝ}
    (hcard : ∑ i, (#{b : Fin K | w b i < l i} + #{b : Fin K | u i < w b i}) < K) :
    ∃ b : Fin K, w b ∈ boxUncertaintySet l u := by
  classical
  have hsum_le : ∑ i : ι, #{b : Fin K | w b i < l i ∨ u i < w b i} < K := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hcard
    rw [Finset.filter_or]
    exact Finset.card_union_le _ _
  obtain ⟨b, hb⟩ := exists_avoiding_bad (fun i b ↦ w b i < l i ∨ u i < w b i) hsum_le
  exact ⟨b, mem_boxUncertaintySet_iff.mpr
    ⟨fun i ↦ ⟨(hw b).1 i, not_lt.mp fun h ↦ hb i (Or.inl h), not_lt.mp fun h ↦ hb i (Or.inr h)⟩,
      (hw b).2⟩⟩

private lemma card_lt_orderStatistic_le {K : ℕ} (k : Fin K) (x : Fin K → ℝ) :
    #{b : Fin K | x b < TauCeti.orderStatistic k x} ≤ (k : ℕ) :=
  Nat.not_lt.mp ((TauCeti.orderStatistic_lt_iff k x (TauCeti.orderStatistic k x)).not.mp
    (lt_irrefl _))

private lemma card_orderStatistic_lt_le {K : ℕ} (k : Fin K) (x : Fin K → ℝ) :
    #{b : Fin K | TauCeti.orderStatistic k x < x b} ≤ K - 1 - (k : ℕ) := by
  have hle : (k : ℕ) < #{b : Fin K | x b ≤ TauCeti.orderStatistic k x} :=
    (TauCeti.orderStatistic_le_iff k x (TauCeti.orderStatistic k x)).mp le_rfl
  have hsum :
      #{b : Fin K | x b ≤ TauCeti.orderStatistic k x} +
        #{b : Fin K | TauCeti.orderStatistic k x < x b} = K := by
    have hcomp :
        (Finset.univ.filter fun b : Fin K ↦ ¬ x b ≤ TauCeti.orderStatistic k x) =
          Finset.univ.filter fun b : Fin K ↦ TauCeti.orderStatistic k x < x b := by
      ext b; simp [not_le]
    rw [← hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

private lemma orderStatistic_mono_index {K : ℕ} {k₁ k₂ : Fin K} (hk : k₁ ≤ k₂) (x : Fin K → ℝ) :
    TauCeti.orderStatistic k₁ x ≤ TauCeti.orderStatistic k₂ x := by
  rw [TauCeti.orderStatistic_le_iff]
  exact lt_of_le_of_lt hk ((TauCeti.orderStatistic_le_iff k₂ x _).mp le_rfl)

private lemma orderStatistic_nonneg_of_nonneg {K : ℕ} (k : Fin K) {x : Fin K → ℝ}
    (hx : ∀ b, 0 ≤ x b) : 0 ≤ TauCeti.orderStatistic k x := by
  by_contra hlt
  have hcard : (k : ℕ) < #{b : Fin K | x b < 0} :=
    (TauCeti.orderStatistic_lt_iff k x 0).mp (not_le.mp hlt)
  have hempty : #{b : Fin K | x b < 0} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ ↦ not_lt.mpr (hx b))
  omega

/-- Nonemptiness of the empirical order-statistic weight box: if each sample `w b` lies on the
probability simplex and rank indices `lo i ≤ hi i` satisfy `∑ i, (lo i : ℕ) < K` and
`∑ i, (K - 1 - (hi i : ℕ)) < K`, then the resulting `boxUncertaintySet` is nonempty. -/
theorem boxUncertaintySet_nonempty_of_orderStatistic {K : ℕ} {w : Fin K → ι → ℝ}
    (hw : ∀ b, (∀ i, 0 ≤ w b i) ∧ ∑ i, w b i = 1) {lo hi : ι → Fin K}
    (hlohi : ∀ i, lo i ≤ hi i) (hlo : ∑ i, (lo i : ℕ) < K)
    (hhi : ∑ i, (K - 1 - (hi i : ℕ)) < K) :
    (boxUncertaintySet (fun i ↦ TauCeti.orderStatistic (lo i) (w · i))
      (fun i ↦ TauCeti.orderStatistic (hi i) (w · i))).Nonempty := by
  refine boxUncertaintySet_nonempty_of_nonneg
    (fun i ↦ orderStatistic_nonneg_of_nonneg (lo i) fun b ↦ (hw b).1 i)
    (fun i ↦ orderStatistic_mono_index (hlohi i) (w · i)) ?_ ?_
  · exact sum_lower_le_one_of_card_lt (fun b ↦ (hw b).2)
      (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ card_lt_orderStatistic_le (lo i) (w · i)) hlo)
  · exact one_le_sum_upper_of_card_lt (fun b ↦ (hw b).2)
      (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ card_orderStatistic_lt_le (hi i) (w · i)) hhi)

/-- Uniform per-criterion specialization of `boxUncertaintySet_nonempty_of_orderStatistic`: if
`Fintype.card ι * (lo i : ℕ) < K` and `Fintype.card ι * (K - 1 - (hi i : ℕ)) < K` for every `i`
with `[NeZero K]`, then the empirical order-statistic weight box is nonempty. -/
theorem boxUncertaintySet_nonempty_of_orderStatistic_uniform {K : ℕ} [NeZero K]
    {w : Fin K → ι → ℝ} (hw : ∀ b, (∀ i, 0 ≤ w b i) ∧ ∑ i, w b i = 1) {lo hi : ι → Fin K}
    (hlohi : ∀ i, lo i ≤ hi i)
    (hlo : ∀ i, Fintype.card ι * (lo i : ℕ) < K)
    (hhi : ∀ i, Fintype.card ι * (K - 1 - (hi i : ℕ)) < K) :
    (boxUncertaintySet (fun i ↦ TauCeti.orderStatistic (lo i) (w · i))
      (fun i ↦ TauCeti.orderStatistic (hi i) (w · i))).Nonempty := by
  by_cases hι : Nonempty ι
  · have hsum_lt (f : ι → ℕ) (hf : ∀ i, Fintype.card ι * f i < K) : ∑ i : ι, f i < K := by
      refine Nat.lt_of_mul_lt_mul_left (a := Fintype.card ι) ?_
      calc Fintype.card ι * ∑ i : ι, f i = ∑ i : ι, Fintype.card ι * f i := Finset.mul_sum _ _ _
        _ < ∑ _i : ι, K := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hf i
        _ = Fintype.card ι * K := by simp [Finset.sum_const]
    exact boxUncertaintySet_nonempty_of_orderStatistic hw hlohi
      (hsum_lt (fun i ↦ (lo i : ℕ)) hlo) (hsum_lt (fun i ↦ K - 1 - (hi i : ℕ)) hhi)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hK : 0 < K := NeZero.pos K
    exact boxUncertaintySet_nonempty_of_orderStatistic hw hlohi (by simpa using hK)
      (by simpa using hK)

end OrderStatisticBox

/-! ### Robust weighted-sum (McRow) scalarization -/

private lemma nonempty_of_convexHull_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {𝒲 𝒱 : Set E} (hne : 𝒲.Nonempty) (hhull : convexHull ℝ 𝒱 = 𝒲) : 𝒱.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, convexHull_empty] at hhull
  exact hne.ne_empty hhull.symm

section WorstWeightedObj

variable {U ι : Type*} [Fintype ι]

/-- Worst-case (McRow) weighted-sum scalarization over a weight uncertainty set `𝒲`:
`sSup ((fun w ↦ weightedObj w J u) '' 𝒲)`. -/
noncomputable def worstWeightedObj (𝒲 : Set (ι → ℝ)) (J : U → ι → ℝ) (u : U) : ℝ :=
  sSup ((fun w ↦ weightedObj w J u) '' 𝒲)

theorem worstWeightedObj_def (𝒲 : Set (ι → ℝ)) (J : U → ι → ℝ) (u : U) :
    worstWeightedObj 𝒲 J u = sSup ((fun w ↦ weightedObj w J u) '' 𝒲) := rfl

@[simp, grind =] theorem worstWeightedObj_apply (𝒲 : Set (ι → ℝ)) (J : U → ι → ℝ) (u : U) :
    worstWeightedObj 𝒲 J u = sSup ((fun w ↦ weightedObj w J u) '' 𝒲) := rfl

/-- Epigraph feasible set `{p : U × ℝ | p.1 ∈ S ∧ ∀ w ∈ 𝒱, weightedObj w J p.1 ≤ p.2}` for
robust weighted-sum minimization over a weight generator set `𝒱`. -/
def robustEpigraph (S : Set U) (𝒱 : Set (ι → ℝ)) (J : U → ι → ℝ) : Set (U × ℝ) :=
  {p | p.1 ∈ S ∧ ∀ w ∈ 𝒱, weightedObj w J p.1 ≤ p.2}

theorem robustEpigraph_def (S : Set U) (𝒱 : Set (ι → ℝ)) (J : U → ι → ℝ) :
    robustEpigraph S 𝒱 J = {p | p.1 ∈ S ∧ ∀ w ∈ 𝒱, weightedObj w J p.1 ≤ p.2} := rfl

@[simp, grind =] theorem mem_robustEpigraph_iff {S : Set U} {𝒱 : Set (ι → ℝ)} {J : U → ι → ℝ}
    {p : U × ℝ} :
    p ∈ robustEpigraph S 𝒱 J ↔ p.1 ∈ S ∧ ∀ w ∈ 𝒱, weightedObj w J p.1 ≤ p.2 := Iff.rfl

/-- Continuity of `w ↦ weightedObj w J u` on `ι → ℝ`. -/
theorem continuous_weightedObj_left (J : U → ι → ℝ) (u : U) :
    Continuous (fun w : ι → ℝ ↦ weightedObj w J u) := by
  simp only [weightedObj_apply]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const

/-- Boundedness of `𝒲` implies `BddAbove` for the image of `𝒲` under `w ↦ weightedObj w J u`. -/
theorem bddAbove_image_weightedObj {𝒲 : Set (ι → ℝ)} (h𝒲 : Bornology.IsBounded 𝒲)
    (J : U → ι → ℝ) (u : U) : BddAbove ((fun w ↦ weightedObj w J u) '' 𝒲) := by
  obtain ⟨C, hC⟩ := h𝒲.subset_closedBall (0 : ι → ℝ)
  refine ⟨∑ i : ι, max C 0 * |J u i|, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [weightedObj_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnorm : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hw
  have hwi : |w i| ≤ max C 0 := ((norm_le_pi_norm w i).trans hnorm).trans (le_max_left C 0)
  calc w i * J u i ≤ |w i * J u i| := le_abs_self _
    _ = |w i| * |J u i| := abs_mul _ _
    _ ≤ max C 0 * |J u i| := mul_le_mul_of_nonneg_right hwi (abs_nonneg _)

/-- Upper-bound domination: for bounded `𝒲` and `w ∈ 𝒲`,
`weightedObj w J u ≤ worstWeightedObj 𝒲 J u`. -/
theorem le_worstWeightedObj_of_mem {𝒲 : Set (ι → ℝ)} (h𝒲 : Bornology.IsBounded 𝒲) {w : ι → ℝ}
    (hw : w ∈ 𝒲) (J : U → ι → ℝ) (u : U) :
    weightedObj w J u ≤ worstWeightedObj 𝒲 J u :=
  le_csSup (bddAbove_image_weightedObj h𝒲 J u) ⟨w, hw, rfl⟩

/-- Guarded characterization of `worstWeightedObj 𝒲 J u ≤ t` for nonempty bounded `𝒲`. -/
theorem worstWeightedObj_le_iff {𝒲 : Set (ι → ℝ)} (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲)
    {J : U → ι → ℝ} {u : U} {t : ℝ} :
    worstWeightedObj 𝒲 J u ≤ t ↔ ∀ w ∈ 𝒲, weightedObj w J u ≤ t := by
  rw [worstWeightedObj_apply, csSup_le_iff (bddAbove_image_weightedObj h𝒲 J u) (hne.image _)]
  simp only [Set.forall_mem_image]

/-- Attainment of `worstWeightedObj 𝒲 J u` on any nonempty compact weight uncertainty set `𝒲`. -/
theorem exists_weightedObj_eq_worstWeightedObj {𝒲 : Set (ι → ℝ)} (hne : 𝒲.Nonempty)
    (hcomp : IsCompact 𝒲) (J : U → ι → ℝ) (u : U) :
    ∃ w ∈ 𝒲, weightedObj w J u = worstWeightedObj 𝒲 J u := by
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_weightedObj_left J u).continuousOn
  refine ⟨w, hw, ?_⟩
  have hgreat : IsGreatest ((fun v ↦ weightedObj v J u) '' 𝒲) (weightedObj w J u) :=
    ⟨⟨w, hw, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩
  exact hgreat.csSup_eq.symm

private lemma convex_sublevel_weightedObj (J : U → ι → ℝ) (u : U) (t : ℝ) :
    Convex ℝ {w : ι → ℝ | weightedObj w J u ≤ t} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change weightedObj (a • w₁ + b • w₂) J u ≤ t
  have hlin : weightedObj (a • w₁ + b • w₂) J u =
      a * weightedObj w₁ J u + b * weightedObj w₂ J u := by
    rw [weightedObj_add_left]
    simp only [Pi.smul_def, smul_eq_mul, weightedObj_smul_left]
  rw [hlin]
  calc a * weightedObj w₁ J u + b * weightedObj w₂ J u
      ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hw₁ ha)
        (mul_le_mul_of_nonneg_left hw₂ hb)
    _ = (a + b) * t := (add_mul a b t).symm
    _ = t := by rw [hab, one_mul]

/-- Vertex reduction: if `𝒲` is nonempty and bounded and `convexHull ℝ 𝒱 = 𝒲`, then
`worstWeightedObj 𝒲 J u = worstWeightedObj 𝒱 J u`. -/
theorem worstWeightedObj_eq_of_convexHull_eq {𝒲 𝒱 : Set (ι → ℝ)} (hne : 𝒲.Nonempty)
    (h𝒲 : Bornology.IsBounded 𝒲) (hhull : convexHull ℝ 𝒱 = 𝒲) (J : U → ι → ℝ) (u : U) :
    worstWeightedObj 𝒲 J u = worstWeightedObj 𝒱 J u := by
  have hsub : 𝒱 ⊆ 𝒲 := hhull ▸ subset_convexHull ℝ 𝒱
  have h𝒱ne : 𝒱.Nonempty := nonempty_of_convexHull_eq hne hhull
  have h𝒱bdd : Bornology.IsBounded 𝒱 := h𝒲.subset hsub
  refine le_antisymm ?_ ?_
  · rw [worstWeightedObj_le_iff hne h𝒲]
    intro w hw
    exact convexHull_min (fun v hv ↦ le_worstWeightedObj_of_mem h𝒱bdd hv J u)
      (convex_sublevel_weightedObj J u _) (hhull.symm ▸ hw)
  · rw [worstWeightedObj_le_iff h𝒱ne h𝒱bdd]
    exact fun v hv ↦ le_worstWeightedObj_of_mem h𝒲 (hsub hv) J u

/-- Finite vertex attainment: if `𝒲` is nonempty and bounded and equals `convexHull ℝ 𝒱` for a
finite set `𝒱`, then some vertex `v ∈ 𝒱` attains `worstWeightedObj 𝒲 J u`. -/
theorem exists_mem_vertex_eq_worstWeightedObj {𝒲 𝒱 : Set (ι → ℝ)} (hne : 𝒲.Nonempty)
    (h𝒲 : Bornology.IsBounded 𝒲) (hfin : 𝒱.Finite) (hhull : convexHull ℝ 𝒱 = 𝒲)
    (J : U → ι → ℝ) (u : U) :
    ∃ v ∈ 𝒱, weightedObj v J u = worstWeightedObj 𝒲 J u := by
  rw [worstWeightedObj_eq_of_convexHull_eq hne h𝒲 hhull]
  exact exists_weightedObj_eq_worstWeightedObj (nonempty_of_convexHull_eq hne hhull)
    hfin.isCompact J u

/-- Extreme-point reduction of `worstWeightedObj` on a nonempty `boxUncertaintySet l u`. -/
theorem worstWeightedObj_boxUncertaintySet_eq_extremePoints {l u : ι → ℝ}
    (hne : (boxUncertaintySet l u).Nonempty) (J : U → ι → ℝ) (x : U) :
    worstWeightedObj (boxUncertaintySet l u) J x =
      worstWeightedObj (Set.extremePoints ℝ (boxUncertaintySet l u)) J x :=
  worstWeightedObj_eq_of_convexHull_eq hne (isCompact_boxUncertaintySet l u).isBounded
    (convexHull_extremePoints_boxUncertaintySet l u) J x

/-- Extreme-point attainment of `worstWeightedObj` on a nonempty `boxUncertaintySet l u`. -/
theorem exists_extremePoint_eq_worstWeightedObj_boxUncertaintySet {l u : ι → ℝ}
    (hne : (boxUncertaintySet l u).Nonempty) (J : U → ι → ℝ) (x : U) :
    ∃ v ∈ Set.extremePoints ℝ (boxUncertaintySet l u),
      weightedObj v J x = worstWeightedObj (boxUncertaintySet l u) J x :=
  exists_mem_vertex_eq_worstWeightedObj hne (isCompact_boxUncertaintySet l u).isBounded
    (finite_extremePoints_boxUncertaintySet l u)
    (convexHull_extremePoints_boxUncertaintySet l u) J x

/-- Exact epigraph reformulation of feasible `worstWeightedObj 𝒲 J` minimization over any
generating set `𝒱` with `convexHull ℝ 𝒱 = 𝒲`. -/
theorem mem_and_isMinOn_worstWeightedObj_iff_epigraph {S : Set U} {𝒲 𝒱 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲) (hhull : convexHull ℝ 𝒱 = 𝒲)
    {J : U → ι → ℝ} {uStar : U} :
    (uStar ∈ S ∧ IsMinOn (worstWeightedObj 𝒲 J) S uStar) ↔
      ∃ tStar : ℝ, (uStar, tStar) ∈ robustEpigraph S 𝒱 J ∧
        IsMinOn Prod.snd (robustEpigraph S 𝒱 J) (uStar, tStar) := by
  have h𝒱ne : 𝒱.Nonempty := nonempty_of_convexHull_eq hne hhull
  have h𝒱bdd : Bornology.IsBounded 𝒱 := h𝒲.subset (hhull ▸ subset_convexHull ℝ 𝒱)
  have hepi (p : U × ℝ) : p ∈ robustEpigraph S 𝒱 J ↔ p.1 ∈ S ∧ worstWeightedObj 𝒲 J p.1 ≤ p.2 := by
    rw [mem_robustEpigraph_iff, worstWeightedObj_eq_of_convexHull_eq hne h𝒲 hhull,
      worstWeightedObj_le_iff h𝒱ne h𝒱bdd]
  constructor
  · rintro ⟨huStar, hmin⟩
    refine ⟨worstWeightedObj 𝒲 J uStar, (hepi _).mpr ⟨huStar, le_rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨hp1, hp2⟩ := (hepi p).mp hp
    exact (hmin hp1).trans hp2
  · rintro ⟨tStar, hmem, hmin⟩
    obtain ⟨huStar, hle⟩ := (hepi _).mp hmem
    refine ⟨huStar, fun u hu ↦ ?_⟩
    exact hle.trans (hmin ((hepi (u, worstWeightedObj 𝒲 J u)).mpr ⟨hu, le_rfl⟩))

/-- Epigraph reformulation of `IsMinOn (worstWeightedObj 𝒲 J) S uStar` for a feasible point
`uStar ∈ S`. -/
theorem isMinOn_worstWeightedObj_iff_epigraph {S : Set U} {𝒲 𝒱 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲) (hhull : convexHull ℝ 𝒱 = 𝒲)
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) :
    IsMinOn (worstWeightedObj 𝒲 J) S uStar ↔
      ∃ tStar : ℝ, (uStar, tStar) ∈ robustEpigraph S 𝒱 J ∧
        IsMinOn Prod.snd (robustEpigraph S 𝒱 J) (uStar, tStar) := by
  rw [← mem_and_isMinOn_worstWeightedObj_iff_epigraph hne h𝒲 hhull, and_iff_right huStar]

/-- Finite extreme-point epigraph reformulation of `worstWeightedObj (boxUncertaintySet l u) J`
minimization for `uStar ∈ S`. -/
theorem isMinOn_worstWeightedObj_boxUncertaintySet_iff_epigraph {S : Set U} {l u : ι → ℝ}
    (hne : (boxUncertaintySet l u).Nonempty) {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) :
    IsMinOn (worstWeightedObj (boxUncertaintySet l u) J) S uStar ↔
      ∃ tStar : ℝ,
        (uStar, tStar) ∈ robustEpigraph S (Set.extremePoints ℝ (boxUncertaintySet l u)) J ∧
        IsMinOn Prod.snd (robustEpigraph S (Set.extremePoints ℝ (boxUncertaintySet l u)) J)
          (uStar, tStar) :=
  isMinOn_worstWeightedObj_iff_epigraph hne (isCompact_boxUncertaintySet l u).isBounded
    (convexHull_extremePoints_boxUncertaintySet l u) huStar

/-- Monotonicity of `worstWeightedObj 𝒲 J` under `J u ≤ J v` when all weights in `𝒲` are
nonnegative. -/
theorem worstWeightedObj_mono {𝒲 : Set (ι → ℝ)} (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲)
    (hnn : ∀ w ∈ 𝒲, ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {u v : U} (huv : J u ≤ J v) :
    worstWeightedObj 𝒲 J u ≤ worstWeightedObj 𝒲 J v := by
  rw [worstWeightedObj_le_iff hne h𝒲]
  exact fun w hw ↦ (weightedObj_mono (hnn w hw) huv).trans (le_worstWeightedObj_of_mem h𝒲 hw J v)

/-- Strict monotonicity of `worstWeightedObj 𝒲 J` under `StronglyDominates` on a nonempty compact
set `𝒲` of nonnegative nonzero weight vectors. -/
theorem worstWeightedObj_lt_of_stronglyDominates {𝒲 : Set (ι → ℝ)} (hne : 𝒲.Nonempty)
    (hcomp : IsCompact 𝒲) (hnn : ∀ w ∈ 𝒲, (∀ i, 0 ≤ w i) ∧ ∃ i, 0 < w i) {J : U → ι → ℝ}
    {u v : U} (huv : StronglyDominates (J u) (J v)) :
    worstWeightedObj 𝒲 J u < worstWeightedObj 𝒲 J v := by
  obtain ⟨w, hw, heq⟩ := exists_weightedObj_eq_worstWeightedObj hne hcomp J u
  calc worstWeightedObj 𝒲 J u = weightedObj w J u := heq.symm
    _ < weightedObj w J v := weightedObj_lt_of_stronglyDominates (hnn w hw).1 (hnn w hw).2 huv
    _ ≤ worstWeightedObj 𝒲 J v := le_worstWeightedObj_of_mem hcomp.isBounded hw J v

/-- Any feasible minimizer of `worstWeightedObj 𝒲 J` over a nonempty compact set `𝒲` of
nonnegative nonzero weights is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_worstWeightedObj {S : Set U} {𝒲 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (hcomp : IsCompact 𝒲)
    (hnn : ∀ w ∈ 𝒲, (∀ i, 0 ≤ w i) ∧ ∃ i, 0 < w i) {J : U → ι → ℝ} {uStar : U}
    (huStar : uStar ∈ S) (hmin : IsMinOn (worstWeightedObj 𝒲 J) S uStar) :
    IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦
    not_lt_of_ge (hmin hu) (worstWeightedObj_lt_of_stronglyDominates hne hcomp hnn hdom)⟩

/-- Any feasible minimizer of `worstWeightedObj (boxUncertaintySet l u) J` for a nonempty box
uncertainty set is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_worstWeightedObj_boxUncertaintySet {S : Set U}
    {l u : ι → ℝ} (hne : (boxUncertaintySet l u).Nonempty) {J : U → ι → ℝ} {uStar : U}
    (huStar : uStar ∈ S) (hmin : IsMinOn (worstWeightedObj (boxUncertaintySet l u) J) S uStar) :
    IsWeaklyEfficient S J uStar :=
  isWeaklyEfficient_of_isMinOn_worstWeightedObj hne (isCompact_boxUncertaintySet l u)
    (fun _ hw ↦ ⟨boxUncertaintySet_nonneg hw, exists_pos_of_mem_boxUncertaintySet hw⟩) huStar hmin

/-- Objective-unique minimizer Pareto efficiency for `worstWeightedObj 𝒲 J` under nonnegative
weights. -/
theorem isEfficient_of_isMinOn_worstWeightedObj_of_obj_eq {S : Set U} {𝒲 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲) (hnn : ∀ w ∈ 𝒲, ∀ i, 0 ≤ w i)
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (worstWeightedObj 𝒲 J) S uStar)
    (huniq : ∀ u ∈ S, worstWeightedObj 𝒲 J u = worstWeightedObj 𝒲 J uStar → J u = J uStar) :
    IsEfficient S J uStar := by
  refine ⟨huStar, fun u hu hlt ↦ ?_⟩
  have heq : worstWeightedObj 𝒲 J u = worstWeightedObj 𝒲 J uStar :=
    le_antisymm (worstWeightedObj_mono hne h𝒲 hnn hlt.le) (hmin hu)
  exact lt_irrefl (J uStar) (huniq u hu heq ▸ hlt)

/-- Unique-minimizer Pareto efficiency for `worstWeightedObj 𝒲 J` under nonnegative weights. -/
theorem isEfficient_of_unique_isMinOn_worstWeightedObj {S : Set U} {𝒲 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲) (hnn : ∀ w ∈ 𝒲, ∀ i, 0 ≤ w i)
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (worstWeightedObj 𝒲 J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (worstWeightedObj 𝒲 J) S u → u = uStar) :
    IsEfficient S J uStar :=
  isEfficient_of_isMinOn_worstWeightedObj_of_obj_eq hne h𝒲 hnn huStar hmin fun u hu heq ↦ by
    rw [huniq u hu fun v hv ↦ heq ▸ hmin hv]

/-- Strict-minimizer Pareto efficiency for `worstWeightedObj 𝒲 J` under nonnegative weights. -/
theorem isEfficient_of_strictMinOn_worstWeightedObj {S : Set U} {𝒲 : Set (ι → ℝ)}
    (hne : 𝒲.Nonempty) (h𝒲 : Bornology.IsBounded 𝒲) (hnn : ∀ w ∈ 𝒲, ∀ i, 0 ≤ w i)
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hstrict : ∀ u ∈ S, u ≠ uStar → worstWeightedObj 𝒲 J uStar < worstWeightedObj 𝒲 J u) :
    IsEfficient S J uStar := by
  refine isEfficient_of_unique_isMinOn_worstWeightedObj hne h𝒲 hnn huStar (fun u hu ↦ ?_)
    fun u hu hmin ↦ ?_
  · by_cases heq : u = uStar
    · subst heq; exact le_rfl
    · exact (hstrict u hu heq).le
  · by_contra hne'
    exact not_lt_of_ge (hmin huStar) (hstrict u hu hne')

end WorstWeightedObj

/-! ### Bi-objective interval reduction and break-even switching -/

section BiObjectiveInterval

/-- Bi-objective simplex weight interval `{![lam, 1 - lam] | lam ∈ Set.Icc L U}` on `Fin 2 → ℝ`. -/
def weightInterval (L U : ℝ) : Set (Fin 2 → ℝ) :=
  (fun lam : ℝ ↦ ![lam, 1 - lam]) '' Set.Icc L U

theorem weightInterval_def (L U : ℝ) :
    weightInterval L U = (fun lam : ℝ ↦ ![lam, 1 - lam]) '' Set.Icc L U := rfl

@[simp, grind =] theorem mem_weightInterval_iff {L U : ℝ} {w : Fin 2 → ℝ} :
    w ∈ weightInterval L U ↔ ∃ lam ∈ Set.Icc L U, ![lam, 1 - lam] = w := Iff.rfl

/-- Identification of `weightInterval L U` with `boxUncertaintySet ![L, 1 - U] ![U, 1 - L]`
whenever `0 ≤ L` and `U ≤ 1`. -/
theorem weightInterval_eq_boxUncertaintySet {L U : ℝ} (hL : 0 ≤ L) (hU : U ≤ 1) :
    weightInterval L U = boxUncertaintySet ![L, 1 - U] ![U, 1 - L] := by
  ext w
  simp only [mem_weightInterval_iff, mem_boxUncertaintySet_iff, Fin.forall_fin_two,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
  constructor
  · rintro ⟨lam, ⟨h1, h2⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨⟨by linarith, h1, h2⟩, ⟨by linarith, by linarith, by linarith⟩⟩, by ring⟩
  · rintro ⟨⟨⟨_, h1, h2⟩, _⟩, hsum⟩
    exact ⟨w 0, ⟨h1, h2⟩, by ext i; fin_cases i <;> [rfl; (dsimp; linarith)]⟩

/-- Representation of `weightInterval L U` as the convex hull of its two endpoints when `L ≤ U`. -/
theorem weightInterval_eq_convexHull_endpoints {L U : ℝ} (hLU : L ≤ U) :
    convexHull ℝ ({![L, 1 - L], ![U, 1 - U]} : Set (Fin 2 → ℝ)) = weightInterval L U := by
  rw [convexHull_pair]
  ext w
  simp only [mem_weightInterval_iff, Set.mem_Icc]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hL : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
    have hU : a * U + b * U = U := by rw [← add_mul, hab, one_mul]
    refine ⟨a * L + b * U, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i
    fin_cases i
    · simp [Pi.add_apply, smul_eq_mul]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linear_combination -hab
  · rintro ⟨lam, ⟨h1, h2⟩, rfl⟩
    by_cases hEq : L = U
    · subst hEq; have hlam : lam = L := le_antisymm h2 h1; subst hlam
      exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp⟩
    · have hpos : 0 < U - L := sub_pos.mpr (lt_of_le_of_ne hLU hEq)
      refine ⟨(U - lam) / (U - L), (lam - L) / (U - L),
        div_nonneg (sub_nonneg.mpr h2) hpos.le, div_nonneg (sub_nonneg.mpr h1) hpos.le,
        by field_simp [hpos.ne']; ring, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp [hpos.ne']; ring
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        field_simp [hpos.ne']; ring

/-- Endpoint supremum formula for an affine function `lam ↦ lam * a + (1 - lam) * b` on
`Set.Icc L U` (`L ≤ U`). -/
theorem sSup_affine_Icc_eq_max {L U a b : ℝ} (hLU : L ≤ U) :
    sSup ((fun lam : ℝ ↦ lam * a + (1 - lam) * b) '' Set.Icc L U) =
      max (L * a + (1 - L) * b) (U * a + (1 - U) * b) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total (L * a + (1 - L) * b) (U * a + (1 - U) * b) with h | h
    · rw [max_eq_right h]; exact ⟨U, ⟨hLU, le_rfl⟩, rfl⟩
    · rw [max_eq_left h]; exact ⟨L, ⟨le_rfl, hLU⟩, rfl⟩
  · rintro _ ⟨lam, ⟨h1, h2⟩, rfl⟩
    rcases le_total b a with hba | hab
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

/-- Bi-objective reduction: on `weightInterval L U` (`L ≤ U`), `worstWeightedObj` reduces to the
maximum of the two endpoint weighted sums. -/
theorem worstWeightedObj_weightInterval {X : Type*} {L U : ℝ} (hLU : L ≤ U)
    (J : X → Fin 2 → ℝ) (x : X) :
    worstWeightedObj (weightInterval L U) J x =
      max (L * J x 0 + (1 - L) * J x 1) (U * J x 0 + (1 - U) * J x 1) := by
  have himg :
      (fun w : Fin 2 → ℝ ↦ weightedObj w J x) '' weightInterval L U =
        (fun lam : ℝ ↦ lam * J x 0 + (1 - lam) * J x 1) '' Set.Icc L U := by
    rw [weightInterval_def, ← Set.image_comp]; congr 1; funext lam
    simp only [Function.comp_apply, weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [worstWeightedObj_apply, himg]
  exact sSup_affine_Icc_eq_max hLU

/-- The bi-objective break-even weight `Δc / (Δw + Δc)` lies strictly in `(0, 1)` whenever
`w₁ < w₂` and `c₂ < c₁`. -/
theorem breakEven_mem_Ioo {w₁ w₂ c₁ c₂ : ℝ} (hw : w₁ < w₂) (hc : c₂ < c₁) :
    (c₁ - c₂) / ((w₂ - w₁) + (c₁ - c₂)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < (w₂ - w₁) + (c₁ - c₂) := add_pos (sub_pos.mpr hw) (sub_pos.mpr hc)
  exact ⟨div_pos (sub_pos.mpr hc) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Equality of two competing bi-objective scalarizations at the break-even weight
`lamStar = (c₁ - c₂) / ((w₂ - w₁) + (c₁ - c₂))`. -/
theorem breakEven_eq {w₁ w₂ c₁ c₂ : ℝ} (hw : w₁ < w₂) (hc : c₂ < c₁) :
    let lamStar := (c₁ - c₂) / ((w₂ - w₁) + (c₁ - c₂))
    lamStar * w₁ + (1 - lamStar) * c₁ = lamStar * w₂ + (1 - lamStar) * c₂ := by
  intro lamStar
  have hden : (w₂ - w₁) + (c₁ - c₂) ≠ 0 := (add_pos (sub_pos.mpr hw) (sub_pos.mpr hc)).ne'
  dsimp only [lamStar]; field_simp [hden]; ring

/-- Below the break-even weight, `(w₂, c₂)` strictly beats `(w₁, c₁)`. -/
theorem breakEven_lt_iff {w₁ w₂ c₁ c₂ lam : ℝ} (hw : w₁ < w₂) (hc : c₂ < c₁) :
    lam < (c₁ - c₂) / ((w₂ - w₁) + (c₁ - c₂)) ↔
      lam * w₂ + (1 - lam) * c₂ < lam * w₁ + (1 - lam) * c₁ := by
  have hden : 0 < (w₂ - w₁) + (c₁ - c₂) := add_pos (sub_pos.mpr hw) (sub_pos.mpr hc)
  rw [lt_div_iff₀ hden]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Above the break-even weight, `(w₁, c₁)` strictly beats `(w₂, c₂)`. -/
theorem breakEven_gt_iff {w₁ w₂ c₁ c₂ lam : ℝ} (hw : w₁ < w₂) (hc : c₂ < c₁) :
    (c₁ - c₂) / ((w₂ - w₁) + (c₁ - c₂)) < lam ↔
      lam * w₁ + (1 - lam) * c₁ < lam * w₂ + (1 - lam) * c₂ := by
  have hden : 0 < (w₂ - w₁) + (c₁ - c₂) := add_pos (sub_pos.mpr hw) (sub_pos.mpr hc)
  rw [div_lt_iff₀ hden]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `weightedObj` form of equality at the bi-objective break-even weight. -/
theorem weightedObj_breakEven_eq {X : Type*} (J : X → Fin 2 → ℝ) {x₁ x₂ : X}
    (h0 : J x₁ 0 < J x₂ 0) (h1 : J x₂ 1 < J x₁ 1) :
    let lamStar := (J x₁ 1 - J x₂ 1) / ((J x₂ 0 - J x₁ 0) + (J x₁ 1 - J x₂ 1))
    weightedObj ![lamStar, 1 - lamStar] J x₁ = weightedObj ![lamStar, 1 - lamStar] J x₂ := by
  simp only [weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact breakEven_eq h0 h1

/-- `weightedObj` form of strict preference below the break-even weight. -/
theorem weightedObj_breakEven_lt_iff {X : Type*} (J : X → Fin 2 → ℝ) {x₁ x₂ : X} {lam : ℝ}
    (h0 : J x₁ 0 < J x₂ 0) (h1 : J x₂ 1 < J x₁ 1) :
    lam < (J x₁ 1 - J x₂ 1) / ((J x₂ 0 - J x₁ 0) + (J x₁ 1 - J x₂ 1)) ↔
      weightedObj ![lam, 1 - lam] J x₂ < weightedObj ![lam, 1 - lam] J x₁ := by
  simp only [weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact breakEven_lt_iff h0 h1

/-- `weightedObj` form of strict preference above the break-even weight. -/
theorem weightedObj_breakEven_gt_iff {X : Type*} (J : X → Fin 2 → ℝ) {x₁ x₂ : X} {lam : ℝ}
    (h0 : J x₁ 0 < J x₂ 0) (h1 : J x₂ 1 < J x₁ 1) :
    (J x₁ 1 - J x₂ 1) / ((J x₂ 0 - J x₁ 0) + (J x₁ 1 - J x₂ 1)) < lam ↔
      weightedObj ![lam, 1 - lam] J x₁ < weightedObj ![lam, 1 - lam] J x₂ := by
  simp only [weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact breakEven_gt_iff h0 h1

end BiObjectiveInterval

/-! ### Sample-mean linearity and robust comparison metrics -/

section MeanAndMetrics

variable {U ι : Type*} [Fintype ι]

/-- Sample-mean linearity: the arithmetic average of `weightedObj (w b) J u` across `K` weight
samples equals `weightedObj` evaluated at the coordinatewise sample mean weight vector. -/
theorem mean_weightedObj_eq_weightedObj_mean {K : ℕ} (w : Fin K → ι → ℝ) (J : U → ι → ℝ) (u : U) :
    (K : ℝ)⁻¹ * ∑ b : Fin K, weightedObj (w b) J u =
      weightedObj (fun i ↦ (K : ℝ)⁻¹ * ∑ b : Fin K, w b i) J u := by
  simp only [weightedObj_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, mul_assoc]

/-- Nonnegativity of the relative mean-weight objective loss
`(weightedObj wBar J xRW - weightedObj wBar J xMW) / weightedObj wBar J xMW` when `xMW` minimizes
`weightedObj wBar J` on `S`, `xRW ∈ S`, and `0 < weightedObj wBar J xMW`. -/
theorem mean_weightedObj_relativeLoss_nonneg {S : Set U} {wBar : ι → ℝ} {J : U → ι → ℝ}
    {xMW xRW : U} (hxRW : xRW ∈ S) (hminMW : IsMinOn (weightedObj wBar J) S xMW)
    (hpos : 0 < weightedObj wBar J xMW) :
    0 ≤ (weightedObj wBar J xRW - weightedObj wBar J xMW) / weightedObj wBar J xMW :=
  div_nonneg (sub_nonneg.mpr (hminMW hxRW)) hpos.le

/-- Nonnegativity of the relative worst-case gain
`(worstWeightedObj 𝒲 J xMW - worstWeightedObj 𝒲 J xRW) / worstWeightedObj 𝒲 J xMW` when `xRW`
minimizes `worstWeightedObj 𝒲 J` on `S`, `xMW ∈ S`, and `0 < worstWeightedObj 𝒲 J xMW`. -/
theorem worstWeightedObj_gain_nonneg {S : Set U} {𝒲 : Set (ι → ℝ)} {J : U → ι → ℝ}
    {xMW xRW : U} (hxMW : xMW ∈ S) (hminRW : IsMinOn (worstWeightedObj 𝒲 J) S xRW)
    (hpos : 0 < worstWeightedObj 𝒲 J xMW) :
    0 ≤ (worstWeightedObj 𝒲 J xMW - worstWeightedObj 𝒲 J xRW) / worstWeightedObj 𝒲 J xMW :=
  div_nonneg (sub_nonneg.mpr (hminRW hxMW)) hpos.le

end MeanAndMetrics

/-! ### Separating witnesses, pigeonhole sharpness, and non-convex-hull McRow selection -/

section Witnesses

/-- Positive witness: `(1 / 2, 1 / 2)` belongs to
`boxUncertaintySet ![1 / 4, 1 / 4] ![3 / 4, 3 / 4]`. -/
theorem mem_boxUncertaintySet_fin_two_witness :
    ![(1 / 2 : ℝ), 1 / 2] ∈ boxUncertaintySet ![(1 / 4 : ℝ), 1 / 4] ![(3 / 4 : ℝ), 3 / 4] := by
  simp only [mem_boxUncertaintySet_iff, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- Negative witness: `(1, 0)` does not belong to
`boxUncertaintySet ![1 / 4, 1 / 4] ![3 / 4, 3 / 4]`. -/
theorem not_mem_boxUncertaintySet_fin_two_witness :
    ![(1 : ℝ), 0] ∉ boxUncertaintySet ![(1 / 4 : ℝ), 1 / 4] ![(3 / 4 : ℝ), 3 / 4] := by
  simp only [mem_boxUncertaintySet_iff, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- Empty-box witness: `boxUncertaintySet ![2 / 3, 2 / 3] ![1, 1] = ∅` since the lower-bound sum
exceeds `1`. -/
theorem boxUncertaintySet_empty_fin_two_witness :
    boxUncertaintySet ![(2 / 3 : ℝ), 2 / 3] ![(1 : ℝ), 1] = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, boxUncertaintySet_nonempty_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Non-vacuity and non-tautology separation for `boxUncertaintySet` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_boxUncertaintySet_separation :
    (∃ w : Fin 2 → ℝ,
      w ∈ boxUncertaintySet ![(1 / 4 : ℝ), 1 / 4] ![(3 / 4 : ℝ), 3 / 4]) ∧
    (∃ w : Fin 2 → ℝ,
      w ∉ boxUncertaintySet ![(1 / 4 : ℝ), 1 / 4] ![(3 / 4 : ℝ), 3 / 4]) :=
  ⟨⟨![1 / 2, 1 / 2], mem_boxUncertaintySet_fin_two_witness⟩,
   ⟨![1, 0], not_mem_boxUncertaintySet_fin_two_witness⟩⟩

/-- Non-vacuity and non-tautology separation for `robustEpigraph` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_robustEpigraph_separation :
    (∃ p : (Fin 2 → ℝ) × ℝ,
      p ∈ robustEpigraph Set.univ (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ)) ∧
    (∃ p : (Fin 2 → ℝ) × ℝ,
      p ∉ robustEpigraph Set.univ (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ)) := by
  refine ⟨⟨(![1, 2], 2), ?_⟩, ⟨(![1, 2], 1), ?_⟩⟩
  · simp only [mem_robustEpigraph_iff, Set.mem_univ, true_and, mem_weightInterval_iff, Set.mem_Icc]
    rintro w ⟨lam, ⟨h0, h1⟩, rfl⟩
    simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · simp only [mem_robustEpigraph_iff, Set.mem_univ, true_and, mem_weightInterval_iff, Set.mem_Icc,
      not_forall, not_le]
    refine ⟨![0, 1], ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
    simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma orderStatistic_one_fin3 {x : Fin 3 → ℝ} (c : ℝ)
    (hle : ∀ b, x b ≤ c) (k₀ : Fin 3) (hge : ∀ b, b ≠ k₀ → c ≤ x b) :
    TauCeti.orderStatistic (1 : Fin 3) x = c := by
  refine le_antisymm ?_ (not_lt.mp ?_)
  · rw [TauCeti.orderStatistic_le_iff]
    have hcard : #{b : Fin 3 | x b ≤ c} = 3 := by
      rw [Finset.filter_true_of_mem fun b _ ↦ hle b, Finset.card_univ, Fintype.card_fin]
    omega
  · rw [TauCeti.orderStatistic_lt_iff]
    have hsub : (Finset.univ.filter fun b : Fin 3 ↦ x b < c) ⊆ {k₀} := fun b hb ↦ by
      rw [Finset.mem_singleton]
      by_contra hne
      exact not_lt_of_ge (hge b hne) (Finset.mem_filter.mp hb).2
    have hcard : #{b : Fin 3 | x b < c} ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton k₀)
    omega

/-- Sharpness counterexample for the empirical order-statistic pigeonhole bound: for `ι = Fin 3`,
`K = 3`, rank `1` (`Fintype.card (Fin 3) * 1 = 3 = K`), and the cyclic simplex sample
`![ ![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2] ]`, every coordinate median equals `1 / 2` and
their sum equals `3 / 2 > 1`. -/
theorem orderStatistic_sharpness_sum_eq :
    let w : Fin 3 → Fin 3 → ℝ :=
      ![ ![(1 / 2 : ℝ), 1 / 2, 0], ![(1 / 2 : ℝ), 0, 1 / 2], ![(0 : ℝ), 1 / 2, 1 / 2] ]
    (∀ b, (∀ i, 0 ≤ w b i) ∧ ∑ i, w b i = 1) ∧
    (∀ i, TauCeti.orderStatistic (1 : Fin 3) (w · i) = 1 / 2) ∧
    ∑ i : Fin 3, TauCeti.orderStatistic (1 : Fin 3) (w · i) = 3 / 2 := by
  intro w
  have hw : ∀ b, (∀ i, 0 ≤ w b i) ∧ ∑ i, w b i = 1 := fun b ↦ by
    fin_cases b <;> exact ⟨fun i ↦ by fin_cases i <;> norm_num [w],
      by simp [w, Fin.sum_univ_three]; norm_num⟩
  have hmed : ∀ i : Fin 3, TauCeti.orderStatistic (1 : Fin 3) (w · i) = 1 / 2 := fun i ↦ by
    fin_cases i
    · exact orderStatistic_one_fin3 (1 / 2) (fun b ↦ by fin_cases b <;> norm_num [w]) 2
        fun b hb ↦ by fin_cases b <;> simp_all [w]
    · exact orderStatistic_one_fin3 (1 / 2) (fun b ↦ by fin_cases b <;> norm_num [w]) 1
        fun b hb ↦ by fin_cases b <;> simp_all [w]
    · exact orderStatistic_one_fin3 (1 / 2) (fun b ↦ by fin_cases b <;> norm_num [w]) 0
        fun b hb ↦ by fin_cases b <;> simp_all [w]
  refine ⟨hw, hmed, ?_⟩
  simp only [hmed, Fin.sum_univ_three]; norm_num

/-- Sharpness emptiness consequence: in the `Fin 3` equality regime of
`orderStatistic_sharpness_sum_eq`, the resulting `boxUncertaintySet` is empty for every upper
bound vector `u : Fin 3 → ℝ`. -/
theorem orderStatistic_sharpness_box_empty (u : Fin 3 → ℝ) :
    let w : Fin 3 → Fin 3 → ℝ :=
      ![ ![(1 / 2 : ℝ), 1 / 2, 0], ![(1 / 2 : ℝ), 0, 1 / 2], ![(0 : ℝ), 1 / 2, 1 / 2] ]
    boxUncertaintySet (fun i ↦ TauCeti.orderStatistic (1 : Fin 3) (w · i)) u = ∅ := by
  intro w
  rw [← Set.not_nonempty_iff_eq_empty, boxUncertaintySet_nonempty_iff]
  rintro ⟨-, hl, -⟩
  obtain ⟨-, hmed, -⟩ := orderStatistic_sharpness_sum_eq
  change ∀ i : Fin 3, TauCeti.orderStatistic (1 : Fin 3) (w · i) = 1 / 2 at hmed
  have hmax : ∑ i : Fin 3, max 0 (TauCeti.orderStatistic (1 : Fin 3) (w · i)) = 3 / 2 := by
    simp only [hmed, Fin.sum_univ_three]; norm_num
  linarith

/-- Three-point discrete bi-objective feasible set `{(0, 1), (1, 0), (3 / 5, 3 / 5)}` separating
fixed weighted-sum scalarization from minimax robust (McRow) scalarization. -/
noncomputable def nonConvexHullSet : Set (Fin 2 → ℝ) :=
  {![(0 : ℝ), 1], ![(1 : ℝ), 0], ![(3 / 5 : ℝ), 3 / 5]}

theorem nonConvexHullSet_def :
    nonConvexHullSet = {![(0 : ℝ), 1], ![(1 : ℝ), 0], ![(3 / 5 : ℝ), 3 / 5]} := rfl

@[simp, grind =] theorem mem_nonConvexHullSet_iff {v : Fin 2 → ℝ} :
    v ∈ nonConvexHullSet ↔
      v = ![(0 : ℝ), 1] ∨ v = ![(1 : ℝ), 0] ∨ v = ![(3 / 5 : ℝ), 3 / 5] := by
  simp only [nonConvexHullSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The non-lower-convex-hull midpoint `(3 / 5, 3 / 5)` is Pareto efficient on
`nonConvexHullSet`. -/
theorem isEfficient_nonConvexHullSet_mid :
    IsEfficient nonConvexHullSet (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![(3 / 5 : ℝ), 3 / 5] := by
  refine ⟨by simp, fun v hv hlt ↦ ?_⟩
  obtain ⟨hle, -⟩ := Pi.lt_def.mp hlt
  rcases mem_nonConvexHullSet_iff.mp hv with rfl | rfl | rfl
  · have := hle 1; norm_num at this
  · have := hle 0; norm_num at this
  · exact lt_irrefl _ hlt

/-- The midpoint `(3 / 5, 3 / 5)` minimizes no fixed weighted sum with at least one strictly
positive coordinate on `nonConvexHullSet`. -/
theorem not_isMinOn_weightedObj_nonConvexHullSet_mid {w : Fin 2 → ℝ} (hw_pos : ∃ i, 0 < w i) :
    ¬ IsMinOn (weightedObj w (id : (Fin 2 → ℝ) → Fin 2 → ℝ)) nonConvexHullSet
        ![(3 / 5 : ℝ), 3 / 5] := by
  intro hmin
  have h1 := isMinOn_iff.mp hmin _ (mem_nonConvexHullSet_iff.mpr (Or.inl rfl))
  have h2 := isMinOn_iff.mp hmin _ (mem_nonConvexHullSet_iff.mpr (Or.inr (Or.inl rfl)))
  simp only [weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  obtain ⟨i, hi⟩ := hw_pos
  fin_cases i
  · change 0 < w 0 at hi; linarith
  · change 0 < w 1 at hi; linarith

/-- In particular, `(3 / 5, 3 / 5)` minimizes no fixed simplex weighted sum `![lam, 1 - lam]`
with `lam ∈ Set.Icc 0 1` on `nonConvexHullSet`. -/
theorem not_isMinOn_weightedObj_interval_nonConvexHullSet_mid {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ¬ IsMinOn (weightedObj ![lam, 1 - lam] (id : (Fin 2 → ℝ) → Fin 2 → ℝ)) nonConvexHullSet
        ![(3 / 5 : ℝ), 3 / 5] := by
  refine not_isMinOn_weightedObj_nonConvexHullSet_mid ?_
  rcases eq_or_lt_of_le hlam.1 with h0 | hpos
  · exact ⟨1, by dsimp; linarith⟩
  · exact ⟨0, hpos⟩

/-- Worst-case weighted-sum values on `nonConvexHullSet` over the full simplex `weightInterval 0 1`:
`(3 / 5, 3 / 5)` has value `3 / 5` while both extreme points have value `1`. -/
theorem worstWeightedObj_weightInterval_nonConvexHullSet_mid :
    worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![(3 / 5 : ℝ), 3 / 5] =
      3 / 5 ∧
    worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![(0 : ℝ), 1] = 1 ∧
    worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![(1 : ℝ), 0] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [worstWeightedObj_weightInterval (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- `(3 / 5, 3 / 5)` is the strict McRow minimizer on `nonConvexHullSet` over
`weightInterval 0 1`. -/
theorem isStrictMinOn_worstWeightedObj_nonConvexHullSet_mid :
    ∀ v ∈ nonConvexHullSet, v ≠ ![(3 / 5 : ℝ), 3 / 5] →
      worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![(3 / 5 : ℝ), 3 / 5] <
        worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ) v := by
  obtain ⟨hmid, h01, h10⟩ := worstWeightedObj_weightInterval_nonConvexHullSet_mid
  intro v hv hne
  rcases mem_nonConvexHullSet_iff.mp hv with rfl | rfl | rfl
  · rw [hmid, h01]; norm_num
  · rw [hmid, h10]; norm_num
  · exact absurd rfl hne

/-- `(3 / 5, 3 / 5)` is the unique McRow minimizer on `nonConvexHullSet` over `weightInterval 0 1`,
demonstrating that minimax robust scalarization can select Pareto-efficient points invisible to
every fixed weighted-sum scalarization. -/
theorem isUniqueMinOn_worstWeightedObj_nonConvexHullSet_mid :
    IsMinOn (worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ))
      nonConvexHullSet ![(3 / 5 : ℝ), 3 / 5] ∧
    ∀ v ∈ nonConvexHullSet,
      IsMinOn (worstWeightedObj (weightInterval 0 1) (id : (Fin 2 → ℝ) → Fin 2 → ℝ))
        nonConvexHullSet v → v = ![(3 / 5 : ℝ), 3 / 5] := by
  refine ⟨isMinOn_iff.mpr fun v hv ↦ ?_, fun v hv hmin ↦ ?_⟩
  · by_cases heq : v = ![(3 / 5 : ℝ), 3 / 5]
    · rw [heq]
    · exact (isStrictMinOn_worstWeightedObj_nonConvexHullSet_mid v hv heq).le
  · by_contra hne
    have hlt := isStrictMinOn_worstWeightedObj_nonConvexHullSet_mid v hv hne
    exact not_lt_of_ge (hmin (mem_nonConvexHullSet_iff.mpr (Or.inr (Or.inr rfl)))) hlt

end Witnesses

end Multiobjective
