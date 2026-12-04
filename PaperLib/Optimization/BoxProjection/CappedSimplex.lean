module

public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.FirstOrder.Dykstra.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Euclidean Projection onto Budget-Capped Nonnegative Orthants (Capped Simplices)

Euclidean projection onto the budget-capped nonnegative orthant (capped simplex / simplex ball)
$\Delta_{\le B}^\iota = \{x \in \mathbb{R}^\iota :
(\forall i,\, 0 \le x_i) \wedge \sum_i x_i \le B\}$
in `EuclideanSpace ℝ ι`:

1. **Capped simplex geometry**: `Optimization.cappedSimplex` with nonemptiness threshold
   `0 ≤ B` (`Optimization.cappedSimplex_nonempty_iff`), convexity, closedness, boundedness,
   compactness, completeness, and hyperplane intersection with `BoxProjection.budgetHyperplane`.
2. **Closed-form water-filling projection**: `Optimization.projCappedSimplex`, clipping via
   `BoxProjection.waterFillVec` at dual variable `0` when the unshifted clipped sum
   `BoxProjection.waterFillSum` is at most `B`, and delegating to
   `BoxProjection.boxSimplexProj` with strictly positive dual root
   `BoxProjection.waterFillDualRoot` otherwise.
3. **Variational, Hilbert, and non-expansiveness theory**: feasibility (`projCappedSimplex_mem`),
   Stampacchia variational inequality (`isVariationalInequalitySol_projCappedSimplex`),
   identification with `GameTheory.hilbertProjection` (`projCappedSimplex_eq_hilbertProjection`)
   and `Optimization.metricProj`, fixed-point characterization (`projCappedSimplex_eq_self`),
   unconditional idempotence (`projCappedSimplex_idem`), quadratic strong-convexity optimality,
   firm non-expansiveness, and unconditional global `1`-Lipschitz continuity
   (`lipschitzWith_one_projCappedSimplex`).
4. **Boyle–Dykstra alternating projection convergence**: splitting `cappedSimplex ι B` into
   `ProperCone.nonnegOrthant ι` and `Optimization.budgetHalfspace ι B`, closed-form halfspace
   projection (`Optimization.metricProj_budgetHalfspace_apply`), and strong norm convergence of
   `PaperLib.Optimization.dykstraPoint` iterates (`Optimization.dykstra_cappedSimplex_tendsto`).
5. **Two-dimensional witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` interior fixed-point
   (`projCappedSimplex_fin2_fixed_witness`) and trace-saturating exterior projection
   (`projCappedSimplex_fin2_saturated_eval`, `projCappedSimplex_fin2_saturated_witness`).

## Main declarations

- `Optimization.cappedSimplex`, `Optimization.cappedSimplex_def`,
  `Optimization.mem_cappedSimplex_iff`, `Optimization.zero_mem_cappedSimplex`,
  `Optimization.coord_le_of_mem_cappedSimplex`, `Optimization.cappedSimplex_nonempty_iff`,
  `Optimization.convex_cappedSimplex`, `Optimization.isClosed_cappedSimplex`,
  `Optimization.isBounded_cappedSimplex`, `Optimization.isCompact_cappedSimplex`,
  `Optimization.isComplete_cappedSimplex`, `Optimization.cappedSimplex_inter_budgetHyperplane_eq`.
- `Optimization.projCappedSimplex`, `Optimization.projCappedSimplex_def`,
  `Optimization.projCappedSimplex_of_waterFillSum_le`,
  `Optimization.projCappedSimplex_of_lt_waterFillSum`,
  `Optimization.projCappedSimplex_apply_of_waterFillSum_le`,
  `Optimization.projCappedSimplex_apply_of_lt_waterFillSum`,
  `Optimization.waterFillDualRoot_pos_of_lt_waterFillSum`,
  `Optimization.projCappedSimplex_nonneg`, `Optimization.sum_projCappedSimplex_le`,
  `Optimization.projCappedSimplex_mem`, `Optimization.projCappedSimplex_le_budget`,
  `Optimization.inner_sub_projCappedSimplex_le_zero`,
  `Optimization.isVariationalInequalitySol_projCappedSimplex`,
  `Optimization.projCappedSimplex_eq_hilbertProjection`,
  `Optimization.projCappedSimplex_eq_metricProj`, `Optimization.projCappedSimplex_eq_self`,
  `Optimization.projCappedSimplex_eq_self_iff`, `Optimization.projCappedSimplex_idem`,
  `Optimization.norm_projCappedSimplex_sub_sq_add_le`,
  `Optimization.isMinOn_half_norm_sq_projCappedSimplex`,
  `Optimization.norm_projCappedSimplex_sub_le_norm`,
  `Optimization.eq_projCappedSimplex_of_norm_sub_le`,
  `Optimization.norm_projCappedSimplex_sub_sq_le_inner`,
  `Optimization.lipschitzWith_one_projCappedSimplex`,
  `Optimization.norm_projCappedSimplex_sub_le`, `Optimization.continuous_projCappedSimplex`.
- `Optimization.budgetHalfspace`, `Optimization.budgetHalfspace_def`,
  `Optimization.mem_budgetHalfspace_iff`, `Optimization.zero_mem_budgetHalfspace`,
  `Optimization.convex_budgetHalfspace`, `Optimization.isClosed_budgetHalfspace`,
  `Optimization.metricProj_budgetHalfspace_apply`, `Optimization.cappedSimplexPair`,
  `Optimization.cappedSimplexPair_def`, `Optimization.cappedSimplexPair_zero`,
  `Optimization.cappedSimplexPair_one`, `Optimization.iInter_cappedSimplexPair`,
  `Optimization.dykstra_cappedSimplex_tendsto`,
  `Optimization.dykstraCycleEnd_cappedSimplex_tendsto`.
- `Optimization.projCappedSimplex_fin2_fixed_witness`,
  `Optimization.projCappedSimplex_fin2_saturated_eval`,
  `Optimization.projCappedSimplex_fin2_saturated_witness`.
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Budget-Capped Nonnegative Orthant and Geometric Permanence -/

section CappedSimplexSet

/-- Budget-capped nonnegative orthant (capped simplex / simplex ball) in `EuclideanSpace ℝ ι`:
`{x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B}`. -/
@[expose]
def cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B}

/-- Definitional unfolding of `Optimization.cappedSimplex`. -/
theorem cappedSimplex_def (ι : Type*) [Fintype ι] (B : ℝ) :
    cappedSimplex ι B = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B} :=
  rfl

/-- Membership characterization for `Optimization.cappedSimplex ι B`. -/
@[simp, grind =]
theorem mem_cappedSimplex_iff {ι : Type*} [Fintype ι] {B : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ cappedSimplex ι B ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B :=
  Iff.rfl

/-- When `0 ≤ B`, the origin `0` belongs to `Optimization.cappedSimplex ι B`. -/
theorem zero_mem_cappedSimplex (ι : Type*) [Fintype ι] {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ ι) ∈ cappedSimplex ι B :=
  ⟨fun _ ↦ le_rfl, by simpa using hB⟩

/-- Every coordinate of a point `x ∈ cappedSimplex ι B` is bounded above by `B`. -/
theorem coord_le_of_mem_cappedSimplex {ι : Type*} [Fintype ι] {B : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cappedSimplex ι B) (i : ι) : x i ≤ B :=
  (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- Exact nonemptiness characterization: `cappedSimplex ι B` is nonempty iff `0 ≤ B`. -/
theorem cappedSimplex_nonempty_iff (ι : Type*) [Fintype ι] (B : ℝ) :
    (cappedSimplex ι B).Nonempty ↔ 0 ≤ B :=
  ⟨fun ⟨_, hx⟩ ↦ (Finset.sum_nonneg fun i _ ↦ hx.1 i).trans hx.2,
    fun hB ↦ ⟨0, zero_mem_cappedSimplex ι hB⟩⟩

/-- Convexity of `Optimization.cappedSimplex ι B` in `EuclideanSpace ℝ ι`. -/
theorem convex_cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) :
    Convex ℝ (cappedSimplex ι B) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_cappedSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hB : a * B + b * B = B := by rw [← add_mul, hab, one_mul]
    nlinarith [hx.2, hy.2]

/-- Closedness of `Optimization.cappedSimplex ι B` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) :
    IsClosed (cappedSimplex ι B) := by
  have heq : cappedSimplex ι B =
      (⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x i}) ∩
        {x : EuclideanSpace ℝ ι | ∑ i, x i ≤ B} := by
    ext x
    simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const)

/-- Boundedness of `Optimization.cappedSimplex ι B` in `EuclideanSpace ℝ ι`. -/
theorem isBounded_cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) :
    Bornology.IsBounded (cappedSimplex ι B) := by
  let R : ℝ := √(Fintype.card ι : ℝ) * max B 0
  have hb : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    Metric.isBounded_closedBall
  refine hb.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (le_max_right B 0)
  refine le_of_sq_le_sq ?_ hR
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : x i ≤ max B 0 := (coord_le_of_mem_cappedSimplex hx i).trans (le_max_left B 0)
  exact pow_le_pow_left₀ (hx.1 i) hxi 2

/-- Compactness of `Optimization.cappedSimplex ι B` in `EuclideanSpace ℝ ι`. -/
theorem isCompact_cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) :
    IsCompact (cappedSimplex ι B) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cappedSimplex ι B)
    (isBounded_cappedSimplex ι B)

/-- Completeness of `Optimization.cappedSimplex ι B` in `EuclideanSpace ℝ ι`. -/
theorem isComplete_cappedSimplex (ι : Type*) [Fintype ι] (B : ℝ) :
    IsComplete (cappedSimplex ι B) :=
  (isCompact_cappedSimplex ι B).isComplete

/-- Intersecting `cappedSimplex ι B` with `BoxProjection.budgetHyperplane B` yields the uniform
box-constrained simplex `BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ B) B`. -/
theorem cappedSimplex_inter_budgetHyperplane_eq (ι : Type*) [Fintype ι] (B : ℝ) :
    cappedSimplex ι B ∩ BoxProjection.budgetHyperplane B =
      BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ B) B := by
  ext x
  simp only [Set.mem_inter_iff, mem_cappedSimplex_iff, BoxProjection.mem_budgetHyperplane_iff,
    BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
  refine ⟨fun ⟨⟨h0, _⟩, hsum⟩ ↦ ⟨fun i ↦ ⟨h0 i, ?_⟩, hsum⟩,
    fun ⟨h0B, hsum⟩ ↦ ⟨⟨fun i ↦ (h0B i).1, hsum.le⟩, hsum⟩⟩
  exact (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hsum.le

end CappedSimplexSet

/-! ### Closed-Form Water-Filling Projection and Variational Theory -/

section CappedSimplexProjection

/-- Closed-form water-filling projection onto the budget-capped nonnegative orthant
`cappedSimplex ι B`: clips coordinatewise to `[0, B]` via `BoxProjection.waterFillVec` at dual
variable `0` when the unshifted clipped sum `BoxProjection.waterFillSum` is at most `B`, and
applies `BoxProjection.boxSimplexProj` onto `[0, B]^ι ∩ {y | ∑ i, y i = B}` otherwise. -/
@[expose]
noncomputable def projCappedSimplex {ι : Type*} [Fintype ι] (B : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B then
    BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ B) x 0
  else
    BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ B) B x

/-- Definitional unfolding of `Optimization.projCappedSimplex`. -/
theorem projCappedSimplex_def {ι : Type*} [Fintype ι] (B : ℝ) (x : EuclideanSpace ℝ ι) :
    projCappedSimplex B x =
      if BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B then
        BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ B) x 0
      else
        BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ B) B x :=
  rfl

/-- Inactive-cap branch of `Optimization.projCappedSimplex`: when
`BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B`, `projCappedSimplex B x` agrees
with `BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ B) x 0`. -/
theorem projCappedSimplex_of_waterFillSum_le {ι : Type*} [Fintype ι] {B : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hsum : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B) :
    projCappedSimplex B x = BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ B) x 0 := by
  rw [projCappedSimplex_def, ite_eq_left hsum]

/-- Active-cap branch of `Optimization.projCappedSimplex`: when
`B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0`, `projCappedSimplex B x` agrees
with `BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ B) B x`. -/
theorem projCappedSimplex_of_lt_waterFillSum {ι : Type*} [Fintype ι] {B : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hsum : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0) :
    projCappedSimplex B x = BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ B) B x := by
  rw [projCappedSimplex_def, ite_eq_right (not_le.mpr hsum)]

/-- Coordinatewise formula for `Optimization.projCappedSimplex` in the inactive-cap branch. -/
theorem projCappedSimplex_apply_of_waterFillSum_le {ι : Type*} [Fintype ι] {B : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hsum : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B) (i : ι) :
    projCappedSimplex B x i = max 0 (min B (x i)) := by
  rw [projCappedSimplex_of_waterFillSum_le hsum, BoxProjection.waterFillVec_apply, sub_zero]

/-- Coordinatewise formula for `Optimization.projCappedSimplex` in the active-cap branch. -/
theorem projCappedSimplex_apply_of_lt_waterFillSum {ι : Type*} [Fintype ι] {B : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hsum : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0) (i : ι) :
    projCappedSimplex B x i =
      max 0 (min B (x i - BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ B) x B)) := by
  rw [projCappedSimplex_of_lt_waterFillSum hsum, BoxProjection.boxSimplexProj_apply]

private lemma boxSimplexSet_zero_const_nonempty_of_lt {ι : Type*} [Fintype ι] {B : ℝ}
    (hB : 0 ≤ B) {x : EuclideanSpace ℝ ι}
    (hsum : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0) :
    (BoxProjection.boxSimplexSet (fun _ : ι ↦ 0) (fun _ : ι ↦ B) B).Nonempty := by
  rw [BoxProjection.boxSimplexSet_nonempty_iff]
  refine ⟨fun _ ↦ hB, by simpa using hB, ?_⟩
  have hle : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ ∑ _i : ι, B := by
    rw [BoxProjection.waterFillSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [BoxProjection.waterFillVec_apply]
    exact max_le hB (min_le_left B (x i - 0))
  exact hsum.le.trans hle

/-- In the active-cap branch (`0 ≤ B` and `B < waterFillSum ... 0`), the canonical water-filling
dual multiplier `BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ B) x B` is strictly
positive. -/
theorem waterFillDualRoot_pos_of_lt_waterFillSum {ι : Type*} [Fintype ι] {B : ℝ}
    (hB : 0 ≤ B) {x : EuclideanSpace ℝ ι}
    (hsum : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0) :
    0 < BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ B) x B := by
  by_contra hle
  push Not at hle
  obtain ⟨hlu, hlB, hBu⟩ := BoxProjection.boxSimplexSet_nonempty_iff.mp
    (boxSimplexSet_zero_const_nonempty_of_lt hB hsum)
  have hroot : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x
      (BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ B) x B) = B :=
    BoxProjection.waterFillSum_waterFillDualRoot hlu hlB hBu x
  have hanti := BoxProjection.waterFillSum_antitone (fun _ : ι ↦ 0) (fun _ : ι ↦ B) x hle
  linarith

/-- Unconditional coordinatewise nonnegativity of `Optimization.projCappedSimplex B x`. -/
theorem projCappedSimplex_nonneg {ι : Type*} [Fintype ι] (B : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) : 0 ≤ projCappedSimplex B x i := by
  rw [projCappedSimplex_def]
  split_ifs
  · rw [BoxProjection.waterFillVec_apply]
    exact le_max_left _ _
  · rw [BoxProjection.boxSimplexProj_apply]
    exact le_max_left _ _

/-- Total-mass cap inequality `∑ i, projCappedSimplex B x i ≤ B` whenever `0 ≤ B`. -/
theorem sum_projCappedSimplex_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) : ∑ i, projCappedSimplex B x i ≤ B := by
  by_cases hsum : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B
  · rw [projCappedSimplex_of_waterFillSum_le hsum, ← BoxProjection.waterFillSum_def]
    exact hsum
  · have hlt : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 := lt_of_not_ge hsum
    rw [projCappedSimplex_of_lt_waterFillSum hlt]
    have hmem := BoxProjection.boxSimplexProj_mem
      (boxSimplexSet_zero_const_nonempty_of_lt hB hlt) x
    exact ((BoxProjection.mem_boxSimplexSet_iff.mp hmem).2).le

/-- Feasibility of `Optimization.projCappedSimplex B x` in `cappedSimplex ι B` whenever `0 ≤ B`. -/
theorem projCappedSimplex_mem {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) : projCappedSimplex B x ∈ cappedSimplex ι B :=
  ⟨projCappedSimplex_nonneg B x, sum_projCappedSimplex_le hB x⟩

/-- Coordinatewise upper bound `projCappedSimplex B x i ≤ B` whenever `0 ≤ B`. -/
theorem projCappedSimplex_le_budget {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) (i : ι) : projCappedSimplex B x i ≤ B :=
  coord_le_of_mem_cappedSimplex (projCappedSimplex_mem hB x) i

private lemma coord_clip_vi {B t y : ℝ} (hB : 0 ≤ B) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    (t - max 0 (min B t)) * (y - max 0 (min B t)) ≤ 0 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_left ((min_le_right B t).trans ht0)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht0) (sub_nonneg.mpr hy0)
  · rcases le_total t B with htB | htB
    · rw [min_eq_right htB, max_eq_right ht0, sub_self, zero_mul]
    · rw [min_eq_left htB, max_eq_right hB]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htB) (sub_nonpos.mpr hyB)

/-- Obtuse-angle variational inequality for `Optimization.projCappedSimplex`: whenever `0 ≤ B`,
`inner ℝ (x - projCappedSimplex B x) (y - projCappedSimplex B x) ≤ 0` for all
`y ∈ cappedSimplex ι B`. -/
theorem inner_sub_projCappedSimplex_le_zero {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ cappedSimplex ι B) :
    inner ℝ (x - projCappedSimplex B x) (y - projCappedSimplex B x) ≤ 0 := by
  have hyB : ∀ i, y i ≤ B := coord_le_of_mem_cappedSimplex hy
  by_cases hsum : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 ≤ B
  · rw [projCappedSimplex_of_waterFillSum_le hsum]
    set p := BoxProjection.waterFillVec (fun _ ↦ 0) (fun _ ↦ B) x 0
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hp : p i = max 0 (min B (x i)) := by simp [p, BoxProjection.waterFillVec_apply]
    rw [hp, mul_comm]
    exact coord_clip_vi hB (hy.1 i) (hyB i)
  · have hlt : B < BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x 0 := lt_of_not_ge hsum
    rw [projCappedSimplex_of_lt_waterFillSum hlt]
    set lam := BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ B) x B
    have hlam_pos : 0 < lam := waterFillDualRoot_pos_of_lt_waterFillSum hB hlt
    obtain ⟨hlu, hlB, hBu⟩ := BoxProjection.boxSimplexSet_nonempty_iff.mp
      (boxSimplexSet_zero_const_nonempty_of_lt hB hlt)
    have hroot : BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ B) x lam = B :=
      BoxProjection.waterFillSum_waterFillDualRoot hlu hlB hBu x
    set p := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ B) B x
    have hp_sum : ∑ i, p i = B := by
      simpa [p, BoxProjection.boxSimplexProj_def, BoxProjection.waterFillSum_def] using hroot
    have hinner : inner ℝ (x - p) (y - p) =
        ∑ i, ((x i - lam) - p i) * (y i - p i) + lam * (∑ i, y i - B) := by
      simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      have hsum_lam : ∑ i, lam * (y i - p i) = lam * (∑ i, y i - B) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum]
      calc ∑ i, (y i - p i) * (x i - p i)
          = ∑ i, (((x i - lam) - p i) * (y i - p i) + lam * (y i - p i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, ((x i - lam) - p i) * (y i - p i)) + ∑ i, lam * (y i - p i) :=
              Finset.sum_add_distrib
        _ = (∑ i, ((x i - lam) - p i) * (y i - p i)) + lam * (∑ i, y i - B) := by
              rw [hsum_lam]
    have hterm1 : ∑ i, ((x i - lam) - p i) * (y i - p i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      have hp : p i = max 0 (min B (x i - lam)) := BoxProjection.boxSimplexProj_apply _ _ _ _ i
      rw [hp]
      exact coord_clip_vi hB (hy.1 i) (hyB i)
    have hterm2 : lam * (∑ i, y i - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr hy.2)
    linarith

/-- Stampacchia variational inequality characterization: whenever `0 ≤ B`,
`projCappedSimplex B x` solves `VI(cappedSimplex ι B, y ↦ y - x)`. -/
theorem isVariationalInequalitySol_projCappedSimplex {ι : Type*} [Fintype ι] {B : ℝ}
    (hB : 0 ≤ B) (x : EuclideanSpace ℝ ι) :
    GameTheory.IsVariationalInequalitySol (cappedSimplex ι B) (fun y ↦ y - x)
      (projCappedSimplex B x) := by
  refine ⟨projCappedSimplex_mem hB x, fun y hy ↦ ?_⟩
  have hle := inner_sub_projCappedSimplex_le_zero hB x hy
  dsimp only
  rwa [show projCappedSimplex B x - x = -(x - projCappedSimplex B x) by abel,
    inner_neg_left, neg_nonneg]

/-- Identification of `Optimization.projCappedSimplex` with `GameTheory.hilbertProjection` on
`cappedSimplex ι B`. -/
theorem projCappedSimplex_eq_hilbertProjection {ι : Type*} [Fintype ι] {B : ℝ}
    (hne : (cappedSimplex ι B).Nonempty) (x : EuclideanSpace ℝ ι) :
    projCappedSimplex B x = GameTheory.hilbertProjection (cappedSimplex ι B) hne
      (isComplete_cappedSimplex ι B) (convex_cappedSimplex ι B) x := by
  have hB : 0 ≤ B := (cappedSimplex_nonempty_iff ι B).mp hne
  exact (GameTheory.eq_hilbertProjection_iff hne (isComplete_cappedSimplex ι B)
    (convex_cappedSimplex ι B)).mpr
    ⟨projCappedSimplex_mem hB x, fun _ hy ↦ inner_sub_projCappedSimplex_le_zero hB x hy⟩

/-- Identification of `Optimization.projCappedSimplex` with `Optimization.metricProj` whenever
`0 ≤ B`. -/
theorem projCappedSimplex_eq_metricProj {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) :
    projCappedSimplex B x = metricProj (cappedSimplex ι B) x := by
  have hne : (cappedSimplex ι B).Nonempty := (cappedSimplex_nonempty_iff ι B).mpr hB
  rw [projCappedSimplex_eq_hilbertProjection hne x,
    metricProj_eq_hilbertProjection hne (isClosed_cappedSimplex ι B) (convex_cappedSimplex ι B)]

/-- Fixed-point property: every point `x ∈ cappedSimplex ι B` is fixed by
`Optimization.projCappedSimplex B`. -/
@[simp]
theorem projCappedSimplex_eq_self {ι : Type*} [Fintype ι] {B : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cappedSimplex ι B) : projCappedSimplex B x = x := by
  have hne : (cappedSimplex ι B).Nonempty := ⟨x, hx⟩
  rw [projCappedSimplex_eq_hilbertProjection hne x]
  exact GameTheory.hilbertProjection_eq_self hne (isComplete_cappedSimplex ι B)
    (convex_cappedSimplex ι B) hx

/-- Fixed-point equivalence: for `0 ≤ B`, `projCappedSimplex B x = x` iff
`x ∈ cappedSimplex ι B`. -/
theorem projCappedSimplex_eq_self_iff {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    {x : EuclideanSpace ℝ ι} : projCappedSimplex B x = x ↔ x ∈ cappedSimplex ι B :=
  ⟨fun hx ↦ hx ▸ projCappedSimplex_mem hB x, projCappedSimplex_eq_self⟩

private lemma projCappedSimplex_eq_zero_of_neg {ι : Type*} [Fintype ι] {B : ℝ}
    (hB : B < 0) (x : EuclideanSpace ℝ ι) : projCappedSimplex B x = 0 := by
  ext i
  rw [projCappedSimplex_def]
  split_ifs
  · rw [BoxProjection.waterFillVec_apply]
    simp [(min_le_left B _).trans hB.le]
  · rw [BoxProjection.boxSimplexProj_apply]
    simp [(min_le_left B _).trans hB.le]

/-- Unconditional idempotence of `Optimization.projCappedSimplex B` for all `B : ℝ`. -/
@[simp, grind =]
theorem projCappedSimplex_idem {ι : Type*} [Fintype ι] (B : ℝ) (x : EuclideanSpace ℝ ι) :
    projCappedSimplex B (projCappedSimplex B x) = projCappedSimplex B x := by
  rcases le_or_gt 0 B with hB | hB
  · exact projCappedSimplex_eq_self (projCappedSimplex_mem hB x)
  · rw [projCappedSimplex_eq_zero_of_neg hB, projCappedSimplex_eq_zero_of_neg hB]

/-- Quadratic strong-convexity gap: whenever `0 ≤ B` and `y ∈ cappedSimplex ι B`,
`‖projCappedSimplex B x - x‖ ^ 2 + ‖y - projCappedSimplex B x‖ ^ 2 ≤ ‖y - x‖ ^ 2`. -/
theorem norm_projCappedSimplex_sub_sq_add_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ cappedSimplex ι B) :
    ‖projCappedSimplex B x - x‖ ^ 2 + ‖y - projCappedSimplex B x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have hvi := inner_sub_projCappedSimplex_le_zero hB x hy
  set p := projCappedSimplex B x
  have hexp : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * inner ℝ (x - p) (y - p) + ‖x - p‖ ^ 2 := by
    rw [show y - x = (y - p) - (x - p) by abel, norm_sub_sq_real, real_inner_comm]
  rw [norm_sub_rev p x]
  linarith

/-- Global quadratic optimality of `Optimization.projCappedSimplex B x` on `cappedSimplex ι B`. -/
theorem isMinOn_half_norm_sq_projCappedSimplex {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) :
    IsMinOn (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖y - x‖ ^ 2)
      (cappedSimplex ι B) (projCappedSimplex B x) := by
  refine isMinOn_iff.mpr fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (norm_projCappedSimplex_sub_sq_add_le hB x hy)

/-- Global Euclidean distance optimality of `Optimization.projCappedSimplex B x` on
`cappedSimplex ι B`. -/
theorem norm_projCappedSimplex_sub_le_norm {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ cappedSimplex ι B) :
    ‖projCappedSimplex B x - x‖ ≤ ‖y - x‖ :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (norm_projCappedSimplex_sub_sq_add_le hB x hy))
    (norm_nonneg _)

/-- Strict uniqueness of the nearest point in `cappedSimplex ι B`: any feasible `y` with
`‖y - x‖ ≤ ‖projCappedSimplex B x - x‖` equals `projCappedSimplex B x`. -/
theorem eq_projCappedSimplex_of_norm_sub_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    {x y : EuclideanSpace ℝ ι} (hy : y ∈ cappedSimplex ι B)
    (hle : ‖y - x‖ ≤ ‖projCappedSimplex B x - x‖) :
    y = projCappedSimplex B x := by
  have hsq : ‖y - x‖ ^ 2 ≤ ‖projCappedSimplex B x - x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hgap : ‖y - projCappedSimplex B x‖ ^ 2 ≤ 0 := by
    linarith [norm_projCappedSimplex_sub_sq_add_le hB x hy]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (y - projCappedSimplex B x)]) (norm_nonneg _)))

/-- Firm non-expansiveness of `Optimization.projCappedSimplex B` whenever `0 ≤ B`. -/
theorem norm_projCappedSimplex_sub_sq_le_inner {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x y : EuclideanSpace ℝ ι) :
    ‖projCappedSimplex B x - projCappedSimplex B y‖ ^ 2 ≤
      inner ℝ (x - y) (projCappedSimplex B x - projCappedSimplex B y) := by
  have hne : (cappedSimplex ι B).Nonempty := (cappedSimplex_nonempty_iff ι B).mpr hB
  rw [projCappedSimplex_eq_hilbertProjection hne x, projCappedSimplex_eq_hilbertProjection hne y]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hne
    (isComplete_cappedSimplex ι B) (convex_cappedSimplex ι B) x y

/-- Unconditional global `1`-Lipschitz continuity (non-expansiveness) of
`Optimization.projCappedSimplex B` for every `B : ℝ`. -/
theorem lipschitzWith_one_projCappedSimplex {ι : Type*} [Fintype ι] (B : ℝ) :
    LipschitzWith 1 (projCappedSimplex (ι := ι) B) := by
  rcases le_or_gt 0 B with hB | hB
  · have hne : (cappedSimplex ι B).Nonempty := (cappedSimplex_nonempty_iff ι B).mpr hB
    rw [show projCappedSimplex (ι := ι) B = GameTheory.hilbertProjection (cappedSimplex ι B) hne
      (isComplete_cappedSimplex ι B) (convex_cappedSimplex ι B) from
      funext (projCappedSimplex_eq_hilbertProjection hne)]
    exact GameTheory.lipschitzWith_one_hilbertProjection (cappedSimplex ι B) hne
      (isComplete_cappedSimplex ι B) (convex_cappedSimplex ι B)
  · rw [show projCappedSimplex (ι := ι) B = fun _ ↦ 0 from
      funext (projCappedSimplex_eq_zero_of_neg hB)]
    exact (LipschitzWith.const 0).weaken zero_le_one

/-- Global Euclidean norm non-expansiveness
`‖projCappedSimplex B x - projCappedSimplex B y‖ ≤ ‖x - y‖`. -/
theorem norm_projCappedSimplex_sub_le {ι : Type*} [Fintype ι] (B : ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ‖projCappedSimplex B x - projCappedSimplex B y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_projCappedSimplex (ι := ι) B).dist_le_mul x y

/-- Global continuity of `Optimization.projCappedSimplex B` for every `B : ℝ`. -/
theorem continuous_projCappedSimplex {ι : Type*} [Fintype ι] (B : ℝ) :
    Continuous (projCappedSimplex (ι := ι) B) :=
  (lipschitzWith_one_projCappedSimplex (ι := ι) B).continuous

end CappedSimplexProjection

/-! ### Boyle–Dykstra Alternating Projection Convergence -/

section DykstraAlternating

/-- Closed trace-budget halfspace `{x : EuclideanSpace ℝ ι | ∑ i, x i ≤ B}`. -/
@[expose]
def budgetHalfspace (ι : Type*) [Fintype ι] (B : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∑ i, x i ≤ B}

/-- Definitional unfolding of `Optimization.budgetHalfspace`. -/
theorem budgetHalfspace_def (ι : Type*) [Fintype ι] (B : ℝ) :
    budgetHalfspace ι B = {x | ∑ i, x i ≤ B} :=
  rfl

/-- Membership characterization for `Optimization.budgetHalfspace ι B`. -/
@[simp, grind =]
theorem mem_budgetHalfspace_iff {ι : Type*} [Fintype ι] {B : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ budgetHalfspace ι B ↔ ∑ i, x i ≤ B :=
  Iff.rfl

/-- When `0 ≤ B`, the origin `0` lies in `Optimization.budgetHalfspace ι B`. -/
theorem zero_mem_budgetHalfspace (ι : Type*) [Fintype ι] {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ ι) ∈ budgetHalfspace ι B := by
  simpa using hB

/-- Convexity of `Optimization.budgetHalfspace ι B` in `EuclideanSpace ℝ ι`. -/
theorem convex_budgetHalfspace (ι : Type*) [Fintype ι] (B : ℝ) :
    Convex ℝ (budgetHalfspace ι B) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_budgetHalfspace_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
  have hB : a * B + b * B = B := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Closedness of `Optimization.budgetHalfspace ι B` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_budgetHalfspace (ι : Type*) [Fintype ι] (B : ℝ) :
    IsClosed (budgetHalfspace ι B) :=
  isClosed_le (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const

/-- Closed-form coordinatewise metric projection onto `Optimization.budgetHalfspace ι B` for a
nonempty finite index type `ι`:
`metricProj (budgetHalfspace ι B) x i = x i - max 0 (∑ j, x j - B) / |ι|`. -/
theorem metricProj_budgetHalfspace_apply {ι : Type*} [Fintype ι] [Nonempty ι] (B : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    metricProj (budgetHalfspace ι B) x i =
      x i - max 0 ((∑ j, x j) - B) / (Fintype.card ι : ℝ) := by
  set s : ℝ := ∑ j, x j
  set c : ℝ := max 0 (s - B) / (Fintype.card ι : ℝ)
  let p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ x j - c
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_sum : ∑ j, p j = s - max 0 (s - B) := by
    simp only [p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard_pos.ne']
  have hp_mem : p ∈ budgetHalfspace ι B := by
    rw [mem_budgetHalfspace_iff, hp_sum]
    rcases le_total s B with hsB | hsB
    · rw [max_eq_left (sub_nonpos.mpr hsB), sub_zero]
      exact hsB
    · rw [max_eq_right (sub_nonneg.mpr hsB), sub_sub_cancel]
  have hp_eq : p = metricProj (budgetHalfspace ι B) x := by
    refine (eq_metricProj_iff ⟨p, hp_mem⟩ (isClosed_budgetHalfspace ι B)
      (convex_budgetHalfspace ι B)).mpr ⟨hp_mem, fun y hy ↦ ?_⟩
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hxp : ∀ j, x j - p j = c := fun j ↦ by simp [p]
    have hinner : ∑ j, (y j - p j) * (x j - p j) = c * ((∑ j, y j) - (s - max 0 (s - B))) := by
      simp_rw [hxp, ← Finset.sum_mul, Finset.sum_sub_distrib, hp_sum, mul_comm]
    rw [hinner]
    rcases le_total s B with hsB | hsB
    · have hc0 : c = 0 := by simp [c, sub_nonpos.mpr hsB]
      rw [hc0, zero_mul]
    · have hc_nn : 0 ≤ c := div_nonneg (le_max_left _ _) hcard_pos.le
      rw [max_eq_right (sub_nonneg.mpr hsB), sub_sub_cancel]
      exact mul_nonpos_of_nonneg_of_nonpos hc_nn (sub_nonpos.mpr hy)
  rw [← hp_eq]

/-- Two-set splitting of `cappedSimplex ι B` into the nonnegative orthant
`ProperCone.nonnegOrthant ι` (index `0`) and the budget halfspace `budgetHalfspace ι B`
(index `1`). -/
@[expose]
def cappedSimplexPair (ι : Type*) [Fintype ι] (B : ℝ) : Fin 2 → Set (EuclideanSpace ℝ ι) :=
  ![(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)), budgetHalfspace ι B]

/-- Definitional unfolding of `Optimization.cappedSimplexPair`. -/
theorem cappedSimplexPair_def (ι : Type*) [Fintype ι] (B : ℝ) :
    cappedSimplexPair ι B =
      ![(ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)), budgetHalfspace ι B] :=
  rfl

/-- First constraint set in `Optimization.cappedSimplexPair ι B` is the nonnegative orthant. -/
@[simp, grind =]
theorem cappedSimplexPair_zero (ι : Type*) [Fintype ι] (B : ℝ) :
    cappedSimplexPair ι B 0 = (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
  rfl

/-- Second constraint set in `Optimization.cappedSimplexPair ι B` is `budgetHalfspace ι B`. -/
@[simp, grind =]
theorem cappedSimplexPair_one (ι : Type*) [Fintype ι] (B : ℝ) :
    cappedSimplexPair ι B 1 = budgetHalfspace ι B :=
  rfl

/-- The intersection of `Optimization.cappedSimplexPair ι B` equals `cappedSimplex ι B`. -/
theorem iInter_cappedSimplexPair (ι : Type*) [Fintype ι] (B : ℝ) :
    (⋂ j : Fin 2, cappedSimplexPair ι B j) = cappedSimplex ι B := by
  ext x
  simp only [Set.mem_iInter, Fin.forall_fin_two, cappedSimplexPair_zero,
    cappedSimplexPair_one, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff,
    mem_budgetHalfspace_iff, mem_cappedSimplex_iff]

private lemma cappedSimplexPair_nonempty_closed_convex (ι : Type*) [Fintype ι] {B : ℝ}
    (hB : 0 ≤ B) (j : Fin 2) :
    (cappedSimplexPair ι B j).Nonempty ∧ IsClosed (cappedSimplexPair ι B j) ∧
      Convex ℝ (cappedSimplexPair ι B j) := by
  fin_cases j
  · exact ⟨(ProperCone.nonnegOrthant ι).nonempty, (ProperCone.nonnegOrthant ι).isClosed,
      (ProperCone.nonnegOrthant ι).convex⟩
  · exact ⟨⟨0, zero_mem_budgetHalfspace ι hB⟩, isClosed_budgetHalfspace ι B,
      convex_budgetHalfspace ι B⟩

/-- Strong convergence of Boyle–Dykstra linearized alternating projections
`PaperLib.Optimization.dykstraPoint` onto `(ProperCone.nonnegOrthant ι, budgetHalfspace ι B)` to
`Optimization.projCappedSimplex B x₀`. -/
theorem dykstra_cappedSimplex_tendsto {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (PaperLib.Optimization.dykstraPoint (cappedSimplexPair ι B) x₀) atTop
      (𝓝 (projCappedSimplex B x₀)) := by
  have hne : (⋂ j : Fin 2, cappedSimplexPair ι B j).Nonempty := by
    rw [iInter_cappedSimplexPair]
    exact (cappedSimplex_nonempty_iff ι B).mpr hB
  have htend := PaperLib.Optimization.tendsto_dykstraPoint_metricProj_iInter
    (cappedSimplexPair_nonempty_closed_convex ι hB) hne x₀
  rwa [iInter_cappedSimplexPair, ← projCappedSimplex_eq_metricProj hB x₀] at htend

/-- Strong convergence of Boyle–Dykstra cycle-end iterates
`PaperLib.Optimization.dykstraCycleEnd` onto
`(ProperCone.nonnegOrthant ι, budgetHalfspace ι B)` to `Optimization.projCappedSimplex B x₀`. -/
theorem dykstraCycleEnd_cappedSimplex_tendsto {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (PaperLib.Optimization.dykstraCycleEnd (cappedSimplexPair ι B) x₀) atTop
      (𝓝 (projCappedSimplex B x₀)) := by
  have hne : (⋂ j : Fin 2, cappedSimplexPair ι B j).Nonempty := by
    rw [iInter_cappedSimplexPair]
    exact (cappedSimplex_nonempty_iff ι B).mpr hB
  have htend := PaperLib.Optimization.tendsto_dykstraCycleEnd_metricProj_iInter
    (cappedSimplexPair_nonempty_closed_convex ι hB) hne x₀
  rwa [iInter_cappedSimplexPair, ← projCappedSimplex_eq_metricProj hB x₀] at htend

end DykstraAlternating

/-! ### Concrete Two-Dimensional Witnesses -/

section TwoDimWitnesses

/-- Concrete interior fixed-point witness in `cappedSimplex (Fin 2) 2`: the strictly positive
sub-budget point `(1 / 2, 1)` lies strictly inside `cappedSimplex (Fin 2) 2` and is fixed by
`projCappedSimplex 2`. -/
theorem projCappedSimplex_fin2_fixed_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (∀ i, 0 < x i) ∧
      ∑ i, x i < 2 ∧
      x ∈ cappedSimplex (Fin 2) 2 ∧
      projCappedSimplex 2 x = x := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1]
  have hx_mem : x ∈ cappedSimplex (Fin 2) 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x, Fin.sum_univ_two]; norm_num⟩
  exact ⟨x, fun i ↦ by fin_cases i <;> norm_num [x],
    by simp [x, Fin.sum_univ_two]; norm_num, hx_mem, projCappedSimplex_eq_self hx_mem⟩

/-- Exact evaluation of `projCappedSimplex 2` on the exterior point `(5 / 2, 3 / 2)`, yielding
`(3 / 2, 1 / 2)` via dual root `λ = 1`. -/
theorem projCappedSimplex_fin2_saturated_eval :
    projCappedSimplex 2 (!₂[5 / 2, 3 / 2] : EuclideanSpace ℝ (Fin 2)) = !₂[3 / 2, 1 / 2] := by
  have hsum0 : (2 : ℝ) <
      BoxProjection.waterFillSum (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 2) !₂[5 / 2, 3 / 2] 0 := by
    simp only [BoxProjection.waterFillSum_def, Fin.sum_univ_two, BoxProjection.waterFillVec_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlu : ∀ i : Fin 2, (0 : ℝ) ≤ 2 := fun _ ↦ by norm_num
  have hsum1 : BoxProjection.waterFillSum (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 2)
      !₂[5 / 2, 3 / 2] 1 = 2 := by
    simp only [BoxProjection.waterFillSum_def, Fin.sum_univ_two, BoxProjection.waterFillVec_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [projCappedSimplex_of_lt_waterFillSum hsum0,
    ← BoxProjection.waterFillVec_eq_boxSimplexProj hlu hsum1]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Concrete trace-saturating exterior witness in `EuclideanSpace ℝ (Fin 2)`: the point
`(5 / 2, 3 / 2)` lies outside `cappedSimplex (Fin 2) 2`, and its projection `(3 / 2, 1 / 2)` lies
in `cappedSimplex (Fin 2) 2` and saturates the trace bound `∑ i, y i = 2`. -/
theorem projCappedSimplex_fin2_saturated_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      x ∉ cappedSimplex (Fin 2) 2 ∧
      projCappedSimplex 2 x ∈ cappedSimplex (Fin 2) 2 ∧
      ∑ i, projCappedSimplex 2 x i = 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[5 / 2, 3 / 2]
  have hx_out : x ∉ cappedSimplex (Fin 2) 2 := by
    intro hx
    have hs := hx.2
    simp only [x, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    norm_num at hs
  refine ⟨x, hx_out, projCappedSimplex_mem (by norm_num) x, ?_⟩
  rw [projCappedSimplex_fin2_saturated_eval]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end TwoDimWitnesses

end Optimization

end
