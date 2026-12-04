/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Boundary Tubes

This module defines the closed $\varepsilon$-boundary tube `PaperLib.Metric.boundaryTube ε E` of a
subset `E` of a pseudo-extended metric space `X`,
$$E^{+\varepsilon} = \mathrm{cthickening}\,\varepsilon\,(\partial E) =
\{x \in X \mid \mathrm{infEDist}(x, \partial E) \le \varepsilon\},$$
and develops its topological, measure-theoretic, and Euclidean scaling properties needed for
aperiodic order, van Hove sequences, and bounded-distance equivalence estimates.

## Main declarations

- `PaperLib.Metric.boundaryTube`, `PaperLib.Metric.boundaryTube_def`,
  `PaperLib.Metric.mem_boundaryTube_iff`: closed $\varepsilon$-thickening of `frontier E`.
- `PaperLib.Metric.isClosed_boundaryTube`, `PaperLib.Metric.measurableSet_boundaryTube`,
  `PaperLib.Metric.boundaryTube_empty`, `PaperLib.Metric.boundaryTube_univ`,
  `PaperLib.Metric.boundaryTube_compl`, `PaperLib.Metric.boundaryTube_of_nonpos`,
  `PaperLib.Metric.boundaryTube_zero`, `PaperLib.Metric.frontier_subset_boundaryTube`,
  `PaperLib.Metric.frontier_boundaryTube_subset`, `PaperLib.Metric.boundaryTube_mono_radius`,
  `PaperLib.Metric.boundaryTube_boundaryTube_subset`:
  closedness, measurability, degeneracies, monotonicity, and iterated-tube nesting.
- `PaperLib.Metric.mem_boundaryTube_iff_infDist_le`, `PaperLib.Metric.mem_boundaryTube_of_dist_le`,
  `PaperLib.Metric.closedBall_subset_boundaryTube`,
  `PaperLib.Metric.boundaryTube_eq_biUnion_closedBall`,
  `PaperLib.Metric.mem_boundaryTube_iff_exists_dist_le`, `PaperLib.Metric.isBounded_boundaryTube`,
  `PaperLib.Metric.isCompact_boundaryTube`, `PaperLib.Metric.measure_boundaryTube_lt_top`,
  `PaperLib.Metric.measure_boundaryTube_ne_top`: metric distance characterization, closed-ball
  union, boundedness, compactness, and finiteness of measure.
- `PaperLib.Metric.frontier_smul`, `PaperLib.Metric.frontier_vadd`,
  `PaperLib.Metric.boundaryTube_vadd`, `PaperLib.Metric.boundaryTube_neg`,
  `PaperLib.Metric.frontier_smul₀`, `PaperLib.Metric.boundaryTube_smul_of_pos`,
  `PaperLib.Metric.smul_boundaryTube_of_pos`: translation, reflection, and positive-dilation
  equivariance.
- `PaperLib.Metric.vadd_sdiff_subset_boundaryTube`,
  `PaperLib.Metric.sdiff_vadd_subset_boundaryTube`,
  `PaperLib.Metric.sdiff_vadd_subset_boundaryTube_self`,
  `PaperLib.Metric.symmDiff_vadd_subset_boundaryTube`:
  symmetric-difference containment in boundary tubes under bounded translations.
- `PaperLib.Metric.addHaar_boundaryTube_le_mul`, `PaperLib.Metric.measure_boundaryTube_le_mul`,
  `PaperLib.Metric.measureReal_boundaryTube_le_mul`,
  `PaperLib.Metric.measureReal_boundaryTube_le_max_one_pow`:
  standard Lean axioms scaling bound $\mu(E^{+\ell}) \le \ell^d \mu(E^{+1})$ for $\ell \ge 1$ via
  tie-broken Voronoi-cell translations on finite $\varepsilon$-nets, avoiding Kneser–Poulsen.
- `PaperLib.Metric.boundaryTube_singleton_zero`,
  `PaperLib.Metric.measure_boundaryTube_singleton_zero`,
  `PaperLib.Metric.not_measureReal_boundaryTube_le_mul_half`:
  positive equality witness and negative sharpness witness showing `1 ≤ ℓ` is necessary.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric Set Filter Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace symmDiff

namespace PaperLib.Metric

section EquivarianceFrontier

/-- Scalar multiplication by a group element acting continuously commutes with `frontier`. -/
@[to_additive
/-- Translation by an additive group element acting continuously commutes with `frontier`. -/]
theorem frontier_smul {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [ContinuousConstSMul G X] (g : G) (s : Set X) :
    frontier (g • s) = g • frontier s := by
  rw [← Set.image_smul, ← Set.image_smul]
  exact ((Homeomorph.smul g).image_frontier s).symm

end EquivarianceFrontier

/-! ### 1. Definition and basic metric properties -/

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The closed `ε`-boundary tube of a set `E ⊆ X`, defined as the closed `ε`-thickening
`Metric.cthickening ε (frontier E)` of its topological boundary. -/
@[expose] def boundaryTube (ε : ℝ) (E : Set X) : Set X :=
  cthickening ε (frontier E)

/-- Definitional unfolding of `PaperLib.Metric.boundaryTube` as
`Metric.cthickening ε (frontier E)`. -/
theorem boundaryTube_def (ε : ℝ) (E : Set X) :
    boundaryTube ε E = cthickening ε (frontier E) :=
  rfl

/-- Membership characterization of `PaperLib.Metric.boundaryTube` via `Metric.infEDist`. -/
@[simp, grind =]
theorem mem_boundaryTube_iff {ε : ℝ} {E : Set X} {x : X} :
    x ∈ boundaryTube ε E ↔ infEDist x (frontier E) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Every boundary tube is closed. -/
theorem isClosed_boundaryTube {ε : ℝ} {E : Set X} : IsClosed (boundaryTube ε E) :=
  isClosed_cthickening

/-- Every boundary tube in a Borel space is measurable. -/
@[measurability]
theorem measurableSet_boundaryTube [MeasurableSpace X] [BorelSpace X] {ε : ℝ} {E : Set X} :
    MeasurableSet (boundaryTube ε E) :=
  isClosed_boundaryTube.measurableSet

/-- The boundary tube of the empty set is empty. -/
@[simp]
theorem boundaryTube_empty (ε : ℝ) : boundaryTube ε (∅ : Set X) = ∅ := by
  simp [boundaryTube_def]

/-- The boundary tube of the whole space is empty. -/
@[simp]
theorem boundaryTube_univ (ε : ℝ) : boundaryTube ε (univ : Set X) = ∅ := by
  simp [boundaryTube_def]

/-- Taking complements preserves boundary tubes. -/
@[simp]
theorem boundaryTube_compl (ε : ℝ) (E : Set X) : boundaryTube ε Eᶜ = boundaryTube ε E := by
  simp [boundaryTube_def]

/-- For nonpositive radius `ε ≤ 0`, the boundary tube collapses to the frontier. -/
theorem boundaryTube_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (E : Set X) :
    boundaryTube ε E = frontier E := by
  rw [boundaryTube_def, cthickening_of_nonpos hε, isClosed_frontier.closure_eq]

/-- The `0`-boundary tube of a set is its frontier. -/
@[simp]
theorem boundaryTube_zero (E : Set X) : boundaryTube 0 E = frontier E :=
  boundaryTube_of_nonpos le_rfl E

/-- The frontier of a set lies in every boundary tube of the set. -/
theorem frontier_subset_boundaryTube (ε : ℝ) (E : Set X) :
    frontier E ⊆ boundaryTube ε E :=
  self_subset_cthickening (frontier E)

/-- The frontier of a boundary tube lies inside the boundary tube itself. -/
theorem frontier_boundaryTube_subset (ε : ℝ) (E : Set X) :
    frontier (boundaryTube ε E) ⊆ boundaryTube ε E :=
  isClosed_boundaryTube.frontier_subset

/-- Boundary tubes are monotone in the radius. -/
@[gcongr]
theorem boundaryTube_mono_radius {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (E : Set X) :
    boundaryTube ε₁ E ⊆ boundaryTube ε₂ E :=
  cthickening_mono hε (frontier E)

/-- Iterated boundary tubes nest inside the tube of summed radii when both radii are
nonnegative. -/
theorem boundaryTube_boundaryTube_subset {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) (E : Set X) :
    boundaryTube r (boundaryTube ℓ E) ⊆ boundaryTube (ℓ + r) E := by
  rw [boundaryTube_def, boundaryTube_def, add_comm ℓ r]
  refine (cthickening_subset_of_subset r (frontier_boundaryTube_subset ℓ E)).trans ?_
  exact cthickening_cthickening_subset hr hℓ (frontier E)

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- For nonnegative radius `0 ≤ ε` and nonempty frontier, membership in `boundaryTube ε E` holds
iff `infDist x (frontier E) ≤ ε`. -/
theorem mem_boundaryTube_iff_infDist_le {E : Set X} (hE : (frontier E).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) {x : X} :
    x ∈ boundaryTube ε E ↔ infDist x (frontier E) ≤ ε :=
  TauCeti.mem_cthickening_iff_infDist_le hE hε

/-- Any point within distance `ε` of a frontier point of `E` belongs to `boundaryTube ε E`. -/
theorem mem_boundaryTube_of_dist_le {x y : X} {ε : ℝ} {E : Set X}
    (hy : y ∈ frontier E) (hxy : dist x y ≤ ε) :
    x ∈ boundaryTube ε E :=
  mem_cthickening_of_dist_le x y ε (frontier E) hy hxy

/-- Every closed ball of radius `ε` centered on `frontier E` lies in `boundaryTube ε E`. -/
theorem closedBall_subset_boundaryTube {y : X} {E : Set X} (hy : y ∈ frontier E) (ε : ℝ) :
    closedBall y ε ⊆ boundaryTube ε E :=
  closedBall_subset_cthickening hy ε

/-- In a proper metric space, a nonnegative boundary tube equals the union of closed `ε`-balls
centered along `frontier E`. -/
theorem boundaryTube_eq_biUnion_closedBall [ProperSpace X] (E : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryTube ε E = ⋃ x ∈ frontier E, closedBall x ε :=
  isClosed_frontier.cthickening_eq_biUnion_closedBall hε

/-- In a proper metric space, for `0 ≤ ε`, `x ∈ boundaryTube ε E` iff `x` has distance at most
`ε` to some frontier point of `E`. -/
theorem mem_boundaryTube_iff_exists_dist_le [ProperSpace X] {E : Set X}
    {ε : ℝ} (hε : 0 ≤ ε) {x : X} :
    x ∈ boundaryTube ε E ↔ ∃ y ∈ frontier E, dist x y ≤ ε := by
  simp [boundaryTube_eq_biUnion_closedBall E hε, mem_closedBall]

/-- Every boundary tube of a bounded set is bounded. -/
theorem isBounded_boundaryTube {ε : ℝ} {E : Set X} (hE : IsBounded E) :
    IsBounded (boundaryTube ε E) :=
  (hE.closure.subset frontier_subset_closure).cthickening

/-- In a proper metric space, every boundary tube of a bounded set is compact. -/
theorem isCompact_boundaryTube [ProperSpace X] {ε : ℝ} {E : Set X} (hE : IsBounded E) :
    IsCompact (boundaryTube ε E) :=
  isCompact_of_isClosed_isBounded isClosed_boundaryTube (isBounded_boundaryTube hE)

/-- In a proper metric space, every boundary tube of a bounded set has finite measure under any
measure finite on compacts. -/
theorem measure_boundaryTube_lt_top [ProperSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {ε : ℝ} {E : Set X} (hE : IsBounded E) :
    μ (boundaryTube ε E) < ⊤ :=
  (isBounded_boundaryTube hE).measure_lt_top

/-- In a proper metric space, every boundary tube of a bounded set has non-top measure under any
measure finite on compacts. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem measure_boundaryTube_ne_top [ProperSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {ε : ℝ} {E : Set X} (hE : IsBounded E) :
    μ (boundaryTube ε E) ≠ ⊤ :=
  (measure_boundaryTube_lt_top hE).ne

end PseudoMetric

/-! ### 2. Translation, reflection, and dilation equivariance -/

section Equivariance

/-- Isometric translation commutes with taking boundary tubes. -/
@[simp]
theorem boundaryTube_vadd {G X : Type*} [PseudoEMetricSpace X] [AddGroup G] [AddAction G X]
    [IsIsometricVAdd G X] (ε : ℝ) (g : G) (E : Set X) :
    boundaryTube ε (g +ᵥ E) = g +ᵥ boundaryTube ε E := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_boundaryTube_iff, mem_boundaryTube_iff, frontier_vadd]
  have h : infEDist x (g +ᵥ frontier E) = infEDist (-g +ᵥ x) (frontier E) := by
    calc infEDist x (g +ᵥ frontier E)
        = infEDist (-g +ᵥ x) (-g +ᵥ (g +ᵥ frontier E)) := (infEDist_vadd (-g) x _).symm
      _ = infEDist (-g +ᵥ x) (frontier E) := by simp
  rw [h]

/-- Negation commutes with taking boundary tubes in a seminormed commutative group. -/
@[simp]
theorem boundaryTube_neg {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (s : Set E) :
    boundaryTube ε (-s) = -boundaryTube ε s := by
  rw [boundaryTube_def, boundaryTube_def, neg_cthickening]
  have hfr : frontier (-s) = -frontier s := by
    rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
    exact ((Homeomorph.neg E).image_frontier s).symm
  rw [hfr]

/-- Nonzero scalar multiplication commutes with `frontier`. -/
theorem frontier_smul₀ {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (s : Set E) :
    frontier (c • s) = c • frontier s := by
  rw [← Set.image_smul, ← Set.image_smul]
  exact ((Homeomorph.smulOfNeZero c hc).image_frontier s).symm

/-- Scaling a set by `c > 0` scales its boundary tube by `c`. -/
theorem boundaryTube_smul_of_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (ε : ℝ) (s : Set E) :
    boundaryTube ε (c • s) = c • boundaryTube (ε / c) s := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_boundaryTube_iff, mem_boundaryTube_iff,
    frontier_smul₀ hc.ne']
  have hinf : infEDist x (c • frontier s) = ‖c‖₊ • infEDist (c⁻¹ • x) (frontier s) := by
    calc infEDist x (c • frontier s)
        = infEDist (c • (c⁻¹ • x)) (c • frontier s) := by rw [smul_inv_smul₀ hc.ne']
      _ = ‖c‖₊ • infEDist (c⁻¹ • x) (frontier s) := infEDist_smul₀ hc.ne' _ _
  have hnn : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hc.le]
  have hmul : ENNReal.ofReal ε = ‖c‖₊ • ENNReal.ofReal (ε / c) := by
    rw [ENNReal.smul_def, smul_eq_mul, hnn, ← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [hinf, hmul, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  have hc0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simp [hc.ne']
  exact ENNReal.mul_le_mul_iff_right hc0 ENNReal.coe_ne_top

/-- Translating a boundary tube under positive scalar multiplication pulls the dilation inside. -/
theorem smul_boundaryTube_of_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (ε : ℝ) (s : Set E) :
    c • boundaryTube ε s = boundaryTube (c * ε) (c • s) := by
  rw [boundaryTube_smul_of_pos hc, mul_div_cancel_left₀ _ hc.ne']

end Equivariance

/-! ### 3. Symmetric-difference containment under bounded translations -/

section SymmDiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points in `(x +ᵥ s) \ s` lie within distance `‖x‖` of `frontier s`, hence in `boundaryTube ℓ s`
whenever `‖x‖ ≤ ℓ`. -/
theorem vadd_sdiff_subset_boundaryTube {x : E} {ℓ : ℝ} (hx : ‖x‖ ≤ ℓ) (s : Set E) :
    (x +ᵥ s) \ s ⊆ boundaryTube ℓ s := by
  intro y hy
  obtain ⟨hy_vadd, hy_not⟩ := hy
  have hy_sub : y - x ∈ s := by
    simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, sub_eq_add_neg,
      add_comm] using hy_vadd
  let γ : ℝ → E := fun t ↦ (y - x) + t • x
  have hγ_cont : Continuous γ := by fun_prop
  have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hγ0 : γ 0 = y - x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  obtain ⟨p, hp_img, hp_fr⟩ := hconn.inter_frontier_nonempty
    ⟨y - x, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, hy_sub⟩
    ⟨y, ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, hy_not⟩
  obtain ⟨t, ht, rfl⟩ := hp_img
  refine mem_boundaryTube_of_dist_le hp_fr ?_
  have hdiff : y - γ t = (1 - t) • x := by
    calc y - ((y - x) + t • x) = x - t • x := by abel
      _ = (1 - t) • x := by rw [sub_smul, one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  calc (1 - t) * ‖x‖ ≤ 1 * ‖x‖ := by
        gcongr
        linarith [ht.1]
    _ = ‖x‖ := one_mul _
    _ ≤ ℓ := hx

/-- Points in `s \ (x +ᵥ s)` lie in `boundaryTube ℓ (x +ᵥ s)` whenever `‖x‖ ≤ ℓ`. -/
theorem sdiff_vadd_subset_boundaryTube {x : E} {ℓ : ℝ} (hx : ‖x‖ ≤ ℓ) (s : Set E) :
    s \ (x +ᵥ s) ⊆ boundaryTube ℓ (x +ᵥ s) := by
  have h := vadd_sdiff_subset_boundaryTube (x := -x) (ℓ := ℓ) (by simpa using hx) (x +ᵥ s)
  simpa using h

/-- Points in `s \ (x +ᵥ s)` also lie directly in `boundaryTube ℓ s` whenever `‖x‖ ≤ ℓ`. -/
theorem sdiff_vadd_subset_boundaryTube_self {x : E} {ℓ : ℝ} (hx : ‖x‖ ≤ ℓ) (s : Set E) :
    s \ (x +ᵥ s) ⊆ boundaryTube ℓ s := by
  have hvadd : (x +ᵥ sᶜ) \ sᶜ = s \ (x +ᵥ s) := by
    ext y
    simp [mem_vadd_set_iff_neg_vadd_mem, and_comm]
  have h := vadd_sdiff_subset_boundaryTube hx sᶜ
  rwa [hvadd, boundaryTube_compl] at h

/-- The symmetric difference `symmDiff s (x +ᵥ s)` is contained in `boundaryTube ℓ s` whenever
`‖x‖ ≤ ℓ`. -/
theorem symmDiff_vadd_subset_boundaryTube {x : E} {ℓ : ℝ} (hx : ‖x‖ ≤ ℓ) (s : Set E) :
    symmDiff s (x +ᵥ s) ⊆ boundaryTube ℓ s :=
  union_subset (sdiff_vadd_subset_boundaryTube_self hx s) (vadd_sdiff_subset_boundaryTube hx s)

end SymmDiff

/-! ### 4. Volume scaling bound via tie-broken Voronoi translations -/

section VolumeScaling

private lemma cthickening_eq_iInter_one_add_inv {X : Type*} [PseudoEMetricSpace X] (K : Set X) :
    cthickening 1 K = ⋂ k : ℕ, cthickening (1 + 1 / ((k : ℝ) + 1)) K := by
  refine Subset.antisymm
    (subset_iInter fun k ↦ cthickening_mono (le_add_of_nonneg_right (by positivity)) K) ?_
  intro x hx
  rw [mem_cthickening_iff]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
  have hxk : infEDist x K ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) :=
    mem_cthickening_iff.1 (mem_iInter.1 hx k)
  calc infEDist x K ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := hxk
    _ ≤ ENNReal.ofReal (1 + (δ : ℝ)) :=
      ENNReal.ofReal_le_ofReal (by linarith [hk])
    _ = ENNReal.ofReal 1 + (δ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add zero_le_one δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma cthickening_smul_one_eq_of_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (S : Set E) :
    cthickening c (c • S) = c • cthickening 1 S := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_cthickening_iff, mem_cthickening_iff]
  have hinf : infEDist x (c • S) = ‖c‖₊ • infEDist (c⁻¹ • x) S := by
    calc infEDist x (c • S)
        = infEDist (c • (c⁻¹ • x)) (c • S) := by rw [smul_inv_smul₀ hc.ne']
      _ = ‖c‖₊ • infEDist (c⁻¹ • x) S := infEDist_smul₀ hc.ne' _ _
  have hnn : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hc.le]
  rw [hinf, ENNReal.smul_def, smul_eq_mul, hnn, ENNReal.ofReal_one]
  simpa only [mul_one] using
    ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal c) (b := infEDist (c⁻¹ • x) S) (c := 1)
      (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

private lemma voronoi_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z z' xi xj : E} (hzi : dist z xi ≤ dist z xj) (hzj : dist z' xj ≤ dist z' xi) :
    0 ≤ ⟪z - z', xi - xj⟫ := by
  have h1 : ‖z - xi‖ ^ 2 ≤ ‖z - xj‖ ^ 2 := by
    simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hzi 2
  have h2 : ‖z' - xj‖ ^ 2 ≤ ‖z' - xi‖ ^ 2 := by
    simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hzj 2
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1 h2
  have hsum : ‖z - z'‖ ^ 2 ≥ 0 := sq_nonneg _
  have hlin : ⟪z - z', xi - xj⟫ =
      (⟪z, xi⟫ - ⟪z, xj⟫) + (⟪z', xj⟫ - ⟪z', xi⟫) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  linarith [hsum]

private lemma addHaar_cthickening_one_smul_inv_le_add_eps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {ℓ : ℝ} (hℓ : 1 < ℓ) {ε : ℝ} (hε : 0 < ε) :
    μ (cthickening 1 (ℓ⁻¹ • K)) ≤ μ (cthickening (1 + ε) K) := by
  have hℓpos : 0 < ℓ := zero_lt_one.trans hℓ
  let S : Set E := ℓ⁻¹ • K
  have hS : IsCompact S := hK.smul ℓ⁻¹
  have hSne : S.Nonempty := hKne.smul_set
  have hℓS : ℓ • S = K := by
    simp [S, smul_smul, mul_inv_cancel₀ hℓpos.ne']
  obtain ⟨t, htS, htfin, htcov⟩ := hS.finite_cover_balls hε
  let F : Finset E := htfin.toFinset
  have hFS : (F : Set E) ⊆ S := by simpa [F] using htS
  have hFcov : S ⊆ ⋃ y ∈ F, ball y ε := by simpa [F] using htcov
  have hFne : F.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨y, hyF, -⟩ := mem_iUnion₂.1 (hFcov hs₀)
    exact ⟨y, hyF⟩
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let x : Fin (Fintype.card F) → E := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_mem : ∀ i, x i ∈ S := fun i ↦ hFS (e i).2
  have hx_cov : S ⊆ ⋃ i, ball (x i) ε := fun s hs ↦ by
    obtain ⟨y, hyF, hsy⟩ := mem_iUnion₂.1 (hFcov hs)
    refine mem_iUnion.2 ⟨e.symm ⟨y, hyF⟩, ?_⟩
    simpa [x] using hsy
  have hcard_pos : 0 < Fintype.card F := Fintype.card_pos_iff.2 hFne.coe_sort
  have hFin_ne : (Finset.univ : Finset (Fin (Fintype.card F))).Nonempty :=
    ⟨⟨0, hcard_pos⟩, Finset.mem_univ _⟩
  let A : Fin (Fintype.card F) → Set E := fun i ↦
    cthickening 1 S ∩ (⋂ j : Fin (Fintype.card F), {z | dist z (x i) ≤ dist z (x j)}) ∩
      (⋂ j : Fin (Fintype.card F), ⋂ (_ : j < i), {z | dist z (x i) < dist z (x j)})
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    refine ((isClosed_cthickening.measurableSet).inter ?_).inter ?_
    · refine MeasurableSet.iInter fun j ↦ ?_
      exact (isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet
    · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet
  have hA_union : ⋃ i, A i = cthickening 1 S := by
    refine Subset.antisymm (iUnion_subset fun i ↦ inter_subset_left.trans inter_subset_left) ?_
    intro z hz
    let minCands : Finset (Fin (Fintype.card F)) :=
      Finset.univ.filter fun i ↦ ∀ j, dist z (x i) ≤ dist z (x j)
    have hmin_ne : minCands.Nonempty := by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist z (x j)) hFin_ne
      exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ _)⟩⟩
    let i := minCands.min' hmin_ne
    have hi_mem := Finset.min'_mem minCands hmin_ne
    have hi_le : ∀ j, dist z (x i) ≤ dist z (x j) := (Finset.mem_filter.1 hi_mem).2
    refine mem_iUnion.2 ⟨i, ⟨⟨hz, mem_iInter.2 hi_le⟩, mem_iInter₂.2 fun j hji ↦ ?_⟩⟩
    change dist z (x i) < dist z (x j)
    by_contra! hle
    have hj_mem : j ∈ minCands := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k ↦
      hle.trans (hi_le k)⟩
    exact (Finset.min'_le minCands j hj_mem).not_gt hji
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
    dsimp only
    rw [disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : dist z (x i) ≤ dist z (x j) := mem_iInter.1 hzi.1.2 j
      have hlt' : dist z (x j) < dist z (x i) := mem_iInter₂.1 hzj.2 i hlt
      exact hlt'.not_ge hle
    · have hle : dist z (x j) ≤ dist z (x i) := mem_iInter.1 hzj.1.2 i
      have hlt' : dist z (x i) < dist z (x j) := mem_iInter₂.1 hzi.2 j hgt
      exact hlt'.not_ge hle
  let T : Fin (Fintype.card F) → E → E := fun i z ↦ (ℓ - 1) • x i + z
  have hT_sub : ∀ i, T i '' A i ⊆ cthickening (1 + ε) K := by
    intro i y hy
    obtain ⟨z, hzA, rfl⟩ := hy
    have hzS : z ∈ cthickening 1 S := hzA.1.1
    rw [hS.cthickening_eq_biUnion_closedBall zero_le_one] at hzS
    obtain ⟨s, hsS, hzs⟩ := mem_iUnion₂.1 hzS
    obtain ⟨k, hsk⟩ := mem_iUnion.1 (hx_cov hsS)
    have hz_le : dist z (x i) ≤ 1 + ε := by
      calc dist z (x i) ≤ dist z (x k) := mem_iInter.1 hzA.1.2 k
        _ ≤ dist z s + dist s (x k) := dist_triangle z s (x k)
        _ ≤ 1 + ε := add_le_add (mem_closedBall.1 hzs) (mem_ball.1 hsk).le
    refine mem_cthickening_of_dist_le (T i z) (ℓ • x i) (1 + ε) K ?_ ?_
    · rw [← hℓS]
      exact Set.smul_mem_smul_set (hx_mem i)
    · have hdiff : T i z - ℓ • x i = z - x i := by
        dsimp only [T]
        rw [sub_smul, one_smul]
        abel
      rwa [dist_eq_norm, hdiff, ← dist_eq_norm]
  have hT_disj : Pairwise fun i j ↦ Disjoint (T i '' A i) (T j '' A j) := fun i j hij ↦ by
    dsimp only
    rw [disjoint_left]
    rintro y ⟨z, hzA, rfl⟩ ⟨z', hz'A, hzz'⟩
    have hzi : dist z (x i) ≤ dist z (x j) := mem_iInter.1 hzA.1.2 j
    have hzj : dist z' (x j) ≤ dist z' (x i) := mem_iInter.1 hz'A.1.2 i
    have hinner : 0 ≤ ⟪z - z', x i - x j⟫ := voronoi_inner_nonneg hzi hzj
    have hdiff : T i z - T j z' = (z - z') + (ℓ - 1) • (x i - x j) := by
      dsimp only [T]
      rw [smul_sub]
      abel
    have hzero : ‖(z - z') + (ℓ - 1) • (x i - x j)‖ ^ 2 = 0 := by
      rw [← hdiff, ← hzz', sub_self, norm_zero, sq, mul_zero]
    have hpos : 0 < ‖(z - z') + (ℓ - 1) • (x i - x j)‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hℓ.le), mul_pow]
      have hc : 0 < ℓ - 1 := sub_pos.2 hℓ
      have hv : 0 < ‖x i - x j‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx_inj.ne hij)))
      have hterm1 : 0 ≤ ‖z - z'‖ ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ 2 * ((ℓ - 1) * ⟪z - z', x i - x j⟫) :=
        mul_nonneg zero_le_two (mul_nonneg hc.le hinner)
      have hterm3 : 0 < (ℓ - 1) ^ 2 * ‖x i - x j‖ ^ 2 := mul_pos (sq_pos_of_pos hc) hv
      linarith
    exact hpos.ne' hzero
  have hT_meas : ∀ i, MeasurableSet (T i '' A i) := fun i ↦
    (Homeomorph.addLeft ((ℓ - 1) • x i)).measurableEmbedding.measurableSet_image.2 (hA_meas i)
  have hT_vol : ∀ i, μ (T i '' A i) = μ (A i) := fun i ↦ by
    simp only [T, image_add_left, measure_preimage_add]
  calc μ (cthickening 1 S)
      = μ (⋃ i, A i) := by rw [hA_union]
    _ = ∑ i, μ (A i) := (measure_iUnion hA_disj hA_meas).trans (tsum_fintype _)
    _ = ∑ i, μ (T i '' A i) := by simp_rw [hT_vol]
    _ = μ (⋃ i, T i '' A i) := ((measure_iUnion hT_disj hT_meas).trans (tsum_fintype _)).symm
    _ ≤ μ (cthickening (1 + ε) K) := measure_mono (iUnion_subset hT_sub)

private lemma addHaar_cthickening_one_smul_inv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    μ (cthickening 1 (ℓ⁻¹ • K)) ≤ μ (cthickening 1 K) := by
  rcases hℓ.eq_or_lt with rfl | hℓlt
  · simp
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rw [cthickening_eq_iInter_one_add_inv K]
  let U : ℕ → Set E := fun k ↦ cthickening (1 + 1 / ((k : ℝ) + 1)) K
  have hU_anti : Antitone U := fun m n hmn ↦ cthickening_mono (by
    gcongr) K
  have hU_meas : ∀ k, NullMeasurableSet (U k) μ := fun k ↦
    isClosed_cthickening.measurableSet.nullMeasurableSet
  have hU_fin : ∃ k, μ (U k) ≠ ⊤ := ⟨0, hK.cthickening.measure_lt_top.ne⟩
  rw [hU_anti.measure_iInter hU_meas hU_fin]
  refine le_iInf fun k ↦ ?_
  exact addHaar_cthickening_one_smul_inv_le_add_eps μ hK hKne hℓlt (by positivity)

/-- standard Lean axioms scaling inequality for boundary tubes under any additive Haar measure on a
finite-dimensional real inner product space: for `1 ≤ ℓ` and bounded `s`,
`μ (boundaryTube ℓ s) ≤ ENNReal.ofReal (ℓ ^ Module.finrank ℝ E) * μ (boundaryTube 1 s)`. -/
theorem addHaar_boundaryTube_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {s : Set E} (hs : IsBounded s) :
    μ (boundaryTube ℓ s) ≤ ENNReal.ofReal (ℓ ^ Module.finrank ℝ E) * μ (boundaryTube 1 s) := by
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hfr_cpt : IsCompact (frontier s) :=
    hs.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let S : Set E := ℓ⁻¹ • frontier s
  have hℓS : ℓ • S = frontier s := by
    simp [S, smul_smul, mul_inv_cancel₀ hℓpos.ne']
  rw [boundaryTube_def, boundaryTube_def]
  nth_rw 1 [← hℓS]
  rw [cthickening_smul_one_eq_of_pos hℓpos S, Measure.addHaar_smul_of_nonneg μ hℓpos.le]
  exact mul_le_mul_of_nonneg_left (addHaar_cthickening_one_smul_inv_le μ hfr_cpt hℓ) zero_le

/-- Standard Lean axioms scaling inequality for boundary tubes in `EuclideanSpace ℝ (Fin d)`:
for `1 ≤ ℓ` and bounded `E`,
`volume (boundaryTube ℓ E) ≤ ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 E)`. -/
theorem measure_boundaryTube_le_mul {d : ℕ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    volume (boundaryTube ℓ E) ≤ ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 E) := by
  simpa only [finrank_euclideanSpace_fin] using addHaar_boundaryTube_le_mul volume hℓ hE

/-- Real-valued scaling inequality for boundary tubes in `EuclideanSpace ℝ (Fin d)`: for `1 ≤ ℓ`
and bounded `E`, `volume.real (boundaryTube ℓ E) ≤ ℓ ^ d * volume.real (boundaryTube 1 E)`. -/
theorem measureReal_boundaryTube_le_mul {d : ℕ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    volume.real (boundaryTube ℓ E) ≤ ℓ ^ d * volume.real (boundaryTube 1 E) := by
  have hle := measure_boundaryTube_le_mul hℓ hE
  have hℓ_nonneg : 0 ≤ ℓ ^ d := pow_nonneg (zero_le_one.trans hℓ) d
  have hfin1 : volume (boundaryTube 1 E) ≠ ⊤ := measure_boundaryTube_ne_top hE
  have hfin : ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 E) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1
  calc volume.real (boundaryTube ℓ E)
      = (volume (boundaryTube ℓ E)).toReal := rfl
    _ ≤ (ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 E)).toReal :=
      ENNReal.toReal_mono hfin hle
    _ = ℓ ^ d * volume.real (boundaryTube 1 E) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ_nonneg, Measure.real_def]

/-- Unified boundary-tube volume scaling bound in `EuclideanSpace ℝ (Fin d)` valid for any
radius `ℓ : ℝ` via `(max 1 ℓ) ^ d`. -/
theorem measureReal_boundaryTube_le_max_one_pow {d : ℕ} (ℓ : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    volume.real (boundaryTube ℓ E) ≤ (max 1 ℓ) ^ d * volume.real (boundaryTube 1 E) := by
  rcases le_total ℓ 1 with hle | hle
  · rw [max_eq_left hle, one_pow, one_mul]
    exact measureReal_mono (boundaryTube_mono_radius hle E) (measure_boundaryTube_ne_top hE)
  · rw [max_eq_right hle]
    exact measureReal_boundaryTube_le_mul hle hE

end VolumeScaling

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- In any nontrivial real normed space, the `ε`-boundary tube of `{0}` for `ε ≥ 0` is the
closed ball `closedBall 0 ε`. -/
theorem boundaryTube_singleton_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryTube ε ({0} : Set E) = closedBall (0 : E) ε := by
  have hfr : frontier ({0} : Set E) = ({0} : Set E) := by
    rw [frontier, isClosed_singleton.closure_eq, interior_singleton, sdiff_empty]
  rw [boundaryTube_def, hfr, cthickening_singleton 0 hε]

/-- Positive equality witness: for `E = {0}` in `EuclideanSpace ℝ (Fin d)`,
`volume (boundaryTube ℓ {0}) = ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 {0})` for `ℓ ≥ 1`. -/
theorem measure_boundaryTube_singleton_zero (d : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    volume (boundaryTube ℓ ({0} : Set (EuclideanSpace ℝ (Fin d)))) =
      ENNReal.ofReal (ℓ ^ d) * volume (boundaryTube 1 ({0} : Set (EuclideanSpace ℝ (Fin d)))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : ({0} : Set (EuclideanSpace ℝ (Fin 0))) = univ :=
      Subsingleton.eq_univ_of_nonempty (singleton_nonempty 0)
    simp [huniv]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩
    have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
    have hcb : closedBall (0 : EuclideanSpace ℝ (Fin d)) ℓ =
        ℓ • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [smul_closedBall' hℓpos.ne', smul_zero, Real.norm_of_nonneg hℓpos.le, mul_one]
    rw [boundaryTube_singleton_zero hℓpos.le, boundaryTube_singleton_zero zero_le_one, hcb,
      Measure.addHaar_smul_of_nonneg volume hℓpos.le, finrank_euclideanSpace_fin]

private noncomputable def euclidOneIsomReal : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.2 fun x y ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma measurePreserving_euclidOneIsomReal :
    MeasurePreserving euclidOneIsomReal volume volume := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have h2 : MeasurePreserving (fun f : Fin 1 → ℝ ↦ f 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  exact h2.comp h1

private theorem boundaryTube_pair_one_dim_witness :
    let S : Set (EuclideanSpace ℝ (Fin 1)) :=
      {0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))}
    volume.real (boundaryTube 1 S) = 3 ∧
      volume.real (boundaryTube 2 S) = 5 ∧
      volume.real (boundaryTube (1 / 2) S) = 2 := by
  intro S
  have hintS : interior S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨r, hr, hball⟩ := _root_.Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy)
    have hsub : ball y r ⊆ S := hball.trans interior_subset
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₀]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun n ↦ y + (((n : ℝ) + 1) * (r / 4)) • e₀
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
      dsimp only [f, e₀] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, _root_.add_right_inj] at h0
      have h0' : ((a : ℝ) + 1) * (r / 4) = ((b : ℝ) + 1) * (r / 4) := by simpa using h0
      have hdiv := mul_right_cancel₀ (div_pos hr (by norm_num : (0 : ℝ) < 4)).ne' h0'
      exact Fin.ext (by exact_mod_cast add_right_cancel hdiv)
    have hf_mem : ∀ n : Fin 3, f n ∈ S := fun n ↦ hsub <| by
      rw [mem_ball, dist_eq_norm, show f n - y = (((n : ℝ) + 1) * (r / 4)) • e₀ by simp [f],
        norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
      have hn : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 n.isLt
      nlinarith
    let Tfin : Finset (EuclideanSpace ℝ (Fin 1)) := {0, e₀}
    have hcard_le : (Finset.univ.image f).card ≤ Tfin.card := Finset.card_le_card fun z hz ↦ by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
      simpa [Tfin, S, e₀] using hf_mem n
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hTcard : Tfin.card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    omega
  have htube (ε : ℝ) (hε : 0 ≤ ε) :
      boundaryTube ε S = euclidOneIsomReal ⁻¹' (Icc (-ε) ε ∪ Icc (1 - ε) (1 + ε)) := by
    have hfrS : frontier S = S := by
      have hfin : S.Finite := (Set.finite_singleton _).insert _
      rw [frontier, hfin.isClosed.closure_eq, hintS, sdiff_empty]
    rw [boundaryTube_eq_biUnion_closedBall S hε, hfrS]
    ext x
    simp only [S, mem_iUnion, exists_prop, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, mem_closedBall, mem_preimage, mem_union, mem_Icc]
    have hx0 : dist x 0 = |euclidOneIsomReal x - 0| := by
      simpa [euclidOneIsomReal, Real.dist_eq] using (euclidOneIsomReal.dist_eq x 0).symm
    have hx1 : dist x (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) =
        |euclidOneIsomReal x - 1| := by
      simpa [euclidOneIsomReal, Real.dist_eq] using
        (euclidOneIsomReal.dist_eq x (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).symm
    rw [hx0, hx1, abs_sub_le_iff, abs_sub_le_iff]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hvol (a b : ℝ) (hab : a ≤ b) : volume.real (Icc a b) = b - a := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have h1 : Icc (-1 : ℝ) 1 ∪ Icc (1 - 1) (1 + 1) = Icc (-1 : ℝ) 2 := by
    ext t
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_total t 1 with ht | ht <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
  have h2 : Icc (-2 : ℝ) 2 ∪ Icc (1 - 2) (1 + 2) = Icc (-2 : ℝ) 3 := by
    ext t
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_total t 2 with ht | ht <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
  have hhalf : Icc (-(1 / 2 : ℝ)) (1 / 2) ∪ Icc (1 - 1 / 2) (1 + 1 / 2) =
      Icc (-(1 / 2 : ℝ)) (3 / 2) := by
    ext t
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_total t (1 / 2) with ht | ht <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
  have hmp (s : Set ℝ) (hs : MeasurableSet s) :
      volume.real (euclidOneIsomReal ⁻¹' s) = volume.real s := by
    rw [Measure.real_def, Measure.real_def,
      measurePreserving_euclidOneIsomReal.measure_preimage hs.nullMeasurableSet]
  refine ⟨?_, ?_, ?_⟩
  · rw [htube 1 zero_le_one, h1, hmp _ measurableSet_Icc, hvol _ _ (by norm_num)]
    norm_num
  · rw [htube 2 zero_le_two, h2, hmp _ measurableSet_Icc, hvol _ _ (by norm_num)]
    norm_num
  · rw [htube (1 / 2) (by norm_num), hhalf, hmp _ measurableSet_Icc, hvol _ _ (by norm_num)]
    norm_num

/-- Sharpness witness for `PaperLib.Metric.measureReal_boundaryTube_le_mul`: the hypothesis
`1 ≤ ℓ` cannot be weakened to `0 < ℓ`, since at `ℓ = 1 / 2` in `EuclideanSpace ℝ (Fin 1)` the
two-point set `{0, e₀}` satisfies `volume.real (boundaryTube (1 / 2) S) = 2 > 3 / 2`. -/
theorem not_measureReal_boundaryTube_le_mul_half :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1))), IsBounded S ∧
      ¬ volume.real (boundaryTube (1 / 2) S) ≤
        (1 / 2 : ℝ) ^ 1 * volume.real (boundaryTube 1 S) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))}
  have hS : IsBounded S := ((Set.finite_singleton _).insert _).isCompact.isBounded
  obtain ⟨h1, -, hhalf⟩ := boundaryTube_pair_one_dim_witness
  refine ⟨S, hS, ?_⟩
  rw [hhalf, h1]
  norm_num

end Witnesses

end PaperLib.Metric
