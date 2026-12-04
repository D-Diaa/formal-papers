module

public import PaperLib.Statistics.Depth.HalfspaceDepth.FlagHalfspace
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Support Confinement, Equal-Depth Null Sets, and Atomic Extreme Points

This module develops the Pokorný–Laketa–Nagy equal-depth null-measure lemma and the Laketa–Nagy
(2022) support confinement, atomic extreme-point, and open-segment depth-jump theorems for Tukey's
halfspace depth in finite-dimensional real inner product spaces:

1. **Pokorný–Laketa–Nagy null-measure lemma on relatively open equal-depth sets**:
   `PaperLib.ProbabilityTheory.measure_eq_zero_of_isOpen_affineSpan_const_depth` and
   `PaperLib.ProbabilityTheory.measureReal_eq_zero_of_isOpen_affineSpan_const_depth`, showing that
   any relatively open subset `K` of its affine hull containing at least two distinct points on
   which `halfspaceDepth μ` is constant has `μ K = 0` (`μ.real K = 0`).
2. **Laketa–Nagy support confinement, atomic extreme-point, and open-segment depth-jump theorems**:
   - `PaperLib.ProbabilityTheory.support_restrict_subset_closure_iUnion_frontier_centralRegion` and
     `PaperLib.ProbabilityTheory.support_restrict_subset_ambient_closure_iUnion_frontier`:
     confinement of `(μ.restrict A).support` on any nontrivial affine subspace `A` to the closure
     of the union of relative boundaries of central regions.
   - `PaperLib.ProbabilityTheory.support_subset_closure_iUnion_frontier_centralRegion`: global
     support confinement `μ.support ⊆ closure (⋃ α ≥ 0, frontier (centralRegion μ α))`.
   - `PaperLib.ProbabilityTheory.mem_extremePoints_centralRegion_of_atom`: every atom `x` of `μ`
     with depth `α = halfspaceDepth μ x` is an extreme point of `centralRegion μ β` for all
     `β ∈ Set.Ioc (α - μ.real {x}) α`.
   - `PaperLib.ProbabilityTheory.halfspaceDepth_le_sub_of_mem_openSegment`: open-segment depth jump
     `halfspaceDepth μ y ≤ halfspaceDepth μ x - μ.real {x}` whenever
     `z ∈ strictCentralRegion μ (halfspaceDepth μ x)` and `x ∈ openSegment ℝ y z`.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` examples**: explicit planar instances illustrating the
   null-measure equal-depth lemma (both on an open disk and on an open line segment) and atomic
   extreme points.

## Main declarations

* `PaperLib.ProbabilityTheory.measure_eq_zero_of_isOpen_affineSpan_const_depth`,
  `PaperLib.ProbabilityTheory.measureReal_eq_zero_of_isOpen_affineSpan_const_depth`.
* `PaperLib.ProbabilityTheory.support_restrict_subset_closure_iUnion_frontier_centralRegion`,
  `PaperLib.ProbabilityTheory.support_restrict_subset_ambient_closure_iUnion_frontier`,
  `PaperLib.ProbabilityTheory.support_subset_closure_iUnion_frontier_centralRegion`.
* `PaperLib.ProbabilityTheory.mem_extremePoints_centralRegion_of_atom`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_le_sub_of_mem_openSegment`.
* `PaperLib.ProbabilityTheory.measure_ball_dirac_zero_eq_zero`,
  `PaperLib.ProbabilityTheory.measure_segment_dirac_zero_eq_zero`,
  `PaperLib.ProbabilityTheory.zero_mem_extremePoints_centralRegion_dirac_zero`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pokorný–Laketa–Nagy Null-Measure Lemma on Relatively Open Equal-Depth Sets -/

section NullOpenConst

private lemma tendsto_one_div_add_two_atTop :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).comp
      (tendsto_add_atTop_nat 1)
  refine h1.congr fun n ↦ ?_
  simp [Nat.cast_add, add_assoc, one_add_one_eq_two]

private lemma inner_sub_eq_zero_of_mem_intrinsicInterior_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z y u : E}
    (hz : z ∈ intrinsicInterior ℝ C) (hy : y ∈ C)
    (hnonneg : ∀ w ∈ C, 0 ≤ ⟪w - z, u⟫_ℝ) :
    ⟪y - z, u⟫_ℝ = 0 := by
  refine le_antisymm ?_ (hnonneg y hy)
  by_cases hyz : y = z
  · simp [hyz]
  · obtain ⟨zA, hzA_int, rfl⟩ := mem_intrinsicInterior.mp hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzA_int)
    have hnorm_pos : 0 < ‖y - (zA : E)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    let ε : ℝ := r / (2 * ‖y - (zA : E)‖)
    have hε_pos : 0 < ε := by positivity
    have hw_dir :
        ((zA : E) - ε • (y - (zA : E))) -ᵥ (zA : E) ∈ (affineSpan ℝ C).direction := by
      rw [vsub_eq_sub, sub_sub_cancel_left]
      exact (affineSpan ℝ C).direction.neg_mem ((affineSpan ℝ C).direction.smul_mem ε
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) zA.2))
    have hw_mem : (zA : E) - ε • (y - (zA : E)) ∈ (affineSpan ℝ C : Set E) :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem zA.2 _).mp hw_dir
    let wA : affineSpan ℝ C := ⟨(zA : E) - ε • (y - (zA : E)), hw_mem⟩
    have hwA_ball : wA ∈ Metric.ball zA r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖(zA : E) - ε • (y - (zA : E)) - (zA : E)‖ < r
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have hmul : ε * ‖y - (zA : E)‖ = r / 2 := by
        simp only [ε]
        field_simp
      linarith
    have hw_nonneg : 0 ≤ ⟪(wA : E) - (zA : E), u⟫_ℝ := hnonneg (wA : E) (hr_sub hwA_ball)
    change 0 ≤ ⟪(zA : E) - ε • (y - (zA : E)) - (zA : E), u⟫_ℝ at hw_nonneg
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonneg] at hw_nonneg
    exact nonpos_of_mul_nonpos_right hw_nonneg hε_pos

private lemma convex_halfspace_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u : E) : Convex ℝ {y : E | 0 ≤ ⟪y - x, u⟫_ℝ} := by
  intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ hab
  simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  have hsplit : a₁ • y₁ + a₂ • y₂ - x = a₁ • (y₁ - x) + a₂ • (y₂ - x) := by
    calc a₁ • y₁ + a₂ • y₂ - x = a₁ • y₁ + a₂ • y₂ - (a₁ + a₂) • x := by rw [hab, one_smul]
      _ = a₁ • (y₁ - x) + a₂ • (y₂ - x) := by simp only [add_smul, smul_sub]; abel
  rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

private lemma finrank_affineSpan_pos_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : K.Nontrivial) :
    1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hK
  have hx₁A : x₁ ∈ (affineSpan ℝ K : Set E) := subset_affineSpan ℝ K hx₁
  have hx₂A : x₂ ∈ (affineSpan ℝ K : Set E) := subset_affineSpan ℝ K hx₂
  have hv_mem : x₂ -ᵥ x₁ ∈ (affineSpan ℝ K).direction :=
    AffineSubspace.vsub_mem_direction hx₂A hx₁A
  have hv_ne : (⟨x₂ -ᵥ x₁, hv_mem⟩ : (affineSpan ℝ K).direction) ≠ 0 :=
    fun h ↦ hne (vsub_eq_zero_iff_eq.mp (Subtype.ext_iff.mp h)).symm
  have hnt : Nontrivial (affineSpan ℝ K).direction := ⟨⟨⟨x₂ -ᵥ x₁, hv_mem⟩, 0, hv_ne⟩⟩
  exact Module.finrank_pos

private lemma measure_ball_halfspace_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ m' < m, 1 ≤ m' → ∀ (A' : AffineSubspace ℝ E), Module.finrank ℝ A'.direction = m' →
      ∀ (U' : Set A'), IsOpen U' → ∀ (α' : ℝ), (∀ y ∈ U', halfspaceDepth μ (y : E) = α') →
      μ (Subtype.val '' U') = 0)
    {A : AffineSubspace ℝ E} (hdim : Module.finrank ℝ A.direction = m)
    {U : Set A} {α : ℝ} (hconst : ∀ y ∈ U, halfspaceDepth μ (y : E) = α)
    {c : A} {r : ℝ} (hball_sub : Metric.closedBall c r ⊆ U)
    {z : A} (hz : z ∈ Metric.ball c r) :
    ∃ u ∈ A.direction, ‖u‖ = 1 ∧
      μ (Subtype.val '' {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ ≤ 0}) = 0 := by
  classical
  have hzU : z ∈ U := hball_sub (Metric.ball_subset_closedBall hz)
  have hz_depth : halfspaceDepth μ (z : E) = α := hconst z hzU
  obtain ⟨F, hF_is, hF_eq⟩ := exists_isMinimizingFlagHalfspace μ (z : E)
  have hzF : (z : E) ∈ F := mem_self_of_isFlagHalfspaceAt hF_is
  have : Nontrivial A.direction := Module.nontrivial_of_finrank_pos (hdim ▸ hm)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.direction)
  obtain ⟨u, hu_dir, hu_norm, hslab⟩ :=
    exists_openSlab_subset_sdiff_vadd_flagHalfspace hF_is
      ⟨v₀.1, v₀.2, Subtype.coe_ne_coe.mpr hv₀⟩
  refine ⟨u, hu_dir, hu_norm, ?_⟩
  let S : A → Set E := fun a ↦ {w : E | w - (z : E) ∈ A.direction ∧
    ⟪(a : E) - z, u⟫_ℝ < ⟪w - (z : E), u⟫_ℝ ∧ ⟪w - (z : E), u⟫_ℝ < 0}
  have hS_eq : ∀ a : A, S a = (A : Set E) ∩
      ({w : E | ⟪(a : E) - z, u⟫_ℝ < ⟪w - (z : E), u⟫_ℝ} ∩
        {w : E | ⟪w - (z : E), u⟫_ℝ < 0}) := by
    intro a
    ext w
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem z.2 w, SetLike.mem_coe]
  have hS_meas : ∀ a : A, MeasurableSet (S a) := by
    intro a
    rw [hS_eq a]
    exact A.isClosed_of_finiteDimensional.measurableSet.inter
      ((isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner
        continuous_const)).measurableSet.inter
      (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const)
        continuous_const).measurableSet)
  have hslab_null : ∀ a : A, a ∈ Metric.ball c r → ⟪(a : E) - z, u⟫_ℝ < 0 →
      μ.real {(z : E)} = 0 ∧ μ (S a) = 0 := by
    intro a ha_ball ha_neg
    have ha_dir : (a : E) - (z : E) ∈ A.direction := AffineSubspace.vsub_mem_direction a.2 z.2
    obtain ⟨ha_sdiff, ha_sub⟩ := hslab (a : E) ha_dir ha_neg
    obtain ⟨hFa_is, hFa_sub⟩ := vadd_flagHalfspace_subset_sdiff hF_is ha_sdiff
    let Fa : Set E := (fun w ↦ w + ((a : E) - z)) '' F
    have hFa_meas : MeasurableSet Fa := hFa_is.measurableSet
    have ha_depth : halfspaceDepth μ (a : E) = α :=
      hconst a (hball_sub (Metric.ball_subset_closedBall ha_ball))
    have hα_le_Fa : α ≤ μ.real Fa :=
      ha_depth ▸ halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt μ hFa_is
    have hFa_le_diff : μ.real Fa ≤ μ.real (F \ {(z : E)}) :=
      measureReal_mono hFa_sub (measure_ne_top μ (F \ {(z : E)}))
    have hdiff_z : μ.real (F \ {(z : E)}) = α - μ.real {(z : E)} := by
      rw [measureReal_sdiff (Set.singleton_subset_iff.mpr hzF) (MeasurableSet.singleton _)
        (measure_ne_top μ F), hF_eq, hz_depth]
    have hz_real_zero : μ.real {(z : E)} = 0 := by
      have hnonneg : 0 ≤ μ.real {(z : E)} := measureReal_nonneg
      linarith
    have hSa_le : μ.real (S a) ≤ μ.real (F \ Fa) :=
      measureReal_mono ha_sub (measure_ne_top μ (F \ Fa))
    have hdiff_Fa : μ.real (F \ Fa) = α - μ.real Fa := by
      rw [measureReal_sdiff (hFa_sub.trans Set.sdiff_subset) hFa_meas (measure_ne_top μ F),
        hF_eq, hz_depth]
    have hSa_real_zero : μ.real (S a) = 0 := by
      have hnonneg : 0 ≤ μ.real (S a) := measureReal_nonneg
      linarith
    exact ⟨hz_real_zero,
      (measureReal_eq_zero_iff (measure_ne_top μ (S a))).mp hSa_real_zero⟩
  have hδ_pos : 0 < r - dist z c := sub_pos.mpr (Metric.mem_ball.mp hz)
  let δ : ℝ := r - dist z c
  have ha₀_mem : (z : E) - (δ / 2) • u ∈ (A : Set E) := by
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem z.2, vsub_eq_sub,
      sub_sub_cancel_left]
    exact A.direction.neg_mem (A.direction.smul_mem _ hu_dir)
  let a₀ : A := ⟨(z : E) - (δ / 2) • u, ha₀_mem⟩
  have ha₀_ball : a₀ ∈ Metric.ball c r := by
    rw [Metric.mem_ball]
    calc dist a₀ c ≤ dist a₀ z + dist z c := dist_triangle a₀ z c
      _ = δ / 2 + dist z c := by
          congr 1
          rw [Subtype.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      _ < r := by simp only [δ]; linarith
  have ha₀_neg : ⟪(a₀ : E) - z, u⟫_ℝ < 0 := by
    simp only [a₀, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    linarith
  have hz_null : μ {(z : E)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ {(z : E)})).mp
      (hslab_null a₀ ha₀_ball ha₀_neg).1
  let T : Set A := {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ < 0}
  have hT_ne : T.Nonempty := ⟨a₀, ha₀_ball, ha₀_neg⟩
  let φ : A → ℝ := fun y ↦ -⟪(y : E) - z, u⟫_ℝ
  have hbdd : BddAbove (φ '' T) := by
    refine ⟨2 * r, ?_⟩
    rintro _ ⟨y, ⟨hy_ball, _⟩, rfl⟩
    have hcs : -⟪(y : E) - z, u⟫_ℝ ≤ ‖(y : E) - z‖ * ‖u‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-((y : E) - z)) u).trans_eq (by rw [norm_neg])
    rw [hu_norm, mul_one] at hcs
    have hdist_yz : ‖(y : E) - z‖ ≤ dist y c + dist c z := by
      rw [← dist_eq_norm, ← Subtype.dist_eq]
      exact dist_triangle y c z
    have hyc : dist y c < r := Metric.mem_ball.mp hy_ball
    have hcz : dist c z < r := by rw [dist_comm]; exact Metric.mem_ball.mp hz
    linarith
  obtain ⟨s, _, hs_tend, hs_mem⟩ := exists_seq_tendsto_sSup (hT_ne.image φ) hbdd
  choose a ha_mem ha_eq using hs_mem
  have hT_sub : Subtype.val '' T ⊆ ⋃ n : ℕ, S (a n) := by
    rintro _ ⟨y, hyT, rfl⟩
    rcases hyT with ⟨hy_ball, hy_neg⟩
    have hδ₁ : 0 < r - dist y c := sub_pos.mpr (Metric.mem_ball.mp hy_ball)
    have hδ₂ : 0 < -⟪(y : E) - z, u⟫_ℝ := neg_pos.mpr hy_neg
    let ε : ℝ := min ((r - dist y c) / 2) ((-⟪(y : E) - z, u⟫_ℝ) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hy'_mem : (y : E) - ε • u ∈ (A : Set E) := by
      rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem y.2, vsub_eq_sub,
        sub_sub_cancel_left]
      exact A.direction.neg_mem (A.direction.smul_mem _ hu_dir)
    let y' : A := ⟨(y : E) - ε • u, hy'_mem⟩
    have hy'_ball : y' ∈ Metric.ball c r := by
      rw [Metric.mem_ball]
      calc dist y' c ≤ dist y' y + dist y c := dist_triangle y' y c
        _ = ε + dist y c := by
            congr 1
            rw [Subtype.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              hu_norm, mul_one, Real.norm_of_nonneg (le_of_lt hε_pos)]
        _ ≤ (r - dist y c) / 2 + dist y c := add_le_add (min_le_left _ _) le_rfl
        _ < r := by linarith
    have hy'_inner : ⟪(y' : E) - z, u⟫_ℝ = ⟪(y : E) - z, u⟫_ℝ - ε := by
      have hsplit : (y : E) - ε • u - (z : E) = ((y : E) - z) - ε • u := by abel
      rw [show (y' : E) - z = (y : E) - ε • u - z from rfl, hsplit, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hy'_neg : ⟪(y' : E) - z, u⟫_ℝ < 0 := by linarith
    have hy'T : y' ∈ T := ⟨hy'_ball, hy'_neg⟩
    have hlt_sup : φ y < sSup (φ '' T) := by
      have hlt1 : φ y < φ y' := by simp only [φ, hy'_inner]; linarith
      exact lt_of_lt_of_le hlt1 (le_csSup hbdd (Set.mem_image_of_mem φ hy'T))
    have htend_a : Tendsto (fun n ↦ φ (a n)) atTop (𝓝 (sSup (φ '' T))) :=
      hs_tend.congr fun n ↦ (ha_eq n).symm
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend_a).1 (φ y) hlt_sup).exists
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨AffineSubspace.vsub_mem_direction y.2 z.2, ?_, hy_neg⟩
    simp only [φ] at hn
    linarith
  have hT_null : μ (Subtype.val '' T) = 0 :=
    measure_mono_null hT_sub (measure_iUnion_null fun n ↦
      (hslab_null (a n) (ha_mem n).1 (ha_mem n).2).2)
  let B₀ : Set A := {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ = 0}
  have hB₀_null : μ (Subtype.val '' B₀) = 0 := by
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · have hB₀_sub : Subtype.val '' B₀ ⊆ {(z : E)} := by
        rintro _ ⟨y, ⟨_, hy_eq⟩, rfl⟩
        let v : A.direction := ⟨(y : E) -ᵥ (z : E), AffineSubspace.vsub_mem_direction y.2 z.2⟩
        let u_dir : A.direction := ⟨u, hu_dir⟩
        have hu_dir_ne : u_dir ≠ 0 := fun h ↦ by
          have h0 : u = 0 := Subtype.ext_iff.mp h
          rw [h0, norm_zero] at hu_norm
          exact zero_ne_one hu_norm
        have hspan_top : Submodule.span ℝ {u_dir} = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            ((finrank_span_singleton hu_dir_ne).trans hdim.symm)
        have hv_span : v ∈ Submodule.span ℝ {u_dir} := hspan_top ▸ Submodule.mem_top
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv_span
        have htu : t • u = (y : E) - (z : E) := by
          have hcoe := congrArg Subtype.val ht
          simpa [u_dir, v, vsub_eq_sub] using hcoe
        have ht0 : t = 0 := by
          have h1 : ⟪t • u, u⟫_ℝ = 0 := htu ▸ hy_eq
          rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
            mul_one] at h1
        rw [ht0, zero_smul] at htu
        exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp htu.symm)
      exact measure_mono_null hB₀_sub hz_null
    · let W' : Submodule ℝ E := A.direction ⊓ (Submodule.span ℝ {u})ᗮ
      let A' : AffineSubspace ℝ E := AffineSubspace.mk' (z : E) W'
      have hW'_sup : W' ⊔ Submodule.span ℝ {u} = A.direction := by
        refine le_antisymm (sup_le inf_le_left
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_dir))) ?_
        intro v hv
        have hv1 : v - ⟪v, u⟫_ℝ • u ∈ W' := by
          refine ⟨A.direction.sub_mem hv (A.direction.smul_mem _ hu_dir), ?_⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
            inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
            one_pow, mul_one, sub_self]
        have hv2 : ⟪v, u⟫_ℝ • u ∈ Submodule.span ℝ {u} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
        rw [← sub_add_cancel v (⟪v, u⟫_ℝ • u)]
        exact Submodule.add_mem_sup hv1 hv2
      have hW'_inf : W' ⊓ Submodule.span ℝ {u} = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨⟨_, hw_orth⟩, hw_span⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
        have ht0 : t = 0 := by
          have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw_orth
          rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
            mul_one] at h1
        simp [ht0]
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
      have hdim_A' : Module.finrank ℝ A'.direction = m - 1 := by
        have hfin := Submodule.finrank_sup_add_finrank_inf_eq W' (Submodule.span ℝ {u})
        rw [hW'_sup, hW'_inf, finrank_bot, add_zero, finrank_span_singleton hu_ne, hdim] at hfin
        rw [AffineSubspace.direction_mk']
        omega
      have hA'_le : A' ≤ A := by
        intro x hx
        rw [AffineSubspace.mem_mk'] at hx
        rw [← AffineSubspace.vsub_right_mem_direction_iff_mem z.2]
        exact hx.1
      let ι : A' → A := fun y' ↦ ⟨y'.1, hA'_le y'.2⟩
      have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
      let U' : Set A' := ι ⁻¹' Metric.ball c r
      have hU'_open : IsOpen U' := Metric.isOpen_ball.preimage hι_cont
      have hU'_const : ∀ y' ∈ U', halfspaceDepth μ (y' : E) = α := fun y' hy' ↦
        hconst (ι y') (hball_sub (Metric.ball_subset_closedBall hy'))
      have hU'_null : μ (Subtype.val '' U') = 0 :=
        ih (m - 1) (by omega) (by omega) A' hdim_A' U' hU'_open α hU'_const
      have hB₀_sub : Subtype.val '' B₀ ⊆ Subtype.val '' U' := by
        rintro _ ⟨y, ⟨hy_ball, hy_eq⟩, rfl⟩
        have hy_mem_A' : (y : E) ∈ (A' : Set E) := by
          rw [SetLike.mem_coe, AffineSubspace.mem_mk']
          refine ⟨AffineSubspace.vsub_mem_direction y.2 z.2, ?_⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          exact hy_eq
        exact ⟨⟨(y : E), hy_mem_A'⟩, hy_ball, rfl⟩
      exact measure_mono_null hB₀_sub hU'_null
  have hle_sub : Subtype.val '' {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ ≤ 0} ⊆
      (Subtype.val '' T) ∪ (Subtype.val '' B₀) := by
    rintro _ ⟨y, ⟨hy_ball, hy_le⟩, rfl⟩
    rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
    · exact Or.inl ⟨y, ⟨hy_ball, hy_lt⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy_ball, hy_eq⟩, rfl⟩
  exact measure_mono_null hle_sub (measure_union_null hT_null hB₀_null)

private lemma measure_ball_eq_zero_of_const_depth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)
    {A : AffineSubspace ℝ E} {c : A} {r : ℝ} (hr : 0 < r)
    (hball_halfspace : ∀ z ∈ Metric.ball c r, ∃ u ∈ A.direction, ‖u‖ = 1 ∧
      μ (Subtype.val '' {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ ≤ 0}) = 0) :
    μ (Subtype.val '' Metric.ball c r) = 0 := by
  classical
  by_contra hpos
  have hunion_ball : Metric.ball c r =
      ⋃ n : ℕ, Metric.ball c (r * (1 - 1 / ((n : ℝ) + 2))) := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_ball]
    constructor
    · intro hy
      have hdiff : 0 < 1 - dist y c / r := sub_pos.mpr ((div_lt_one hr).mpr hy)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
      refine ⟨n, ?_⟩
      have hn2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
        gcongr
        linarith
      have hlt_div : dist y c / r < 1 - 1 / ((n : ℝ) + 2) := by linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hr).mp hlt_div
    · rintro ⟨n, hn⟩
      have hlt1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hle_r : r * (1 - 1 / ((n : ℝ) + 2)) ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt1) (le_of_lt hr)
      linarith
  have himg_union : Subtype.val '' Metric.ball c r =
      ⋃ n : ℕ, Subtype.val '' Metric.ball c (r * (1 - 1 / ((n : ℝ) + 2))) := by
    rw [hunion_ball, Set.image_iUnion]
  have hex_n : ∃ n : ℕ, μ (Subtype.val '' Metric.ball c (r * (1 - 1 / ((n : ℝ) + 2)))) ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [himg_union, measure_iUnion_null hno] at hpos
    exact hpos rfl
  obtain ⟨n, hn_ne⟩ := hex_n
  let r' : ℝ := r * (1 - 1 / ((n : ℝ) + 2))
  have hr'_lt : r' < r := by
    have hlt1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
      have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    calc r' = r * (1 - 1 / ((n : ℝ) + 2)) := rfl
      _ < r * 1 := mul_lt_mul_of_pos_left hlt1 hr
      _ = r := mul_one r
  let B' : Set E := Subtype.val '' Metric.ball c r'
  let ν : Measure E := μ.restrict B'
  have hν_pos : 0 < ν Set.univ := by
    rw [Measure.restrict_apply_univ B']
    exact pos_iff_ne_zero.mpr hn_ne
  have hν_ne : ν ≠ 0 := fun h ↦ by simp [h] at hν_pos
  have hν_supp_ne : ν.support.Nonempty := Measure.nonempty_support hν_ne
  have : ProperSpace A := ProperSpace.of_isClosed A.isClosed_of_finiteDimensional
  have hK'_closed : IsClosed (Subtype.val '' Metric.closedBall c r') :=
    (isCompact_closedBall c r').image continuous_subtype_val |>.isClosed
  have hK'_ae : (Subtype.val '' Metric.closedBall c r') ∈ ae ν := by
    rw [mem_ae_iff, Measure.restrict_apply hK'_closed.isOpen_compl.measurableSet]
    have hinter : (Subtype.val '' Metric.closedBall c r')ᶜ ∩ B' = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hnot, y, hy, rfl⟩
      exact hnot ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
    rw [hinter, measure_empty]
  have hν_supp_sub_K' : ν.support ⊆ Subtype.val '' Metric.closedBall c r' :=
    Measure.support_subset_of_isClosed hK'_closed hK'_ae
  have hK'_sub_ball :
      Subtype.val '' Metric.closedBall c r' ⊆ Subtype.val '' Metric.ball c r := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hr'_lt, rfl⟩
  have hν_supp_sub : ν.support ⊆ Subtype.val '' Metric.ball c r :=
    hν_supp_sub_K'.trans hK'_sub_ball
  have hball_conv : Convex ℝ (Subtype.val '' Metric.ball c r) := by
    have himg_eq : Subtype.val '' Metric.ball c r = (A : Set E) ∩ Metric.ball (c : E) r := by
      ext x
      simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hxA, hxd⟩ ↦ ⟨⟨x, hxA⟩, hxd, rfl⟩⟩
    rw [himg_eq]
    exact A.convex.inter (convex_ball (c : E) r)
  let C : Set E := convexHull ℝ ν.support
  have hC_ne : C.Nonempty := hν_supp_ne.convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ ν.support
  have hC_sub : C ⊆ Subtype.val '' Metric.ball c r := convexHull_min hν_supp_sub hball_conv
  obtain ⟨z₀, hz₀_int⟩ := hC_ne.intrinsicInterior hC_conv
  obtain ⟨z, hz_ball, rfl⟩ := hC_sub (intrinsicInterior_subset hz₀_int)
  obtain ⟨u, _, _, hu_null⟩ := hball_halfspace z hz_ball
  have hsupp_ge : ν.support ⊆ {w : E | 0 ≤ ⟪w - (z : E), u⟫_ℝ} := by
    intro w hw
    rw [Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    let V : Set E := Metric.ball (c : E) r ∩ {x : E | ⟪x - (z : E), u⟫_ℝ < 0}
    have hV_open : IsOpen V := Metric.isOpen_ball.inter
      (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
    obtain ⟨yw, hyw_ball, rfl⟩ := hν_supp_sub hw
    have hyw_V : (yw : E) ∈ V := ⟨hyw_ball, hlt⟩
    have hνV_pos : 0 < ν V := (Measure.mem_support_iff_forall (yw : E)).mp hw V
      (hV_open.mem_nhds hyw_V)
    have hVB'_sub : V ∩ B' ⊆
        Subtype.val '' {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ ≤ 0} := by
      rintro _ ⟨⟨_, hx_neg⟩, ⟨y, hy_ball', rfl⟩⟩
      exact ⟨y, ⟨lt_trans (Metric.mem_ball.mp hy_ball') hr'_lt, le_of_lt hx_neg⟩, rfl⟩
    have hνV_zero : ν V = 0 := by
      rw [Measure.restrict_apply hV_open.measurableSet]
      exact measure_mono_null hVB'_sub hu_null
    rw [hνV_zero] at hνV_pos
    exact lt_irrefl 0 hνV_pos
  have hC_ge : ∀ w ∈ C, 0 ≤ ⟪w - (z : E), u⟫_ℝ :=
    convexHull_min hsupp_ge (convex_halfspace_ge (z : E) u)
  have hC_eq : ∀ w ∈ C, ⟪w - (z : E), u⟫_ℝ = 0 :=
    fun w hw ↦ inner_sub_eq_zero_of_mem_intrinsicInterior_of_nonneg hz₀_int hw hC_ge
  have hsupp_sub_slice : ν.support ⊆
      Subtype.val '' {y : A | y ∈ Metric.ball c r ∧ ⟪(y : E) - z, u⟫_ℝ ≤ 0} := by
    intro w hw
    obtain ⟨y, hy_ball, rfl⟩ := hν_supp_sub hw
    exact ⟨y, ⟨hy_ball, le_of_eq (hC_eq (y : E) (subset_convexHull ℝ ν.support hw))⟩, rfl⟩
  have hν_supp_zero : ν ν.support = 0 :=
    le_antisymm ((Measure.restrict_apply_le B' ν.support).trans
      ((measure_mono hsupp_sub_slice).trans_eq hu_null)) bot_le
  have hν_univ_le : ν Set.univ ≤ ν ν.support + ν ν.supportᶜ := by
    simpa [Set.compl_eq_univ_sdiff] using measure_le_inter_add_sdiff ν Set.univ ν.support
  rw [hν_supp_zero, Measure.measure_compl_support, add_zero] at hν_univ_le
  exact absurd (lt_of_lt_of_le hν_pos hν_univ_le) (lt_irrefl 0)

private lemma measure_eq_zero_of_isOpen_subspace_const_depth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (A : AffineSubspace ℝ E), Module.finrank ℝ A.direction = m →
      ∀ (U : Set A), IsOpen U → ∀ (α : ℝ),
      (∀ y ∈ U, halfspaceDepth μ (y : E) = α) →
      μ (Subtype.val '' U) = 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm A hdim U hU α hconst
    have : ProperSpace A := ProperSpace.of_isClosed A.isClosed_of_finiteDimensional
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense A
    have hD_sub_count : Countable D := hD_count.to_subtype
    let P : Type _ := {p : D × ℕ // Metric.closedBall (p.1 : A) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
    have hU_sub : U ⊆ ⋃ p : P, Metric.ball (p.1.1 : A) (1 / ((p.1.2 : ℝ) + 1)) := by
      intro y hyU
      obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hU y hyU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      let r : ℝ := 1 / ((n : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      obtain ⟨q, hq_ball, hqD⟩ := hD_dense.inter_open_nonempty
        (Metric.ball y r) Metric.isOpen_ball ⟨y, Metric.mem_ball_self hr_pos⟩
      have hclosed_sub : Metric.closedBall q r ⊆ U := by
        intro w hw
        apply hball_ε
        rw [Metric.mem_ball]
        have hwq : dist w q ≤ r := Metric.mem_closedBall.mp hw
        have hqy : dist q y < r := Metric.mem_ball.mp hq_ball
        calc dist w y ≤ dist w q + dist q y := dist_triangle w q y
          _ < r + r := add_lt_add_of_le_of_lt hwq hqy
          _ < ε := by simp only [r]; linarith
      refine Set.mem_iUnion.mpr ⟨⟨(⟨q, hqD⟩, n), hclosed_sub⟩, ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact hq_ball
    have himg_U : Subtype.val '' U ⊆
        ⋃ p : P, Subtype.val '' Metric.ball (p.1.1 : A) (1 / ((p.1.2 : ℝ) + 1)) :=
      (Set.image_mono hU_sub).trans_eq (Set.image_iUnion)
    exact measure_mono_null himg_U (measure_iUnion_null fun p ↦
      measure_ball_eq_zero_of_const_depth μ (by positivity) fun z hz ↦
        measure_ball_halfspace_eq_zero μ hm ih hdim hconst p.2 hz)

/-- **Pokorný–Laketa–Nagy (2022) Null-Measure Lemma on Relatively Open Equal-Depth Sets**:
if `K` is a relatively open subset of its affine span containing at least two distinct points on
which `halfspaceDepth μ` is constant, then `μ K = 0`. -/
theorem measure_eq_zero_of_isOpen_affineSpan_const_depth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {K : Set E}
    (hK_open : IsOpen (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)))
    (hK_ne : K.Nontrivial)
    (hK_const : ∃ α : ℝ, ∀ x ∈ K, halfspaceDepth μ x = α) :
    μ K = 0 := by
  obtain ⟨α, hα⟩ := hK_const
  have hdim : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction :=
    finrank_affineSpan_pos_of_nontrivial hK_ne
  have himg : Subtype.val '' (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) = K :=
    Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, subset_affineSpan ℝ K hx⟩, rfl⟩
  rw [← himg]
  exact measure_eq_zero_of_isOpen_subspace_const_depth μ
    (Module.finrank ℝ (affineSpan ℝ K).direction) hdim (affineSpan ℝ K) rfl
    (Subtype.val ⁻¹' K) hK_open α fun y hy ↦ hα y.1 hy

/-- `Measure.real` form of `measure_eq_zero_of_isOpen_affineSpan_const_depth`: any relatively
open subset `K` of its affine span containing at least two distinct points on which
`halfspaceDepth μ` is constant satisfies `μ.real K = 0`. -/
theorem measureReal_eq_zero_of_isOpen_affineSpan_const_depth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {K : Set E}
    (hK_open : IsOpen (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)))
    (hK_ne : K.Nontrivial)
    (hK_const : ∃ α : ℝ, ∀ x ∈ K, halfspaceDepth μ x = α) :
    μ.real K = 0 := by
  simp [Measure.real, measure_eq_zero_of_isOpen_affineSpan_const_depth μ hK_open hK_ne hK_const]

end NullOpenConst

/-! ### 2. Support Confinement, Atomic Extreme Points, and Open-Segment Depth Jump -/

section SupportAndAtoms

private lemma exists_frontier_mem_of_closed_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) {C : Set A} (hC : IsClosed C) {u v : A} (hu : u ∈ C) (hv : v ∉ C) :
    ∃ w ∈ frontier C, dist u w ≤ dist u v ∧ dist v w ≤ dist u v := by
  have hmem : ∀ t : ℝ, (1 - t) • (u : E) + t • (v : E) ∈ (A : Set E) := fun t ↦ by
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem u.2, vsub_eq_sub]
    have hsplit : (1 - t) • (u : E) + t • (v : E) - (u : E) = t • ((v : E) - (u : E)) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hsplit]
    exact A.direction.smul_mem t (AffineSubspace.vsub_mem_direction v.2 u.2)
  let γ : ℝ → A := fun t ↦ ⟨(1 - t) • (u : E) + t • (v : E), hmem t⟩
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ C}
  have hγ0 : γ 0 = u := Subtype.ext (by simp [γ])
  have hγ1 : γ 1 = v := Subtype.ext (by simp [γ])
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [hγ0] using hu⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)) _
  have hS_closed : IsClosed S := isClosed_Icc.inter (hC.preimage hγ_cont)
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun ht1 ↦ ?_
    have h1 := ht₀_mem.2
    rw [ht1, hγ1] at h1
    exact hv h1
  let sseq : ℕ → ℝ := fun n ↦ t₀ + (1 - t₀) / ((n : ℝ) + 2)
  have hsseq_not : ∀ n : ℕ, γ (sseq n) ∉ C := by
    intro n hC_mem
    have hgt : t₀ < sseq n := by
      have hpos : 0 < (1 - t₀) / ((n : ℝ) + 2) := by
        have : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt1
        positivity
      simp only [sseq]
      linarith
    have hle1 : sseq n ≤ 1 := by
      have hdiv : (1 - t₀) / ((n : ℝ) + 2) ≤ 1 - t₀ :=
        div_le_self (sub_nonneg.mpr ht₀_mem.1.2) (by linarith)
      simp only [sseq]
      linarith
    have hs_mem : sseq n ∈ S := ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt hgt), hle1⟩, hC_mem⟩
    have hle_sup := le_csSup hS_bdd hs_mem
    linarith
  have hsseq_tend : Tendsto sseq atTop (𝓝 t₀) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - t₀) * ((1 : ℝ) / ((n : ℝ) + 2))) atTop
        (𝓝 ((1 - t₀) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_two_atTop
    have hadd : Tendsto (fun n : ℕ ↦ t₀ + (1 - t₀) * ((1 : ℝ) / ((n : ℝ) + 2))) atTop
        (𝓝 (t₀ + (1 - t₀) * 0)) := tendsto_const_nhds.add hdiv
    rw [mul_zero, add_zero] at hadd
    exact hadd.congr fun n ↦ by simp [sseq, div_eq_mul_inv]
  have hfront : γ t₀ ∈ frontier C := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure ht₀_mem.2, ?_⟩
    exact mem_closure_of_tendsto (hγ_cont.continuousAt.tendsto.comp hsseq_tend)
      (Eventually.of_forall hsseq_not)
  have hdist1 : dist u (γ t₀) ≤ dist u v := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsplit : (u : E) - (γ t₀ : E) = t₀ • ((u : E) - (v : E)) := by
      calc (u : E) - ((1 - t₀) • (u : E) + t₀ • (v : E))
          = (1 - (1 - t₀)) • (u : E) - t₀ • (v : E) := by
            simp only [sub_smul, one_smul]; abel
        _ = t₀ • ((u : E) - (v : E)) := by simp [smul_sub]
    rw [hsplit, norm_smul, Real.norm_of_nonneg ht₀_mem.1.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.1.2
  have hdist2 : dist v (γ t₀) ≤ dist u v := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsplit : (v : E) - (γ t₀ : E) = (1 - t₀) • ((v : E) - (u : E)) := by
      calc (v : E) - ((1 - t₀) • (u : E) + t₀ • (v : E))
          = (1 - t₀) • (v : E) - (1 - t₀) • (u : E) := by
            simp only [sub_smul, one_smul]; abel
        _ = (1 - t₀) • ((v : E) - (u : E)) := by simp [smul_sub]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_mem.1.2), norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht₀_mem.1.1])
  exact ⟨γ t₀, hfront, hdist1, hdist2⟩

/-- **Laketa–Nagy (2022) Subspace Support Confinement**: for any affine subspace `A` containing at
least two distinct points, the support of `μ.restrict A` is contained in the image of the
`A`-closure of `⋃ α ≥ 0, frontier (Subtype.val ⁻¹' centralRegion μ α : Set A)`. -/
theorem support_restrict_subset_closure_iUnion_frontier_centralRegion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ]
    (A : AffineSubspace ℝ E) (hA : (A : Set E).Nontrivial) :
    (μ.restrict (A : Set E)).support ⊆
      Subtype.val '' closure
        (⋃ α ≥ (0 : ℝ), frontier (Subtype.val ⁻¹' centralRegion μ α : Set A)) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hA
  have : Nontrivial E := ⟨⟨x₁, x₂, hne⟩⟩
  have hdim : 1 ≤ Module.finrank ℝ A.direction := by
    have hv_mem : x₂ -ᵥ x₁ ∈ A.direction := AffineSubspace.vsub_mem_direction hx₂ hx₁
    have hv_ne : (⟨x₂ -ᵥ x₁, hv_mem⟩ : A.direction) ≠ 0 :=
      fun h ↦ hne (vsub_eq_zero_iff_eq.mp (Subtype.ext_iff.mp h)).symm
    have hnt : Nontrivial A.direction := ⟨⟨⟨x₂ -ᵥ x₁, hv_mem⟩, 0, hv_ne⟩⟩
    exact Module.finrank_pos
  have hsupp_A : (μ.restrict (A : Set E)).support ⊆ (A : Set E) := by
    refine Measure.support_subset_of_isClosed A.isClosed_of_finiteDimensional ?_
    rw [mem_ae_iff, Measure.restrict_apply
      A.isClosed_of_finiteDimensional.isOpen_compl.measurableSet,
      Set.compl_inter_self, measure_empty]
  intro x hx_supp
  have hxA : x ∈ (A : Set E) := hsupp_A hx_supp
  let xA : A := ⟨x, hxA⟩
  refine ⟨xA, ?_, rfl⟩
  rw [Metric.mem_closure_iff]
  intro r hr
  let B : Set A := Metric.ball xA r
  have hB_pos : 0 < μ (Subtype.val '' B) := by
    have himg : Subtype.val '' B = Metric.ball x r ∩ (A : Set E) := by
      ext y
      simp only [B, Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨hz, z.2⟩, fun ⟨hy, hyA⟩ ↦ ⟨⟨y, hyA⟩, hy, rfl⟩⟩
    rw [himg, ← Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx_supp (Metric.ball x r)
      (Metric.ball_mem_nhds x hr)
  let α : ℝ := halfspaceDepth μ x
  have hα_nonneg : 0 ≤ α := halfspaceDepth_nonneg μ x
  have hnot_const : ¬ (∀ y ∈ B, halfspaceDepth μ (y : E) = α) := by
    intro hconst
    have hzero := measure_eq_zero_of_isOpen_subspace_const_depth μ
      (Module.finrank ℝ A.direction) hdim A rfl B Metric.isOpen_ball α hconst
    rw [hzero] at hB_pos
    exact lt_irrefl 0 hB_pos
  push Not at hnot_const
  obtain ⟨zA, hzA_ball, hzA_ne⟩ := hnot_const
  have hxz : dist xA zA < r := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hzA_ball
  rcases lt_or_gt_of_ne hzA_ne with hzA_lt | hzA_gt
  · let C : Set A := Subtype.val ⁻¹' centralRegion μ α
    have hC_closed : IsClosed C := (isClosed_centralRegion μ α).preimage continuous_subtype_val
    have hxA_mem : xA ∈ C := by change α ≤ α; exact le_rfl
    have hzA_not : zA ∉ C := not_le.mpr hzA_lt
    obtain ⟨w₀, hw₀_front, hdist1, _⟩ :=
      exists_frontier_mem_of_closed_segment A hC_closed hxA_mem hzA_not
    refine ⟨w₀, Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨hα_nonneg, hw₀_front⟩⟩, ?_⟩
    exact lt_of_le_of_lt hdist1 hxz
  · let β : ℝ := halfspaceDepth μ (zA : E)
    have hβ_nonneg : 0 ≤ β := le_trans hα_nonneg (le_of_lt hzA_gt)
    let C : Set A := Subtype.val ⁻¹' centralRegion μ β
    have hC_closed : IsClosed C := (isClosed_centralRegion μ β).preimage continuous_subtype_val
    have hzA_mem : zA ∈ C := by change β ≤ β; exact le_rfl
    have hxA_not : xA ∉ C := not_le.mpr hzA_gt
    obtain ⟨w₀, hw₀_front, _, hdist2⟩ :=
      exists_frontier_mem_of_closed_segment A hC_closed hzA_mem hxA_not
    refine ⟨w₀, Set.mem_iUnion.mpr ⟨β, Set.mem_iUnion.mpr ⟨hβ_nonneg, hw₀_front⟩⟩, ?_⟩
    exact lt_of_le_of_lt (hdist2.trans_eq (dist_comm zA xA)) hxz

/-- Ambient-closure form of `support_restrict_subset_closure_iUnion_frontier_centralRegion`:
the support of `μ.restrict A` is contained in the ambient closure in `E` of the union of
relative boundaries of central regions in `A`. -/
theorem support_restrict_subset_ambient_closure_iUnion_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ]
    (A : AffineSubspace ℝ E) (hA : (A : Set E).Nontrivial) :
    (μ.restrict (A : Set E)).support ⊆
      closure
        (⋃ α ≥ (0 : ℝ), Subtype.val '' frontier (Subtype.val ⁻¹' centralRegion μ α : Set A)) := by
  refine (support_restrict_subset_closure_iUnion_frontier_centralRegion μ A hA).trans ?_
  refine (image_closure_subset_closure_image continuous_subtype_val).trans ?_
  rw [Set.image_iUnion]
  refine closure_mono (Set.iUnion_mono fun α ↦ ?_)
  rw [Set.image_iUnion]

/-- **Laketa–Nagy (2022) Global Support Confinement**: in a nontrivial finite-dimensional real
inner product space, the topological support of a finite Borel measure `μ` is contained in the
closure of the union of the boundaries of all central regions `centralRegion μ α` (`α ≥ 0`). -/
theorem support_subset_closure_iUnion_frontier_centralRegion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    μ.support ⊆ closure (⋃ α ≥ (0 : ℝ), frontier (centralRegion μ α)) := by
  have htop_nt : ((⊤ : AffineSubspace ℝ E) : Set E).Nontrivial := by
    rw [AffineSubspace.top_coe]
    exact Set.nontrivial_univ
  have hsupp : μ.support = (μ.restrict ((⊤ : AffineSubspace ℝ E) : Set E)).support := by
    rw [AffineSubspace.top_coe, Measure.restrict_univ]
  rw [hsupp]
  refine (support_restrict_subset_ambient_closure_iUnion_frontier μ ⊤ htop_nt).trans ?_
  let e : (⊤ : AffineSubspace ℝ E) ≃ₜ E :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hfront_eq : ∀ α : ℝ,
      Subtype.val '' frontier (Subtype.val ⁻¹' centralRegion μ α : Set (⊤ : AffineSubspace ℝ E)) =
        frontier (centralRegion μ α) := by
    intro α
    change e '' frontier (e ⁻¹' centralRegion μ α) = frontier (centralRegion μ α)
    rw [e.image_frontier, e.image_preimage]
  refine closure_mono (Set.iUnion_mono fun α ↦ Set.iUnion_mono fun _ ↦ ?_)
  exact le_of_eq (hfront_eq α)

private lemma halfspaceDepth_le_sub_of_mem_flagHalfspace_sdiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {x w : E} {F : Set E}
    (hF : IsMinimizingFlagHalfspace μ x F) (hw : w ∈ F \ {x}) :
    halfspaceDepth μ w ≤ halfspaceDepth μ x - μ.real {x} := by
  obtain ⟨hF_is, hF_eq⟩ := hF
  obtain ⟨hF'_is, hF'_sub⟩ := vadd_flagHalfspace_subset_sdiff hF_is hw
  let F' : Set E := (fun z ↦ z + (w - x)) '' F
  calc halfspaceDepth μ w ≤ μ.real F' :=
        halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt μ hF'_is
    _ ≤ μ.real (F \ {x}) := measureReal_mono hF'_sub (measure_ne_top μ (F \ {x}))
    _ = μ.real F - μ.real {x} :=
        measureReal_sdiff (Set.singleton_subset_iff.mpr (mem_self_of_isFlagHalfspaceAt hF_is))
          (MeasurableSet.singleton x) (measure_ne_top μ F)
    _ = halfspaceDepth μ x - μ.real {x} := by rw [hF_eq]

/-- **Laketa–Nagy (2022) Atomic Extreme-Point Theorem**: every point `x` (in particular, every
atom `0 < μ.real {x}`) with depth `α := halfspaceDepth μ x` is an extreme point of
`centralRegion μ β` for every `β ∈ Set.Ioc (α - μ.real {x}) α`. -/
theorem mem_extremePoints_centralRegion_of_atom
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {x : E}
    {β : ℝ} (hβ : β ∈ Set.Ioc (halfspaceDepth μ x - μ.real {x}) (halfspaceDepth μ x)) :
    x ∈ (centralRegion μ β).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨mem_centralRegion_iff.mpr hβ.2, fun x₁ hx₁ x₂ hx₂ hx_seg ↦ ?_⟩
  have hx12 : x₁ = x₂ := by
    by_contra hne
    obtain ⟨F, hF⟩ := exists_isMinimizingFlagHalfspace μ x
    rcases exists_unique_mem_flagHalfspace_sdiff_of_mem_openSegment hF.1 hne hx_seg with
      ⟨hx₁F, _⟩ | ⟨hx₂F, _⟩
    · have hle := halfspaceDepth_le_sub_of_mem_flagHalfspace_sdiff μ hF hx₁F
      linarith [mem_centralRegion_iff.mp hx₁, hβ.1]
    · have hle := halfspaceDepth_le_sub_of_mem_flagHalfspace_sdiff μ hF hx₂F
      linarith [mem_centralRegion_iff.mp hx₂, hβ.1]
  subst hx12
  rw [openSegment_same] at hx_seg
  exact ⟨hx_seg.symm, hx_seg.symm⟩

/-- **Laketa–Nagy (2022) Open-Segment Depth Jump**: if
`z ∈ strictCentralRegion μ (halfspaceDepth μ x)` and `x ∈ openSegment ℝ y z`, then
`halfspaceDepth μ y ≤ halfspaceDepth μ x - μ.real {x}`. -/
theorem halfspaceDepth_le_sub_of_mem_openSegment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {x y z : E}
    (hz : z ∈ strictCentralRegion μ (halfspaceDepth μ x))
    (hx : x ∈ openSegment ℝ y z) :
    halfspaceDepth μ y ≤ halfspaceDepth μ x - μ.real {x} := by
  have hyz : y ≠ z := by
    rintro rfl
    rw [openSegment_same] at hx
    subst hx
    exact lt_irrefl _ (mem_strictCentralRegion_iff.mp hz)
  obtain ⟨F, hF⟩ := exists_isMinimizingFlagHalfspace μ x
  have hyF : y ∈ F \ {x} := by
    rcases exists_unique_mem_flagHalfspace_sdiff_of_mem_openSegment hF.1 hyz hx with
      ⟨hyF, _⟩ | ⟨hzF, _⟩
    · exact hyF
    · exfalso
      have hle := halfspaceDepth_le_sub_of_mem_flagHalfspace_sdiff μ hF hzF
      have hnonneg : 0 ≤ μ.real {x} := measureReal_nonneg
      linarith [mem_strictCentralRegion_iff.mp hz]
  exact halfspaceDepth_le_sub_of_mem_flagHalfspace_sdiff μ hF hyF

end SupportAndAtoms

/-! ### 3. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section PlanarWitnesses

private lemma single_zero_one_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- Planar null-measure witness for `measure_eq_zero_of_isOpen_affineSpan_const_depth`: the open
unit disk centered at `(2, 0)` in `EuclideanSpace ℝ (Fin 2)` has constant halfspace depth `0`
under `Measure.dirac 0` and therefore has measure `0`. -/
theorem measure_ball_dirac_zero_eq_zero :
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1) = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c 1
  have hK_open : IsOpen (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hK_ne : K.Nontrivial := by
    let p : EuclideanSpace ℝ (Fin 2) := c + (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1
    have hpc : p ≠ c := by
      intro h
      have h0 : (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by
        simpa [p] using sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h0 with hhalf | hsingle
      · norm_num at hhalf
      · exact single_zero_one_ne_zero hsingle
    refine ⟨c, Metric.mem_ball_self zero_lt_one, p, ?_, hpc.symm⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    norm_num
  have hK_const : ∃ α : ℝ, ∀ x ∈ K, halfspaceDepth μ x = α := by
    refine ⟨0, fun x hx ↦ halfspaceDepth_dirac_zero_of_ne fun hx0 ↦ ?_⟩
    rw [hx0, Metric.mem_ball, dist_zero_left] at hx
    have hc_norm : ‖c‖ = 2 := by
      simp [c, PiLp.norm_single]
    linarith
  exact measure_eq_zero_of_isOpen_affineSpan_const_depth μ hK_open hK_ne hK_const

/-- Planar one-dimensional subspace witness for `measure_eq_zero_of_isOpen_affineSpan_const_depth`:
an open line segment in `EuclideanSpace ℝ (Fin 2)` away from `0` has `1`-dimensional affine span,
constant halfspace depth `0` under `Measure.dirac 0`, and measure `0`. -/
theorem measure_segment_dirac_zero_eq_zero :
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
      {x : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Set.Ioo (1 : ℝ) 2,
        x = t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ t ∈ Set.Ioo (1 : ℝ) 2, x = t • e₀}
  have hK_open : IsOpen (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Ioo (1 : ℝ) 2}
    have hU_open : IsOpen U :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hpre : (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) = Subtype.val ⁻¹' U := by
      ext ⟨x, hxA⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, K, U]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa [e₀] using ht
      · intro hx0
        have hspan_le : affineSpan ℝ K ≤ AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2))
            (Submodule.span ℝ {e₀}) := by
          refine affineSpan_le.mpr ?_
          rintro y ⟨t, _, rfl⟩
          rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
          exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton e₀))
        have hx_span : x ∈ Submodule.span ℝ {e₀} := by
          have hmem := hspan_le hxA
          rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] at hmem
          exact hmem
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
        exact ⟨t, by simpa [e₀] using hx0, rfl⟩
    rw [hpre]
    exact hU_open.preimage continuous_subtype_val
  have hK_ne : K.Nontrivial := by
    refine ⟨(5 / 4 : ℝ) • e₀, ⟨5 / 4, by norm_num, rfl⟩,
      (7 / 4 : ℝ) • e₀, ⟨7 / 4, by norm_num, rfl⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  have hK_const : ∃ α : ℝ, ∀ x ∈ K, halfspaceDepth μ x = α := by
    refine ⟨0, fun x ⟨t, ht, hxt⟩ ↦ halfspaceDepth_dirac_zero_of_ne fun hx0 ↦ ?_⟩
    rw [hxt] at hx0
    rcases smul_eq_zero.mp hx0 with ht0 | he0
    · linarith [ht.1]
    · exact single_zero_one_ne_zero he0
  exact measure_eq_zero_of_isOpen_affineSpan_const_depth μ hK_open hK_ne hK_const

/-- Planar witness for `mem_extremePoints_centralRegion_of_atom`: `0` is an extreme point of
`centralRegion (Measure.dirac 0) β` for every `β ∈ Set.Ioc 0 1`. -/
theorem zero_mem_extremePoints_centralRegion_dirac_zero
    {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (centralRegion (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) β).extremePoints ℝ := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmass : μ.real {(0 : EuclideanSpace ℝ (Fin 2))} = 1 := by simp [μ, Measure.real]
  have hβ' : β ∈ Set.Ioc (halfspaceDepth μ 0 - μ.real {(0 : EuclideanSpace ℝ (Fin 2))})
      (halfspaceDepth μ 0) := by
    rw [halfspaceDepth_dirac_zero_self, hmass, sub_self]
    exact hβ
  exact mem_extremePoints_centralRegion_of_atom μ hβ'

end PlanarWitnesses

end PaperLib.ProbabilityTheory

end
