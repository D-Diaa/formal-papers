/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.SubsmoothDistance

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.Analysis.ODE.SqrtDissipation
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Moving-Set Distance Calculus, Subdifferential Regularity, and Effros Measurability

In a real Hilbert space $H$, the distance function $d_S(z) = \inf_{a \in S} \|z - a\|$ to an
arbitrary nonempty subset $S \subseteq H$ satisfies the Asplund identity
$\frac{1}{2}\|z\|^2 - \frac{1}{2} d_S(z)^2 = \sup_{a \in S}(\langle z, a \rangle -
\frac{1}{2}\|a\|^2)$, making $h_S(z) := \frac{1}{2}\|z\|^2 - \frac{1}{2} d_S(z)^2$ convex and
locally Lipschitz. This module develops:

1. **Asplund distance potential and semiconcave distance subdifferentials**:
   `halfNormSqSubHalfInfDistSq`, global convexity (`convexOn_halfNormSqSubHalfInfDistSq`), the
   squared-distance Clarke directional derivative (`clarkeDirDeriv_halfInfDistSq`), and the convex
   subgradient / quadratic upper-bound characterization outside $S$
   (`mem_clarkeGradSubdiff_infDist_iff_convexSubdiff`,
   `halfInfDistSq_sub_le_of_mem_clarkeGradSubdiff_infDist`).
2. **Moving-set distance absolute continuity and derivative inequality**:
   `isAbsolutelyContinuousOn_infDist_moving` and `hasDerivAt_infDist_moving_le` along absolutely
   continuous curves $z : [a, b] \to H$ under Lipschitz-in-state, absolutely-continuous-in-time
   distance variation.
3. **Joint norm-to-weak closed graph and upper hemicontinuity on equi-uniformly subsmooth
   families**: `mem_clarkeGradSubdiff_infDist_of_equiUniformlySubsmooth` and
   `upperHemicontinuous_clarkeGradSubdiff_infDist_toWeakSpace`.
4. **Effros measurability and scalar-multiplied weak upper hemicontinuity**:
   `isEffrosMeasurable_of_isClosed_weakGraph_closedBall`,
   `isEffrosMeasurable_clarkeGradSubdiff_infDist_moving`, `isEffrosMeasurable_smul_add`,
   `upperHemicontinuousAt_smul_add_toWeakSpace`, and `upperHemicontinuous_smul_add_toWeakSpace`,
   together with a moving half-space equality witness (`movingHalfspaceWitness`,
   `exists_movingHalfspace_deriv_witness`).

## Main declarations

- `VariationalAnalysis.halfNormSqSubHalfInfDistSq`,
  `VariationalAnalysis.halfNormSqSubHalfInfDistSq_def`,
  `VariationalAnalysis.halfNormSqSubHalfInfDistSq_apply`,
  `VariationalAnalysis.convexOn_halfNormSqSubHalfInfDistSq`,
  `VariationalAnalysis.clarkeDirDeriv_halfInfDistSq`,
  `VariationalAnalysis.mem_clarkeGradSubdiff_infDist_iff_convexSubdiff`,
  `VariationalAnalysis.halfInfDistSq_sub_le_of_mem_clarkeGradSubdiff_infDist`.
- `VariationalAnalysis.isAbsolutelyContinuousOn_infDist_moving`,
  `VariationalAnalysis.hasDerivAt_infDist_moving_le`.
- `VariationalAnalysis.mem_clarkeGradSubdiff_infDist_of_equiUniformlySubsmooth`,
  `VariationalAnalysis.upperHemicontinuous_clarkeGradSubdiff_infDist_toWeakSpace`.
- `VariationalAnalysis.isEffrosMeasurable_of_isClosed_weakGraph_closedBall`,
  `VariationalAnalysis.isEffrosMeasurable_clarkeGradSubdiff_infDist_moving`,
  `VariationalAnalysis.isEffrosMeasurable_smul_add`,
  `VariationalAnalysis.upperHemicontinuousAt_smul_add_toWeakSpace`,
  `VariationalAnalysis.upperHemicontinuous_smul_add_toWeakSpace`.
- `VariationalAnalysis.movingHalfspaceWitness`,
  `VariationalAnalysis.movingHalfspaceWitness_apply`,
  `VariationalAnalysis.exists_movingHalfspace_deriv_witness`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace VariationalAnalysis
section LocalHelpers
private lemma ereal_limsup_le_of_eventually_le_mdc {α : Type*} {l : Filter α}
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b :=
  sInf_le (by simpa using h)

private lemma isLocallyLipschitzWithAt_infDist_mdc {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

private lemma hasStrictFDerivAt_half_norm_sq_mdc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z : H) :
    HasStrictFDerivAt (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ z) z := by
  convert (hasStrictFDerivAt_norm_sq z).const_mul (1 / 2 : ℝ) using 1
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma continuous_smul_weakSpace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Continuous (fun p : ℝ × WeakSpace ℝ H ↦ p.1 • p.2) :=
  continuous_smul
end LocalHelpers

/-! ### Part 1: Asplund Distance Potential and Semiconcave Distance Subdifferentials -/
section AsplundPotential
/-- The **Asplund distance potential** $h_S(z) := \frac{1}{2}\|z\|^2 - \frac{1}{2} d_S(z)^2$
associated with a subset $S \subseteq H$. -/
@[expose] def halfNormSqSubHalfInfDistSq {H : Type*} [NormedAddCommGroup H] (S : Set H)
    (z : H) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2 - halfInfDistSq S z

/-- Definitional unfolding of `VariationalAnalysis.halfNormSqSubHalfInfDistSq`. -/
lemma halfNormSqSubHalfInfDistSq_def {H : Type*} [NormedAddCommGroup H] (S : Set H) :
    halfNormSqSubHalfInfDistSq S = fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - halfInfDistSq S z := rfl

/-- Pointwise evaluation of `VariationalAnalysis.halfNormSqSubHalfInfDistSq`. -/
@[simp, grind =]
lemma halfNormSqSubHalfInfDistSq_apply {H : Type*} [NormedAddCommGroup H] (S : Set H) (z : H) :
    halfNormSqSubHalfInfDistSq S z = (1 / 2 : ℝ) * ‖z‖ ^ 2 - halfInfDistSq S z := rfl

/-- Continuity of `halfNormSqSubHalfInfDistSq S` at every point `z : H`. -/
private lemma continuous_halfNormSqSubHalfInfDistSq {H : Type*} [NormedAddCommGroup H] (S : Set H) :
    Continuous (halfNormSqSubHalfInfDistSq S) := by
  rw [halfNormSqSubHalfInfDistSq_def]
  refine (continuous_const.mul (continuous_norm.pow 2)).sub ?_
  have heq : halfInfDistSq S = fun z ↦ (1 / 2 : ℝ) * Metric.infDist z S ^ 2 :=
    funext fun z ↦ halfInfDistSq_def S z
  rw [heq]
  exact continuous_const.mul ((Metric.continuous_infDist_pt S).pow 2)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- For any nonempty subset $S \subseteq H$ of a real inner product space, the Asplund potential
`halfNormSqSubHalfInfDistSq S` is globally convex on `H`. -/
theorem convexOn_halfNormSqSubHalfInfDistSq {S : Set H} (hS : S.Nonempty) :
    ConvexOn ℝ Set.univ (halfNormSqSubHalfInfDistSq S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  suffices hbd : (1 / 2 : ℝ) * ‖z‖ ^ 2 - (a * halfNormSqSubHalfInfDistSq S x +
      b * halfNormSqSubHalfInfDistSq S y) ≤ halfInfDistSq S z by
    simp only [halfNormSqSubHalfInfDistSq_apply, smul_eq_mul] at hbd ⊢; linarith
  by_cases hpos : (1 / 2 : ℝ) * ‖z‖ ^ 2 - (a * halfNormSqSubHalfInfDistSq S x +
      b * halfNormSqSubHalfInfDistSq S y) ≤ 0
  · exact hpos.trans (halfInfDistSq_nonneg S z)
  push Not at hpos
  let c : ℝ := (1 / 2 : ℝ) * ‖z‖ ^ 2 - (a * halfNormSqSubHalfInfDistSq S x +
    b * halfNormSqSubHalfInfDistSq S y)
  have hc_pos : 0 < c := hpos
  have hdist_ge : ∀ w ∈ S, Real.sqrt (2 * c) ≤ dist z w := fun w hw ↦ by
    have hsq_le : ∀ u : H, ⟪u, w⟫_ℝ - (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ halfNormSqSubHalfInfDistSq S u := by
      intro u
      have hd : Metric.infDist u S ^ 2 ≤ ‖u - w‖ ^ 2 := by
        have h1 : Metric.infDist u S ≤ ‖u - w‖ := by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw
        exact pow_le_pow_left₀ Metric.infDist_nonneg h1 2
      have hexp : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real u w
      rw [halfNormSqSubHalfInfDistSq_apply, halfInfDistSq_def]; linarith
    have hx := mul_le_mul_of_nonneg_left (hsq_le x) ha
    have hy := mul_le_mul_of_nonneg_left (hsq_le y) hb
    have haff : a * (⟪x, w⟫_ℝ - (1 / 2 : ℝ) * ‖w‖ ^ 2) +
        b * (⟪y, w⟫_ℝ - (1 / 2 : ℝ) * ‖w‖ ^ 2) = ⟪z, w⟫_ℝ - (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      dsimp [z]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linear_combination -(1 / 2 : ℝ) * ‖w‖ ^ 2 * hab
    have hzw : 2 * c ≤ ‖z - w‖ ^ 2 := by
      have hexp : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real z w
      dsimp [c]
      simp only [halfNormSqSubHalfInfDistSq_apply] at hx hy
      linarith
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (z - w))]
    exact Real.sqrt_le_sqrt hzw
  have hinf : Real.sqrt (2 * c) ≤ Metric.infDist z S := (Metric.le_infDist hS).2 hdist_ge
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinf 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  dsimp [c] at hsq
  rw [halfInfDistSq_def]
  simp only [halfNormSqSubHalfInfDistSq_apply] at *
  linarith

/-- Chain rule for the Clarke generalized directional derivative of `halfInfDistSq S`:
for every `z, v : H`, `clarkeDirDeriv (halfInfDistSq S) z v =
(Metric.infDist z S : EReal) * clarkeDirDeriv (fun w ↦ Metric.infDist w S) z v`. -/
theorem clarkeDirDeriv_halfInfDistSq (S : Set H) (z v : H) :
    clarkeDirDeriv (halfInfDistSq S) z v =
      (Metric.infDist z S : EReal) * clarkeDirDeriv (fun w ↦ Metric.infDist w S) z v := by
  let d : H → ℝ := fun w ↦ Metric.infDist w S
  have hd_lip : IsLocallyLipschitzWithAt 1 d z := isLocallyLipschitzWithAt_infDist_mdc S z
  have hsq_lip : IsLocallyLipschitzAt (halfInfDistSq S) z := by
    refine ⟨Metric.infDist z S + 1, by linarith [Metric.infDist_nonneg (x := z) (s := S)],
      Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, fun a ha b hb ↦ ?_⟩
    rw [halfInfDistSq_def, halfInfDistSq_def]
    have hda : d a ≤ d z + 1 := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := a) (y := z) (s := S)
      linarith [Metric.mem_ball.1 ha]
    have hdb : d b ≤ d z + 1 := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := b) (y := z) (s := S)
      linarith [Metric.mem_ball.1 hb]
    have hdiff : |(1 / 2 : ℝ) * d a ^ 2 - (1 / 2 : ℝ) * d b ^ 2| =
        (1 / 2 : ℝ) * (d a + d b) * |d a - d b| := by
      rw [show (1 / 2 : ℝ) * d a ^ 2 - (1 / 2 : ℝ) * d b ^ 2 =
        (1 / 2 : ℝ) * (d a + d b) * (d a - d b) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg Metric.infDist_nonneg
          Metric.infDist_nonneg))]
    have hab : |d a - d b| ≤ ‖a - b‖ := by
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul a b
    rw [hdiff]
    calc (1 / 2 : ℝ) * (d a + d b) * |d a - d b|
        ≤ (d z + 1) * |d a - d b| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (d z + 1) * ‖a - b‖ :=
          mul_le_mul_of_nonneg_left hab (by linarith [Metric.infDist_nonneg (x := z) (s := S)])
  obtain ⟨Ksq, hKsq⟩ := hsq_lip
  rw [← hKsq.coe_toReal_clarkeDirDeriv v, ← hd_lip.coe_toReal_clarkeDirDeriv v, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff]
  have hcont_of_pos : ∀ {η : ℝ}, 0 < η → ∀ᶠ p : H × ℝ in 𝓝 z ×ˢ 𝓝[>] (0 : ℝ),
      |((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z)| < η ∧ 0 < p.2 := fun {η} hη ↦ by
    have hprod_le : 𝓝 z ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (z, (0 : ℝ)) := by
      rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have h1 : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa using ((continuous_fst.tendsto (z, (0 : ℝ))).mono_left hprod_le).add
        (((continuous_snd.tendsto (z, (0 : ℝ))).mono_left hprod_le).smul_const v)
    have h2 : Tendsto (fun p : H × ℝ ↦ p.1) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z) :=
      (continuous_fst.tendsto (z, (0 : ℝ))).mono_left hprod_le
    have hsum : Tendsto (fun p : H × ℝ ↦ (1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z)
        (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (1 / 2 : ℝ) * (d z + d z) - d z = 0 := by ring
      have hlim := (((((Metric.continuous_infDist_pt S).tendsto z).comp h1).add
        (((Metric.continuous_infDist_pt S).tendsto z).comp h2)).const_mul
          (1 / 2 : ℝ)).sub_const (d z)
      rwa [h0] at hlim
    exact ((tendsto_zero_iff_norm_tendsto_zero.1 hsum).eventually (Iio_mem_nhds hη)).and
      (Filter.Eventually.mono (Filter.prod_mem_prod univ_mem self_mem_nhdsWithin) fun p hp ↦ hp.2)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · set rd : ℝ := (clarkeDirDeriv d z v).toReal
    have hdz1 : 0 < 2 * (d z + 1) := by linarith [Metric.infDist_nonneg (x := z) (s := S)]
    have hd_lt : clarkeDirDeriv d z v < ((rd + ε / (2 * (d z + 1)) : ℝ) : EReal) := by
      rw [← hd_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ (div_pos hε hdz1)
    have hev_d := eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hd_lt)
    let η : ℝ := ε / (2 * (‖v‖ + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have hle : clarkeDirDeriv (halfInfDistSq S) z v ≤ ((d z * rd + ε : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]
      refine ereal_limsup_le_of_eventually_le_mdc ?_
      filter_upwards [hev_d, hcont_of_pos hη] with p hp ⟨hclose, ht_pos⟩
      rw [EReal.coe_le_coe_iff]
      have hq_d : (d (p.1 + p.2 • v) - d p.1) / p.2 < rd + ε / (2 * (d z + 1)) :=
        EReal.coe_lt_coe_iff.1 hp
      have hq_norm : |(d (p.1 + p.2 • v) - d p.1) / p.2| ≤ ‖v‖ := by
        rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
        simpa [Real.dist_eq, dist_eq_norm, one_mul, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_comm] using
          (Metric.lipschitz_infDist_pt S).dist_le_mul (p.1 + p.2 • v) p.1
      have hident : (halfInfDistSq S (p.1 + p.2 • v) - halfInfDistSq S p.1) / p.2 =
          d z * ((d (p.1 + p.2 • v) - d p.1) / p.2) +
            ((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z) *
              ((d (p.1 + p.2 • v) - d p.1) / p.2) := by
        rw [halfInfDistSq_def, halfInfDistSq_def]; field_simp [ht_pos.ne']; ring
      have herr : ((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z) *
          ((d (p.1 + p.2 • v) - d p.1) / p.2) ≤ ε / 2 := by
        have h1 := (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul hclose.le hq_norm (abs_nonneg _) hη.le))
        refine h1.trans ?_
        dsimp [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg v]
      have hmain : d z * ((d (p.1 + p.2 • v) - d p.1) / p.2) ≤ d z * rd + ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hq_d.le (Metric.infDist_nonneg : 0 ≤ d z)
        have h2 : d z * (ε / (2 * (d z + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hdz1 two_pos]
          nlinarith [Metric.infDist_nonneg (x := z) (s := S)]
        linarith
      rw [hident]; linarith
    exact EReal.coe_le_coe_iff.1 ((hKsq.coe_toReal_clarkeDirDeriv v).trans_le hle)
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg : 0 ≤ d z) with hdz0 | hdz_pos
    · rw [← hdz0, zero_mul]
      have hmin : IsLocalMin (halfInfDistSq S) z := by
        rw [IsLocalMin, IsMinFilter]
        refine Eventually.of_forall fun w ↦ ?_
        change halfInfDistSq S z ≤ halfInfDistSq S w
        have hz0 : halfInfDistSq S z = 0 := by rw [halfInfDistSq_def, ← hdz0]; norm_num
        rw [hz0]; exact halfInfDistSq_nonneg S w
      have h0 := zero_mem_clarkeGradSubdiff_of_isLocalMin hmin v
      rw [← hKsq.coe_toReal_clarkeDirDeriv v] at h0
      have h0' : (0 : ℝ) ≤ (clarkeDirDeriv (halfInfDistSq S) z v).toReal :=
        EReal.coe_le_coe_iff.1 (by simpa using h0)
      linarith
    · set rsq : ℝ := (clarkeDirDeriv (halfInfDistSq S) z v).toReal
      have hsq_lt : clarkeDirDeriv (halfInfDistSq S) z v < ((rsq + ε / 2 : ℝ) : EReal) := by
        rw [← hKsq.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; linarith
      have hev_sq := eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hsq_lt)
      let η : ℝ := ε / (2 * (‖v‖ + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      have hd_le : clarkeDirDeriv d z v ≤ (((rsq + ε) / d z : ℝ) : EReal) := by
        rw [clarkeDirDeriv_def]
        refine ereal_limsup_le_of_eventually_le_mdc ?_
        filter_upwards [hev_sq, hcont_of_pos hη] with p hp ⟨hclose, ht_pos⟩
        rw [EReal.coe_le_coe_iff, le_div_iff₀' hdz_pos]
        have hq_sq : (halfInfDistSq S (p.1 + p.2 • v) - halfInfDistSq S p.1) / p.2 < rsq + ε / 2 :=
          EReal.coe_lt_coe_iff.1 hp
        have hq_norm : |(d (p.1 + p.2 • v) - d p.1) / p.2| ≤ ‖v‖ := by
          rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          simpa [Real.dist_eq, dist_eq_norm, one_mul, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_comm] using
            (Metric.lipschitz_infDist_pt S).dist_le_mul (p.1 + p.2 • v) p.1
        have hident : d z * ((d (p.1 + p.2 • v) - d p.1) / p.2) =
            (halfInfDistSq S (p.1 + p.2 • v) - halfInfDistSq S p.1) / p.2 -
              ((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z) *
                ((d (p.1 + p.2 • v) - d p.1) / p.2) := by
          rw [halfInfDistSq_def, halfInfDistSq_def]; field_simp [ht_pos.ne']; ring
        have herr : |((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z) *
            ((d (p.1 + p.2 • v) - d p.1) / p.2)| ≤ ε / 2 := by
          rw [abs_mul]
          refine (mul_le_mul hclose.le hq_norm (abs_nonneg _) hη.le).trans ?_
          dsimp [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg v]
        rw [hident]; linarith [neg_abs_le (((1 / 2 : ℝ) * (d (p.1 + p.2 • v) + d p.1) - d z) *
          ((d (p.1 + p.2 • v) - d p.1) / p.2))]
      have h1 := EReal.coe_le_coe_iff.1 ((hd_lip.coe_toReal_clarkeDirDeriv v).trans_le hd_le)
      have h2 := (le_div_iff₀' hdz_pos).1 h1
      linarith

/-- Convex-subgradient characterization of `clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z`
outside `S`: when `S` is nonempty and `0 < Metric.infDist z S`, `g ∈ ∂_C d_S(z)` iff
`z - r • g` is a global convex subgradient of `halfNormSqSubHalfInfDistSq S` at `z`, where
`r = Metric.infDist z S`.
-/
theorem mem_clarkeGradSubdiff_infDist_iff_convexSubdiff {S : Set H}
    (hS : S.Nonempty) {z g : H} (hz : 0 < Metric.infDist z S) :
    g ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z ↔
      ∀ w : H, halfNormSqSubHalfInfDistSq S z + ⟪z - Metric.infDist z S • g, w - z⟫_ℝ ≤
        halfNormSqSubHalfInfDistSq S w := by
  set r : ℝ := Metric.infDist z S
  have hconv_eq := clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn (x := z)
    (convexOn_halfNormSqSubHalfInfDistSq hS)
    ((continuous_halfNormSqSubHalfInfDistSq S).continuousAt)
  have hneg_fn : -halfNormSqSubHalfInfDistSq S =
      halfInfDistSq S + -(fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
    ext w; simp [halfNormSqSubHalfInfDistSq_apply]; ring
  have hstrict_neg : HasStrictFDerivAt (-(fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2))
      (innerSL ℝ (-z)) z := by
    convert (hasStrictFDerivAt_half_norm_sq_mdc z).neg using 1
    ext v; simp
  have hsub_neg : clarkeGradSubdiff (-halfNormSqSubHalfInfDistSq S) z =
      clarkeGradSubdiff (halfInfDistSq S) z + {-z} := by
    rw [hneg_fn, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict_neg]
  have hsub_sq : clarkeGradSubdiff (halfInfDistSq S) z =
      r • clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z := by
    ext u
    rw [mem_clarkeGradSubdiff_iff_forall_inner_le, Set.mem_smul_set_iff_inv_smul_mem₀ hz.ne',
      mem_clarkeGradSubdiff_iff_forall_inner_le]
    refine ⟨fun hu v ↦ ?_, fun hu v ↦ ?_⟩
    · have hv := hu v
      have hhd := (isLocallyLipschitzWithAt_infDist_mdc S z).coe_toReal_clarkeDirDeriv v
      rw [clarkeDirDeriv_halfInfDistSq, ← hhd, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hv
      rw [← hhd, EReal.coe_le_coe_iff, real_inner_smul_left]
      exact (inv_mul_le_iff₀ hz).2 (by linarith)
    · have hv := hu v
      have hhd := (isLocallyLipschitzWithAt_infDist_mdc S z).coe_toReal_clarkeDirDeriv v
      rw [← hhd, EReal.coe_le_coe_iff, real_inner_smul_left, inv_mul_le_iff₀ hz] at hv
      rw [clarkeDirDeriv_halfInfDistSq, ← hhd, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact hv
  have hmem_iff : z - r • g ∈ clarkeGradSubdiff (halfNormSqSubHalfInfDistSq S) z ↔
      g ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z := by
    have hsub_neg' : clarkeGradSubdiff (-halfNormSqSubHalfInfDistSq S) z =
        -clarkeGradSubdiff (halfNormSqSubHalfInfDistSq S) z :=
      clarkeGradSubdiff_neg (halfNormSqSubHalfInfDistSq S) z
    have hmem_neg : z - r • g ∈ clarkeGradSubdiff (halfNormSqSubHalfInfDistSq S) z ↔
        -(z - r • g) ∈ -clarkeGradSubdiff (halfNormSqSubHalfInfDistSq S) z :=
      Set.neg_mem_neg.symm
    rw [hmem_neg, ← hsub_neg', hsub_neg, hsub_sq, Set.mem_add]
    constructor
    · rintro ⟨u, ⟨g', hg', rfl⟩, _, rfl, heq⟩
      have hrg : r • g' = r • g := by
        have h := congrArg (fun x : H ↦ x + z) heq
        dsimp only at h
        have h' : r • g' = -(z - r • g) + z := by simpa [add_assoc] using h
        rwa [neg_sub, sub_add_cancel] at h'
      rw [smul_right_inj hz.ne'] at hrg
      rwa [← hrg]
    · intro hg
      exact ⟨r • g, ⟨g, hg, rfl⟩, -z, rfl, by abel⟩
  rw [← hmem_iff, hconv_eq]
  rfl

/-- Semiconcave quadratic upper bound for `halfInfDistSq S` outside `S`: if `S` is nonempty,
`0 < Metric.infDist z S`, and `g ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z`, then for all
`w : H`, `halfInfDistSq S w - halfInfDistSq S z ≤ Metric.infDist z S * ⟪g, w - z⟫_ℝ +
(1 / 2) * ‖w - z‖ ^ 2`. -/
theorem halfInfDistSq_sub_le_of_mem_clarkeGradSubdiff_infDist {S : Set H}
    (hS : S.Nonempty) {z g : H} (hz : 0 < Metric.infDist z S)
    (hg : g ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z) (w : H) :
    halfInfDistSq S w - halfInfDistSq S z ≤
      Metric.infDist z S * ⟪g, w - z⟫_ℝ + (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
  have hineq := (mem_clarkeGradSubdiff_infDist_iff_convexSubdiff hS hz).1 hg w
  rw [halfNormSqSubHalfInfDistSq_apply, halfNormSqSubHalfInfDistSq_apply, inner_sub_left,
    real_inner_smul_left] at hineq
  have hexp : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪z, w - z⟫_ℝ - ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm w z]; ring
  linarith
end AsplundPotential

/-! ### Part 2: Moving-Set Distance Absolute Continuity and Derivative Inequality -/
section MovingInfDistDeriv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- If $C : \mathbb{R} \to H \to \mathcal{P}(H)$ satisfies
$|d(y_1, C(t, x_1)) - d(y_2, C(s, x_2))| \le |\zeta(t) - \zeta(s)| + \|y_1 - y_2\| + L\|x_1 - x_2\|$
on $[a, b]$ ($a \le b$) with $\zeta : \mathbb{R} \to \mathbb{R}$ and $z : \mathbb{R} \to H$
absolutely continuous on $[a, b]$, then $\varphi(t) := d(z(t), C(t, z(t)))$ is absolutely continuous
on $[a, b]$. -/
theorem isAbsolutelyContinuousOn_infDist_moving {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    {C : ℝ → H → Set H} {ζ : ℝ → ℝ} {z : ℝ → H}
    (hC : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x₁ x₂ y₁ y₂ : H,
      |Metric.infDist y₁ (C t x₁) - Metric.infDist y₂ (C s x₂)| ≤
        |ζ t - ζ s| + ‖y₁ - y₂‖ + L * ‖x₁ - x₂‖)
    (hζ : ODE.IsAbsolutelyContinuousOn ζ a b) (hz : ODE.IsAbsolutelyContinuousOn z a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ Metric.infDist (z t) (C t (z t))) a b := by
  refine ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab ?_
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  have hζ_ac := hζ.absolutelyContinuousOnInterval hab
  have hz_ac := hz.absolutelyContinuousOnInterval hab
  rw [absolutelyContinuousOnInterval_iff] at hζ_ac hz_ac
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hζ_ac (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hz_ac (ε / (2 * (1 + L + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun E hE hE_sum ↦ ?_⟩
  have hsum1 := hδ₁ E hE (hE_sum.trans_le (min_le_left _ _))
  have hsum2 := hδ₂ E hE (hE_sum.trans_le (min_le_right _ _))
  have hterm : ∀ i ∈ Finset.range E.1,
      dist (Metric.infDist (z (E.2 i).1) (C (E.2 i).1 (z (E.2 i).1)))
        (Metric.infDist (z (E.2 i).2) (C (E.2 i).2 (z (E.2 i).2))) ≤
      dist (ζ (E.2 i).1) (ζ (E.2 i).2) + (1 + L) * dist (z (E.2 i).1) (z (E.2 i).2) := by
    intro i hi
    have hmem := hE.1 i hi
    rw [uIcc_of_le hab] at hmem
    have hc := hC (E.2 i).1 hmem.1 (E.2 i).2 hmem.2 (z (E.2 i).1) (z (E.2 i).2)
      (z (E.2 i).1) (z (E.2 i).2)
    simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, add_assoc, add_mul, one_mul] using hc
  calc ∑ i ∈ Finset.range E.1,
        dist (Metric.infDist (z (E.2 i).1) (C (E.2 i).1 (z (E.2 i).1)))
          (Metric.infDist (z (E.2 i).2) (C (E.2 i).2 (z (E.2 i).2)))
      ≤ (∑ i ∈ Finset.range E.1, dist (ζ (E.2 i).1) (ζ (E.2 i).2)) +
          (1 + L) * ∑ i ∈ Finset.range E.1, dist (z (E.2 i).1) (z (E.2 i).2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
    _ < ε / 2 + (1 + L) * (ε / (2 * (1 + L + 1))) := by
        have hm := mul_le_mul_of_nonneg_left hsum2.le (by positivity : 0 ≤ 1 + L)
        linarith
    _ ≤ ε := by
        have h1 : (1 + L) * (ε / (2 * (1 + L + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
        linarith

/-- Pointwise derivative upper bounds for $\varphi(t) = d(z(t), C(t, z(t)))$:
(1) if $t \in [a, b)$ (or $s \to t$ within $[a, b]$), $|\varphi'| \le |\zeta'| + (1 + L)\|z'\|$;
(2) if $t \in [a, b)$, $C(t, z(t))$ is nonempty and closed, and $z(t) \notin C(t, z(t))$, then for
every $y^* \in \partial_C d_{C(t, z(t))}(z(t))$, $\varphi' \le |\zeta'| + L\|z'\| + \langle y^*,
z' \rangle$. -/
theorem hasDerivAt_infDist_moving_le {a b t L φ' ζ' : ℝ} {z' : H}
    {C : ℝ → H → Set H} {ζ : ℝ → ℝ} {z : ℝ → H}
    (ht_lo : a ≤ t) (ht_hi : t < b) (_hL : 0 ≤ L)
    (hC : ∀ u ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x₁ x₂ y₁ y₂ : H,
      |Metric.infDist y₁ (C u x₁) - Metric.infDist y₂ (C s x₂)| ≤
        |ζ u - ζ s| + ‖y₁ - y₂‖ + L * ‖x₁ - x₂‖)
    (hφ : HasDerivAt (fun s ↦ Metric.infDist (z s) (C s (z s))) φ' t)
    (hζ : HasDerivAt ζ ζ' t) (hz : HasDerivAt z z' t) :
    |φ'| ≤ |ζ'| + (1 + L) * ‖z'‖ ∧
      ((C t (z t)).Nonempty → IsClosed (C t (z t)) → z t ∉ C t (z t) →
        ∀ y_star ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w (C t (z t))) (z t),
          φ' ≤ |ζ'| + L * ‖z'‖ + ⟪y_star, z'⟫_ℝ) := by
  let φ : ℝ → ℝ := fun s ↦ Metric.infDist (z s) (C s (z s))
  have hnhds_pos : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have hφ_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (t + h) - φ t)) (𝓝[>] 0) (𝓝 φ') := by
    simpa [smul_eq_mul] using hφ.tendsto_slope_zero_right
  have hζ_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * (ζ (t + h) - ζ t)) (𝓝[>] 0) (𝓝 ζ') := by
    simpa [smul_eq_mul] using hζ.tendsto_slope_zero_right
  have hz_lim : Tendsto (fun h : ℝ ↦ h⁻¹ • (z (t + h) - z t)) (𝓝[>] 0) (𝓝 z') :=
    hz.tendsto_slope_zero_right
  have hz_norm_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * ‖z (t + h) - z t‖) (𝓝[>] 0) (𝓝 ‖z'‖) := by
    refine (hz_lim.norm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  have hζ_abs_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * |ζ (t + h) - ζ t|) (𝓝[>] 0) (𝓝 |ζ'|) := by
    refine (hζ_lim.abs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
  have hev_mem : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ t + h ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht_hi)] with h ⟨hh0, hhb⟩
    exact ⟨hh0, ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, fun hS_ne hS_closed hzt_not y_star hy_star ↦ ?_⟩
  · have hev_abs : ∀ᶠ h : ℝ in 𝓝[>] 0,
        |h⁻¹ * (φ (t + h) - φ t)| ≤
          h⁻¹ * |ζ (t + h) - ζ t| + (1 + L) * (h⁻¹ * ‖z (t + h) - z t‖) := by
      filter_upwards [hev_mem] with h ⟨hh_pos, hth⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
      have hc := hC (t + h) hth t ⟨ht_lo, ht_hi.le⟩ (z (t + h)) (z t) (z (t + h)) (z t)
      have hc' : |φ (t + h) - φ t| ≤ |ζ (t + h) - ζ t| + (1 + L) * ‖z (t + h) - z t‖ := by
        dsimp [φ]; linarith
      have hm := mul_le_mul_of_nonneg_left hc' (inv_nonneg.2 hh_pos.le)
      linarith
    exact le_of_tendsto_of_tendsto hφ_lim.abs
      (hζ_abs_lim.add (hz_norm_lim.const_mul (1 + L))) hev_abs
  · let S : Set H := C t (z t)
    set r : ℝ := Metric.infDist (z t) S
    have hr_pos : 0 < r :=
      lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
        hzt_not ((hS_closed.mem_iff_infDist_zero hS_ne).2 h0.symm)
    have hd_cont : Tendsto (fun h : ℝ ↦ (Metric.infDist (z (t + h)) S + r) / 2)
        (𝓝[>] 0) (𝓝 r) := by
      have h1 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 (t + 0)) :=
        (tendsto_const_nhds (x := t)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [add_zero] at h1
      have h2 := ((Metric.continuous_infDist_pt S).tendsto (z t)).comp
        (hz.continuousAt.tendsto.comp h1)
      have h3 : Tendsto (fun h : ℝ ↦ (Metric.infDist (z (t + h)) S + r) / 2)
          (𝓝[>] 0) (𝓝 ((Metric.infDist (z t) S + r) / 2)) :=
        (h2.add (tendsto_const_nhds (x := r))).div_const 2
      rwa [show (Metric.infDist (z t) S + r) / 2 = r by dsimp [r]; ring] at h3
    have hev_dpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < (Metric.infDist (z (t + h)) S + r) / 2 :=
      hd_cont.eventually (Ioi_mem_nhds hr_pos)
    have hquad_lim : Tendsto (fun h : ℝ ↦
        ((Metric.infDist (z (t + h)) S + r) / 2)⁻¹ *
          (r * ⟪y_star, h⁻¹ • (z (t + h) - z t)⟫_ℝ +
            (1 / 2 : ℝ) * h * (h⁻¹ * ‖z (t + h) - z t‖) ^ 2))
        (𝓝[>] 0) (𝓝 ⟪y_star, z'⟫_ℝ) := by
      have hinner_lim : Tendsto (fun h : ℝ ↦ r * ⟪y_star, h⁻¹ • (z (t + h) - z t)⟫_ℝ)
          (𝓝[>] 0) (𝓝 (r * ⟪y_star, z'⟫_ℝ)) :=
        (((continuous_const.inner continuous_id).tendsto z').comp hz_lim).const_mul r
      have hrem_lim : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * h * (h⁻¹ * ‖z (t + h) - z t‖) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        have hh0 : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
            nhdsWithin_le_nhds).const_mul (1 / 2 : ℝ)
        simpa using hh0.mul (hz_norm_lim.pow 2)
      convert (hd_cont.inv₀ hr_pos.ne').mul (hinner_lim.add hrem_lim) using 1
      rw [add_zero, inv_mul_cancel_left₀ hr_pos.ne']
    have hev_upper : ∀ᶠ h : ℝ in 𝓝[>] 0,
        h⁻¹ * (φ (t + h) - φ t) ≤
          h⁻¹ * |ζ (t + h) - ζ t| + L * (h⁻¹ * ‖z (t + h) - z t‖) +
            ((Metric.infDist (z (t + h)) S + r) / 2)⁻¹ *
              (r * ⟪y_star, h⁻¹ • (z (t + h) - z t)⟫_ℝ +
                (1 / 2 : ℝ) * h * (h⁻¹ * ‖z (t + h) - z t‖) ^ 2) := by
      filter_upwards [hev_mem, hev_dpos] with h ⟨hh_pos, hth⟩ hd_pos_h
      have hstep1 : φ (t + h) - Metric.infDist (z (t + h)) S ≤
          |ζ (t + h) - ζ t| + L * ‖z (t + h) - z t‖ := by
        have hc := hC (t + h) hth t ⟨ht_lo, ht_hi.le⟩ (z (t + h)) (z t) (z (t + h)) (z (t + h))
        simp only [sub_self, norm_zero, add_zero] at hc
        exact (le_abs_self _).trans hc
      have hstep2 := halfInfDistSq_sub_le_of_mem_clarkeGradSubdiff_infDist hS_ne hr_pos hy_star
        (z (t + h))
      have hdiff_sq : halfInfDistSq S (z (t + h)) - halfInfDistSq S (z t) =
          ((Metric.infDist (z (t + h)) S + r) / 2) * (Metric.infDist (z (t + h)) S - r) := by
        rw [halfInfDistSq_def, halfInfDistSq_def]; dsimp [r]; ring
      rw [hdiff_sq] at hstep2
      change ((Metric.infDist (z (t + h)) S + r) / 2) * (Metric.infDist (z (t + h)) S - r) ≤
        r * ⟪y_star, z (t + h) - z t⟫_ℝ + (1 / 2 : ℝ) * ‖z (t + h) - z t‖ ^ 2 at hstep2
      have hstep2' : Metric.infDist (z (t + h)) S - r ≤
          ((Metric.infDist (z (t + h)) S + r) / 2)⁻¹ *
            (r * ⟪y_star, z (t + h) - z t⟫_ℝ + (1 / 2 : ℝ) * ‖z (t + h) - z t‖ ^ 2) := by
        rwa [← le_inv_mul_iff₀ hd_pos_h] at hstep2
      have hdiv2 : h⁻¹ * (Metric.infDist (z (t + h)) S - r) ≤
          ((Metric.infDist (z (t + h)) S + r) / 2)⁻¹ *
            (r * ⟪y_star, h⁻¹ • (z (t + h) - z t)⟫_ℝ +
              (1 / 2 : ℝ) * h * (h⁻¹ * ‖z (t + h) - z t‖) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hstep2' (inv_nonneg.2 hh_pos.le)
        refine hm.trans_eq ?_
        rw [real_inner_smul_right]; field_simp [hh_pos.ne', hd_pos_h.ne']
      have hdiv1 := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.2 hh_pos.le)
      have hsplit : φ (t + h) - φ t =
          (φ (t + h) - Metric.infDist (z (t + h)) S) + (Metric.infDist (z (t + h)) S - r) := by
        dsimp [φ, r, S]; ring
      rw [hsplit, mul_add]; linarith
    exact le_of_tendsto_of_tendsto hφ_lim
      ((hζ_abs_lim.add (hz_norm_lim.const_mul L)).add hquad_lim) hev_upper
end MovingInfDistDeriv

/-! ### Part 3: Joint Norm-to-Weak Closed Graph and Upper Hemicontinuity on Subsmooth Families -/
section SubsmoothMovingUsc
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma near_unit_normal_subsmooth {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {y : H} (hy : y ∉ S) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ S, ∃ x_star ∈ clarkeNormalCone S x ∩ Metric.closedBall (0 : H) 1,
      ‖y - x‖ < Metric.infDist y S + η ∧
        ‖x_star - ((‖y - x‖⁻¹ : ℝ) • (y - x))‖ ≤ 2 * η := by
  obtain ⟨w₀, hw₀S, hw₀_lt⟩ := (Metric.infDist_lt_iff hS_ne).1
    (lt_add_of_pos_right (Metric.infDist y S) hη)
  obtain ⟨x, hxS, u, huN, hx_le, hu_diff⟩ :=
    exists_mem_clarkeNormalCone_near_infDist hS_closed hy hw₀S hη
  let r : ℝ := ‖y - x‖
  have hr_pos : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy (h ▸ hxS))
  let n : H := (r⁻¹ : ℝ) • (y - x)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), ← show r = ‖y - x‖ from rfl,
      inv_mul_cancel₀ hr_pos.ne']
  have hu_norm : ‖u‖ ≤ 1 + η := by
    have h1 := norm_add_le (u - n) n; rw [sub_add_cancel, hn_norm] at h1; linarith
  let x_star : H := (1 + η)⁻¹ • u
  refine ⟨x, hxS, x_star, ⟨⟨hxS, ?_⟩, ?_⟩,
    hx_le.trans_lt (by simpa [dist_eq_norm] using hw₀_lt), ?_⟩
  · rw [Metric.mem_polarCone_iff]
    intro h hh; change ⟪(1 + η)⁻¹ • u, h⟫_ℝ ≤ 0; rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (by positivity))
      ((Metric.mem_polarCone_iff.1 huN.2) h hh)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hsplit : x_star - n = (u - n) - (η / (1 + η)) • u := by
      dsimp [x_star]
      have hcoef : (1 : ℝ) - η / (1 + η) = (1 + η)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + η := by positivity
        field_simp; ring
      rw [← hcoef, sub_smul, one_smul]; abel
    have hnorm2 : ‖(η / (1 + η)) • u‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hu_norm hη.le
    calc ‖x_star - n‖ ≤ ‖u - n‖ + ‖(η / (1 + η)) • u‖ := by rw [hsplit]; exact norm_sub_le _ _
      _ ≤ η + η := add_le_add hu_diff hnorm2
      _ = 2 * η := by ring

private lemma subdiff_infDist_inner_le_of_subsmooth {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {ε δ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16) (hδ_pos : 0 < δ)
    (hsub : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ < δ →
      ∀ x₁' ∈ clarkeNormalCone S x₁ ∩ Metric.closedBall (0 : H) 1,
      ∀ x₂' ∈ clarkeNormalCone S x₂ ∩ Metric.closedBall (0 : H) 1,
        -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ)
    {z g y' : H} (hd_lt : Metric.infDist z S < δ / 8)
    (hg : g ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w S) z)
    (hy' : y' ∈ S) (hzy'_lt : ‖y' - z‖ < δ / 2) :
    ⟪g, y' - z⟫_ℝ ≤ (Real.sqrt (3 * ε) + 2 * ε) * ‖y' - z‖ := by
  by_cases hzS : z ∈ S
  · have hgN := clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_closedBall hzS hg
    have h0N : (0 : H) ∈ clarkeNormalCone S y' ∩ Metric.closedBall (0 : H) 1 :=
      ⟨⟨hy', Metric.mem_polarCone_iff.2 fun w _ ↦ by simp⟩, by simp⟩
    have hzy' : ‖z - y'‖ < δ := by rw [norm_sub_rev]; linarith
    have hineq := hsub z hzS y' hy' hzy' g hgN 0 h0N
    rw [sub_zero, norm_sub_rev] at hineq
    have hneg : ⟪g, z - y'⟫_ℝ = -⟪g, y' - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have h1 : ⟪g, y' - z⟫_ℝ ≤ ε * ‖y' - z‖ := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.sqrt_nonneg (3 * ε)]) (norm_nonneg _))
  · have hd_pos : 0 < Metric.infDist z S :=
      lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
        hzS ((hS_closed.mem_iff_infDist_zero hS_ne).2 h0.symm)
    let η₀ : ℝ := min (ε / 16) (δ / 16)
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
    obtain ⟨x₀, hx₀S, x₀_star, hx₀_star_mem, hx₀_lt, hx₀_star_diff⟩ :=
      near_unit_normal_subsmooth hS_ne hS_closed hzS hη₀_pos
    let r₀ : ℝ := ‖z - x₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hzS (h ▸ hx₀S))
    have hr₀_lt : r₀ < 3 * δ / 16 := by
      have : η₀ ≤ δ / 16 := min_le_right _ _; dsimp [r₀]; linarith
    let n₀ : H := (r₀⁻¹ : ℝ) • (z - x₀)
    have hn₀_norm : ‖n₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀_pos.le), ← show r₀ = ‖z - x₀‖ from rfl,
        inv_mul_cancel₀ hr₀_pos.ne']
    have hx₀_diff' : ‖x₀_star - n₀‖ ≤ 2 * (ε / 16) :=
      hx₀_star_diff.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
    have hdir_ub : ∀ v : H,
        clarkeDirDeriv (fun w ↦ Metric.infDist w S) z v ≤
          ((⟪n₀, v⟫_ℝ + Real.sqrt (3 * ε) * ‖v‖ : ℝ) : EReal) := fun v ↦ by
      rw [← (isLocallyLipschitzWithAt_infDist_mdc S z).coe_toReal_clarkeDirDeriv v,
        EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
      let η : ℝ := min (ε / 16) (min (δ / 16) (Metric.infDist z S / 16))
      have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hη_le_eps : η ≤ ε / 16 := min_le_left _ _
      have hη_le_delta : η ≤ δ / 16 := (min_le_right _ _).trans (min_le_left _ _)
      let r_ball : ℝ := min (η * Metric.infDist z S) (min (δ / 16) (Metric.infDist z S / 4))
      have hr_ball_pos : 0 < r_ball :=
        lt_min (by positivity) (lt_min (by positivity) (by positivity))
      let t_max : ℝ := min (τ / 3)
        ((τ / 3) * (3 * Metric.infDist z S / 4) / (‖v‖ ^ 2 + 1))
      have ht_max_pos : 0 < t_max := lt_min (by positivity) (by positivity)
      have hd_le : clarkeDirDeriv (fun w ↦ Metric.infDist w S) z v ≤
          ((⟪n₀, v⟫_ℝ + Real.sqrt (3 * ε) * ‖v‖ + τ : ℝ) : EReal) := by
        rw [clarkeDirDeriv_def]
        refine ereal_limsup_le_of_eventually_le_mdc ?_
        filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds z hr_ball_pos)
          (Ioo_mem_nhdsGT ht_max_pos)] with p ⟨hy_ball, ht_pos, ht_lt⟩
        rw [EReal.coe_le_coe_iff]
        have hyz_norm : ‖p.1 - z‖ < r_ball := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        have hy_dist_lo : 3 * Metric.infDist z S / 4 < Metric.infDist p.1 S := by
          have h1 := Metric.infDist_le_infDist_add_dist (x := z) (y := p.1) (s := S)
          rw [dist_comm, dist_eq_norm] at h1
          have h2 : ‖p.1 - z‖ < Metric.infDist z S / 4 :=
            hyz_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          linarith
        have hy_not : p.1 ∉ S := fun hmem ↦ by
          rw [Metric.infDist_zero_of_mem hmem] at hy_dist_lo; linarith
        let ηy : ℝ := min η (p.2 ^ 2)
        have hηy_pos : 0 < ηy := lt_min hη_pos (sq_pos_of_pos ht_pos)
        obtain ⟨xy, hxyS, xy_star, hxy_star_mem, hry_hi, hxy_star_diff⟩ :=
          near_unit_normal_subsmooth hS_ne hS_closed hy_not hηy_pos
        let ry : ℝ := ‖p.1 - xy‖
        have hry_lo : Metric.infDist p.1 S ≤ ry := by
          simpa [ry, dist_eq_norm] using Metric.infDist_le_dist_of_mem hxyS
        have hry_pos : 0 < ry := lt_of_lt_of_le (by linarith) hry_lo
        let ny : H := (ry⁻¹ : ℝ) • (p.1 - xy)
        have hny_norm : ‖ny‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hry_pos.le),
            ← show ry = ‖p.1 - xy‖ from rfl, inv_mul_cancel₀ hry_pos.ne']
        have hy_dist_hi : Metric.infDist p.1 S < Metric.infDist z S + δ / 16 := by
          have h1 := Metric.infDist_le_infDist_add_dist (x := p.1) (y := z) (s := S)
          rw [dist_eq_norm] at h1
          have h2 : ‖p.1 - z‖ < δ / 16 :=
            hyz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          linarith
        have hry_lt_delta : ry < Metric.infDist z S + δ / 8 := by
          have : ηy ≤ δ / 16 := (min_le_left _ _).trans hη_le_delta; linarith
        have hxx_split : x₀ - xy = (x₀ - z) + (z - p.1) + (p.1 - xy) := by abel
        have hxx_lt : ‖x₀ - xy‖ < δ := by
          have h1 : ‖x₀ - z‖ < 3 * δ / 16 := by rwa [norm_sub_rev]
          have h2 : ‖z - p.1‖ < δ / 16 := by
            rw [norm_sub_rev]; exact hyz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h3 : ‖p.1 - xy‖ < δ / 8 + δ / 8 := by linarith [hry_lt_delta, hd_lt]
          have htri : ‖x₀ - xy‖ ≤ ‖x₀ - z‖ + ‖z - p.1‖ + ‖p.1 - xy‖ := by
            rw [hxx_split]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          linarith
        have hsub_ineq := hsub x₀ hx₀S xy hxyS hxx_lt x₀_star hx₀_star_mem xy_star hxy_star_mem
        have hxx_le : ‖x₀ - xy‖ ≤ r₀ + ry + ‖z - p.1‖ := by
          have htri : ‖x₀ - xy‖ ≤ ‖x₀ - z‖ + ‖z - p.1‖ + ‖p.1 - xy‖ := by
            rw [hxx_split]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          rw [norm_sub_rev x₀ z] at htri; dsimp [r₀, ry]; linarith
        have hdiff_star : ‖(x₀_star - xy_star) - (n₀ - ny)‖ ≤ ε / 4 := by
          have h2 : ‖xy_star - ny‖ ≤ 2 * (ε / 16) := hxy_star_diff.trans
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hη_le_eps) zero_le_two)
          rw [show (x₀_star - xy_star) - (n₀ - ny) = (x₀_star - n₀) - (xy_star - ny) by abel]
          exact (norm_sub_le _ _).trans (by linarith)
        have hinner_diff : -((5 / 4 * ε) * ‖x₀ - xy‖) ≤ ⟪n₀ - ny, x₀ - xy⟫_ℝ := by
          have h1 : ⟪n₀ - ny, x₀ - xy⟫_ℝ =
              ⟪x₀_star - xy_star, x₀ - xy⟫_ℝ + ⟪n₀ - ny - (x₀_star - xy_star), x₀ - xy⟫_ℝ := by
            rw [← inner_add_left, add_sub_cancel]
          have hcs : ⟪(x₀_star - xy_star) - (n₀ - ny), x₀ - xy⟫_ℝ ≤ (ε / 4) * ‖x₀ - xy‖ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff_star (norm_nonneg _))
          rw [show ⟪n₀ - ny - (x₀_star - xy_star), x₀ - xy⟫_ℝ =
              -⟪(x₀_star - xy_star) - (n₀ - ny), x₀ - xy⟫_ℝ by rw [← inner_neg_left, neg_sub]] at h1
          linarith
        have hvec_id : x₀ - xy = ry • ny - r₀ • n₀ + (z - p.1) := by
          have hz₀ : z - x₀ = r₀ • n₀ := by
            dsimp [n₀]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
          have hpy : p.1 - xy = ry • ny := by
            dsimp [ny]; rw [smul_smul, mul_inv_cancel₀ hry_pos.ne', one_smul]
          calc x₀ - xy = (z - (z - x₀)) - (p.1 - (p.1 - xy)) := by abel
            _ = ry • ny - r₀ • n₀ + (z - p.1) := by rw [hz₀, hpy]; abel
        have hinner_id : ⟪n₀ - ny, x₀ - xy⟫_ℝ =
            -(r₀ + ry) * (1 - ⟪n₀, ny⟫_ℝ) + ⟪n₀ - ny, z - p.1⟫_ℝ := by
          have hn₀n₀ : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
          have hnny : ⟪ny, ny⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hny_norm, one_pow]
          have ha : ⟪n₀, ry • ny - r₀ • n₀⟫_ℝ = ry * ⟪n₀, ny⟫_ℝ - r₀ := by
            rw [inner_sub_right, real_inner_smul_right n₀ ny ry, real_inner_smul_right n₀ n₀ r₀,
              hn₀n₀, mul_one]
          have hb : ⟪ny, ry • ny - r₀ • n₀⟫_ℝ = ry - r₀ * ⟪n₀, ny⟫_ℝ := by
            rw [inner_sub_right, real_inner_smul_right ny ny ry, real_inner_smul_right ny n₀ r₀,
              hnny, mul_one, real_inner_comm ny n₀]
          rw [hvec_id, inner_add_right, inner_sub_left, ha, hb]; ring
        have hz_p_le : ‖z - p.1‖ ≤ η * (r₀ + ry) := by
          have h1 : ‖z - p.1‖ < η * Metric.infDist z S := by
            rw [norm_sub_rev]; exact hyz_norm.trans_le (min_le_left _ _)
          have h2 : Metric.infDist z S ≤ r₀ := by
            simpa [r₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀S
          have h3 : η * Metric.infDist z S ≤ η * (r₀ + ry) :=
            mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          linarith
        have hinner_zp : ⟪n₀ - ny, z - p.1⟫_ℝ ≤ 2 * η * (r₀ + ry) := by
          have hn_diff : ‖n₀ - ny‖ ≤ 2 :=
            (norm_sub_le n₀ ny).trans (by rw [hn₀_norm, hny_norm]; norm_num)
          exact (real_inner_le_norm _ _).trans (by
            simpa [mul_assoc] using mul_le_mul hn_diff hz_p_le (norm_nonneg _) (by norm_num))
        have hr_sum_pos : 0 < r₀ + ry := by positivity
        have hone_sub : 1 - ⟪n₀, ny⟫_ℝ ≤ 3 / 2 * ε := by
          have hxx_bd : ‖x₀ - xy‖ ≤ (1 + η) * (r₀ + ry) := by linarith
          have hle1 :
              (r₀ + ry) * (1 - ⟪n₀, ny⟫_ℝ) ≤ (5 / 4 * ε) * ‖x₀ - xy‖ + 2 * η * (r₀ + ry) := by
            rw [hinner_id] at hinner_diff; linarith
          have hη1 : η ≤ 1 / 16 := hη_le_eps.trans (by linarith)
          have hη_bound : (5 / 4 * ε) * (1 + η) + 2 * η ≤ 3 / 2 * ε := by
            have h1 : (5 / 4 * ε) * (1 + η) ≤ (5 / 4 * ε) * (1 + 1 / 16) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h2 : 2 * η ≤ 2 * (ε / 16) := mul_le_mul_of_nonneg_left hη_le_eps zero_le_two
            linarith
          have hmul : (1 - ⟪n₀, ny⟫_ℝ) * (r₀ + ry) ≤ (3 / 2 * ε) * (r₀ + ry) := by
            calc (1 - ⟪n₀, ny⟫_ℝ) * (r₀ + ry) = (r₀ + ry) * (1 - ⟪n₀, ny⟫_ℝ) := mul_comm _ _
              _ ≤ (5 / 4 * ε) * ((1 + η) * (r₀ + ry)) + 2 * η * (r₀ + ry) :=
                hle1.trans (add_le_add (mul_le_mul_of_nonneg_left hxx_bd (by positivity)) le_rfl)
              _ = ((5 / 4 * ε) * (1 + η) + 2 * η) * (r₀ + ry) := by ring
              _ ≤ (3 / 2 * ε) * (r₀ + ry) := mul_le_mul_of_nonneg_right hη_bound hr_sum_pos.le
          exact (mul_le_mul_iff_left₀ hr_sum_pos).1 hmul
        have hny_n₀_norm : ‖ny - n₀‖ ≤ Real.sqrt (3 * ε) := by
          have hsq : ‖ny - n₀‖ ^ 2 ≤ 3 * ε := by
            rw [norm_sub_sq_real, hny_norm, hn₀_norm, one_pow, real_inner_comm n₀ ny]; linarith
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
        let u : ℝ := ‖ry • ny + p.2 • v‖
        have hu_ry_pos : 0 < u + ry := by have : 0 ≤ u := norm_nonneg _; positivity
        have hdist_u : Metric.infDist (p.1 + p.2 • v) S ≤ u := by
          have h1 : Metric.infDist (p.1 + p.2 • v) S ≤ ‖(p.1 + p.2 • v) - xy‖ := by
            simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxyS
          have hpy : p.1 - xy = ry • ny := by
            dsimp [ny]; rw [smul_smul, mul_inv_cancel₀ hry_pos.ne', one_smul]
          rwa [show (p.1 + p.2 • v) - xy = (p.1 - xy) + p.2 • v by abel, hpy] at h1
        have hu_sq : u ^ 2 - ry ^ 2 = 2 * p.2 * ry * ⟪ny, v⟫_ℝ + p.2 ^ 2 * ‖v‖ ^ 2 := by
          dsimp [u]
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hry_pos.le, hny_norm, mul_one,
            norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_left, real_inner_smul_right]
          ring
        have hu_sub_le : (u - ry) / p.2 ≤ ⟪ny, v⟫_ℝ + 2 * (p.2 * ‖v‖ ^ 2 / ry) := by
          have hdiff_ry : u - ry = (u ^ 2 - ry ^ 2) / (u + ry) := by
            rw [show u ^ 2 - ry ^ 2 = (u - ry) * (u + ry) by ring,
              mul_div_cancel_right₀ _ hu_ry_pos.ne']
          rw [hdiff_ry, hu_sq, div_div, mul_comm (u + ry) p.2, ← div_div,
            show (2 * p.2 * ry * ⟪ny, v⟫_ℝ + p.2 ^ 2 * ‖v‖ ^ 2) / p.2 =
              2 * ry * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2 by field_simp [ht_pos.ne']]
          rw [div_le_iff₀ hu_ry_pos]
          have hu_lo : ry - p.2 * ‖v‖ ≤ u := by
            have h1 := norm_sub_norm_le (ry • ny) (-(p.2 • v))
            rw [sub_neg_eq_add, norm_smul, Real.norm_of_nonneg hry_pos.le, hny_norm, mul_one,
              norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
            exact h1
          have hcs : |⟪ny, v⟫_ℝ| ≤ ‖v‖ := by
            simpa [hny_norm, one_mul] using abs_real_inner_le_norm ny v
          have h1 : 2 * ry * ⟪ny, v⟫_ℝ ≤ (u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2 := by
            rcases le_or_gt 0 ⟪ny, v⟫_ℝ with hsign | hsign
            · calc 2 * ry * ⟪ny, v⟫_ℝ ≤ ((u + ry) + p.2 * ‖v‖) * ⟪ny, v⟫_ℝ :=
                  mul_le_mul_of_nonneg_right (by linarith) hsign
                _ = (u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ * ⟪ny, v⟫_ℝ := by ring
                _ ≤ (u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ * ‖v‖ :=
                  add_le_add le_rfl
                    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) (by positivity))
                _ = (u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2 := by ring
            · have hu_hi : u ≤ ry + p.2 * ‖v‖ := (norm_add_le _ _).trans (by
                rw [norm_smul, Real.norm_of_nonneg hry_pos.le, hny_norm, mul_one,
                  norm_smul, Real.norm_of_nonneg ht_pos.le])
              have hneg_le : -⟪ny, v⟫_ℝ ≤ ‖v‖ := (neg_le_abs _).trans hcs
              have hprod : (u + ry) * (-⟪ny, v⟫_ℝ) ≤ (2 * ry + p.2 * ‖v‖) * (-⟪ny, v⟫_ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (neg_pos.2 hsign).le
              have hprod2 : p.2 * ‖v‖ * (-⟪ny, v⟫_ℝ) ≤ p.2 * ‖v‖ ^ 2 := by
                calc p.2 * ‖v‖ * (-⟪ny, v⟫_ℝ) ≤ p.2 * ‖v‖ * ‖v‖ :=
                      mul_le_mul_of_nonneg_left hneg_le (by positivity)
                  _ = p.2 * ‖v‖ ^ 2 := by ring
              linarith [show (u + ry) * (-⟪ny, v⟫_ℝ) = -((u + ry) * ⟪ny, v⟫_ℝ) by ring,
                show (2 * ry + p.2 * ‖v‖) * (-⟪ny, v⟫_ℝ) =
                  -(2 * ry * ⟪ny, v⟫_ℝ) + p.2 * ‖v‖ * (-⟪ny, v⟫_ℝ) by ring]
          have h2 : p.2 * ‖v‖ ^ 2 ≤ p.2 * ‖v‖ ^ 2 / ry * (u + ry) := by
            have hry_le_sum : ry ≤ u + ry := by have : 0 ≤ u := norm_nonneg _; linarith
            calc p.2 * ‖v‖ ^ 2 = p.2 * ‖v‖ ^ 2 / ry * ry := by field_simp [hry_pos.ne']
              _ ≤ p.2 * ‖v‖ ^ 2 / ry * (u + ry) :=
                mul_le_mul_of_nonneg_left hry_le_sum (by positivity)
          calc 2 * ry * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2
              ≤ ((u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2) + p.2 * ‖v‖ ^ 2 := add_le_add h1 le_rfl
            _ ≤ ((u + ry) * ⟪ny, v⟫_ℝ + p.2 * ‖v‖ ^ 2 / ry * (u + ry)) +
                  p.2 * ‖v‖ ^ 2 / ry * (u + ry) :=
                add_le_add (add_le_add le_rfl h2) h2
            _ = (⟪ny, v⟫_ℝ + 2 * (p.2 * ‖v‖ ^ 2 / ry)) * (u + ry) := by ring
        have hry_dist : ry - Metric.infDist p.1 S ≤ p.2 ^ 2 := by
          have : ηy ≤ p.2 ^ 2 := min_le_right _ _; linarith
        have hquot : (Metric.infDist (p.1 + p.2 • v) S - Metric.infDist p.1 S) / p.2 ≤
            (u - ry) / p.2 + p.2 := by
          rw [div_le_iff₀ ht_pos]
          have h2 : ((u - ry) / p.2 + p.2) * p.2 = (u - ry) + p.2 ^ 2 := by field_simp
          linarith
        have ht_tau1 : p.2 ≤ τ / 3 := ht_lt.le.trans (min_le_left _ _)
        have ht_tau2 : p.2 * ‖v‖ ^ 2 / ry ≤ τ / 3 := by
          rw [div_le_iff₀ hry_pos]
          have ht2 := ht_lt.le.trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at ht2
          have hry_gt : 3 * Metric.infDist z S / 4 ≤ ry := hy_dist_lo.le.trans hry_lo
          calc p.2 * ‖v‖ ^ 2 ≤ p.2 * (‖v‖ ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
            _ ≤ τ / 3 * (3 * Metric.infDist z S / 4) := ht2
            _ ≤ τ / 3 * ry := mul_le_mul_of_nonneg_left hry_gt (by positivity)
        have hny_v : ⟪ny, v⟫_ℝ ≤ ⟪n₀, v⟫_ℝ + Real.sqrt (3 * ε) * ‖v‖ := by
          have hsplit : ⟪ny, v⟫_ℝ = ⟪n₀, v⟫_ℝ + ⟪ny - n₀, v⟫_ℝ := by
            rw [← inner_add_left, add_sub_cancel]
          have hcs := (real_inner_le_norm (ny - n₀) v).trans
            (mul_le_mul_of_nonneg_right hny_n₀_norm (norm_nonneg v))
          linarith
        linarith
      exact EReal.coe_le_coe_iff.1
        (((isLocallyLipschitzWithAt_infDist_mdc S z).coe_toReal_clarkeDirDeriv v).trans_le hd_le)
    have hg_n₀_norm : ‖g - n₀‖ ≤ Real.sqrt (3 * ε) := by
      have h1 := EReal.coe_le_coe_iff.1 ((hg (g - n₀)).trans (hdir_ub (g - n₀)))
      simp only [innerSL_apply_apply] at h1
      have h2 : ‖g - n₀‖ ^ 2 = ⟪g, g - n₀⟫_ℝ - ⟪n₀, g - n₀⟫_ℝ := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      by_cases hgn0 : ‖g - n₀‖ = 0
      · rw [hgn0]; exact Real.sqrt_nonneg _
      · have hpos : 0 < ‖g - n₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgn0)
        have hsq : ‖g - n₀‖ ^ 2 ≤ Real.sqrt (3 * ε) * ‖g - n₀‖ := by linarith
        rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hpos
    have hg_star_norm : ‖g - x₀_star‖ ≤ Real.sqrt (3 * ε) + ε / 8 := by
      have htri := norm_add_le (g - n₀) (n₀ - x₀_star)
      rw [sub_add_sub_cancel, norm_sub_rev n₀ x₀_star] at htri; linarith
    have hxy'_lt : ‖x₀ - y'‖ < δ := by
      have htri : ‖x₀ - y'‖ ≤ ‖z - x₀‖ + ‖y' - z‖ := by
        calc ‖x₀ - y'‖ = ‖-(z - x₀) - (y' - z)‖ := by abel_nf
          _ ≤ ‖-(z - x₀)‖ + ‖y' - z‖ := norm_sub_le _ _
          _ = ‖z - x₀‖ + ‖y' - z‖ := by rw [norm_neg]
      dsimp [r₀] at hr₀_lt; linarith
    have h0N : (0 : H) ∈ clarkeNormalCone S y' ∩ Metric.closedBall (0 : H) 1 :=
      ⟨⟨hy', Metric.mem_polarCone_iff.2 fun w _ ↦ by simp⟩, by simp⟩
    have hsub_y' := hsub x₀ hx₀S y' hy' hxy'_lt x₀_star hx₀_star_mem 0 h0N
    rw [sub_zero, norm_sub_rev x₀ y'] at hsub_y'
    have hstar_y' : ⟪x₀_star, y' - x₀⟫_ℝ ≤ ε * ‖y' - x₀‖ := by
      have hneg : ⟪x₀_star, x₀ - y'⟫_ℝ = -⟪x₀_star, y' - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    have hy'x₀_le : ‖y' - x₀‖ ≤ ‖y' - z‖ + r₀ := by
      calc ‖y' - x₀‖ = ‖(y' - z) + (z - x₀)‖ := by abel_nf
        _ ≤ ‖y' - z‖ + ‖z - x₀‖ := norm_add_le _ _
    have hstar_z : ⟪x₀_star, x₀ - z⟫_ℝ ≤ -r₀ * (1 - ε / 8) := by
      have hz₀ : x₀ - z = (-r₀) • n₀ := by
        dsimp [n₀]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, neg_sub]
      rw [hz₀, real_inner_smul_right]
      have hn₀_inner : 1 - ε / 8 ≤ ⟪x₀_star, n₀⟫_ℝ := by
        have h1 : ⟪n₀, n₀⟫_ℝ - ⟪x₀_star, n₀⟫_ℝ = ⟪n₀ - x₀_star, n₀⟫_ℝ := by rw [inner_sub_left]
        have hn₀n₀ : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
        have hcs : ⟪n₀ - x₀_star, n₀⟫_ℝ ≤ ε / 8 :=
          (real_inner_le_norm (n₀ - x₀_star) n₀).trans
            (by rw [hn₀_norm, mul_one, norm_sub_rev]; linarith [hx₀_diff'])
        linarith
      nlinarith
    have hsplit_inner : ⟪g, y' - z⟫_ℝ =
        ⟪g - x₀_star, y' - z⟫_ℝ + ⟪x₀_star, y' - x₀⟫_ℝ + ⟪x₀_star, x₀ - z⟫_ℝ := by
      rw [add_assoc, ← inner_add_right x₀_star, sub_add_sub_cancel, ← inner_add_left,
        sub_add_cancel]
    have hcs_g : ⟪g - x₀_star, y' - z⟫_ℝ ≤ (Real.sqrt (3 * ε) + ε / 8) * ‖y' - z‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg_star_norm (norm_nonneg _))
    have hstar_y'2 : ⟪x₀_star, y' - x₀⟫_ℝ ≤ ε * ‖y' - z‖ + ε * r₀ :=
      hstar_y'.trans (by linarith [mul_le_mul_of_nonneg_left hy'x₀_le hε_pos.le])
    have hr₀_cancel : ε * r₀ + (-r₀ * (1 - ε / 8)) ≤ 0 := by nlinarith
    have hcoef_mul := mul_le_mul_of_nonneg_right
      (by linarith : (Real.sqrt (3 * ε) + ε / 8) + ε ≤ Real.sqrt (3 * ε) + 2 * ε)
      (norm_nonneg (y' - z))
    linarith

/-- **Joint norm-to-weak closed-graph theorem on equi-uniformly subsmooth families**:
if `S : ι → Set H` is an equi-uniformly subsmooth family of nonempty closed subsets of a real
Hilbert space `H`, and along a proper filter `l` on `Ω` we have `x ω → x₀` in norm,
`g ω → g₀` weakly in `H`, `d(w, S (u ω)) → d(w, S i₀)` for every `w : H`, and
`g ω ∈ ∂_C d_{S (u ω)}(x ω)` eventually, then `g₀ ∈ ∂_C d_{S i₀}(x₀)`. -/
theorem mem_clarkeGradSubdiff_infDist_of_equiUniformlySubsmooth {ι Ω : Type*} {l : Filter Ω}
    [l.NeBot] {S : ι → Set H} (hS_ne : ∀ i, (S i).Nonempty) (hS : IsEquiUniformlySubsmooth S)
    {u : Ω → ι} {i₀ : ι} {x g : Ω → H} {x₀ g₀ : H}
    (hx : Tendsto x l (𝓝 x₀))
    (hg : Tendsto (fun ω ↦ toWeakSpace ℝ H (g ω)) l (𝓝 (toWeakSpace ℝ H g₀)))
    (hd : ∀ w : H, Tendsto (fun ω ↦ Metric.infDist w (S (u ω))) l (𝓝 (Metric.infDist w (S i₀))))
    (hmem : ∀ᶠ ω in l, g ω ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (u ω))) (x ω)) :
    g₀ ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w (S i₀)) x₀ := by
  have hd_diag : Tendsto (fun ω ↦ Metric.infDist (x ω) (S (u ω))) l
      (𝓝 (Metric.infDist x₀ (S i₀))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hx.eventually (Metric.ball_mem_nhds x₀ (half_pos hε)),
      (hd x₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with ω hxω hdω
    rw [Real.dist_eq]
    have htri := abs_add_le (Metric.infDist (x ω) (S (u ω)) - Metric.infDist x₀ (S (u ω)))
      (Metric.infDist x₀ (S (u ω)) - Metric.infDist x₀ (S i₀))
    rw [sub_add_sub_cancel] at htri
    have h1 : |Metric.infDist (x ω) (S (u ω)) - Metric.infDist x₀ (S (u ω))| ≤ dist (x ω) x₀ := by
      simpa [Real.dist_eq, one_mul] using
        (Metric.lipschitz_infDist_pt (S (u ω))).dist_le_mul (x ω) x₀
    rw [Real.dist_eq] at hdω
    linarith
  have hg₀_norm : ‖g₀‖ ≤ 1 := by
    have hclosed_w : IsClosed (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) := by
      rw [← Metric.isClosed_closedBall.closure_eq,
        (convex_closedBall (0 : H) 1).toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hev_ball : ∀ᶠ ω in l, toWeakSpace ℝ H (g ω) ∈
        toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1 := by
      filter_upwards [hmem] with ω hω
      refine ⟨g ω, ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (isLocallyLipschitzWithAt_infDist_mdc (S (u ω)) (x ω)).norm_le_of_mem_clarkeGradSubdiff hω
    obtain ⟨y, hy_ball, hy_eq⟩ := hclosed_w.mem_of_tendsto hg hev_ball
    have : y = g₀ := (toWeakSpace ℝ H).injective hy_eq
    subst this
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball
  by_cases hx₀S : x₀ ∈ S i₀
  · have hd_x0 : Tendsto (fun ω ↦ Metric.infDist (x ω) (S (u ω))) l (𝓝 0) := by
      simpa [Metric.infDist_zero_of_mem hx₀S] using hd_diag
    refine innerFrechetNormalCone_inter_closedBall_subset_clarkeGradSubdiff_infDist hx₀S ⟨?_, ?_⟩
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hx₀S, fun η hη ↦ ?_⟩
      let ε : ℝ := min (1 / 16) (min (η / 4) ((η / 2) ^ 2 / 3))
      have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hε_le16 : ε ≤ 1 / 16 := min_le_left _ _
      have hε_eta : Real.sqrt (3 * ε) + 2 * ε ≤ η := by
        have hsqrt : Real.sqrt (3 * ε) ≤ η / 2 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ η / 2)]
          exact Real.sqrt_le_sqrt (by
            have : ε ≤ (η / 2) ^ 2 / 3 := (min_le_right _ _).trans (min_le_right _ _)
            linarith)
        have h2 : 2 * ε ≤ η / 2 := by
          have : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
        linarith
      obtain ⟨δ, hδ_pos, hsub⟩ := hS.2 ε hε_pos
      refine ⟨δ / 4, by positivity, fun y hyS hyx₀ ↦ ?_⟩
      rcases eq_or_ne y x₀ with rfl | hy_ne
      · simp
      refine le_of_forall_pos_le_add fun σ hσ ↦ ?_
      have hd_y0 : Tendsto (fun ω ↦ Metric.infDist y (S (u ω))) l (𝓝 0) := by
        simpa [Metric.infDist_zero_of_mem hyS] using hd y
      let C : ℝ := Real.sqrt (3 * ε) + 2 * ε + 2
      have hC_pos : 0 < C := by positivity
      let τy : ℝ := min (δ / 16) (σ / (8 * C))
      have hτy_pos : 0 < τy := lt_min (by positivity) (by positivity)
      have hev : ∀ᶠ ω in l, ⟪g ω, y - x₀⟫_ℝ ≤
          (Real.sqrt (3 * ε) + 2 * ε) * ‖y - x₀‖ + σ := by
        filter_upwards [hmem,
          hx.eventually (Metric.ball_mem_nhds x₀ (lt_min (by positivity : 0 < δ / 8)
            (div_pos hσ (by positivity : 0 < 4 * C)))),
          hd_x0.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 8)),
          hd_y0.eventually (Metric.ball_mem_nhds 0 hτy_pos)] with ω hgω hxω hd_xω hd_yω
        have hxω_norm : ‖x ω - x₀‖ < min (δ / 8) (σ / (4 * C)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hxω
        have hdx_lt : Metric.infDist (x ω) (S (u ω)) < δ / 8 := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hd_xω
        have hdy_lt : Metric.infDist y (S (u ω)) < τy := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hd_yω
        obtain ⟨y', hy'S, hyy'⟩ := (Metric.infDist_lt_iff (hS_ne (u ω))).1
          (lt_add_of_pos_right (Metric.infDist y (S (u ω))) hτy_pos)
        have hy'y_lt : ‖y' - y‖ < 2 * τy := by rw [← dist_eq_norm, dist_comm]; linarith
        have hy'x_lt : ‖y' - x ω‖ < δ / 2 := by
          have htri : ‖y' - x ω‖ ≤ ‖y' - y‖ + ‖y - x₀‖ + ‖x₀ - x ω‖ := by
            calc ‖y' - x ω‖ = ‖(y' - y) + (y - x₀) + (x₀ - x ω)‖ := by abel_nf
              _ ≤ ‖(y' - y) + (y - x₀)‖ + ‖x₀ - x ω‖ := norm_add_le _ _
              _ ≤ ‖y' - y‖ + ‖y - x₀‖ + ‖x₀ - x ω‖ := add_le_add (norm_add_le _ _) le_rfl
          have h1 : 2 * τy ≤ δ / 8 := by have := min_le_left (δ / 16) (σ / (8 * C)); linarith
          have h2 : ‖x₀ - x ω‖ < δ / 8 := by
            rw [norm_sub_rev]; exact hxω_norm.trans_le (min_le_left _ _)
          linarith
        have hcore := subdiff_infDist_inner_le_of_subsmooth (hS_ne (u ω)) (hS.1 (u ω))
          hε_pos hε_le16 hδ_pos (hsub (u ω)) hdx_lt hgω hy'S hy'x_lt
        have hgω_norm : ‖g ω‖ ≤ 1 :=
          (isLocallyLipschitzWithAt_infDist_mdc (S (u ω)) (x ω)).norm_le_of_mem_clarkeGradSubdiff
            hgω
        have hsplit : ⟪g ω, y - x₀⟫_ℝ =
            ⟪g ω, y' - x ω⟫_ℝ + ⟪g ω, (y - y') + (x ω - x₀)⟫_ℝ := by
          rw [← inner_add_right]; congr 1; abel
        have herr1 : ⟪g ω, (y - y') + (x ω - x₀)⟫_ℝ ≤ ‖y - y'‖ + ‖x ω - x₀‖ :=
          (real_inner_le_norm _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hgω_norm).trans (norm_add_le _ _))
        have herr2 : ‖y' - x ω‖ ≤ ‖y - x₀‖ + ‖y' - y‖ + ‖x ω - x₀‖ := by
          calc ‖y' - x ω‖ = ‖(y - x₀) + (y' - y) - (x ω - x₀)‖ := by abel_nf
            _ ≤ ‖(y - x₀) + (y' - y)‖ + ‖x ω - x₀‖ := norm_sub_le _ _
            _ ≤ ‖y - x₀‖ + ‖y' - y‖ + ‖x ω - x₀‖ := add_le_add (norm_add_le _ _) le_rfl
        have hbd_y'y : ‖y' - y‖ ≤ σ / (4 * C) := by
          have h2τ : 2 * τy ≤ σ / (4 * C) :=
            (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_eq
              (by field_simp [hC_pos.ne']; ring)
          linarith
        have hbd_xω : ‖x ω - x₀‖ ≤ σ / (4 * C) := hxω_norm.le.trans (min_le_right _ _)
        have hrem : (Real.sqrt (3 * ε) + 2 * ε + 1) * (‖y' - y‖ + ‖x ω - x₀‖) ≤ σ := by
          have h1 : ‖y' - y‖ + ‖x ω - x₀‖ ≤ σ / (2 * C) :=
            (add_le_add hbd_y'y hbd_xω).trans_eq (by field_simp [hC_pos.ne']; ring)
          have h2 : (Real.sqrt (3 * ε) + 2 * ε + 1) * (‖y' - y‖ + ‖x ω - x₀‖) ≤
              C * (σ / (2 * C)) :=
            mul_le_mul (by dsimp [C]; linarith) h1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
              hC_pos.le
          have h3 : C * (σ / (2 * C)) = σ / 2 := by field_simp [hC_pos.ne']
          linarith
        rw [norm_sub_rev y y'] at herr1
        have hmul_sub : (Real.sqrt (3 * ε) + 2 * ε) * ‖y' - x ω‖ ≤
            (Real.sqrt (3 * ε) + 2 * ε) * (‖y - x₀‖ + ‖y' - y‖ + ‖x ω - x₀‖) :=
          mul_le_mul_of_nonneg_left herr2 (by positivity)
        linarith
      have heval : Tendsto (fun ω ↦ ⟪g ω, y - x₀⟫_ℝ) l (𝓝 ⟪g₀, y - x₀⟫_ℝ) := by
        simpa only [innerSL_apply_apply, real_inner_comm (y - x₀)] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hg) (innerSL ℝ (y - x₀))
      have hlim := le_of_tendsto heval hev
      have hmul := mul_le_mul_of_nonneg_right hε_eta (norm_nonneg (y - x₀))
      linarith
    · simpa [Metric.mem_closedBall, dist_zero_right] using hg₀_norm
  · have hr₀_pos : 0 < Metric.infDist x₀ (S i₀) :=
      lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
        hx₀S ((hS.1 i₀).mem_iff_infDist_zero (hS_ne i₀) |>.2 h0.symm)
    rw [mem_clarkeGradSubdiff_infDist_iff_convexSubdiff (hS_ne i₀) hr₀_pos]
    intro w
    have hev_r : ∀ᶠ ω in l, 0 < Metric.infDist (x ω) (S (u ω)) :=
      hd_diag.eventually (Ioi_mem_nhds hr₀_pos)
    have hev_sub : ∀ᶠ ω in l,
        halfNormSqSubHalfInfDistSq (S (u ω)) (x ω) +
          ⟪x ω - Metric.infDist (x ω) (S (u ω)) • g ω, w - x ω⟫_ℝ ≤
            halfNormSqSubHalfInfDistSq (S (u ω)) w := by
      filter_upwards [hmem, hev_r] with ω hω hrω
      exact (mem_clarkeGradSubdiff_infDist_iff_convexSubdiff (hS_ne (u ω)) hrω).1 hω w
    have hlhs : Tendsto (fun ω ↦
        halfNormSqSubHalfInfDistSq (S (u ω)) (x ω) +
          ⟪x ω - Metric.infDist (x ω) (S (u ω)) • g ω, w - x ω⟫_ℝ) l
        (𝓝 (halfNormSqSubHalfInfDistSq (S i₀) x₀ +
          ⟪x₀ - Metric.infDist x₀ (S i₀) • g₀, w - x₀⟫_ℝ)) := by
      have hhx : Tendsto (fun ω ↦ halfNormSqSubHalfInfDistSq (S (u ω)) (x ω)) l
          (𝓝 (halfNormSqSubHalfInfDistSq (S i₀) x₀)) := by
        simp only [halfNormSqSubHalfInfDistSq_apply, halfInfDistSq_def]
        exact (((hx.norm.pow 2).const_mul (1 / 2 : ℝ)).sub ((hd_diag.pow 2).const_mul (1 / 2 : ℝ)))
      have hg_ev : Tendsto (fun ω ↦ ⟪g ω, w - x₀⟫_ℝ) l (𝓝 ⟪g₀, w - x₀⟫_ℝ) := by
        simpa only [innerSL_apply_apply, real_inner_comm (w - x₀)] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hg) (innerSL ℝ (w - x₀))
      have hx_prod : Tendsto (fun ω ↦ ⟪x ω, w - x ω⟫_ℝ) l (𝓝 ⟪x₀, w - x₀⟫_ℝ) :=
        ((continuous_fst.inner continuous_snd).tendsto (x₀, w - x₀)).comp
          (hx.prodMk_nhds ((tendsto_const_nhds (x := w)).sub hx))
      have hsub_x0 : Tendsto (fun ω ↦ x₀ - x ω) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := x₀)).sub hx
      have hg_tail : Tendsto (fun ω ↦ ⟪g ω, x₀ - x ω⟫_ℝ) l (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_zero_iff_norm_tendsto_zero.1 hsub_x0)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
        filter_upwards [hmem] with ω hω
        have hgω_bd : ‖g ω‖ ≤ 1 :=
          (isLocallyLipschitzWithAt_infDist_mdc (S (u ω)) (x ω)).norm_le_of_mem_clarkeGradSubdiff hω
        exact (abs_real_inner_le_norm (g ω) (x₀ - x ω)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hgω_bd)
      have hinner_lim : Tendsto (fun ω ↦ ⟪x ω - Metric.infDist (x ω) (S (u ω)) • g ω, w - x ω⟫_ℝ) l
          (𝓝 ⟪x₀ - Metric.infDist x₀ (S i₀) • g₀, w - x₀⟫_ℝ) := by
        have heq_fn : (fun ω ↦ ⟪x ω - Metric.infDist (x ω) (S (u ω)) • g ω, w - x ω⟫_ℝ) =
            fun ω ↦ ⟪x ω, w - x ω⟫_ℝ -
              Metric.infDist (x ω) (S (u ω)) * (⟪g ω, w - x₀⟫_ℝ + ⟪g ω, x₀ - x ω⟫_ℝ) := by
          ext ω
          rw [inner_sub_left, real_inner_smul_left,
            show w - x ω = (w - x₀) + (x₀ - x ω) by abel, inner_add_right (g ω)]
        have hlim_eq : ⟪x₀, w - x₀⟫_ℝ - Metric.infDist x₀ (S i₀) * (⟪g₀, w - x₀⟫_ℝ + 0) =
            ⟪x₀ - Metric.infDist x₀ (S i₀) • g₀, w - x₀⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left, add_zero]
        rw [heq_fn, ← hlim_eq]
        exact hx_prod.sub (hd_diag.mul (hg_ev.add hg_tail))
      exact hhx.add hinner_lim
    have hrhs : Tendsto (fun ω ↦ halfNormSqSubHalfInfDistSq (S (u ω)) w) l
        (𝓝 (halfNormSqSubHalfInfDistSq (S i₀) w)) := by
      simp only [halfNormSqSubHalfInfDistSq_apply, halfInfDistSq_def]
      exact tendsto_const_nhds.sub (((hd w).pow 2).const_mul (1 / 2 : ℝ))
    exact le_of_tendsto_of_tendsto hlhs hrhs hev_sub

private lemma isClosed_weakGraph_clarkeGradSubdiff_infDist {X ι : Type*}
    [TopologicalSpace X] [TopologicalSpace ι] {S : ι → Set H}
    (hS_ne : ∀ i, (S i).Nonempty) (hS : IsEquiUniformlySubsmooth S)
    (hd : ∀ w : H, Continuous (fun i : ι ↦ Metric.infDist w (S i)))
    {u : X → ι} {x : X → H} (hu : Continuous u) (hx : Continuous x) :
    IsClosed {q : X × (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) |
      (q.2 : WeakSpace ℝ H) ∈ toWeakSpace ℝ H ''
        clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (u q.1))) (x q.1)} := by
  rw [isClosed_iff_clusterPt]
  intro q₀ hq₀
  let G : Set (X × (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1)) :=
    {q | (q.2 : WeakSpace ℝ H) ∈ toWeakSpace ℝ H ''
      clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (u q.1))) (x q.1)}
  let l := 𝓝 q₀ ⊓ 𝓟 G
  have hl : l.NeBot := hq₀.neBot
  have ht := (continuous_fst.tendsto q₀).mono_left (inf_le_left (b := 𝓟 G))
  let g₀ : H := (toWeakSpace ℝ H).symm (q₀.2 : WeakSpace ℝ H)
  have hg : Tendsto (fun q : X × (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) ↦
      toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (q.2 : WeakSpace ℝ H))) l
      (𝓝 (toWeakSpace ℝ H g₀)) := by
    have heq1 : (fun q : X × (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) ↦
        toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (q.2 : WeakSpace ℝ H))) =
        fun q ↦ (q.2 : WeakSpace ℝ H) := funext fun q ↦ (toWeakSpace ℝ H).apply_symm_apply _
    rw [heq1, show toWeakSpace ℝ H g₀ = (q₀.2 : WeakSpace ℝ H) from
      (toWeakSpace ℝ H).apply_symm_apply _]
    exact ((continuous_subtype_val.comp continuous_snd).tendsto q₀).mono_left inf_le_left
  have hmem : ∀ᶠ q in l, (toWeakSpace ℝ H).symm (q.2 : WeakSpace ℝ H) ∈
      clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (u q.1))) (x q.1) := by
    filter_upwards [inf_le_right (b := 𝓟 G) (mem_principal_self G)] with q ⟨g, hg_mem, hg_eq⟩
    rwa [← hg_eq, LinearEquiv.symm_apply_apply]
  exact ⟨g₀, mem_clarkeGradSubdiff_infDist_of_equiUniformlySubsmooth hS_ne hS
    (hx.continuousAt.tendsto.comp ht) hg
    (fun w ↦ (((hd w).comp hu).continuousAt.tendsto.comp ht)) hmem,
    (toWeakSpace ℝ H).apply_symm_apply _⟩

/-- **Joint norm-to-weak upper hemicontinuity of moving distance subdifferentials**:
if `S : ι → Set H` is an equi-uniformly subsmooth family of nonempty closed subsets of a real
Hilbert space `H` and `i ↦ Metric.infDist w (S i)` is continuous on `ι` for every `w : H`, then
`(i, x) ↦ toWeakSpace ℝ H '' clarkeGradSubdiff (fun w ↦ Metric.infDist w (S i)) x` is upper
hemicontinuous on `ι × H`. -/
theorem upperHemicontinuous_clarkeGradSubdiff_infDist_toWeakSpace {ι : Type*}
    [TopologicalSpace ι] {S : ι → Set H} (hS_ne : ∀ i, (S i).Nonempty)
    (hS : IsEquiUniformlySubsmooth S)
    (hd : ∀ w : H, Continuous (fun i : ι ↦ Metric.infDist w (S i))) :
    UpperHemicontinuous
      (fun p : ι × H ↦ toWeakSpace ℝ H ''
        clarkeGradSubdiff (fun w ↦ Metric.infDist w (S p.1)) p.2) := by
  let L : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1
  have hL : IsCompact L := InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H) 1
  have hΦL : ∀ p ∈ (Set.univ : Set (ι × H)),
      toWeakSpace ℝ H '' clarkeGradSubdiff (fun w ↦ Metric.infDist w (S p.1)) p.2 ⊆ L := by
    rintro p _ _ ⟨g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (isLocallyLipschitzWithAt_infDist_mdc (S p.1) p.2).norm_le_of_mem_clarkeGradSubdiff hg
  have hclosed :=
    isClosed_weakGraph_clarkeGradSubdiff_infDist hS_ne hS hd continuous_fst continuous_snd
  let K_univ : Set (ι × H) := Set.univ
  have hclosed_sub : IsClosed {p : K_univ × L |
      (p.2 : WeakSpace ℝ H) ∈ toWeakSpace ℝ H ''
        clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (p.1 : ι × H).1)) (p.1 : ι × H).2} :=
    hclosed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have huhcOn := upperHemicontinuousOn_of_isClosed_subspace_graph hL hΦL hclosed_sub
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro p U hU hΦU
  obtain ⟨V, hV, hsub⟩ :=
    (upperHemicontinuousOn_iff_exists_nhds.1 huhcOn) p (Set.mem_univ p) U hU hΦU
  exact Filter.mem_of_superset hV fun p' hp' ↦ hsub p' (Set.mem_univ p') hp'

end SubsmoothMovingUsc

/-! ### Part 4: Effros Measurability and Scalar-Multiplied Weak Upper Hemicontinuity -/

section EffrosWeakGraph

/-- If $H$ is a separable real Hilbert space, $T$ is a topological measurable space with measurable
open sets, $R \ge 0$, and $\Phi : T \to \mathcal{P}(H)$ takes values inside $\overline{B}(0, R)$
with closed graph in $T \times \overline{B}(0, R)_{\mathrm{w}}$, then $\Phi$ is Effros
measurable. -/
theorem isEffrosMeasurable_of_isClosed_weakGraph_closedBall {T H : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {R : ℝ} {Φ : T → Set H} (hΦR : ∀ t, Φ t ⊆ Metric.closedBall (0 : H) R)
    (hclosed : IsClosed {q : T × (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) |
      (q.2 : WeakSpace ℝ H) ∈ toWeakSpace ℝ H '' Φ q.1}) :
    IsEffrosMeasurable Φ := by
  let L : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall
      (InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H) 1)
  have hL : IsCompact L := InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H) R
  rw [isEffrosMeasurable_iff]
  intro U hU
  rcases isEmpty_or_nonempty H with _ | _
  · rw [show SetValuedMap.preimage Φ U = ∅ by ext t; simp [Set.Nonempty]]; exact MeasurableSet.empty
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    let pairs := {p : ℕ × ℕ | Metric.closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹) ⊆ U}
    have hcov : U = ⋃ p ∈ pairs, Metric.closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹) := by
      ext z; simp only [Set.mem_iUnion, exists_prop, pairs, Set.mem_ofPred_eq]
      refine ⟨fun hzU ↦ ?_, fun ⟨p, hpU, hzB⟩ ↦ hpU hzB⟩
      obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU z hzU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr_pos)
      obtain ⟨n, hn⟩ := hd.exists_mem_open Metric.isOpen_ball
        ⟨z, Metric.mem_ball_self (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)⟩
      refine ⟨(n, m), fun y hy ↦ hrU ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball] at hn ⊢
        have h1 : ((m : ℝ) + 1)⁻¹ < r / 2 := by simpa [one_div] using hm
        linarith [dist_triangle y (d n) z]
      · rw [Metric.mem_closedBall, dist_comm]; exact (Metric.mem_ball.1 hn).le
    have hpre_eq : SetValuedMap.preimage Φ U =
        ⋃ p ∈ pairs, (SetValuedMap.preimage Φ
          (Metric.closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹) ∩ Metric.closedBall (0 : H) R))ᶜᶜ := by
      ext t
      simp only [hcov, SetValuedMap.mem_preimage_iff, Set.mem_iUnion, exists_prop,
        Set.mem_compl_iff, not_not, Set.Nonempty, Set.mem_inter_iff]
      constructor
      · rintro ⟨w, hwΦ, p, hp, hwB⟩
        exact ⟨p, hp, w, hwΦ, hwB, hΦR t hwΦ⟩
      · rintro ⟨p, hp, w, hwΦ, hwB, _⟩
        exact ⟨w, hwΦ, p, hp, hwB⟩
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.compl (IsOpen.measurableSet ?_)
    rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
    simp only [Set.mem_compl_iff, SetValuedMap.mem_preimage_iff,
      Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
      not_and] at ht₀
    let K := Metric.closedBall (d p.1) (((p.2 : ℝ) + 1)⁻¹) ∩ Metric.closedBall (0 : H) R
    have hK_cpt : IsCompact (toWeakSpace ℝ H '' K) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl
        (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall)
        ((convex_closedBall _ _).inter (convex_closedBall _ _))
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    let KL : Set L := Subtype.val ⁻¹' (toWeakSpace ℝ H '' K)
    have hKL_cpt : IsCompact KL := (Topology.IsInducing.subtypeVal.isCompact_iff).2 (by
      rwa [Subtype.image_preimage_val,
        Set.inter_eq_right.2 (Set.image_mono Set.inter_subset_right)])
    have hsub : ({t₀} : Set T) ×ˢ KL ⊆
        {q : T × L | (q.2 : WeakSpace ℝ H) ∈ toWeakSpace ℝ H '' Φ q.1}ᶜ := by
      rintro ⟨t, y⟩ ⟨rfl, x, hxK, hxy⟩ ⟨w, hwΦ, hwy⟩
      have hxw : x = w := (toWeakSpace ℝ H).injective (hxy.trans hwy.symm)
      rw [← hxw] at hwΦ; exact ht₀ x hwΦ hxK.1 hxK.2
    obtain ⟨V, W, hVo, _, ht₀V, hKLW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hKL_cpt hclosed.isOpen_compl hsub
    refine ⟨V, fun t htV ↦ ?_, hVo, ht₀V rfl⟩
    simp only [Set.mem_compl_iff, SetValuedMap.mem_preimage_iff,
      Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
      not_and]
    intro w hwΦ hwB hwR
    let yL : L := ⟨toWeakSpace ℝ H w, ⟨w, hwR, rfl⟩⟩
    exact hVW (Set.mk_mem_prod htV (hKLW (a := yL) ⟨w, ⟨hwB, hwR⟩, rfl⟩)) ⟨w, hwΦ, rfl⟩

/-- Effros measurability of $t \mapsto \partial_C d_{S_{u(t)}}(x(t))$ for continuous
$u : T \to \iota$ and $x : T \to H$ into a separable real Hilbert space $H$, when $\{S_i\}$ is
equi-uniformly subsmooth with nonempty closed values and continuous $i \mapsto d(w, S_i)$. -/
theorem isEffrosMeasurable_clarkeGradSubdiff_infDist_moving {T ι H : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [TopologicalSpace ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {S : ι → Set H} (hS_ne : ∀ i, (S i).Nonempty) (hS : IsEquiUniformlySubsmooth S)
    (hd : ∀ w : H, Continuous (fun i : ι ↦ Metric.infDist w (S i)))
    {u : T → ι} {x : T → H} (hu : Continuous u) (hx : Continuous x) :
    IsEffrosMeasurable
      (fun t : T ↦ clarkeGradSubdiff (fun w ↦ Metric.infDist w (S (u t))) (x t)) :=
  isEffrosMeasurable_of_isClosed_weakGraph_closedBall (R := 1)
    (fun t _ hg ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (isLocallyLipschitzWithAt_infDist_mdc (S (u t)) (x t)).norm_le_of_mem_clarkeGradSubdiff hg)
    (isClosed_weakGraph_clarkeGradSubdiff_infDist hS_ne hS hd hu hx)

/-- Pointwise scalar multiplication and Minkowski sum preserve Effros measurability into a
separable real normed vector space: if `a : T → ℝ` is measurable and `Φ₁, Φ₂ : T → Set E` are
Effros measurable, then `t ↦ a t • Φ₁ t + Φ₂ t` is Effros measurable. -/
theorem isEffrosMeasurable_smul_add {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    {a : T → ℝ} (ha : Measurable a) {Φ₁ Φ₂ : T → Set E}
    (hΦ₁ : IsEffrosMeasurable Φ₁) (hΦ₂ : IsEffrosMeasurable Φ₂) :
    IsEffrosMeasurable (fun t : T ↦ a t • Φ₁ t + Φ₂ t) := by
  rw [isEffrosMeasurable_iff]
  intro U hU
  let B_R := TopologicalSpace.countableBasis ℝ
  let B_E := TopologicalSpace.countableBasis E
  let triples : Set (Set ℝ × Set E × Set E) :=
    {q : Set ℝ × Set E × Set E | q.1 ∈ B_R ∧ q.2.1 ∈ B_E ∧ q.2.2 ∈ B_E ∧
      ∀ s ∈ q.1, ∀ v₁ ∈ q.2.1, ∀ v₂ ∈ q.2.2, s • v₁ + v₂ ∈ U}
  have htriples_cnt : triples.Countable :=
    ((TopologicalSpace.countable_countableBasis ℝ).prod
      ((TopologicalSpace.countable_countableBasis E).prod
        (TopologicalSpace.countable_countableBasis E))).mono fun q hq ↦ by
      simp only [triples, Set.mem_ofPred_eq] at hq
      exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hcont_act : Continuous (fun p : ℝ × E × E ↦ p.1 • p.2.1 + p.2.2) :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  have hpre_eq : SetValuedMap.preimage (fun t : T ↦ a t • Φ₁ t + Φ₂ t) U =
      ⋃ q ∈ triples,
        a ⁻¹' q.1 ∩ SetValuedMap.preimage Φ₁ q.2.1 ∩ SetValuedMap.preimage Φ₂ q.2.2 := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      exists_prop, triples, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨_, ⟨v₁, hv₁, rfl⟩, v₂, hv₂, rfl⟩, huU⟩
      obtain ⟨I, V₁₂, hI_open, hV₁₂_open, haI, hv₁₂, hIV₁₂⟩ :=
        isOpen_prod_iff.1 (hU.preimage hcont_act) (a t) (v₁, v₂) huU
      obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hv₁V₁, hv₂V₂, hV₁V₂⟩ :=
        isOpen_prod_iff.1 hV₁₂_open v₁ v₂ hv₁₂
      obtain ⟨I', hI'B, haI', hI'I⟩ :=
        (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open haI hI_open
      obtain ⟨V₁', hV₁'B, hv₁V₁', hV₁'V₁⟩ :=
        (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open hv₁V₁ hV₁_open
      obtain ⟨V₂', hV₂'B, hv₂V₂', hV₂'V₂⟩ :=
        (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open hv₂V₂ hV₂_open
      refine ⟨(I', V₁', V₂'), ⟨hI'B, hV₁'B, hV₂'B, fun s hs w₁ hw₁ w₂ hw₂ ↦
        hIV₁₂ (Set.mk_mem_prod (hI'I hs) (hV₁V₂ (Set.mk_mem_prod (hV₁'V₁ hw₁) (hV₂'V₂ hw₂))))⟩,
        ⟨haI', ⟨v₁, hv₁, hv₁V₁'⟩⟩, ⟨v₂, hv₂, hv₂V₂'⟩⟩
    · rintro ⟨⟨I, V₁, V₂⟩, ⟨_, _, _, hsub⟩, ⟨haI, ⟨v₁, hv₁, hv₁V₁⟩⟩, ⟨v₂, hv₂, hv₂V₂⟩⟩
      exact ⟨a t • v₁ + v₂, Set.add_mem_add ⟨v₁, hv₁, rfl⟩ hv₂, hsub _ haI _ hv₁V₁ _ hv₂V₂⟩
  rw [hpre_eq]
  refine MeasurableSet.biUnion htriples_cnt fun q hq ↦ ?_
  exact ((ha (TopologicalSpace.isOpen_of_mem_countableBasis hq.1).measurableSet).inter
    (hΦ₁ _ (TopologicalSpace.isOpen_of_mem_countableBasis hq.2.1))).inter
    (hΦ₂ _ (TopologicalSpace.isOpen_of_mem_countableBasis hq.2.2.1))

/-- Norm-to-weak upper hemicontinuity at a point `x₀` of `x ↦ a x • Φ₁ x + Φ₂ x` when `a : X → ℝ`
is continuous at `x₀` and `Φ₁, Φ₂ : X → Set H` are norm-to-weak upper hemicontinuous at `x₀` with
weakly compact values at `x₀`. -/
theorem upperHemicontinuousAt_smul_add_toWeakSpace {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X → ℝ} {Φ₁ Φ₂ : X → Set H} {x₀ : X}
    (ha : ContinuousAt a x₀)
    (h₁ : UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' Φ₁ y) x₀)
    (h₂ : UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' Φ₂ y) x₀)
    (hc₁ : IsCompact (toWeakSpace ℝ H '' Φ₁ x₀))
    (hc₂ : IsCompact (toWeakSpace ℝ H '' Φ₂ x₀)) :
    UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' (a y • Φ₁ y + Φ₂ y)) x₀ := by
  have himg_smul : ∀ y, toWeakSpace ℝ H '' (a y • Φ₁ y) = a y • (toWeakSpace ℝ H '' Φ₁ y) := by
    intro y; ext w; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨toWeakSpace ℝ H v, ⟨v, hv, rfl⟩, by rw [← h, map_smul]⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨a y • v, ⟨v, hv, rfl⟩, by rw [← h, map_smul]⟩⟩
  have hsmul_cpt : IsCompact (toWeakSpace ℝ H '' (a x₀ • Φ₁ x₀)) := by
    rw [himg_smul]; exact hc₁.image (continuous_const_smul (a x₀))
  have hsmul_uhc : UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' (a y • Φ₁ y)) x₀ := by
    rw [upperHemicontinuousAt_iff_forall_isOpen] at h₁ ⊢
    intro W hW hsub
    rw [himg_smul] at hsub
    have hpre : ({a x₀} : Set ℝ) ×ˢ (toWeakSpace ℝ H '' Φ₁ x₀) ⊆
        (fun p : ℝ × WeakSpace ℝ H ↦ p.1 • p.2) ⁻¹' W := by
      rintro ⟨r, w⟩ ⟨rfl, hw⟩; exact hsub (Set.smul_mem_smul_set hw)
    obtain ⟨I, V, hIo, hVo, haI, h₁V, hIV⟩ :=
      generalized_tube_lemma isCompact_singleton hc₁ (hW.preimage continuous_smul_weakSpace) hpre
    filter_upwards [ha.tendsto.eventually (hIo.mem_nhds (haI rfl)), h₁ V hVo h₁V] with y hyI hyV
    rw [himg_smul]; rintro _ ⟨w, hw, rfl⟩
    exact hIV (Set.mk_mem_prod hyI (hyV hw))
  exact upperHemicontinuousAt_add_toWeakSpace hsmul_uhc h₂ hsmul_cpt hc₂

/-- Global norm-to-weak upper hemicontinuity of `x ↦ a x • Φ₁ x + Φ₂ x`. -/
theorem upperHemicontinuous_smul_add_toWeakSpace {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X → ℝ} {Φ₁ Φ₂ : X → Set H}
    (ha : Continuous a)
    (h₁ : UpperHemicontinuous (fun y ↦ toWeakSpace ℝ H '' Φ₁ y))
    (h₂ : UpperHemicontinuous (fun y ↦ toWeakSpace ℝ H '' Φ₂ y))
    (hc₁ : ∀ x, IsCompact (toWeakSpace ℝ H '' Φ₁ x))
    (hc₂ : ∀ x, IsCompact (toWeakSpace ℝ H '' Φ₂ x)) :
    UpperHemicontinuous (fun y ↦ toWeakSpace ℝ H '' (a y • Φ₁ y + Φ₂ y)) := fun x₀ ↦
  upperHemicontinuousAt_smul_add_toWeakSpace ha.continuousAt (h₁ x₀) (h₂ x₀) (hc₁ x₀) (hc₂ x₀)

end EffrosWeakGraph

/-! ### Part 5: Moving Half-Space Equality Witness -/

section MovingWitness

/-- Moving half-space $C(t) = [t, \infty) \subseteq \mathbb{R}$ witnessing exact equality in the
moving-set distance derivative bound. -/
def movingHalfspaceWitness (t : ℝ) : Set ℝ := Set.Ici t

/-- Membership characterization for `VariationalAnalysis.movingHalfspaceWitness`. -/
@[simp, grind =]
lemma movingHalfspaceWitness_apply (t x : ℝ) :
    x ∈ movingHalfspaceWitness t ↔ t ≤ x := Iff.rfl

/-- Along $z(t) = 0$ and $C(t) = [t, \infty)$ on $[0, 1]$, $\varphi(t) = d(0, [t, \infty)) = t$
satisfies $\varphi'(t) = 1$, $-1 \in \partial_C d_{[t, \infty)}(0)$ for $t > 0$, and equality in
`hasDerivAt_infDist_moving_le` with $\zeta(t) = t$ and $L = 0$. -/
theorem exists_movingHalfspace_deriv_witness :
    ∃ (C : ℝ → ℝ → Set ℝ) (ζ : ℝ → ℝ) (z : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x₁ x₂ y₁ y₂ : ℝ,
        |Metric.infDist y₁ (C t x₁) - Metric.infDist y₂ (C s x₂)| ≤
          |ζ t - ζ s| + ‖y₁ - y₂‖ + 0 * ‖x₁ - x₂‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Metric.infDist (z t) (C t (z t)) = t) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (-1 : ℝ) ∈ clarkeGradSubdiff (fun w ↦ Metric.infDist w (C t (z t))) (z t) ∧
        HasDerivAt (fun s ↦ Metric.infDist (z s) (C s (z s))) 1 t ∧
        (1 : ℝ) = |1| + 0 * ‖(0 : ℝ)‖ + ⟪(-1 : ℝ), (0 : ℝ)⟫_ℝ := by
  let C : ℝ → ℝ → Set ℝ := fun t _ ↦ movingHalfspaceWitness t
  have hdist_eq (t y : ℝ) : Metric.infDist y (movingHalfspaceWitness t) = max 0 (t - y) := by
    by_cases hty : t ≤ y
    · rw [Metric.infDist_zero_of_mem hty, max_eq_left (sub_nonpos.2 hty)]
    · push Not at hty
      rw [max_eq_right (sub_pos.2 hty).le]
      refine le_antisymm ?_ ((Metric.le_infDist ⟨t, le_rfl⟩).2 fun w hw ↦ ?_)
      · have hle := Metric.infDist_le_dist_of_mem (x := y) (y := t)
          (s := movingHalfspaceWitness t) le_rfl
        rwa [Real.dist_eq, abs_of_neg (sub_neg.2 hty), neg_sub] at hle
      · rw [Real.dist_eq, abs_of_neg (sub_neg.2 (hty.trans_le hw))]
        linarith [show t ≤ w from hw]
  refine ⟨C, fun t ↦ t, fun _ ↦ 0, fun t _ s _ _ _ y₁ y₂ ↦ ?_,
    fun t ht ↦ by simp only [C, hdist_eq, sub_zero, max_eq_right ht.1], fun t ht ↦ ?_⟩
  · simp only [C, hdist_eq, zero_mul, add_zero, Real.norm_eq_abs]
    have hts := le_abs_self (t - s)
    have hts' := neg_le_abs (t - s)
    have hy := le_abs_self (y₁ - y₂)
    have hy' := neg_le_abs (y₁ - y₂)
    rcases le_or_gt t y₁ with h1 | h1 <;> rcases le_or_gt s y₂ with h2 | h2
    · rw [max_eq_left (sub_nonpos.2 h1), max_eq_left (sub_nonpos.2 h2), sub_self, abs_zero]
      positivity
    · rw [max_eq_left (sub_nonpos.2 h1), max_eq_right (sub_pos.2 h2).le, zero_sub, abs_neg,
        abs_of_pos (sub_pos.2 h2)]
      linarith
    · rw [max_eq_right (sub_pos.2 h1).le, max_eq_left (sub_nonpos.2 h2), sub_zero,
        abs_of_pos (sub_pos.2 h1)]
      linarith
    · rw [max_eq_right (sub_pos.2 h1).le, max_eq_right (sub_pos.2 h2).le,
        show t - y₁ - (s - y₂) = (t - s) - (y₁ - y₂) by ring]
      exact abs_sub _ _
  · refine ⟨?_, ?_, by simp⟩
    · have hderiv (y : ℝ) : HasFDerivAt (fun w : ℝ ↦ t - w) (innerSL ℝ (-1 : ℝ)) y :=
        ((hasFDerivAt_const t y).sub (hasFDerivAt_id y)).congr_fderiv (by ext; simp)
      have hfderiv : ∀ᶠ y in 𝓝 (0 : ℝ),
          HasFDerivAt (fun w : ℝ ↦ Metric.infDist w (C t 0)) (innerSL ℝ (-1 : ℝ)) y := by
        filter_upwards [Iio_mem_nhds ht.1] with y (hy : y < t)
        have hev_y : (fun w : ℝ ↦ Metric.infDist w (C t 0)) =ᶠ[𝓝 y] fun w : ℝ ↦ t - w := by
          filter_upwards [Iio_mem_nhds hy] with w (hw : w < t)
          simp only [C, hdist_eq, max_eq_right (sub_pos.2 hw).le]
        exact (hderiv y).congr_of_eventuallyEq hev_y
      rw [HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
        (g := fun _ : ℝ ↦ (-1 : ℝ)) hfderiv continuousAt_const]
      rfl
    · have hev : (fun s : ℝ ↦ Metric.infDist (0 : ℝ) (C s 0)) =ᶠ[𝓝 t] fun s : ℝ ↦ s := by
        filter_upwards [Ioi_mem_nhds ht.1] with s (hs : 0 < s)
        simp only [C, hdist_eq, sub_zero, max_eq_right hs.le]
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev

end MovingWitness
end VariationalAnalysis
