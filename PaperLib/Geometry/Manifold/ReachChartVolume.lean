module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.RegularEmbedded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Geometry.Manifold.TangentCone.Prod
public import TauCeti.MeasureTheory.Function.AreaFormula.Circle
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ConstantSpeed
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Reach Lower Bounds, Chart Coverage, and Ahlfors Volume Bounds on Regular Submanifolds

This module establishes the reach lower bound, local tangent-normal chart coverage, and
Ahlfors-regular $d$-dimensional Hausdorff measure estimates for regular embedded submanifolds
$M \subseteq E$ in a finite-dimensional real inner product space $E$ (all proved under standard
Lean axioms).

## Main declarations

* `Manifold.federerReachEdist_ge_min_regularChartRadius`: Federer's reach of $M$ is at least
  $\min(\tau, r_L)$ where $r_L = 1/(4L)$.
* `Manifold.eq_chartMap_tangentOrthProj_of_mem_inter_ball`,
  `Manifold.inter_ball_subset_chartMap_image_ball`,
  `Manifold.chartMap_image_ball_supset_inter_ball`,
  `Manifold.chartMap_image_half_ball_subset_inter_ball`: every point of $M \cap B(x, \rho)$ is
  realized as the graph point over its orthogonal projection onto $T_x M$, and nested Euclidean
  chart balls sandwich $M \cap B(x, r)$ for $0 < r \le \rho$.
* `Manifold.unitBallEuclideanVolume`, `Manifold.unitBallEuclideanVolume_def`,
  `Manifold.unitBallEuclideanVolume_pos`: Euclidean volume $\omega_d$ of the unit ball in
  $\mathbb{R}^d$.
* `Manifold.euclideanHausdorffMeasure_inter_ball_lt_top`,
  `Manifold.le_euclideanHausdorffMeasure_inter_ball`,
  `Manifold.euclideanHausdorffMeasure_inter_ball_le`,
  `Manifold.euclideanHausdorffMeasure_inter_ball_asymp`,
  `Manifold.exists_uniform_localVolume_bounds`: Ahlfors-regular $d$-dimensional Hausdorff measure
  bounds on $M \cap B(x, r)$ for $0 < r \le \rho$ and $1 \le d$.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Manifold

section ReachLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma holderOrder_ge_one {β : ℝ} (hβ : 2 ≤ β) : 1 ≤ Real.holderOrder β := by
  have h2 : Real.holderOrder (2 : ℝ) = 1 := by simpa using Real.holderOrder_natCast 2
  exact h2 ▸ Real.holderOrder_mono hβ

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.hasFDerivAt_normalMap {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (_hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    HasFDerivAt c.normalMap
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v) v := by
  have hord : (1 : WithTop ℕ∞) ≤ (Real.holderOrder β : ℕ∞ω) := by
    exact_mod_cast holderOrder_ge_one hβ
  have hdiff : DifferentiableOn ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) :=
    (c.contDiffOn.of_le hord).differentiableOn (by simp)
  exact (hdiff v hv).hasFDerivWithinAt.hasFDerivAt (Metric.isOpen_ball.mem_nhds hv)

private def TangentNormalChart.chartDeriv {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v : ambientTangentSubspace M x) :
    ambientTangentSubspace M x →L[ℝ] E :=
  (ambientTangentSubspace M x).subtypeL +
    (ambientTangentSubspace M x)ᗮ.subtypeL.comp
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v)

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.chartDeriv_apply {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v h : ambientTangentSubspace M x) :
    c.chartDeriv v h =
      (h : E) + (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h : E) :=
  rfl

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.hasFDerivAt_chartMap {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    HasFDerivAt c.chartMap (c.chartDeriv v) v := by
  have hfun : c.chartMap = fun w : ambientTangentSubspace M x ↦
      x + (ambientTangentSubspace M x).subtypeL w +
        (ambientTangentSubspace M x)ᗮ.subtypeL (c.normalMap w) := by
    ext w; rw [c.chartMap_apply]; rfl
  rw [hfun]
  exact (((ambientTangentSubspace M x).subtypeL.hasFDerivAt).const_add x).add
    ((ambientTangentSubspace M x)ᗮ.subtypeL.hasFDerivAt.comp v
      (c.hasFDerivAt_normalMap hβ hL hv))

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.hasFDerivAt_chartMap_zero {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L) :
    HasFDerivAt c.chartMap (ambientTangentSubspace M x).subtypeL 0 := by
  have h := c.hasFDerivAt_chartMap hβ hL (Metric.mem_ball_self (regularChartRadius_pos hL))
  have hderiv0 : c.chartDeriv 0 = (ambientTangentSubspace M x).subtypeL := by
    ext h'; simp [TangentNormalChart.chartDeriv, c.fderiv_zero]
  rwa [hderiv0] at h

omit [FiniteDimensional ℝ E] in
private lemma federerNormalCone_subset_orthogonal_tangent {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L)
    {p : E} (hp : p ∈ M) :
    Metric.federerNormalCone M p ⊆ ((ambientTangentSubspace M p)ᗮ : Set E) := by
  obtain ⟨c⟩ := hM.exists_chart hp
  have hmem : ∀ᶠ v in 𝓝 (0 : ambientTangentSubspace M p), c.chartMap v ∈ M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ambientTangentSubspace M p)
      (regularChartRadius_pos hL)] with v hv
    exact c.chartMap_mem hv
  have hsub := Metric.federerNormalCone_subset_orthogonal_range_fderiv
    (c.hasFDerivAt_chartMap_zero hβ hL) c.chartMap_zero hmem
  have hrange : LinearMap.range (ambientTangentSubspace M p).subtypeL.toLinearMap =
      ambientTangentSubspace M p := by ext y; simp
  rwa [hrange] at hsub

omit [FiniteDimensional ℝ E] in
private lemma chartMap_nearestPointProj_param_eq_zero {M : Set E}
    {p u : E} {β L : ℝ} (hβ : 2 ≤ β) (hL : 0 < L)
    (hu_orth : u ∈ (ambientTangentSubspace M p)ᗮ) (hu_norm : ‖u‖ = 1)
    (c : TangentNormalChart M p β L) {s : ℝ} (hs_nonneg : 0 ≤ s)
    (hs_lt : s < regularChartRadius L)
    {v : ambientTangentSubspace M p} (hv : v ∈ Metric.ball 0 (regularChartRadius L))
    (hmin : ∀ w ∈ Metric.ball (0 : ambientTangentSubspace M p) (regularChartRadius L),
      ‖c.chartMap v - (p + s • u)‖ ≤ ‖c.chartMap w - (p + s • u)‖) :
    v = 0 := by
  let z : E := p + s • u
  let g : ambientTangentSubspace M p → ℝ := fun w ↦ ‖c.chartMap w - z‖ ^ 2
  have hg_loc : IsLocalMin g v := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds v
      (sub_pos.mpr (mem_ball_zero_iff.mp hv))) fun w hw ↦ ?_
    have hwB : w ∈ Metric.ball (0 : ambientTangentSubspace M p) (regularChartRadius L) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - v) v
      linarith
    have hn1 : 0 ≤ ‖c.chartMap v - z‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖c.chartMap w - z‖ := norm_nonneg _
    exact sq_le_sq' (by linarith) (hmin w hwB)
  have hg_deriv : HasFDerivAt g
      ((2 : ℝ) • ((innerSL ℝ (c.chartMap v - z)).comp (c.chartDeriv v))) v := by
    have h1 := ((c.hasFDerivAt_chartMap hβ hL hv).sub_const z).norm_sq
    rwa [← Nat.cast_ofNat (n := 2), Nat.cast_smul_eq_nsmul]
  have hfderiv_zero := hg_loc.fderiv_eq_zero
  rw [hg_deriv.fderiv] at hfderiv_zero
  have hinner0 : ⟪c.chartMap v - z, c.chartDeriv v v⟫ = 0 := by
    have h0 := ContinuousLinearMap.ext_iff.mp hfderiv_zero v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, zero_apply,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0
    exact h0
  have hsub_eq : c.chartMap v - z = (v : E) + ((c.normalMap v : E) - s • u) := by
    rw [c.chartMap_apply]; dsimp [z]; abel
  have horth1 : ⟪(v : E),
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v : E)⟫ = 0 :=
    (ambientTangentSubspace M p).inner_right_of_mem_orthogonal (SetLike.coe_mem v)
      (SetLike.coe_mem
        (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v))
  have horth2 : ⟪(c.normalMap v : E) - s • u, (v : E)⟫ = 0 := by
    rw [real_inner_comm]
    exact (ambientTangentSubspace M p).inner_right_of_mem_orthogonal (SetLike.coe_mem v)
      ((ambientTangentSubspace M p)ᗮ.sub_mem (SetLike.coe_mem (c.normalMap v))
        ((ambientTangentSubspace M p)ᗮ.smul_mem s hu_orth))
  have hexpand : ‖v‖ ^ 2 = -⟪(c.normalMap v : E) - s • u,
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v : E)⟫ := by
    rw [hsub_eq, c.chartDeriv_apply v v, inner_add_left, inner_add_right, inner_add_right,
      horth1, horth2, add_zero, zero_add] at hinner0
    have hvv : ⟪(v : E), (v : E)⟫ = ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; rfl
    linarith
  by_contra hv0
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hDN_le : ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v‖ ≤
      L * ‖v‖ ^ 2 := by
    calc ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v‖
      _ ≤ ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (c.norm_fderiv_le hβ hL hv) (norm_nonneg v)
      _ = L * ‖v‖ ^ 2 := by ring
  have hN_le : ‖(c.normalMap v : E) - s • u‖ ≤ L * ‖v‖ ^ 2 + s := by
    calc ‖(c.normalMap v : E) - s • u‖
      _ ≤ ‖(c.normalMap v : E)‖ + ‖s • u‖ := norm_sub_le _ _
      _ = ‖c.normalMap v‖ + s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nonneg, hu_norm, mul_one]; rfl
      _ ≤ L * ‖v‖ ^ 2 + s := by linarith [c.norm_normalMap_le hβ hL hv]
  have hcs : ‖v‖ ^ 2 ≤ (L * s + L ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by
    calc ‖v‖ ^ 2
      _ = -⟪(c.normalMap v : E) - s • u,
            (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v : E)⟫ :=
        hexpand
      _ ≤ ‖⟪(c.normalMap v : E) - s • u,
            (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v : E)⟫‖ := by
        rw [← norm_neg]; exact le_abs_self _
      _ ≤ ‖(c.normalMap v : E) - s • u‖ *
            ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v v : E)‖ :=
        norm_inner_le_norm _ _
      _ ≤ (L * ‖v‖ ^ 2 + s) * (L * ‖v‖ ^ 2) :=
        mul_le_mul hN_le hDN_le (norm_nonneg _) (by positivity)
      _ = (L * s + L ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by ring
  have h1_le : 1 ≤ L * s + L ^ 2 * ‖v‖ ^ 2 := (le_mul_iff_one_le_left hv_sq_pos).mp hcs
  have hs_quarter : L * s < 1 / 4 := by
    rw [regularChartRadius_def] at hs_lt
    calc L * s < L * (1 / (4 * L)) := mul_lt_mul_of_pos_left hs_lt hL
      _ = 1 / 4 := by field_simp [hL.ne']
  have hv_quarter : L * ‖v‖ < 1 / 4 := by
    have hv_lt : ‖v‖ < 1 / (4 * L) := by
      simpa [Metric.mem_ball, dist_zero_right, regularChartRadius_def] using hv
    calc L * ‖v‖ < L * (1 / (4 * L)) := mul_lt_mul_of_pos_left hv_lt hL
      _ = 1 / 4 := by field_simp [hL.ne']
  have hv_sq_lt : L ^ 2 * ‖v‖ ^ 2 < 1 / 16 := by
    have hnn : 0 ≤ L * ‖v‖ := mul_nonneg hL.le (norm_nonneg v)
    have hsq : (L * ‖v‖) ^ 2 < (1 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hv_quarter
    nlinarith
  linarith

/-- For a regular embedded submanifold `M` with `β ≥ 2`, `L > 0`, and `τ > 0`, Federer's reach is
at least `min τ (regularChartRadius L)`. -/
theorem federerReachEdist_ge_min_regularChartRadius {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (_hτ : 0 < τ) :
    ENNReal.ofReal (min τ (regularChartRadius L)) ≤ Metric.federerReachEdist M := by
  set R₀ := min τ (regularChartRadius L)
  have hfor_R : ∀ R ∈ Set.Ioo 0 R₀, ENNReal.ofReal R ≤ Metric.federerReachEdist M := by
    rintro R ⟨hR_pos, hR_lt⟩
    rw [Metric.ofReal_le_federerReachEdist_iff_disjoint_ball hR_pos]
    intro p hp u hu_cone hu_norm
    have hu_orth := federerNormalCone_subset_orthogonal_tangent hM hβ hL hp hu_cone
    obtain ⟨c⟩ := hM.exists_chart hp
    let z : ℝ → E := fun t ↦ p + t • u
    let γ : ℝ → E := fun t ↦ Metric.nearestPointProj M (z t)
    have hz_unp : ∀ t ∈ Set.Icc 0 R, z t ∈ Metric.unpSet M := by
      intro t ht
      apply (Metric.infDist_lt_subset_unpSet_iff hM.nonempty hM.isClosed τ).mpr hM.reach_ge
      have hinf_le : Metric.infDist (z t) M ≤ dist (z t) p := Metric.infDist_le_dist_of_mem hp
      have hdist_eq : dist (z t) p = t := by
        rw [dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
          abs_of_nonneg ht.1]
      have hR_lt_τ : R < τ := hR_lt.trans_le (min_le_left _ _)
      calc Metric.infDist (z t) M ≤ dist (z t) p := hinf_le
        _ = t := hdist_eq
        _ ≤ R := ht.2
        _ < τ := hR_lt_τ
    have hγ_cont : ContinuousOn γ (Set.Icc 0 R) := fun t ht ↦
      ((Metric.continuousAt_nearestPointProj hM.nonempty hM.isClosed (hz_unp t ht)).comp
        (continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).continuousWithinAt
    let K := ↥(Set.Icc (0 : ℝ) R)
    have : ConnectedSpace K := Subtype.connectedSpace (isConnected_Icc hR_pos.le)
    let I : Set K := {t : K | γ t.1 = p}
    have hI_closed : IsClosed I :=
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
    have hI_open : IsOpen I := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      let U_M : Set M := Subtype.val ⁻¹'
        (c.chartMap '' Metric.ball (0 : ambientTangentSubspace M p) (regularChartRadius L))
      have hU_M_open : IsOpen U_M := by
        simpa [U_M, TangentNormalChart.chartMap_def] using c.isOpen_image
      have hγM_cont : Continuous (fun s : K ↦
          (⟨γ s.1, Metric.nearestPointProj_mem_of_mem_unpSet (hz_unp s.1 s.2)⟩ : M)) :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hγ_cont) _
      have ht_mem : (⟨γ t.1, Metric.nearestPointProj_mem_of_mem_unpSet (hz_unp t.1 t.2)⟩ : M) ∈
          U_M := by
        change γ t.1 ∈ c.chartMap '' Metric.ball 0 (regularChartRadius L)
        rw [show γ t.1 = p from ht]
        exact ⟨0, Metric.mem_ball_self (regularChartRadius_pos hL), c.chartMap_zero⟩
      filter_upwards [hU_M_open.preimage hγM_cont |>.mem_nhds ht_mem] with s hs
      rcases hs with ⟨v, hvB, hvs⟩
      have hmin : ∀ w ∈ Metric.ball (0 : ambientTangentSubspace M p) (regularChartRadius L),
          ‖c.chartMap v - (p + s.1 • u)‖ ≤ ‖c.chartMap w - (p + s.1 • u)‖ := by
        intro w hwB
        have hmem_proj := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet (hz_unp s.1 s.2)
        rw [Metric.mem_metricProjSet_iff_norm] at hmem_proj
        have hle := hmem_proj.2 (c.chartMap w) (c.chartMap_mem hwB)
        have hvs' : c.chartMap v = γ s.1 := hvs
        change ‖z s.1 - γ s.1‖ ≤ ‖z s.1 - c.chartMap w‖ at hle
        rw [norm_sub_rev (z s.1) (γ s.1), norm_sub_rev (z s.1) (c.chartMap w), ← hvs'] at hle
        exact hle
      have hv0 := chartMap_nearestPointProj_param_eq_zero hβ hL hu_orth hu_norm c s.2.1
        (lt_of_le_of_lt s.2.2 (lt_of_lt_of_le hR_lt (min_le_right _ _))) hvB hmin
      change γ s.1 = p
      have hvs' : c.chartMap v = γ s.1 := hvs
      rw [← hvs', hv0, c.chartMap_zero]
    have h0_mem : (⟨0, Set.left_mem_Icc.mpr hR_pos.le⟩ : K) ∈ I := by
      change γ 0 = p
      have hz0 : z 0 = p := by simp [z]
      dsimp [γ]; rw [hz0, Metric.nearestPointProj_of_mem hp]
    have hγR : γ R = p := by
      have hR_mem : (⟨R, Set.right_mem_Icc.mpr hR_pos.le⟩ : K) ∈ I := by
        rw [IsClopen.eq_univ ⟨hI_closed, hI_open⟩ ⟨_, h0_mem⟩]
        exact Set.mem_univ _
      exact hR_mem
    have hp_proj : p ∈ Metric.metricProjSet M (p + R • u) := by
      have hp_proj' : γ R ∈ Metric.metricProjSet M (z R) :=
        Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
          (hz_unp R (Set.right_mem_Icc.mpr hR_pos.le))
      rwa [hγR] at hp_proj'
    rw [Metric.mem_metricProjSet_iff] at hp_proj
    rw [Set.disjoint_left]
    intro q hq_ball hq_M
    rw [Metric.mem_ball, dist_comm] at hq_ball
    have hdist_p : dist (p + R • u) p = R := by
      rw [dist_eq_norm]
      simp [norm_smul, Real.norm_eq_abs, hu_norm, abs_of_nonneg hR_pos.le]
    linarith [hp_proj.2 q hq_M]
  have htend : Filter.Tendsto (fun R ↦ ENNReal.ofReal R) (nhdsWithin R₀ (Set.Iio R₀))
      (𝓝 (ENNReal.ofReal R₀)) :=
    (ENNReal.continuous_ofReal.tendsto R₀).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun (R : ℝ) hR ↦ ?_)
  by_cases hR0 : (0 : ℝ) < R
  · exact hfor_R R ⟨hR0, hR⟩
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hR0)]

end ReachLowerBound

section ChartCoverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every point of `M` within distance `< (1 / 4) * min τ (regularChartRadius L)` of `x ∈ M` is
the chart image of its orthogonal projection onto `T_x M`. -/
theorem eq_chartMap_tangentOrthProj_of_mem_inter_ball {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (hτ : 0 < τ)
    {x y : E} (_hx : x ∈ M) (hy : y ∈ M)
    (hdist : dist y x < (1 / 4 : ℝ) * min τ (regularChartRadius L))
    (c : TangentNormalChart M x β L) :
    c.chartMap ⟨tangentOrthProj M x (y - x), tangentOrthProj_apply_mem_tangent M x (y - x)⟩ =
      y := by
  set R₀ := min τ (regularChartRadius L)
  have hR₀_pos : 0 < R₀ := lt_min hτ (regularChartRadius_pos hL)
  let u : ambientTangentSubspace M x :=
    ⟨tangentOrthProj M x (y - x), tangentOrthProj_apply_mem_tangent M x (y - x)⟩
  change c.chartMap u = y
  have hyx_lt : ‖y - x‖ < (1 / 4 : ℝ) * R₀ := by rwa [← dist_eq_norm]
  have hu_lt_quarter : ‖u‖ < (1 / 4 : ℝ) * R₀ :=
    (norm_tangentOrthProj_apply_le M x (y - x)).trans_lt hyx_lt
  have huB : u ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [min_le_right τ (regularChartRadius L)]
  let q : E := c.chartMap u
  have hqM : q ∈ M := c.chartMap_mem huB
  let ψ : E → ambientTangentSubspace M x := fun z ↦
    ⟨tangentOrthProj M x (z - x), tangentOrthProj_apply_mem_tangent M x (z - x)⟩
  let Lψ : E →L[ℝ] ambientTangentSubspace M x :=
    (ambientTangentSubspace M x).starProjection.codRestrict
      (ambientTangentSubspace M x) fun v ↦ Submodule.starProjection_apply_mem _ v
  have hψ_deriv : HasFDerivAt ψ Lψ q := by
    have hfun : ψ = fun z : E ↦ Lψ (z - x) := by
      ext z; change tangentOrthProj M x (z - x) = (Lψ (z - x) : E); rw [tangentOrthProj_def]; rfl
    rw [hfun]
    exact Lψ.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const x)
  have hψq : ψ q = u := by ext; exact c.tangentOrthProj_chartMap_sub u
  let U_M : Set M := Subtype.val ⁻¹'
    (c.chartMap '' Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L))
  have hU_M_open : IsOpen U_M := by
    simpa [U_M, TangentNormalChart.chartMap_def] using c.isOpen_image
  obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := isOpen_induced_iff.mp hU_M_open
  have hqV₀ : q ∈ V₀ := by
    have h1 : (⟨q, hqM⟩ : M) ∈ U_M := ⟨u, huB, rfl⟩
    rwa [← hV₀_eq] at h1
  have hret : ∀ z ∈ M ∩ V₀, c.chartMap (ψ z) = z := by
    rintro z ⟨hzM, hzV₀⟩
    have hzUM : (⟨z, hzM⟩ : M) ∈ U_M := by rwa [← hV₀_eq]
    rcases hzUM with ⟨v, _, hvz⟩
    have hvz' : c.chartMap v = z := hvz
    have hψz : ψ z = v := by ext; rw [← hvz']; exact c.tangentOrthProj_chartMap_sub v
    rw [hψz, hvz]
  have hmem_nhds : ∀ᶠ v in 𝓝 u, c.chartMap v ∈ M := by
    filter_upwards [Metric.isOpen_ball.mem_nhds huB] with v hv; exact c.chartMap_mem hv
  have hcone := Metric.federerNormalCone_eq_orthogonal_of_hasFDerivAt_retraction
    (c.hasFDerivAt_chartMap hβ hL huB) rfl hmem_nhds hψ_deriv hψq
    (hV₀_open.mem_nhds hqV₀) hret
  let w : E := y - q
  have hw_orth : w ∈ (ambientTangentSubspace M x)ᗮ := by
    have hproj_w : tangentOrthProj M x w = 0 := by
      have hw_split : w = (y - x) - (c.chartMap u - x) := by dsimp [w, q]; abel
      rw [hw_split, map_sub, c.tangentOrthProj_chartMap_sub u, sub_self]
    have hsub := sub_tangentOrthProj_mem_orthogonal M x w
    rwa [hproj_w, sub_zero] at hsub
  have hw_norm_lt : ‖w‖ < (17 / 64 : ℝ) * R₀ := by
    have hw_split : w = ((y - x) - (u : E)) - (c.normalMap u : E) := by
      dsimp [w, q]; rw [c.chartMap_apply]; abel
    have hyxu_le : ‖(y - x) - (u : E)‖ ≤ ‖y - x‖ := by
      have horth_yu : ⟪(u : E), (y - x) - (u : E)⟫ = 0 :=
        (ambientTangentSubspace M x).inner_right_of_mem_orthogonal (SetLike.coe_mem u)
          (sub_tangentOrthProj_mem_orthogonal M x (y - x))
      have hsq : ‖y - x‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖(y - x) - (u : E)‖ ^ 2 := by
        have hadd : (u : E) + ((y - x) - (u : E)) = y - x := add_sub_cancel _ _
        calc ‖y - x‖ ^ 2 = ‖(u : E) + ((y - x) - (u : E))‖ ^ 2 := by rw [hadd]
          _ = ‖(u : E)‖ ^ 2 + 2 * ⟪(u : E), (y - x) - (u : E)⟫ +
                ‖(y - x) - (u : E)‖ ^ 2 := norm_add_sq_real _ _
          _ = ‖(u : E)‖ ^ 2 + ‖(y - x) - (u : E)‖ ^ 2 := by rw [horth_yu]; ring
      nlinarith [norm_nonneg (y - x), norm_nonneg ((y - x) - (u : E)), norm_nonneg (u : E)]
    have hLR₀ : L * R₀ ≤ 1 / 4 := by
      have hmin : R₀ ≤ 1 / (4 * L) := by
        rw [← regularChartRadius_def]; exact min_le_right τ (regularChartRadius L)
      have h1 : L * R₀ ≤ L * (1 / (4 * L)) := mul_le_mul_of_nonneg_left hmin hL.le
      have h2 : L * (1 / (4 * L)) = 1 / 4 := by field_simp [hL.ne']
      linarith
    have hNu_lt : ‖(c.normalMap u : E)‖ < (1 / 64 : ℝ) * R₀ := by
      have hu_sq_lt : ‖u‖ ^ 2 < (1 / 16 : ℝ) * R₀ ^ 2 := by
        have hnn : 0 ≤ ‖u‖ := norm_nonneg u
        have h1 : ‖u‖ ^ 2 < ((1 / 4 : ℝ) * R₀) ^ 2 := sq_lt_sq' (by linarith) hu_lt_quarter
        nlinarith
      have hstep1 : ‖(c.normalMap u : E)‖ ≤ L * ‖u‖ ^ 2 := c.norm_normalMap_le hβ hL huB
      calc ‖(c.normalMap u : E)‖ ≤ L * ‖u‖ ^ 2 := hstep1
        _ < L * ((1 / 16 : ℝ) * R₀ ^ 2) := mul_lt_mul_of_pos_left hu_sq_lt hL
        _ = (1 / 16 : ℝ) * (L * R₀) * R₀ := by ring
        _ ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) * R₀ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLR₀ (by norm_num)) hR₀_pos.le
        _ = (1 / 64 : ℝ) * R₀ := by ring
    have htri : ‖w‖ ≤ ‖(y - x) - (u : E)‖ + ‖(c.normalMap u : E)‖ := by
      rw [hw_split]; exact norm_sub_le _ _
    linarith
  let T_q : Submodule ℝ E := LinearMap.range (c.chartDeriv u).toLinearMap
  let v_q : E := T_q.starProjection w
  let n_q : E := w - v_q
  have hv_q_mem : v_q ∈ T_q := Submodule.starProjection_apply_mem T_q w
  have hn_q_orth : n_q ∈ T_qᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hn_q_cone : n_q ∈ Metric.federerNormalCone M q := by rw [hcone]; exact hn_q_orth
  have hTq_mem : v_q ∈ T_q := hv_q_mem
  obtain ⟨h, hh⟩ := hTq_mem
  have hv_q_eq : v_q = (h : E) +
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E) := by
    rw [← hh]; rfl
  have horth_vn : ⟪v_q, n_q⟫ = 0 := T_q.inner_right_of_mem_orthogonal hv_q_mem hn_q_orth
  have horth_nv : ⟪n_q, v_q⟫ = 0 := by rw [real_inner_comm]; exact horth_vn
  have hw_sq : ‖w‖ ^ 2 = ‖v_q‖ ^ 2 + ‖n_q‖ ^ 2 := by
    have hadd : v_q + n_q = w := by dsimp [n_q]; abel
    calc ‖w‖ ^ 2 = ‖v_q + n_q‖ ^ 2 := by rw [hadd]
      _ = ‖v_q‖ ^ 2 + 2 * ⟪v_q, n_q⟫ + ‖n_q‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖v_q‖ ^ 2 + ‖n_q‖ ^ 2 := by rw [horth_vn]; ring
  have hh_le_vq : ‖h‖ ≤ ‖v_q‖ := by
    have horth_hDN : ⟪(h : E),
        (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ = 0 :=
      (ambientTangentSubspace M x).inner_right_of_mem_orthogonal (SetLike.coe_mem h)
        (SetLike.coe_mem
          (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h))
    have hvq_sq : ‖v_q‖ ^ 2 = ‖(h : E)‖ ^ 2 +
        ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)‖ ^ 2 := by
      rw [hv_q_eq, norm_add_sq_real, horth_hDN]; ring
    change ‖(h : E)‖ ≤ ‖v_q‖
    nlinarith [norm_nonneg (h : E), norm_nonneg v_q,
      norm_nonneg (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)]
  have hvq_le_quarter : ‖v_q‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
    have hwh : ⟪w, (h : E)⟫ = 0 := by
      rw [real_inner_comm]
      exact (ambientTangentSubspace M x).inner_right_of_mem_orthogonal
        (SetLike.coe_mem h) hw_orth
    have hvq_sq : ‖v_q‖ ^ 2 =
        ⟪w, (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ := by
      have hadd : v_q + n_q = w := by dsimp [n_q]; abel
      calc ‖v_q‖ ^ 2 = ⟪v_q, v_q⟫ := (real_inner_self_eq_norm_sq v_q).symm
        _ = ⟪v_q + n_q, v_q⟫ := by rw [inner_add_left, horth_nv, add_zero]
        _ = ⟪w, v_q⟫ := by rw [hadd]
        _ = ⟪w, (h : E) +
              (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ := by
          rw [hv_q_eq]
        _ = ⟪w, (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ := by
          rw [inner_add_right, hwh, zero_add]
    have hDN_le : ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h‖ ≤
        (1 / 4 : ℝ) * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (c.norm_fderiv_le_quarter hβ hL huB) (norm_nonneg h))
    have hvq_sq_le : ‖v_q‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖w‖) * ‖v_q‖ := by
      calc ‖v_q‖ ^ 2
        _ = ⟪w, (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ :=
          hvq_sq
        _ ≤ ‖w‖ * ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)‖ :=
          real_inner_le_norm _ _
        _ ≤ ‖w‖ * ((1 / 4 : ℝ) * ‖h‖) := mul_le_mul_of_nonneg_left hDN_le (norm_nonneg w)
        _ ≤ ‖w‖ * ((1 / 4 : ℝ) * ‖v_q‖) := by gcongr
        _ = ((1 / 4 : ℝ) * ‖w‖) * ‖v_q‖ := by ring
    by_cases hvq0 : v_q = 0
    · simp [hvq0, norm_nonneg w]
    · exact le_of_mul_le_mul_right (by simpa [sq] using hvq_sq_le) (norm_pos_iff.mpr hvq0)
  have hnq_sq_ge : (15 / 16 : ℝ) * ‖w‖ ^ 2 ≤ ‖n_q‖ ^ 2 := by
    have hvq_sq_le : ‖v_q‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖w‖ ^ 2 := by
      have h1 := sq_le_sq' (by nlinarith [norm_nonneg v_q, norm_nonneg w]) hvq_le_quarter
      nlinarith
    linarith
  have hreach := (Metric.ofReal_le_federerReachEdist_iff_inner_le (S := M) hR₀_pos).mp
    (federerReachEdist_ge_min_regularChartRadius hM hβ hL hτ) q hqM y hy n_q hn_q_cone
  have hinner_nq : ⟪n_q, y - q⟫ = ‖n_q‖ ^ 2 := by
    have hw_eq : y - q = v_q + n_q := by dsimp [w, n_q]; abel
    rw [hw_eq, inner_add_right, horth_nv, zero_add, real_inner_self_eq_norm_sq]
  rw [hinner_nq] at hreach
  by_cases hw0 : w = 0
  · exact (sub_eq_zero.mp hw0).symm
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnq_sq_pos : 0 < ‖n_q‖ ^ 2 := by nlinarith [sq_pos_of_pos hw_pos]
    have hnq_ne : n_q ≠ 0 := fun h0 ↦ by simp [h0] at hnq_sq_pos
    have hnq_pos : 0 < ‖n_q‖ := norm_pos_iff.mpr hnq_ne
    have h2nq_le : 2 * ‖n_q‖ ≤ ‖w‖ ^ 2 / R₀ := by
      have hmul : (2 * ‖n_q‖) * ‖n_q‖ ≤ (‖w‖ ^ 2 / R₀) * ‖n_q‖ := by
        calc (2 * ‖n_q‖) * ‖n_q‖ = 2 * ‖n_q‖ ^ 2 := by ring
          _ ≤ (‖n_q‖ / R₀) * ‖w‖ ^ 2 := hreach
          _ = (‖w‖ ^ 2 / R₀) * ‖n_q‖ := by ring
      exact le_of_mul_le_mul_right hmul hnq_pos
    have h4nq_sq : 4 * ‖n_q‖ ^ 2 ≤ (‖w‖ ^ 2 / R₀) ^ 2 := by
      have hn1 : 0 ≤ 2 * ‖n_q‖ := by positivity
      have hn2 : 0 ≤ ‖w‖ ^ 2 / R₀ := by positivity
      have h1 := sq_le_sq' (by linarith) h2nq_le
      nlinarith
    have hw_div_lt : ‖w‖ / R₀ < 17 / 64 := (div_lt_iff₀ hR₀_pos).mpr hw_norm_lt
    have hw_div_sq : (‖w‖ / R₀) ^ 2 < (17 / 64 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [div_nonneg (norm_nonneg w) hR₀_pos.le]) hw_div_lt
    have h_lhs : (‖w‖ ^ 2 / R₀) ^ 2 = (‖w‖ / R₀) ^ 2 * ‖w‖ ^ 2 := by ring
    have hlt_sq : (‖w‖ ^ 2 / R₀) ^ 2 < (17 / 64 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
      rw [h_lhs]
      exact mul_lt_mul_of_pos_right hw_div_sq (sq_pos_of_pos hw_pos)
    have h15 : (15 / 4 : ℝ) * ‖w‖ ^ 2 ≤ 4 * ‖n_q‖ ^ 2 := by linarith
    have h17 : (17 / 64 : ℝ) ^ 2 * ‖w‖ ^ 2 < (15 / 4 : ℝ) * ‖w‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hw_pos]
    linarith

/-- For any `r ≤ c_geo * min τ (regularChartRadius L)` (`c_geo ≤ 1 / 4`), `M ∩ Metric.ball x r`
is contained in `c.chartMap '' Metric.ball 0 r`. -/
theorem inter_ball_subset_chartMap_image_ball {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (hτ : 0 < τ)
    (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    (c : TangentNormalChart M x β L) {r : ℝ}
    (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    M ∩ Metric.ball x r ⊆ c.chartMap '' Metric.ball 0 r := by
  rintro y ⟨hyM, hy_ball⟩
  have hR₀_pos : 0 < min τ (regularChartRadius L) := lt_min hτ (regularChartRadius_pos hL)
  have hy_dist : dist y x < (1 / 4 : ℝ) * min τ (regularChartRadius L) := by
    rw [Metric.mem_ball] at hy_ball
    exact hy_ball.trans_le (hr_le.trans (mul_le_mul_of_nonneg_right hc_le hR₀_pos.le))
  let u : ambientTangentSubspace M x :=
    ⟨tangentOrthProj M x (y - x), tangentOrthProj_apply_mem_tangent M x (y - x)⟩
  refine ⟨u, ?_, eq_chartMap_tangentOrthProj_of_mem_inter_ball hM hβ hL hτ hx hyM hy_dist c⟩
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖u‖ = ‖tangentOrthProj M x (y - x)‖ := rfl
    _ ≤ ‖y - x‖ := norm_tangentOrthProj_apply_le M x (y - x)
    _ = dist y x := (dist_eq_norm y x).symm
    _ < r := hy_ball

/-- For `c_geo ≤ 1 / 4` and `ρ = c_geo * min τ (regularChartRadius L)`, the tangent-normal
chart ball `c.chartMap '' Metric.ball 0 ρ` contains `M ∩ Metric.ball x ρ`. -/
theorem chartMap_image_ball_supset_inter_ball {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (hτ : 0 < τ)
    (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    (c : TangentNormalChart M x β L) :
    M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L)) ⊆
      c.chartMap '' Metric.ball 0 (c_geo * min τ (regularChartRadius L)) :=
  inter_ball_subset_chartMap_image_ball hM hβ hL hτ hc_le hx c le_rfl

omit [FiniteDimensional ℝ E] in
/-- For any `0 < r ≤ c_geo * min τ (regularChartRadius L)`, `c.chartMap '' Metric.ball 0 (r / 2)`
is contained in `M ∩ Metric.ball x r`. -/
theorem chartMap_image_half_ball_subset_inter_ball {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (_hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L) (hτ : 0 < τ)
    (hc_le : c_geo ≤ 1 / 4) {x : E}
    (c : TangentNormalChart M x β L) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    c.chartMap '' Metric.ball 0 (r / 2) ⊆ M ∩ Metric.ball x r := by
  rintro _ ⟨v, hv, rfl⟩
  have hR₀_pos : 0 < min τ (regularChartRadius L) := lt_min hτ (regularChartRadius_pos hL)
  have hr_lt_rL : r < regularChartRadius L := by
    have h1 : c_geo * min τ (regularChartRadius L) ≤ (1 / 4 : ℝ) * regularChartRadius L :=
      mul_le_mul hc_le (min_le_right _ _) hR₀_pos.le (by norm_num)
    linarith [regularChartRadius_pos hL]
  have hvB : v ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L) := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    linarith
  refine ⟨c.chartMap_mem hvB, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rw [Metric.mem_ball, dist_zero_right] at hv
  calc ‖c.chartMap v - x‖
    _ ≤ (5 / 4 : ℝ) * ‖v‖ := c.norm_chartMap_sub_le hβ hL hvB
    _ < (5 / 4 : ℝ) * (r / 2) := mul_lt_mul_of_pos_left hv (by norm_num)
    _ < r := by linarith

end ChartCoverage

section LocalVolumeBounds

open MeasureTheory

/-- Euclidean Lebesgue volume `ω_d` of the open unit ball in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitBallEuclideanVolume (d : ℕ) : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- Definitional unfolding of `Manifold.unitBallEuclideanVolume`. -/
theorem unitBallEuclideanVolume_def (d : ℕ) :
    unitBallEuclideanVolume d =
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  rfl

/-- Positivity of the unit-ball Euclidean volume `unitBallEuclideanVolume d` for every `d : ℕ`. -/
theorem unitBallEuclideanVolume_pos (d : ℕ) : 0 < unitBallEuclideanVolume d := by
  rw [unitBallEuclideanVolume_def]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    MeasureTheory.measure_ball_lt_top.ne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma euclideanHausdorffMeasure_ball_tangent [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β)
    {x : E} (hx : x ∈ M) {s : ℝ} (hs : 0 ≤ s) :
    Measure.euclideanHausdorffMeasure d
        (Metric.ball (0 : ambientTangentSubspace M x) s) =
      ENNReal.ofReal (s ^ d) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_fun (congr_arg (WithLp.equiv 2 (Fin d → ℝ)) h) ⟨0, hd⟩
    simp at h0
  let e : ambientTangentSubspace M x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ (ambientTangentSubspace M x)).reindex
      (finCongr (hM.finrank_tangent hβ hx))).repr
  have himg : e '' Metric.ball (0 : ambientTangentSubspace M x) s =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s := by simp
  rw [← e.isometry.euclideanHausdorffMeasure_image, himg,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.addHaar_ball MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin d)) hs,
    finrank_euclideanSpace_fin]

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.antilipschitzWith_one {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) :
    AntilipschitzWith 1 c.chartMap := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : c.chartMap u - c.chartMap v =
      ((u : E) - (v : E)) + ((c.normalMap u : E) - (c.normalMap v : E)) := by
    rw [c.chartMap_apply, c.chartMap_apply]; abel
  have horth : ⟪(u : E) - (v : E), (c.normalMap u : E) - (c.normalMap v : E)⟫ = 0 :=
    (ambientTangentSubspace M x).inner_right_of_mem_orthogonal
      (Submodule.sub_mem _ (SetLike.coe_mem u) (SetLike.coe_mem v))
      (Submodule.sub_mem _ (SetLike.coe_mem (c.normalMap u)) (SetLike.coe_mem (c.normalMap v)))
  have hsq : ‖c.chartMap u - c.chartMap v‖ ^ 2 =
      ‖(u : E) - (v : E)‖ ^ 2 + ‖(c.normalMap u : E) - (c.normalMap v : E)‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, horth]; ring
  change ‖(u : E) - (v : E)‖ ≤ ‖c.chartMap u - c.chartMap v‖
  nlinarith [norm_nonneg ((u : E) - (v : E)), norm_nonneg (c.chartMap u - c.chartMap v),
    norm_nonneg ((c.normalMap u : E) - (c.normalMap v : E))]

omit [FiniteDimensional ℝ E] in
private lemma TangentNormalChart.lipschitzOnWith_chartMap {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {r : ℝ} (hr_le : r ≤ regularChartRadius L) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (17 / 16))) c.chartMap (Metric.ball 0 r) := by
  have hsub : Metric.ball (0 : ambientTangentSubspace M x) r ⊆
      Metric.ball 0 (regularChartRadius L) := Metric.ball_subset_ball hr_le
  have hdiff : DifferentiableOn ℝ c.chartMap (Metric.ball 0 r) :=
    fun v hv ↦ (c.hasFDerivAt_chartMap hβ hL (hsub hv)).differentiableAt.differentiableWithinAt
  have hbound : ∀ v ∈ Metric.ball (0 : ambientTangentSubspace M x) r,
      ‖fderivWithin ℝ c.chartMap (Metric.ball 0 r) v‖ ≤ Real.sqrt (17 / 16) := by
    intro v hv
    have hvB : v ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L) := hsub hv
    have hfderiv : fderivWithin ℝ c.chartMap (Metric.ball 0 r) v = c.chartDeriv v :=
      (c.hasFDerivAt_chartMap hβ hL hvB).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hv)
    rw [hfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
    have horth : ⟪(h : E),
        (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h : E)⟫ = 0 :=
      (ambientTangentSubspace M x).inner_right_of_mem_orthogonal (SetLike.coe_mem h)
        (SetLike.coe_mem
          (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h))
    have hDN : ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h‖ ≤
        (1 / 4 : ℝ) * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (c.norm_fderiv_le_quarter hβ hL hvB) (norm_nonneg h))
    have hsq : ‖c.chartDeriv v h‖ ^ 2 ≤ (Real.sqrt (17 / 16) * ‖h‖) ^ 2 := by
      rw [c.chartDeriv_apply, norm_add_sq_real, horth]
      have h1 : ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h : E)‖ ^ 2 ≤
          ((1 / 4 : ℝ) * ‖h‖) ^ 2 :=
        sq_le_sq' (by
          have hn1 : 0 ≤ ‖(fderivWithin ℝ c.normalMap
              (Metric.ball 0 (regularChartRadius L)) v h : E)‖ := norm_nonneg _
          have hn2 : 0 ≤ (1 / 4 : ℝ) * ‖h‖ := by positivity
          linarith) hDN
      have hsqrt_sq : Real.sqrt (17 / 16) ^ 2 = 17 / 16 := Real.sq_sqrt (by norm_num)
      have hcoe_h : ‖(h : E)‖ = ‖h‖ := rfl
      rw [hcoe_h]
      calc ‖h‖ ^ 2 + 2 * 0 +
            ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v h : E)‖ ^ 2
        _ ≤ ‖h‖ ^ 2 + ((1 / 4 : ℝ) * ‖h‖) ^ 2 := by linarith
        _ = (17 / 16 : ℝ) * ‖h‖ ^ 2 := by ring
        _ = (Real.sqrt (17 / 16) * ‖h‖) ^ 2 := by rw [mul_pow, hsqrt_sq]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg h))
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  have hmvt :=
    (convex_ball (0 : ambientTangentSubspace M x) r).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hbound hv hu
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact hmvt

private lemma le_regularChartRadius_of_le_scaled {L τ c_geo r : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hc_le : c_geo ≤ 1 / 4) (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    r ≤ regularChartRadius L := by
  have hR₀_pos : 0 < min τ (regularChartRadius L) := lt_min hτ (regularChartRadius_pos hL)
  have h1 : c_geo * min τ (regularChartRadius L) ≤ (1 / 4 : ℝ) * regularChartRadius L :=
    mul_le_mul hc_le (min_le_right _ _) hR₀_pos.le (by norm_num)
  linarith [regularChartRadius_pos hL]

/-- Finiteness of the `d`-dimensional Euclidean Hausdorff measure of `M ∩ Metric.ball x r` for
`1 ≤ d` and `0 < r ≤ c_geo * min τ (regularChartRadius L)`. -/
theorem euclideanHausdorffMeasure_inter_ball_lt_top [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r) < ⊤ := by
  obtain ⟨c⟩ := hM.exists_chart hx
  have hsub := inter_ball_subset_chartMap_image_ball hM hβ hL hτ hc_le hx c hr_le
  have hr_rL := le_regularChartRadius_of_le_scaled hL hτ hc_le hr_le
  have hlip := (c.lipschitzOnWith_chartMap hβ hL hr_rL).euclideanHausdorffMeasure_image_le d
  have hball_r := euclideanHausdorffMeasure_ball_tangent hM hd hβ hx hr_pos.le
  refine (measure_mono hsub).trans_lt (hlip.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_))
  rw [hball_r]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.measure_ball_lt_top

/-- Lower bound on the `d`-dimensional Euclidean Hausdorff measure of `M ∩ Metric.ball x r` for
`1 ≤ d` and `0 < r ≤ c_geo * min τ (regularChartRadius L)`. -/
theorem le_euclideanHausdorffMeasure_inter_ball [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * r ^ d ≤
      (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal := by
  obtain ⟨c⟩ := hM.exists_chart hx
  have hsub := chartMap_image_half_ball_subset_inter_ball hM hβ hL hτ hc_le c hr_pos hr_le
  have hanti := c.antilipschitzWith_one.le_hausdorffMeasure_image (by positivity : (0 : ℝ) ≤ d)
    (Metric.ball (0 : ambientTangentSubspace M x) (r / 2))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hanti
  have hmeas_ball_le : Measure.euclideanHausdorffMeasure d
      (Metric.ball (0 : ambientTangentSubspace M x) (r / 2)) ≤
      Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r) := by
    have h1 : Measure.euclideanHausdorffMeasure d
        (Metric.ball (0 : ambientTangentSubspace M x) (r / 2)) ≤
        Measure.euclideanHausdorffMeasure d (c.chartMap '' Metric.ball 0 (r / 2)) := by
      rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def]
      simp only [smul_apply]
      exact mul_le_mul_of_nonneg_left hanti (by positivity)
    exact h1.trans (measure_mono hsub)
  have hball_eq := euclideanHausdorffMeasure_ball_tangent hM hd hβ hx (by positivity : 0 ≤ r / 2)
  have hne_top :=
    (euclideanHausdorffMeasure_inter_ball_lt_top hM hd hβ hL hτ hc_le hx hr_pos hr_le).ne
  have htoReal := ENNReal.toReal_mono hne_top hmeas_ball_le
  rw [hball_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← unitBallEuclideanVolume_def] at htoReal
  have hpow : (r / 2) ^ d * unitBallEuclideanVolume d =
      (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * r ^ d := by
    simp only [div_eq_mul_inv, mul_pow]; ring
  linarith

/-- Upper bound on the `d`-dimensional Euclidean Hausdorff measure of `M ∩ Metric.ball x r` for
`1 ≤ d` and `0 < r ≤ c_geo * min τ (regularChartRadius L)`. -/
theorem euclideanHausdorffMeasure_inter_ball_le [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ c_geo * min τ (regularChartRadius L)) :
    (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ≤
      (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d * r ^ d := by
  obtain ⟨c⟩ := hM.exists_chart hx
  have hsub := inter_ball_subset_chartMap_image_ball hM hβ hL hτ hc_le hx c hr_le
  have hr_rL := le_regularChartRadius_of_le_scaled hL hτ hc_le hr_le
  have hlip := (c.lipschitzOnWith_chartMap hβ hL hr_rL).euclideanHausdorffMeasure_image_le d
  have hmeas_le : Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r) ≤
      (Real.toNNReal (Real.sqrt (17 / 16)) : ENNReal) ^ d *
        Measure.euclideanHausdorffMeasure d (Metric.ball (0 : ambientTangentSubspace M x) r) :=
    (measure_mono hsub).trans hlip
  have hball_r := euclideanHausdorffMeasure_ball_tangent hM hd hβ hx hr_pos.le
  have htop : (Real.toNNReal (Real.sqrt (17 / 16)) : ENNReal) ^ d *
      Measure.euclideanHausdorffMeasure d (Metric.ball (0 : ambientTangentSubspace M x) r) ≠ ⊤ := by
    rw [hball_r]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top MeasureTheory.measure_ball_lt_top.ne)
  have htoReal := ENNReal.toReal_mono htop hmeas_le
  rw [hball_r, ENNReal.toReal_mul, ← ENNReal.coe_pow, ENNReal.coe_toReal, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← unitBallEuclideanVolume_def] at htoReal
  have hpow : Real.sqrt (17 / 16) ^ d = (17 / 16 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [hpow] at htoReal
  linarith [mul_comm (r ^ d) (unitBallEuclideanVolume d)]

/-- Two-sided Ahlfors-regular Hausdorff measure bounds on `M ∩ Metric.ball x r` for `1 ≤ d` and
`r ∈ Set.Ioc 0 (c_geo * min τ (regularChartRadius L))`. -/
theorem euclideanHausdorffMeasure_inter_ball_asymp [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 (c_geo * min τ (regularChartRadius L))) :
    (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * r ^ d ≤
        (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ∧
      (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ≤
        (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d * r ^ d :=
  ⟨le_euclideanHausdorffMeasure_inter_ball hM hd hβ hL hτ hc_le hx hr.1 hr.2,
    euclideanHausdorffMeasure_inter_ball_le hM hd hβ hL hτ hc_le hx hr.1 hr.2⟩

/-- Uniform local volume constants `0 < c_vol ≤ C_vol` depending only on the dimension cap `dMax`
for all `1 ≤ d ≤ dMax`. -/
theorem exists_uniform_localVolume_bounds (dMax : ℕ) :
    ∃ c_vol C_vol : ℝ, 0 < c_vol ∧ c_vol ≤ C_vol ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        {d : ℕ}, 1 ≤ d → d ≤ dMax → ∀ {β L τ c_geo : ℝ} {M : Set E},
        IsRegularEmbeddedManifold d β L τ M → 2 ≤ β → 0 < L → 0 < τ →
        c_geo ≤ 1 / 4 → ∀ {x : E}, x ∈ M → ∀ {r : ℝ}, 0 < r →
        r ≤ c_geo * min τ (regularChartRadius L) →
        c_vol * r ^ d ≤ (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ∧
          (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ≤ C_vol * r ^ d := by
  by_cases hdMax0 : dMax = 0
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    intro E _ _ _ _ _ d hd1 hdMax; omega
  · have hne : (Finset.Icc 1 dMax).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hdMax0⟩⟩
    let c_vol := (Finset.Icc 1 dMax).inf' hne fun d ↦ (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d
    let C_vol := (Finset.Icc 1 dMax).sup' hne fun d ↦
      (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d
    have hc_pos : 0 < c_vol :=
      (Finset.lt_inf'_iff _).mpr fun d _ ↦ mul_pos (by positivity) (unitBallEuclideanVolume_pos d)
    have hc_le_C : c_vol ≤ C_vol := by
      have h1 : 1 ∈ Finset.Icc 1 dMax := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hdMax0⟩
      have h17 : (1 : ℝ) ≤ (17 / 16 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      calc c_vol ≤ (1 / 2 : ℝ) ^ 1 * unitBallEuclideanVolume 1 := Finset.inf'_le _ h1
        _ ≤ (17 / 16 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * unitBallEuclideanVolume 1 := by
          gcongr
          · exact (unitBallEuclideanVolume_pos 1).le
          · linarith
        _ ≤ C_vol := Finset.le_sup'
          (fun d : ℕ ↦ (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d) h1
    refine ⟨c_vol, C_vol, hc_pos, hc_le_C, ?_⟩
    intro E _ _ _ _ _ d hd1 hdMax β L τ c_geo M hM hβ hL hτ hc_le x hx r hr_pos hr_le
    have hd_mem : d ∈ Finset.Icc 1 dMax := Finset.mem_Icc.mpr ⟨hd1, hdMax⟩
    have hasymp := euclideanHausdorffMeasure_inter_ball_asymp hM hd1 hβ hL hτ hc_le hx
      ⟨hr_pos, hr_le⟩
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le _ hd_mem) (by positivity)).trans hasymp.1,
      hasymp.2.trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup'
          (fun d : ℕ ↦ (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d)
          hd_mem) (by positivity))⟩

end LocalVolumeBounds

end Manifold
