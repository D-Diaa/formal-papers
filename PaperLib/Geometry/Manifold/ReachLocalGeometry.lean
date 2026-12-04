module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.ReachChartVolume
public import PaperLib.Geometry.Manifold.RegularEmbedded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Analysis.ConstantSpeed
public import TauCeti.Geometry.Manifold.TangentCone.Prod
public import TauCeti.MeasureTheory.Function.AreaFormula.Circle
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Intrinsic Metric Bi-Lipschitz Equivalence and Tangent Projection Variation

This module establishes the local $2$-bi-Lipschitz equivalence between intrinsic geodesic
distance and ambient Euclidean distance, the $L$-Lipschitz continuity of the orthogonal tangent
projection $y \mapsto P_{T_y M}$, the bundled `Manifold.reachLocalFacts` theorem, and concrete
positive and negative witnesses on planar curves for regular embedded submanifolds $M \subseteq E$
(all proved under standard Lean axioms).

## Main declarations

* `Manifold.intrinsicEDist_biLip_on_inter_ball`, `Manifold.intrinsicDist_biLip_on_inter_ball`:
  local $2$-bi-Lipschitz equivalence between intrinsic geodesic distance and ambient Euclidean
  distance on $M \cap B(x, \rho)$.
* `Manifold.norm_graphProj_sub_le`, `Manifold.ambientTangentSubspace_eq_graph_of_chartMap`,
  `Manifold.norm_tangentOrthProj_sub_le`: $L$-Lipschitz continuity of the orthogonal tangent
  projection $y \mapsto P_{T_y M}$ on $M \cap B(x, \rho)$.
* `Manifold.reachLocalFacts`, `Manifold.reachLocalFacts_quarter`: bundled local geometric
  properties on $M \cap B(x, \rho)$.
* `Manifold.reachLocalFacts_unitCircle`, `Manifold.pi_le_intrinsicEDist_unitCircle_antipodal`,
  `Manifold.intrinsicEDist_unitCircle_antipodal`,
  `Manifold.not_intrinsicDist_le_three_halves_norm_unitCircle_antipodal`,
  `Manifold.not_intrinsicDist_le_two_mul_norm_ellipse`: concrete positive and negative witnesses on
  planar curves.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

namespace Manifold

section ChartDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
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

end ChartDerivHelpers

section IntrinsicMetricBiLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `M ∩ Metric.ball x ρ` with `ρ = c_geo * min τ (regularChartRadius L)` (`c_geo ≤ 1 / 4`),
the intrinsic extended distance `TauCeti.intrinsicEDist` is `2`-bi-Lipschitz equivalent to the
ambient extended distance. -/
theorem intrinsicEDist_biLip_on_inter_ball {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    {y z : E} (hy : y ∈ M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L)))
    (hz : z ∈ M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L))) :
    edist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ ≤
        TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ ∧
      TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ ≤
        2 * edist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ := by
  refine ⟨TauCeti.edist_le_intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩, ?_⟩
  let ρ := c_geo * min τ (regularChartRadius L)
  have hR₀_pos : 0 < min τ (regularChartRadius L) := lt_min hτ (regularChartRadius_pos hL)
  have hρ_le_rL : ρ ≤ regularChartRadius L := by
    have h1 : ρ ≤ (1 / 4 : ℝ) * min τ (regularChartRadius L) :=
      mul_le_mul_of_nonneg_right hc_le hR₀_pos.le
    linarith [regularChartRadius_pos hL, min_le_right τ (regularChartRadius L)]
  obtain ⟨c⟩ := hM.exists_chart hx
  let u : ambientTangentSubspace M x :=
    ⟨tangentOrthProj M x (y - x), tangentOrthProj_apply_mem_tangent M x (y - x)⟩
  let v : ambientTangentSubspace M x :=
    ⟨tangentOrthProj M x (z - x), tangentOrthProj_apply_mem_tangent M x (z - x)⟩
  have hy_dist : dist y x < (1 / 4 : ℝ) * min τ (regularChartRadius L) := by
    have hy_ball : y ∈ Metric.ball x ρ := hy.2
    rw [Metric.mem_ball] at hy_ball
    exact hy_ball.trans_le (mul_le_mul_of_nonneg_right hc_le hR₀_pos.le)
  have hz_dist : dist z x < (1 / 4 : ℝ) * min τ (regularChartRadius L) := by
    have hz_ball : z ∈ Metric.ball x ρ := hz.2
    rw [Metric.mem_ball] at hz_ball
    exact hz_ball.trans_le (mul_le_mul_of_nonneg_right hc_le hR₀_pos.le)
  have hu_eq : c.chartMap u = y :=
    eq_chartMap_tangentOrthProj_of_mem_inter_ball hM hβ hL hτ hx hy.1 hy_dist c
  have hv_eq : c.chartMap v = z :=
    eq_chartMap_tangentOrthProj_of_mem_inter_ball hM hβ hL hτ hx hz.1 hz_dist c
  have hu_ball : u ∈ Metric.ball (0 : ambientTangentSubspace M x) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_tangentOrthProj_apply_le M x (y - x)).trans_lt (by simpa [dist_eq_norm] using hy.2)
  have hv_ball : v ∈ Metric.ball (0 : ambientTangentSubspace M x) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_tangentOrthProj_apply_le M x (z - x)).trans_lt (by simpa [dist_eq_norm] using hz.2)
  let seg : unitInterval → ambientTangentSubspace M x :=
    fun t ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v
  have hseg_ball : ∀ t : unitInterval, seg t ∈ Metric.ball (0 : ambientTangentSubspace M x) ρ :=
    fun t ↦ (convex_ball (0 : ambientTangentSubspace M x) ρ) hu_ball hv_ball
      (unitInterval.one_sub_nonneg t) (unitInterval.nonneg t) (sub_add_cancel 1 (t : ℝ))
  have hseg_mem : ∀ t : unitInterval, c.chartMap (seg t) ∈ M :=
    fun t ↦ c.chartMap_mem (Metric.ball_subset_ball hρ_le_rL (hseg_ball t))
  have hlip_chart : LipschitzOnWith 2 c.chartMap (Metric.ball 0 ρ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := c.chartDeriv)
      (fun w hw ↦ (c.hasFDerivAt_chartMap hβ hL
        (Metric.ball_subset_ball hρ_le_rL hw)).hasFDerivWithinAt)
      (fun w hw ↦ ?_) (convex_ball 0 ρ)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
    have hnorm := c.norm_fderiv_le_quarter hβ hL (Metric.ball_subset_ball hρ_le_rL hw)
    have hle := ContinuousLinearMap.le_opNorm
      (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) w) h
    calc ‖c.chartDeriv w h‖
      _ = ‖(h : E) +
            (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) w h : E)‖ := rfl
      _ ≤ ‖(h : E)‖ +
            ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) w h‖ :=
          norm_add_le _ _
      _ ≤ ‖h‖ + (1 / 4 : ℝ) * ‖h‖ :=
          add_le_add le_rfl (hle.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg h)))
      _ ≤ 2 * ‖h‖ := by linarith [norm_nonneg h]
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  let γ : Path (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ :=
    { toFun := fun t ↦ ⟨c.chartMap (seg t), hseg_mem t⟩
      continuous_toFun := (hlip_chart.continuousOn.comp_continuous hseg_cont hseg_ball).subtype_mk _
      source' := by
        ext; change c.chartMap (seg 0) = y
        have h0 : seg 0 = u := by simp [seg]
        rw [h0, hu_eq]
      target' := by
        ext; change c.chartMap (seg 1) = z
        have h1 : seg 1 = v := by simp [seg]
        rw [h1, hv_eq] }
  have hγ_lip : LipschitzWith (2 * nndist u v) γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    have h2 : dist (c.chartMap (seg t₁)) (c.chartMap (seg t₂)) ≤
        (2 : ℝ≥0) * dist (seg t₁) (seg t₂) :=
      hlip_chart.dist_le_mul (seg t₁) (hseg_ball t₁) (seg t₂) (hseg_ball t₂)
    have h3 : dist (seg t₁) (seg t₂) = dist t₁ t₂ * dist u v := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub_seg : seg t₁ - seg t₂ = ((t₁ : ℝ) - (t₂ : ℝ)) • (v - u) := by dsimp [seg]; module
      rw [hsub_seg, norm_smul, Real.norm_eq_abs, norm_sub_rev v u]; rfl
    change dist (c.chartMap (seg t₁)) (c.chartMap (seg t₂)) ≤ _
    calc dist (c.chartMap (seg t₁)) (c.chartMap (seg t₂))
      _ ≤ (2 : ℝ) * (dist t₁ t₂ * dist u v) := h2.trans_eq (by rw [h3, NNReal.coe_ofNat])
      _ = ((2 * nndist u v : ℝ≥0) : ℝ) * dist t₁ t₂ := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_nndist]; ring
  have huv_le : nndist u v ≤ nndist y z := by
    rw [← NNReal.coe_le_coe, coe_nndist, coe_nndist, dist_eq_norm, dist_eq_norm]
    have huv_eq : (u : E) - (v : E) = tangentOrthProj M x (y - z) := by
      change tangentOrthProj M x (y - x) - tangentOrthProj M x (z - x) =
        tangentOrthProj M x (y - z)
      rw [← map_sub]; congr 1; abel
    change ‖(u : E) - (v : E)‖ ≤ ‖y - z‖
    rw [huv_eq]
    exact norm_tangentOrthProj_apply_le M x (y - z)
  calc TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩
    _ ≤ eVariationOn γ Set.univ := Path.intrinsicEDist_le_eVariationOn γ
    _ ≤ (2 * nndist u v : ENNReal) := hγ_lip.eVariationOn_unitInterval_le
    _ ≤ (2 * nndist y z : ENNReal) := by
      exact_mod_cast mul_le_mul_of_nonneg_left huv_le (by norm_num)
    _ = 2 * edist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ := by
      rw [edist_nndist]; rfl

/-- Real-valued intrinsic distance bi-Lipschitz equivalence on `M ∩ Metric.ball x ρ` for
`ρ = c_geo * min τ (regularChartRadius L)` (`c_geo ≤ 1 / 4`). -/
theorem intrinsicDist_biLip_on_inter_ball {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    {y z : E} (hy : y ∈ M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L)))
    (hz : z ∈ M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L))) :
    ‖y - z‖ ≤ (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ∧
      (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ≤ 2 * ‖y - z‖ := by
  obtain ⟨hlow, hhigh⟩ := intrinsicEDist_biLip_on_inter_ball hM hβ hL hτ hc_le hx hy hz
  have hedist_eq : edist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ = ENNReal.ofReal ‖y - z‖ := by
    change edist y z = ENNReal.ofReal ‖y - z‖
    rw [edist_dist, dist_eq_norm]
  have h2top : 2 * edist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩ ≠ ⊤ := by
    rw [hedist_eq]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top h2top hhigh) hlow
    rwa [hedist_eq, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  · have h2 := ENNReal.toReal_mono h2top hhigh
    rwa [hedist_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (norm_nonneg _)] at h2

end IntrinsicMetricBiLipschitz

section TangentProjectionLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma starProjection_congr {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h
  rfl

/-- Graph projection perturbation inequality: for any submodule `W` of a finite-dimensional real
inner product space `E` and continuous linear map `A : W →L[ℝ] Wᗮ`, the orthogonal projection onto
the graph `{v + A v | v ∈ W}` differs from `W.starProjection` by at most `‖A‖`. -/
theorem norm_graphProj_sub_le (W : Submodule ℝ E) (A : W →L[ℝ] Wᗮ) :
    ‖(LinearMap.range (W.subtypeL + Wᗮ.subtypeL.comp A).toLinearMap).starProjection -
        W.starProjection‖ ≤ ‖A‖ := by
  let T : W →L[ℝ] E := W.subtypeL + Wᗮ.subtypeL.comp A
  let G : Submodule ℝ E := LinearMap.range T.toLinearMap
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
  let w₀ : E := W.starProjection z
  have hw₀ : w₀ ∈ W := Submodule.starProjection_apply_mem W z
  let n : E := z - w₀
  have hn : n ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal z
  let p : E := G.starProjection z
  have hpG : p ∈ G := Submodule.starProjection_apply_mem G z
  have hzp_orth : z - p ∈ Gᗮ := Submodule.sub_starProjection_mem_orthogonal z
  obtain ⟨u, hu⟩ := hpG
  have hp_eq : p = (u : E) + (A u : E) := by rw [← hu]; rfl
  let dW : W := ⟨w₀ - (u : E), W.sub_mem hw₀ u.2⟩
  have hinner0 : ⟪z - p, T dW⟫ = 0 := G.inner_left_of_mem_orthogonal ⟨dW, rfl⟩ hzp_orth
  have hzp_eq : z - p = (w₀ - (u : E)) + (n - (A u : E)) := by dsimp [n]; rw [hp_eq]; abel
  have horth1 : ⟪w₀ - (u : E), (A dW : E)⟫ = 0 :=
    W.inner_right_of_mem_orthogonal dW.2 (A dW).2
  have horth2 : ⟪n - (A u : E), w₀ - (u : E)⟫ = 0 :=
    W.inner_left_of_mem_orthogonal dW.2 (Wᗮ.sub_mem hn (A u).2)
  have hwu_sq : ‖w₀ - (u : E)‖ ^ 2 = -⟪n - (A u : E), (A dW : E)⟫ := by
    have hTdW : T dW = (w₀ - (u : E)) + (A dW : E) := rfl
    rw [hzp_eq, hTdW, inner_add_left, inner_add_right, inner_add_right,
      horth1, horth2, add_zero, zero_add, real_inner_self_eq_norm_sq] at hinner0
    linarith
  have hwu_le : ‖w₀ - (u : E)‖ ≤ ‖A‖ * ‖n - (A u : E)‖ := by
    by_cases hwu0 : w₀ - (u : E) = 0
    · simp only [hwu0, norm_zero]; positivity
    · have hAdW : ‖A dW‖ ≤ ‖A‖ * ‖w₀ - (u : E)‖ := ContinuousLinearMap.le_opNorm A dW
      have hcs : ‖w₀ - (u : E)‖ ^ 2 ≤ (‖A‖ * ‖n - (A u : E)‖) * ‖w₀ - (u : E)‖ := by
        calc ‖w₀ - (u : E)‖ ^ 2 = -⟪n - (A u : E), (A dW : E)⟫ := hwu_sq
          _ ≤ |⟪n - (A u : E), (A dW : E)⟫| := by rw [← abs_neg]; exact le_abs_self _
          _ ≤ ‖n - (A u : E)‖ * ‖(A dW : E)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖n - (A u : E)‖ * (‖A‖ * ‖w₀ - (u : E)‖) :=
            mul_le_mul_of_nonneg_left hAdW (norm_nonneg _)
          _ = (‖A‖ * ‖n - (A u : E)‖) * ‖w₀ - (u : E)‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hcs) (norm_pos_iff.mpr hwu0)
  have horth_pw : ⟪(u : E) - w₀, (A u : E)⟫ = 0 :=
    W.inner_right_of_mem_orthogonal (W.sub_mem u.2 hw₀) (A u).2
  have hpw_sq : ‖p - w₀‖ ^ 2 = ‖w₀ - (u : E)‖ ^ 2 + ‖A u‖ ^ 2 := by
    have hpw_eq : p - w₀ = ((u : E) - w₀) + (A u : E) := by rw [hp_eq]; abel
    rw [hpw_eq, norm_add_sq_real, horth_pw, norm_sub_rev (u : E) w₀]
    change ‖w₀ - (u : E)‖ ^ 2 + 2 * 0 + ‖A u‖ ^ 2 = _; ring
  have horth_zp_p : ⟪z - p, p⟫ = 0 :=
    G.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem G z) hzp_orth
  have horth_zp : ⟪w₀ - (u : E), n - (A u : E)⟫ = 0 :=
    W.inner_right_of_mem_orthogonal dW.2 (Wᗮ.sub_mem hn (A u).2)
  have horth_p : ⟪(u : E), (A u : E)⟫ = 0 := W.inner_right_of_mem_orthogonal u.2 (A u).2
  have hz_sq : ‖z‖ ^ 2 = ‖w₀ - (u : E)‖ ^ 2 + ‖n - (A u : E)‖ ^ 2 + ‖u‖ ^ 2 + ‖A u‖ ^ 2 := by
    have h1 : ‖z‖ ^ 2 = ‖z - p‖ ^ 2 + ‖p‖ ^ 2 := by
      calc ‖z‖ ^ 2 = ‖(z - p) + p‖ ^ 2 := by rw [sub_add_cancel]
        _ = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p⟫ + ‖p‖ ^ 2 := norm_add_sq_real _ _
        _ = ‖z - p‖ ^ 2 + ‖p‖ ^ 2 := by rw [horth_zp_p]; ring
    have h2 : ‖z - p‖ ^ 2 = ‖w₀ - (u : E)‖ ^ 2 + ‖n - (A u : E)‖ ^ 2 := by
      rw [hzp_eq, norm_add_sq_real, horth_zp]; ring
    have h3 : ‖p‖ ^ 2 = ‖u‖ ^ 2 + ‖A u‖ ^ 2 := by
      rw [hp_eq, norm_add_sq_real, horth_p]; change ‖u‖ ^ 2 + 2 * 0 + ‖A u‖ ^ 2 = _; ring
    linarith
  have hpw_sq_le : ‖p - w₀‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 := by
    have h1 := sq_le_sq' (by
      nlinarith [norm_nonneg (w₀ - (u : E)), norm_nonneg A, norm_nonneg (n - (A u : E))]) hwu_le
    have h2 := sq_le_sq' (by nlinarith [norm_nonneg (A u), norm_nonneg A, norm_nonneg u])
      (ContinuousLinearMap.le_opNorm A u)
    have h3 : ‖n - (A u : E)‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      linarith [sq_nonneg ‖w₀ - (u : E)‖, sq_nonneg ‖A u‖]
    calc ‖p - w₀‖ ^ 2 = ‖w₀ - (u : E)‖ ^ 2 + ‖A u‖ ^ 2 := hpw_sq
      _ ≤ (‖A‖ * ‖n - (A u : E)‖) ^ 2 + (‖A‖ * ‖u‖) ^ 2 := add_le_add h1 h2
      _ = ‖A‖ ^ 2 * (‖n - (A u : E)‖ ^ 2 + ‖u‖ ^ 2) := by ring
      _ ≤ ‖A‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (‖A‖ * ‖z‖) ^ 2 := by ring
  exact le_of_sq_le_sq hpw_sq_le (mul_nonneg (norm_nonneg A) (norm_nonneg z))

omit [FiniteDimensional ℝ E] in
private lemma posTangentConeAt_subset_tangentConeAt (M : Set E) (y : E) :
    tangentConeAt ℝ≥0 M y ⊆ tangentConeAt ℝ M y := by
  intro w hw
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, _, c_seq, d_seq, hd₀, hds, hcd⟩
  exact mem_tangentConeAt_of_seq l (fun a ↦ (c_seq a : ℝ)) d_seq hd₀ hds hcd

/-- At `y = c.chartMap u` (`u ∈ Metric.ball 0 (regularChartRadius L)`), the intrinsic tangent
subspace `ambientTangentSubspace M y` equals the graph of `Df(u)` over
`ambientTangentSubspace M x`. -/
theorem ambientTangentSubspace_eq_graph_of_chartMap {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L)
    {x : E} (hx : x ∈ M) (c : TangentNormalChart M x β L)
    {u : ambientTangentSubspace M x} (hu : u ∈ Metric.ball 0 (regularChartRadius L)) :
    ambientTangentSubspace M (c.chartMap u) =
      LinearMap.range ((ambientTangentSubspace M x).subtypeL +
        (ambientTangentSubspace M x)ᗮ.subtypeL.comp
          (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u)).toLinearMap := by
  let y := c.chartMap u
  have hyM : y ∈ M := c.chartMap_mem hu
  have hmem : ∀ᶠ v in 𝓝 u, c.chartMap v ∈ M := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact c.chartMap_mem hv
  have hpos := Metric.range_fderiv_subset_posTangentConeAt
    (c.hasFDerivAt_chartMap hβ hL hu) rfl hmem
  have hspan : ambientTangentSubspace M y = Submodule.span ℝ (tangentConeAt ℝ M y) := by
    rw [ambientTangentSubspace_def, submanifoldTangentSubspace_eq_span_mtangentConeAt,
      TauCeti.mtangentConeAt_eq_tangentConeAt]
  have hle : LinearMap.range (c.chartDeriv u).toLinearMap ≤ ambientTangentSubspace M y := by
    rw [hspan]
    intro w hw
    exact Submodule.subset_span (posTangentConeAt_subset_tangentConeAt M y (hpos hw))
  have hinj : Function.Injective (c.chartDeriv u).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have horth : ⟪(h : E),
        (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)⟫ = 0 :=
      (ambientTangentSubspace M x).inner_right_of_mem_orthogonal (SetLike.coe_mem h)
        (SetLike.coe_mem
          (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h))
    have hsq : ‖c.chartDeriv u h‖ ^ 2 = ‖(h : E)‖ ^ 2 +
        ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)‖ ^ 2 := by
      rw [c.chartDeriv_apply, norm_add_sq_real, horth]; ring
    change c.chartDeriv u h = 0 at hh
    rw [hh, norm_zero, sq, mul_zero] at hsq
    have hh_sq : ‖(h : E)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖(h : E)‖,
        sq_nonneg ‖(fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u h : E)‖]
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hh_sq))
  have hdim : Module.finrank ℝ (LinearMap.range (c.chartDeriv u).toLinearMap) =
      Module.finrank ℝ (ambientTangentSubspace M y) := by
    rw [LinearMap.finrank_range_of_inj hinj, hM.finrank_tangent hβ hx,
      hM.finrank_tangent hβ hyM]
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- Local `L`-Lipschitz continuity of the orthogonal tangent projection `y ↦ tangentOrthProj M y`
on `M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L))` for `c_geo ≤ 1 / 4`. -/
theorem norm_tangentOrthProj_sub_le {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (hc_le : c_geo ≤ 1 / 4) {x : E} (hx : x ∈ M)
    {y : E} (hy : y ∈ M ∩ Metric.ball x (c_geo * min τ (regularChartRadius L))) :
    ‖tangentOrthProj M y - tangentOrthProj M x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨c⟩ := hM.exists_chart hx
  have hR₀_pos : 0 < min τ (regularChartRadius L) := lt_min hτ (regularChartRadius_pos hL)
  have hy_dist : dist y x < (1 / 4 : ℝ) * min τ (regularChartRadius L) := by
    have hy_ball : y ∈ Metric.ball x (c_geo * min τ (regularChartRadius L)) := hy.2
    rw [Metric.mem_ball] at hy_ball
    exact hy_ball.trans_le (mul_le_mul_of_nonneg_right hc_le hR₀_pos.le)
  let u : ambientTangentSubspace M x :=
    ⟨tangentOrthProj M x (y - x), tangentOrthProj_apply_mem_tangent M x (y - x)⟩
  have hu_eq : c.chartMap u = y :=
    eq_chartMap_tangentOrthProj_of_mem_inter_ball hM hβ hL hτ hx hy.1 hy_dist c
  have hu_norm : ‖u‖ ≤ ‖y - x‖ := norm_tangentOrthProj_apply_le M x (y - x)
  have huB : u ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L) := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖y - x‖ < (1 / 4 : ℝ) * min τ (regularChartRadius L) := by rwa [← dist_eq_norm]
    linarith [regularChartRadius_pos hL, min_le_right τ (regularChartRadius L)]
  have hTy : ambientTangentSubspace M y =
      LinearMap.range ((ambientTangentSubspace M x).subtypeL +
        (ambientTangentSubspace M x)ᗮ.subtypeL.comp
          (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u)).toLinearMap := by
    rw [← hu_eq]
    exact ambientTangentSubspace_eq_graph_of_chartMap hM hβ hL hx c huB
  rw [tangentOrthProj_def, tangentOrthProj_def, starProjection_congr hTy]
  calc ‖(LinearMap.range ((ambientTangentSubspace M x).subtypeL +
          (ambientTangentSubspace M x)ᗮ.subtypeL.comp
            (fderivWithin ℝ c.normalMap
              (Metric.ball 0 (regularChartRadius L)) u)).toLinearMap).starProjection -
          (ambientTangentSubspace M x).starProjection‖
    _ ≤ ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u‖ :=
      norm_graphProj_sub_le (ambientTangentSubspace M x)
        (fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) u)
    _ ≤ L * ‖u‖ := c.norm_fderiv_le hβ hL huB
    _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_left hu_norm hL.le

end TangentProjectionLipschitz

section BundledLocalFacts

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bundled local geometric properties of a regular embedded submanifold `M` on balls of radius
`ρ = c_geo * min τ (regularChartRadius L)` for any `0 < c_geo ≤ 1 / 4`: reach lower bound,
chart coverage, Ahlfors-regular Hausdorff measure bounds, `2`-bi-Lipschitz equivalence of
intrinsic distance, and `L`-Lipschitz continuity of the orthogonal tangent projection. -/
theorem reachLocalFacts {d : ℕ} {β L τ c_geo : ℝ} {M : Set E}
    [MeasurableSpace E] [BorelSpace E]
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) (_hc_pos : 0 < c_geo) (hc_le : c_geo ≤ 1 / 4) :
    let ρ := c_geo * min τ (regularChartRadius L)
    ENNReal.ofReal (min τ (regularChartRadius L)) ≤ Metric.federerReachEdist M ∧
      (∀ x ∈ M, ∀ c : TangentNormalChart M x β L,
        M ∩ Metric.ball x ρ ⊆ c.chartMap '' Metric.ball 0 ρ ∧
          ∀ r ∈ Set.Ioc 0 ρ,
            c.chartMap '' Metric.ball 0 (r / 2) ⊆ M ∩ Metric.ball x r ∧
              M ∩ Metric.ball x r ⊆ c.chartMap '' Metric.ball 0 r ∧
              (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * r ^ d ≤
                (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ∧
              (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ≤
                (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d * r ^ d) ∧
      (∀ x ∈ M, ∀ y (hy : y ∈ M ∩ Metric.ball x ρ) z (hz : z ∈ M ∩ Metric.ball x ρ),
        ‖y - z‖ ≤ (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ∧
          (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ≤ 2 * ‖y - z‖) ∧
      (∀ x ∈ M, ∀ y ∈ M ∩ Metric.ball x ρ,
        ‖tangentOrthProj M y - tangentOrthProj M x‖ ≤ L * ‖y - x‖) :=
  ⟨federerReachEdist_ge_min_regularChartRadius hM hβ hL hτ,
    fun _ hx c ↦ ⟨chartMap_image_ball_supset_inter_ball hM hβ hL hτ hc_le hx c,
      fun _ hr ↦ ⟨chartMap_image_half_ball_subset_inter_ball hM hβ hL hτ hc_le c hr.1 hr.2,
        inter_ball_subset_chartMap_image_ball hM hβ hL hτ hc_le hx c hr.2,
        le_euclideanHausdorffMeasure_inter_ball hM hd hβ hL hτ hc_le hx hr.1 hr.2,
        euclideanHausdorffMeasure_inter_ball_le hM hd hβ hL hτ hc_le hx hr.1 hr.2⟩⟩,
    fun _ hx _ hy _ hz ↦ intrinsicDist_biLip_on_inter_ball hM hβ hL hτ hc_le hx hy hz,
    fun _ hx _ hy ↦ norm_tangentOrthProj_sub_le hM hβ hL hτ hc_le hx hy⟩

/-- Specialization of `Manifold.reachLocalFacts` at the canonical scale factor `c_geo = 1 / 4`. -/
theorem reachLocalFacts_quarter {d : ℕ} {β L τ : ℝ} {M : Set E}
    [MeasurableSpace E] [BorelSpace E]
    (hM : IsRegularEmbeddedManifold d β L τ M) (hd : 1 ≤ d) (hβ : 2 ≤ β) (hL : 0 < L)
    (hτ : 0 < τ) :
    let ρ := (1 / 4 : ℝ) * min τ (regularChartRadius L)
    ENNReal.ofReal (min τ (regularChartRadius L)) ≤ Metric.federerReachEdist M ∧
      (∀ x ∈ M, ∀ c : TangentNormalChart M x β L,
        M ∩ Metric.ball x ρ ⊆ c.chartMap '' Metric.ball 0 ρ ∧
          ∀ r ∈ Set.Ioc 0 ρ,
            c.chartMap '' Metric.ball 0 (r / 2) ⊆ M ∩ Metric.ball x r ∧
              M ∩ Metric.ball x r ⊆ c.chartMap '' Metric.ball 0 r ∧
              (1 / 2 : ℝ) ^ d * unitBallEuclideanVolume d * r ^ d ≤
                (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ∧
              (Measure.euclideanHausdorffMeasure d (M ∩ Metric.ball x r)).toReal ≤
                (17 / 16 : ℝ) ^ ((d : ℝ) / 2) * unitBallEuclideanVolume d * r ^ d) ∧
      (∀ x ∈ M, ∀ y (hy : y ∈ M ∩ Metric.ball x ρ) z (hz : z ∈ M ∩ Metric.ball x ρ),
        ‖y - z‖ ≤ (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ∧
          (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ≤ 2 * ‖y - z‖) ∧
      (∀ x ∈ M, ∀ y ∈ M ∩ Metric.ball x ρ,
        ‖tangentOrthProj M y - tangentOrthProj M x‖ ≤ L * ‖y - x‖) :=
  reachLocalFacts hM hd hβ hL hτ (by norm_num) le_rfl

end BundledLocalFacts

section PlanarWitnesses

open MeasureTheory

private def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨z 0, z 1⟩
  map_add' x y := Complex.ext (by simp) (by simp)
  map_smul' c x := Complex.ext (by simp) (by simp)
  invFun w := !₂[w.re, w.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv w := Complex.ext rfl rfl
  norm_map' x := by
    have h1 : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have h3 : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := h1.trans h2.symm
    exact le_antisymm (le_of_sq_le_sq h3.le (norm_nonneg x))
      (le_of_sq_le_sq h3.symm.le (norm_nonneg _))

private def complexConjIso : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' r x := by simp [Algebra.smul_def]
  invFun := starRingEnd ℂ
  left_inv := star_star
  right_inv := star_star
  norm_map' := Complex.norm_conj

private lemma hasDerivAt_complex_mk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ (⟨f s, g s⟩ : ℂ)) ⟨f', g'⟩ t := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg).mul_const Complex.I)
  have hfun : ((Complex.ofRealCLM ∘ f) + fun y : ℝ ↦ (Complex.ofRealCLM ∘ g) y * Complex.I) =
      fun s : ℝ ↦ (⟨f s, g s⟩ : ℂ) := by
    funext s
    refine Complex.ext ?_ ?_ <;>
      simp only [Pi.add_apply, Function.comp_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [hfun] at h1
  refine h1.congr_deriv (Complex.ext ?_ ?_) <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofRealCLM_apply,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

lemma unitCircle_mem_east :
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

lemma unitCircle_mem_west :
    (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖(!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_east_sub_west :
    ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0]‖ = 2 := by
  have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0]‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
  exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

/-- Positive witness: the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` satisfies all conclusions
of `Manifold.reachLocalFacts_quarter` with `(d, β, L, τ) = (1, 2, 2, 1)`. -/
theorem reachLocalFacts_unitCircle :
    let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let ρ := (1 / 4 : ℝ) * min 1 (regularChartRadius 2)
    ENNReal.ofReal (min 1 (regularChartRadius 2)) ≤ Metric.federerReachEdist M ∧
      (∀ x ∈ M, ∀ c : TangentNormalChart M x 2 2,
        M ∩ Metric.ball x ρ ⊆ c.chartMap '' Metric.ball 0 ρ ∧
          ∀ r ∈ Set.Ioc 0 ρ,
            c.chartMap '' Metric.ball 0 (r / 2) ⊆ M ∩ Metric.ball x r ∧
              M ∩ Metric.ball x r ⊆ c.chartMap '' Metric.ball 0 r ∧
              (1 / 2 : ℝ) ^ 1 * unitBallEuclideanVolume 1 * r ^ 1 ≤
                (Measure.euclideanHausdorffMeasure 1 (M ∩ Metric.ball x r)).toReal ∧
              (Measure.euclideanHausdorffMeasure 1 (M ∩ Metric.ball x r)).toReal ≤
                (17 / 16 : ℝ) ^ ((1 : ℝ) / 2) * unitBallEuclideanVolume 1 * r ^ 1) ∧
      (∀ x ∈ M, ∀ y (hy : y ∈ M ∩ Metric.ball x ρ) z (hz : z ∈ M ∩ Metric.ball x ρ),
        ‖y - z‖ ≤ (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ∧
          (TauCeti.intrinsicEDist (⟨y, hy.1⟩ : M) ⟨z, hz.1⟩).toReal ≤ 2 * ‖y - z‖) ∧
      (∀ x ∈ M, ∀ y ∈ M ∩ Metric.ball x ρ,
        ‖tangentOrthProj M y - tangentOrthProj M x‖ ≤ 2 * ‖y - x‖) :=
  by
    simpa using reachLocalFacts_quarter isRegularEmbeddedManifold_unitCircle
      le_rfl le_rfl (by norm_num) (by norm_num)

/-- Antipodal points `(1, 0)` and `(-1, 0)` on the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` have
extended intrinsic distance at least `π`. -/
theorem pi_le_intrinsicEDist_unitCircle_antipodal :
    ENNReal.ofReal Real.pi ≤
      TauCeti.intrinsicEDist
        (⟨!₂[(1 : ℝ), 0], unitCircle_mem_east⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨!₂[-1, 0], unitCircle_mem_west⟩ := by
  rw [TauCeti.le_intrinsicEDist_iff]
  intro γ
  let U_pos : Set ℂ := Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | 0 < w.im}
  let U_neg : Set ℂ := Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.im < 0}
  have hU_pos_meas : MeasurableSet U_pos :=
    Metric.isClosed_sphere.measurableSet.inter
      (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hU_neg_meas : MeasurableSet U_neg :=
    Metric.isClosed_sphere.measurableSet.inter
      (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hdisj : Disjoint U_pos U_neg := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have h1 : 0 < w.im := hw1.2
    have h2 : w.im < 0 := hw2.2
    linarith
  have himg_conj : complexConjIso '' U_pos = U_neg := by
    ext w
    simp only [Set.mem_image, U_pos, U_neg, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
      Set.mem_ofPred_eq, complexConjIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
    constructor
    · rintro ⟨z, ⟨hz1, hzim⟩, rfl⟩
      exact ⟨by simpa using hz1, by simpa using hzim⟩
    · rintro ⟨hw1, hwim⟩
      exact ⟨starRingEnd ℂ w, ⟨by simpa using hw1, by simpa using hwim⟩, star_star w⟩
  have hmeas_eq : Measure.euclideanHausdorffMeasure 1 U_neg =
      Measure.euclideanHausdorffMeasure 1 U_pos := by
    rw [← himg_conj, complexConjIso.isometry.euclideanHausdorffMeasure_image]
  have hsphere_sub : Metric.sphere (0 : ℂ) 1 ⊆ U_pos ∪ U_neg ∪ {(1 : ℂ), (-1 : ℂ)} := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 := Complex.normSq_apply w
      rw [← Complex.sq_norm, hw, one_pow] at h1
      linarith
    rcases lt_trichotomy w.im 0 with him_neg | him0 | him_pos
    · exact Or.inl (Or.inr ⟨Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hw), him_neg⟩)
    · have hre_sq : w.re ^ 2 = 1 := by rw [him0] at hsq; linarith
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
      · exact Or.inr (Or.inl (Complex.ext hre1 (by simpa using him0)))
      · exact Or.inr (Or.inr (Complex.ext hre_neg1 (by simpa using him0)))
    · exact Or.inl (Or.inl ⟨Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hw), him_pos⟩)
  have hpair_zero :
      (Measure.euclideanHausdorffMeasure 1 : Measure ℂ) ({(1 : ℂ), (-1 : ℂ)} : Set ℂ) = 0 := by
    have hsing : ∀ a : ℂ, (Measure.euclideanHausdorffMeasure 1 : Measure ℂ) {a} = 0 := fun a ↦ by
      refine (Measure.euclideanHausdorffMeasure_zero_or_top
        (by norm_num : 0 < 1) {a}).resolve_right ?_
      rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
      exact ENNReal.one_ne_top
    have hunion : ({(1 : ℂ), (-1 : ℂ)} : Set ℂ) = {(1 : ℂ)} ∪ {(-1 : ℂ)} := rfl
    rw [hunion]
    exact le_antisymm
      ((measure_union_le {(1 : ℂ)} {(-1 : ℂ)}).trans (by simp [hsing 1, hsing (-1)])) bot_le
  have hpi_le_Upos : ENNReal.ofReal Real.pi ≤ Measure.euclideanHausdorffMeasure 1 U_pos := by
    have h2pi : ENNReal.ofReal (2 * Real.pi) =
        Measure.euclideanHausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
      simpa using (Complex.euclideanHausdorffMeasure_sphere (0 : ℂ) (r := 1)).symm
    have hle1 : Measure.euclideanHausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) ≤
        Measure.euclideanHausdorffMeasure 1 U_pos +
          Measure.euclideanHausdorffMeasure 1 U_neg +
          Measure.euclideanHausdorffMeasure 1 ({(1 : ℂ), (-1 : ℂ)} : Set ℂ) :=
      (measure_mono hsphere_sub).trans
        ((measure_union_le (U_pos ∪ U_neg) _).trans
          (add_le_add (measure_union_le U_pos U_neg) le_rfl))
    rw [← h2pi, hmeas_eq, hpair_zero, add_zero] at hle1
    have h2eq : ENNReal.ofReal (2 * Real.pi) = 2 * ENNReal.ofReal Real.pi := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have h2eq' : Measure.euclideanHausdorffMeasure 1 U_pos +
        Measure.euclideanHausdorffMeasure 1 U_pos =
        2 * Measure.euclideanHausdorffMeasure 1 U_pos := (two_mul _).symm
    rw [h2eq, h2eq'] at hle1
    exact (ENNReal.mul_le_mul_iff_right (two_ne_zero) ENNReal.ofNat_ne_top).mp hle1
  let K : Set ℂ := Set.range (fun t : unitInterval ↦ planeToComplex (γ t).1)
  have hUpos_sub_K : U_pos ⊆ (K ∩ U_pos) ∪ complexConjIso '' (K ∩ U_neg) := by
    rintro w ⟨hw_sph, hw_im⟩
    have hw_im_pos : 0 < w.im := hw_im
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 := Complex.normSq_apply w
      rw [← Complex.sq_norm, hw_sph, one_pow] at h1
      linarith
    have hre_lt1 : w.re < 1 := by nlinarith [sq_pos_of_pos hw_im_pos]
    have hre_gt_neg1 : -1 < w.re := by nlinarith [sq_pos_of_pos hw_im_pos]
    let f : unitInterval → ℝ := fun t ↦ (planeToComplex (γ t).1).re
    have hf_cont : Continuous f :=
      Complex.continuous_re.comp (planeToComplex.continuous.comp
        (continuous_subtype_val.comp γ.continuous))
    have hf0 : f 0 = 1 := by
      have h0 : (γ 0).1 = !₂[(1 : ℝ), 0] := congr_arg Subtype.val γ.source
      change (planeToComplex (γ 0).1).re = 1
      rw [h0]; rfl
    have hf1 : f 1 = -1 := by
      have h1 : (γ 1).1 = !₂[(-1 : ℝ), 0] := congr_arg Subtype.val γ.target
      change (planeToComplex (γ 1).1).re = -1
      rw [h1]; rfl
    obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 1)
      (Set.mem_univ 0) hf_cont.continuousOn (⟨by linarith,
        by linarith⟩ : w.re ∈ Set.Icc (f 1) (f 0))
    have ht_sph : ‖planeToComplex (γ t).1‖ = 1 := by
      rw [planeToComplex.norm_map]
      have hmem := (γ t).2
      rw [Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    have ht_sq : (planeToComplex (γ t).1).re ^ 2 + (planeToComplex (γ t).1).im ^ 2 = 1 := by
      have h1 := Complex.normSq_apply (planeToComplex (γ t).1)
      rw [← Complex.sq_norm, ht_sph, one_pow] at h1
      linarith
    have him_sq : (planeToComplex (γ t).1).im ^ 2 = w.im ^ 2 := by
      change f t ^ 2 + (planeToComplex (γ t).1).im ^ 2 = 1 at ht_sq
      rw [ht] at ht_sq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_eq | him_neg
    · exact Or.inl ⟨⟨t, Complex.ext ht him_eq⟩,
        Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hw_sph), hw_im_pos⟩
    · have hconj_eq : planeToComplex (γ t).1 = complexConjIso w :=
        Complex.ext ht (by simpa [complexConjIso] using him_neg)
      have hconj_mem : complexConjIso w ∈ K ∩ U_neg :=
        ⟨⟨t, hconj_eq⟩, by simpa [complexConjIso] using hw_sph,
          by simpa [complexConjIso] using hw_im_pos⟩
      exact Or.inr ⟨complexConjIso w, hconj_mem, star_star w⟩
  let μ : Measure ℂ := (Measure.euclideanHausdorffMeasure 1).restrict K
  have hUpos_le_K : Measure.euclideanHausdorffMeasure 1 U_pos ≤
      Measure.euclideanHausdorffMeasure 1 K := by
    calc Measure.euclideanHausdorffMeasure 1 U_pos
      _ ≤ Measure.euclideanHausdorffMeasure 1 ((K ∩ U_pos) ∪ complexConjIso '' (K ∩ U_neg)) :=
        measure_mono hUpos_sub_K
      _ ≤ Measure.euclideanHausdorffMeasure 1 (K ∩ U_pos) +
            Measure.euclideanHausdorffMeasure 1 (complexConjIso '' (K ∩ U_neg)) :=
        measure_union_le _ _
      _ = Measure.euclideanHausdorffMeasure 1 (K ∩ U_pos) +
            Measure.euclideanHausdorffMeasure 1 (K ∩ U_neg) := by
        rw [complexConjIso.isometry.euclideanHausdorffMeasure_image]
      _ = Measure.euclideanHausdorffMeasure 1 (U_pos ∩ K) +
            Measure.euclideanHausdorffMeasure 1 (U_neg ∩ K) := by
        rw [Set.inter_comm K U_pos, Set.inter_comm K U_neg]
      _ = μ U_pos + μ U_neg := by
        dsimp [μ]
        rw [Measure.restrict_apply hU_pos_meas, Measure.restrict_apply hU_neg_meas]
      _ = μ (U_pos ∪ U_neg) := (measure_union hdisj hU_neg_meas).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = Measure.euclideanHausdorffMeasure 1 K := Measure.restrict_apply_univ K
  have hK_le_var : Measure.euclideanHausdorffMeasure 1 K ≤ eVariationOn γ Set.univ := by
    have hK_var : Measure.euclideanHausdorffMeasure 1 K ≤
        eVariationOn (fun t : unitInterval ↦ planeToComplex (γ t).1) Set.univ := by
      simpa [K] using eVariationOn.euclideanHausdorffMeasure_image_le
        (fun t : unitInterval ↦ planeToComplex (γ t).1) Set.univ
    have hlip : LipschitzOnWith 1 (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        planeToComplex x.1) Set.univ := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, planeToComplex.norm_map]
      rfl
    have hcomp := hlip.comp_eVariationOn_le (g := γ) (s := Set.univ) (Set.mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul] at hcomp
    exact hK_var.trans hcomp
  exact hpi_le_Upos.trans (hUpos_le_K.trans hK_le_var)

/-- Antipodal points `(1, 0)` and `(-1, 0)` on `S¹` have extended intrinsic distance equal to
`ENNReal.ofReal π`. -/
theorem intrinsicEDist_unitCircle_antipodal :
    TauCeti.intrinsicEDist
        (⟨!₂[(1 : ℝ), 0], unitCircle_mem_east⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨!₂[-1, 0], unitCircle_mem_west⟩ =
      ENNReal.ofReal Real.pi := by
  refine le_antisymm ?_ pi_le_intrinsicEDist_unitCircle_antipodal
  let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ planeToComplex.symm ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩
  have hg_mem : ∀ t : ℝ, g t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro t
    rw [Metric.mem_sphere, dist_zero_right, planeToComplex.symm.norm_map]
    have hsq : ‖(⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one)
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (planeToComplex.symm ⟨-Real.pi * Real.sin (Real.pi * t), Real.pi * Real.cos (Real.pi * t)⟩)
      t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
        (-Real.pi * Real.sin (Real.pi * t)) t := by
      have h1 := (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
      have hfun : (Real.cos ∘ fun s : ℝ ↦ Real.pi * s) = fun s : ℝ ↦ Real.cos (Real.pi * s) := rfl
      rw [hfun] at h1
      exact h1.congr_deriv (by ring)
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.pi * Real.cos (Real.pi * t)) t := by
      have h1 := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
      have hfun : (Real.sin ∘ fun s : ℝ ↦ Real.pi * s) = fun s : ℝ ↦ Real.sin (Real.pi * s) := rfl
      rw [hfun] at h1
      exact h1.congr_deriv (by ring)
    exact planeToComplex.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complex_mk hc hs)
  have hg_lip : LipschitzWith (Real.toNNReal Real.pi) g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ Real.pi_nonneg, planeToComplex.symm.norm_map]
    have hsq : ‖(⟨-Real.pi * Real.sin (Real.pi * t), Real.pi * Real.cos (Real.pi * t)⟩ : ℂ)‖ ^ 2 =
        Real.pi ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      calc (-Real.pi * Real.sin (Real.pi * t)) * (-Real.pi * Real.sin (Real.pi * t)) +
            Real.pi * Real.cos (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t))
        _ = Real.pi ^ 2 * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by ring
        _ = Real.pi ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    exact le_of_sq_le_sq hsq.le Real.pi_nonneg
  let γ : Path (⟨!₂[(1 : ℝ), 0], unitCircle_mem_east⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨!₂[-1, 0], unitCircle_mem_west⟩ :=
    { toFun := fun t ↦ ⟨g t, hg_mem t⟩
      continuous_toFun := (hg_lip.continuous.comp continuous_subtype_val).subtype_mk _
      source' := by
        ext i; fin_cases i
        · change Real.cos (Real.pi * 0) = 1; simp
        · change Real.sin (Real.pi * 0) = 0; simp
      target' := by
        ext i; fin_cases i
        · change Real.cos (Real.pi * 1) = -1; simp
        · change Real.sin (Real.pi * 1) = 0; simp }
  have hγ_lip : LipschitzWith (Real.toNNReal Real.pi) γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    exact hg_lip.dist_le_mul t₁ t₂
  calc TauCeti.intrinsicEDist _ _
    _ ≤ eVariationOn γ Set.univ := Path.intrinsicEDist_le_eVariationOn γ
    _ ≤ (Real.toNNReal Real.pi : ENNReal) := hγ_lip.eVariationOn_unitInterval_le
    _ = ENNReal.ofReal Real.pi := by simp [ENNReal.ofReal]

/-- Negative witness on `S¹`: antipodal points `(1, 0)` and `(-1, 0)` have intrinsic distance `π`
and ambient distance `2`, violating `(3 / 2) * ‖p - q‖`. -/
theorem not_intrinsicDist_le_three_halves_norm_unitCircle_antipodal :
    ¬ ((TauCeti.intrinsicEDist
        (⟨!₂[(1 : ℝ), 0], unitCircle_mem_east⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨!₂[-1, 0], unitCircle_mem_west⟩).toReal ≤
      (3 / 2 : ℝ) * ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0]‖) := by
  rw [intrinsicEDist_unitCircle_antipodal, ENNReal.toReal_ofReal Real.pi_nonneg,
    norm_east_sub_west]
  linarith [Real.pi_gt_three]

/-- Negative witness on a closed `1`-dimensional planar ellipse showing that the global
`2`-bi-Lipschitz inequality `intrinsicDist p q ≤ 2 * ‖p - q‖` fails outside local balls. -/
theorem not_intrinsicDist_le_two_mul_norm_ellipse :
    let E4 : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ^ 2 + (4 * z 1) ^ 2 = 1}
    have hp : (!₂[0, (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ E4 := by
      norm_num [E4]
    have hq : (!₂[0, (-1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ E4 := by
      norm_num [E4]
    IsClosed E4 ∧
      ¬ ((TauCeti.intrinsicEDist (⟨!₂[0, (1 / 4 : ℝ)], hp⟩ : E4)
        ⟨!₂[0, (-1 / 4 : ℝ)], hq⟩).toReal ≤
        2 * ‖(!₂[0, (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[0, (-1 / 4 : ℝ)]‖) := by
  intro E4 hp hq
  have hclosed : IsClosed E4 := isClosed_singleton.preimage
    (((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((continuous_const.mul (PiLp.continuous_apply 2 _ 1)).pow 2))
  refine ⟨hclosed, ?_⟩
  have hnorm_pq : ‖(!₂[0, (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[0, (-1 / 4 : ℝ)]‖ =
      1 / 2 := by
    have hsq : ‖(!₂[0, (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[0, (-1 / 4 : ℝ)]‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hge_two : (2 : ENNReal) ≤
      TauCeti.intrinsicEDist (⟨!₂[0, (1 / 4 : ℝ)], hp⟩ : E4) ⟨!₂[0, (-1 / 4 : ℝ)], hq⟩ := by
    rw [TauCeti.le_intrinsicEDist_iff]
    intro γ
    let ycoord : unitInterval → ℝ := fun t ↦ (γ t).1 1
    have hy_cont : Continuous ycoord :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp γ.continuous)
    have hy0 : ycoord 0 = 1 / 4 := by
      have h0 := congr_arg (fun z : E4 ↦ z.1 1) γ.source
      exact h0
    have hy1 : ycoord 1 = -1 / 4 := by
      have h1 := congr_arg (fun z : E4 ↦ z.1 1) γ.target
      exact h1
    obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 1)
      (Set.mem_univ 0) hy_cont.continuousOn (⟨by linarith,
        by linarith⟩ : (0 : ℝ) ∈ Set.Icc (ycoord 1) (ycoord 0))
    have ht_mem : (γ t).1 0 ^ 2 + (4 * (γ t).1 1) ^ 2 = 1 := (γ t).2
    have hxt_sq : (γ t).1 0 ^ 2 = 1 := by
      change (γ t).1 0 ^ 2 + (4 * ycoord t) ^ 2 = 1 at ht_mem
      rw [ht] at ht_mem; linarith
    have hxt_abs : |(γ t).1 0| = 1 := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hxt_sq, Real.sqrt_one]
    have h0t : (1 : ENNReal) ≤ edist (γ 0) (γ t) := by
      rw [← ENNReal.ofReal_one]
      change ENNReal.ofReal 1 ≤ edist (γ 0).1 (γ t).1
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0_eq : (γ 0).1 0 = 0 := congr_arg (fun z : E4 ↦ z.1 0) γ.source
      calc (1 : ℝ) = |(γ t).1 0| := hxt_abs.symm
        _ = |((γ 0).1 - (γ t).1) 0| := by rw [PiLp.sub_apply, h0_eq, zero_sub, abs_neg]
        _ ≤ ‖(γ 0).1 - (γ t).1‖ := PiLp.norm_apply_le ((γ 0).1 - (γ t).1) (0 : Fin 2)
    have ht1 : (1 : ENNReal) ≤ edist (γ t) (γ 1) := by
      rw [← ENNReal.ofReal_one]
      change ENNReal.ofReal 1 ≤ edist (γ t).1 (γ 1).1
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1_eq : (γ 1).1 0 = 0 := congr_arg (fun z : E4 ↦ z.1 0) γ.target
      calc (1 : ℝ) = |(γ t).1 0| := hxt_abs.symm
        _ = |((γ t).1 - (γ 1).1) 0| := by rw [PiLp.sub_apply, h1_eq, sub_zero]
        _ ≤ ‖(γ t).1 - (γ 1).1‖ := PiLp.norm_apply_le ((γ t).1 - (γ 1).1) (0 : Fin 2)
    have hvar_ge : edist (γ 0) (γ t) + edist (γ t) (γ 1) ≤ eVariationOn γ Set.univ := by
      have hsplit := eVariationOn.Icc_add_Icc γ (s := Set.univ)
        (unitInterval.nonneg' (t := t)) (unitInterval.le_one' (t := t)) (Set.mem_univ t)
      simp only [Set.univ_inter] at hsplit
      have hle1 : edist (γ 0) (γ t) ≤ eVariationOn γ (Set.Icc 0 t) :=
        eVariationOn.edist_le γ ⟨le_rfl, unitInterval.nonneg'⟩ ⟨unitInterval.nonneg', le_rfl⟩
      have hle2 : edist (γ t) (γ 1) ≤ eVariationOn γ (Set.Icc t 1) :=
        eVariationOn.edist_le γ ⟨le_rfl, unitInterval.le_one'⟩ ⟨unitInterval.le_one', le_rfl⟩
      have huniv : Set.Icc (0 : unitInterval) 1 = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ ⟨unitInterval.nonneg', unitInterval.le_one'⟩
      rw [huniv] at hsplit
      exact (add_le_add hle1 hle2).trans_eq hsplit
    calc (2 : ENNReal) = 1 + 1 := by norm_num
      _ ≤ edist (γ 0) (γ t) + edist (γ t) (γ 1) := add_le_add h0t ht1
      _ ≤ eVariationOn γ Set.univ := hvar_ge
  have hlt_top : TauCeti.intrinsicEDist (⟨!₂[0, (1 / 4 : ℝ)], hp⟩ : E4)
      ⟨!₂[0, (-1 / 4 : ℝ)], hq⟩ ≠ ⊤ := by
    let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ planeToComplex.symm ⟨Real.sin (Real.pi * t), (1 / 4 : ℝ) * Real.cos (Real.pi * t)⟩
    have hg_mem : ∀ t : ℝ, g t ∈ E4 := by
      intro t
      change Real.sin (Real.pi * t) ^ 2 + (4 * ((1 / 4 : ℝ) * Real.cos (Real.pi * t))) ^ 2 = 1
      calc Real.sin (Real.pi * t) ^ 2 + (4 * ((1 / 4 : ℝ) * Real.cos (Real.pi * t))) ^ 2
        _ = Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 := by ring
        _ = 1 := Real.sin_sq_add_cos_sq _
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (planeToComplex.symm ⟨Real.pi * Real.cos (Real.pi * t),
          -(1 / 4 : ℝ) * Real.pi * Real.sin (Real.pi * t)⟩) t := by
      intro t
      have h0 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
          (Real.pi * Real.cos (Real.pi * t)) t := by
        have h1 := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        have hfun : (Real.sin ∘ fun s : ℝ ↦ Real.pi * s) = fun s : ℝ ↦ Real.sin (Real.pi * s) := rfl
        rw [hfun] at h1
        exact h1.congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.cos (Real.pi * s))
          (-(1 / 4 : ℝ) * Real.pi * Real.sin (Real.pi * t)) t := by
        have h2 := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul Real.pi)).const_mul (1 / 4 : ℝ)
        have hfun : (fun y : ℝ ↦ (1 / 4 : ℝ) * (Real.cos ∘ HMul.hMul Real.pi) y) =
            fun s : ℝ ↦ (1 / 4 : ℝ) * Real.cos (Real.pi * s) := rfl
        rw [hfun] at h2
        exact h2.congr_deriv (by ring)
      exact planeToComplex.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complex_mk h0 h1)
    have hg_lip : LipschitzWith (Real.toNNReal Real.pi) g := by
      refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ ?_
      rw [(hg_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal _ Real.pi_nonneg, planeToComplex.symm.norm_map]
      have hsq : ‖(⟨Real.pi * Real.cos (Real.pi * t),
          -(1 / 4 : ℝ) * Real.pi * Real.sin (Real.pi * t)⟩ : ℂ)‖ ^ 2 ≤ Real.pi ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t),
          sq_nonneg (Real.pi * Real.sin (Real.pi * t))]
      exact le_of_sq_le_sq hsq Real.pi_nonneg
    let γ : Path (⟨!₂[0, (1 / 4 : ℝ)], hp⟩ : E4) ⟨!₂[0, (-1 / 4 : ℝ)], hq⟩ :=
      { toFun := fun t ↦ ⟨g t, hg_mem t⟩
        continuous_toFun := (hg_lip.continuous.comp continuous_subtype_val).subtype_mk _
        source' := by
          ext i; fin_cases i
          · change Real.sin (Real.pi * 0) = 0; simp
          · change (1 / 4 : ℝ) * Real.cos (Real.pi * 0) = 1 / 4; simp
        target' := by
          ext i; fin_cases i
          · change Real.sin (Real.pi * 1) = 0; simp
          · change (1 / 4 : ℝ) * Real.cos (Real.pi * 1) = -1 / 4; simp; norm_num }
    have hγ_lip : LipschitzWith (Real.toNNReal Real.pi) γ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro t₁ t₂
      exact hg_lip.dist_le_mul t₁ t₂
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((Path.intrinsicEDist_le_eVariationOn γ).trans hγ_lip.eVariationOn_unitInterval_le)
  have htoReal : (2 : ℝ) ≤ (TauCeti.intrinsicEDist (⟨!₂[0, (1 / 4 : ℝ)], hp⟩ : E4)
      ⟨!₂[0, (-1 / 4 : ℝ)], hq⟩).toReal := by
    simpa using ENNReal.toReal_mono hlt_top hge_two
  rw [hnorm_pq]
  linarith

end PlanarWitnesses

end Manifold
