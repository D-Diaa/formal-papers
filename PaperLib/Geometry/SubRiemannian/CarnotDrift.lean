module

public import PaperLib.Analysis.HomogeneousGroup.Calculus
public import PaperLib.Geometry.SubRiemannian.CarnotHom
public import PaperLib.MeasureTheory.Geometric.CurveFragment
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Coordinate Lipschitz Regularity, Pansu-to-ODE Bridge, and Fragment Endpoint Drift

This module proves quantitative endpoint drift along Pansu-differentiable Lipschitz curve fragments
in stratified Carnot groups (`CarnotGroup`):

1. **Local coordinate Lipschitz regularity**: `CarnotGroup.exists_lipschitzOnWith_coords_closedBall`
   showing that canonical global coordinates `HomogeneousGroup.coords` are locally Lipschitz on
   bounded Carnot balls because every dilation weight satisfies `1 ≤ d_i`.
2. **Left-translation differential and Pansu-to-ODE bridge**: `CarnotGroup.leftTransDiff`,
   `CarnotGroup.contDiff_leftTransDiff`, `CarnotGroup.hasDerivAt_coords_mul_horizontalEmbed`, and
   `HasCurvePansuDerivWithinAt.hasDerivWithinAt_coords`.
3. **Fragment Endpoint Drift Lemma**: `CarnotGroup.endpointDrift_bound` proving the quantitative
   `σ ^ (1 / step G) * |ρ|` drift bound via coordinate McShane extension, Rademacher a.e.
   differentiability, the Fundamental Theorem of Calculus, Grönwall's inequality, and the
   Ball–Box `1 / step G`-Hölder comparison.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace CarnotGroup

section EndpointDrift

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private theorem curvePansuDerivWithin_eq_choose {γ : ℝ → G} {dom : Set ℝ} {t₀ : ℝ}
    (h : CurvePansuDifferentiableWithinAt γ dom t₀) :
    curvePansuDerivWithin γ dom t₀ = Classical.choose h :=
  dite_eq_left h

private theorem curvePansuDerivWithin_of_not_diff {γ : ℝ → G} {dom : Set ℝ} {t₀ : ℝ}
    (h : ¬ CurvePansuDifferentiableWithinAt γ dom t₀) :
    curvePansuDerivWithin γ dom t₀ = 0 :=
  dite_eq_right h

private theorem hasCurvePansuDerivWithinAt_curvePansuDerivWithin {γ : ℝ → G} {dom : Set ℝ} {t₀ : ℝ}
    (h : CurvePansuDifferentiableWithinAt γ dom t₀) :
    HasCurvePansuDerivWithinAt γ (curvePansuDerivWithin γ dom t₀) dom t₀ := by
  rw [curvePansuDerivWithin_eq_choose h]; exact Classical.choose_spec h

/-- **Local Euclidean Lipschitz regularity of `coords` on bounded Carnot balls**. -/
theorem exists_lipschitzOnWith_coords_closedBall (R : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K (HomogeneousGroup.coords (G := G)) (closedBall 1 R) := by
  let R' : ℝ := max R 1
  obtain ⟨K_s, hK_s⟩ := ((isCompact_sphere (1 : G) 1).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let K_u : ℝ := max K_s 1
  have hKu_pos : 0 < K_u := lt_of_lt_of_le zero_lt_one (le_max_right K_s 1)
  have hnorm_u : ∀ u : G, homNorm u ≤ 1 → ‖HomogeneousGroup.coords u‖ ≤ K_u * homNorm u := by
    intro u hu1
    by_cases hu0 : u = 1
    · simp [hu0]
    · have hnu : 0 < homNorm u := homNorm_pos_iff.mpr hu0
      let u₀ : G := HomogeneousGroup.dilation (homNorm u)⁻¹ u
      have hu₀_S : u₀ ∈ sphere (1 : G) 1 := by
        rw [mem_sphere, dist_one_right, homNorm_dilation (inv_pos.mpr hnu).le,
          inv_mul_cancel₀ hnu.ne']
      have hcu₀ : ‖HomogeneousGroup.coords u₀‖ ≤ K_u := by
        have hm := hK_s ⟨u₀, hu₀_S, rfl⟩
        rw [mem_closedBall, dist_zero_right] at hm; exact hm.trans (le_max_left K_s 1)
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hKu_pos.le hnu.le)]; intro i
      obtain ⟨k, hk1, _, hwi⟩ := weights_mem_Icc (G := G) i
      have hpow : homNorm u ^ HomogeneousGroup.weights (G := G) i ≤ homNorm u := by
        rw [hwi, Real.rpow_natCast]; exact pow_le_of_le_one hnu.le hu1 (by omega)
      calc ‖HomogeneousGroup.coords u i‖
        _ = ‖HomogeneousGroup.coords (HomogeneousGroup.dilation (homNorm u) u₀) i‖ := by
            rw [HomogeneousGroup.dilation_dilation_inv hnu u]
        _ = homNorm u ^ HomogeneousGroup.weights (G := G) i * ‖HomogeneousGroup.coords u₀ i‖ := by
            rw [HomogeneousGroup.coords_dilation, norm_mul,
              Real.norm_of_nonneg (Real.rpow_nonneg hnu.le _)]
        _ ≤ K_u * homNorm u := by
            rw [mul_comm K_u]
            exact mul_le_mul hpow ((norm_le_pi_norm _ i).trans hcu₀) (norm_nonneg _) hnu.le
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (1 : G) R').image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M : ℝ := max (max M₀ K_u) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  obtain ⟨L_mul, hL_mul⟩ := (HomogeneousGroup.contDiff_mulCoords (G := G)).contDiffOn
    |>.exists_lipschitzOnWith (by simp)
    ((convex_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M).prod
      (convex_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M))
    ((isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M).prod
      (isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M))
  let K_real : ℝ := max ((L_mul : ℝ) * K_u + 1) (2 * M)
  have hK_pos : 0 < K_real := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let K : ℝ≥0 := ⟨K_real, hK_pos.le⟩
  refine ⟨K, by exact_mod_cast hK_pos, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx' : x ∈ closedBall (1 : G) R' := closedBall_subset_closedBall (le_max_left R 1) hx
  have hy' : y ∈ closedBall (1 : G) R' := closedBall_subset_closedBall (le_max_left R 1) hy
  have hcx_M : HomogeneousGroup.coords x ∈ closedBall 0 M :=
    closedBall_subset_closedBall ((le_max_left M₀ K_u).trans (le_max_left _ 1)) (hM₀ ⟨x, hx', rfl⟩)
  have hcy_M : HomogeneousGroup.coords y ∈ closedBall 0 M :=
    closedBall_subset_closedBall ((le_max_left M₀ K_u).trans (le_max_left _ 1)) (hM₀ ⟨y, hy', rfl⟩)
  by_cases hd1 : dist x y ≤ 1
  · let u : G := x⁻¹ * y
    have hnu_eq : homNorm u = dist x y := by dsimp [u]; rw [← dist_eq_homNorm, dist_comm]
    have hnu : homNorm u ≤ 1 := hnu_eq.trans_le hd1
    have hcu_le : ‖HomogeneousGroup.coords u‖ ≤ K_u * dist x y := hnu_eq ▸ hnorm_u u hnu
    have hcu_M : HomogeneousGroup.coords u ∈ closedBall 0 M := by
      rw [mem_closedBall, dist_zero_right]
      exact (hnorm_u u hnu).trans
        (by nlinarith [(le_max_right M₀ K_u).trans (le_max_left (max M₀ K_u) 1)])
    have hmul := hL_mul.dist_le_mul (x := (HomogeneousGroup.coords x, HomogeneousGroup.coords u))
      ⟨hcx_M, hcu_M⟩ (y := (HomogeneousGroup.coords x, 0)) ⟨hcx_M, mem_closedBall_self hM_pos.le⟩
    have hy_eq : HomogeneousGroup.mulCoords (HomogeneousGroup.coords x)
        (HomogeneousGroup.coords u) = HomogeneousGroup.coords y := by
      rw [HomogeneousGroup.mulCoords_coords, mul_inv_cancel_left]
    rw [hy_eq, HomogeneousGroup.mulCoords_zero_right, Prod.dist_eq] at hmul
    simp only [dist_self, dist_zero_right, max_eq_right (norm_nonneg _),
      dist_comm (HomogeneousGroup.coords y)] at hmul
    calc dist (HomogeneousGroup.coords x) (HomogeneousGroup.coords y)
      _ ≤ (L_mul : ℝ) * (K_u * dist x y) :=
          hmul.trans (mul_le_mul_of_nonneg_left hcu_le L_mul.coe_nonneg)
      _ ≤ ((L_mul : ℝ) * K_u + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · push Not at hd1
    calc dist (HomogeneousGroup.coords x) (HomogeneousGroup.coords y)
      _ ≤ dist (HomogeneousGroup.coords x) 0 + dist 0 (HomogeneousGroup.coords y) :=
          dist_triangle _ 0 _
      _ ≤ M + M := add_le_add (mem_closedBall.mp hcx_M)
          (by rw [dist_comm]; exact mem_closedBall.mp hcy_M)
      _ ≤ (2 * M) * dist x y := by nlinarith
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- **Left-translation differential on horizontal vectors** at coordinate point `u`. -/
noncomputable def leftTransDiff (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ) :=
  fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (horDim G)) ↦
    HomogeneousGroup.mulCoords (G := G) u (HomogeneousGroup.coords (horizontalEmbed v))) 0

/-- Definitional unfolding of `CarnotGroup.leftTransDiff`. -/
theorem leftTransDiff_def (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    leftTransDiff (G := G) u =
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (horDim G)) ↦
        HomogeneousGroup.mulCoords (G := G) u (HomogeneousGroup.coords (horizontalEmbed v))) 0 :=
  rfl

/-- Smoothness of `u ↦ leftTransDiff u`. -/
theorem contDiff_leftTransDiff :
    ContDiff ℝ ⊤ (leftTransDiff (G := G)) := by
  rw [contDiff_clm_apply_iff]; intro v
  let H : ((Fin (HomogeneousGroup.dim G) → ℝ) × EuclideanSpace ℝ (Fin (horDim G))) →
      (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun p ↦ HomogeneousGroup.mulCoords (G := G) p.1 (HomogeneousGroup.coords (horizontalEmbed p.2))
  have hH : ContDiff ℝ ⊤ H :=
    HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_fst.prodMk (contDiff_coords_horizontalEmbed.comp contDiff_snd))
  have heq : (fun u ↦ leftTransDiff (G := G) u v) = fun u ↦ fderiv ℝ H (u, 0) (0, v) := by
    ext u i
    have hf := (((hH.differentiable (by simp)) (u, 0)).hasFDerivAt.comp
      (0 : EuclideanSpace ℝ (Fin (horDim G))) (hasFDerivAt_prodMk_right u 0)).fderiv
    have hfun : (H ∘ Prod.mk u) = fun w ↦
        HomogeneousGroup.mulCoords (G := G) u (HomogeneousGroup.coords (horizontalEmbed w)) := rfl
    rw [hfun] at hf; exact congrFun (DFunLike.congr_fun hf v) i
  rw [heq]
  exact (hH.contDiff_fderiv_apply (m := ⊤) (by simp)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

/-- Along a horizontal ray `τ ↦ coords (x * horizontalEmbed (τ • v))`, the derivative at `τ = 0`
equals `leftTransDiff (coords x) v`. -/
theorem hasDerivAt_coords_mul_horizontalEmbed (x : G)
    (v : EuclideanSpace ℝ (Fin (horDim G))) :
    HasDerivAt (fun τ : ℝ ↦ HomogeneousGroup.coords (x * horizontalEmbed (τ • v)))
      (leftTransDiff (G := G) (HomogeneousGroup.coords x) v) 0 := by
  let g : EuclideanSpace ℝ (Fin (horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (HomogeneousGroup.coords x)
      (HomogeneousGroup.coords (horizontalEmbed w))
  have hg_smooth : ContDiff ℝ ⊤ g :=
    HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_const.prodMk contDiff_coords_horizontalEmbed)
  have hg_zero : HasFDerivAt g (leftTransDiff (HomogeneousGroup.coords x)) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact (hg_smooth.differentiable (by simp) 0).hasFDerivAt
  have hray : HasDerivAt (fun τ : ℝ ↦ τ • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  exact (hg_zero.comp_hasDerivAt (0 : ℝ) hray).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by
      dsimp [g, Function.comp_apply]; rw [HomogeneousGroup.mulCoords_coords])

/-- **Pansu-to-coordinate-ODE derivative identity**. -/
theorem _root_.HasCurvePansuDerivWithinAt.hasDerivWithinAt_coords
    {γ : ℝ → G} {v : EuclideanSpace ℝ (Fin (horDim G))} {dom : Set ℝ} {t₀ : ℝ}
    (hγ : HasCurvePansuDerivWithinAt γ v dom t₀) :
    HasDerivWithinAt (HomogeneousGroup.coords ∘ γ)
      (leftTransDiff (G := G) (HomogeneousGroup.coords (γ t₀)) v) dom t₀ := by
  let R : ℝ := homNorm (γ t₀) + ‖v‖ + 2
  obtain ⟨K_c, _, hLip_c⟩ := exists_lipschitzOnWith_coords_closedBall (G := G) R
  let ray : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun t ↦ HomogeneousGroup.coords (γ t₀ * horizontalEmbed ((t - t₀) • v))
  have hray_deriv : HasDerivWithinAt ray
      (leftTransDiff (HomogeneousGroup.coords (γ t₀)) v) dom t₀ := by
    have h0 := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_coords_mul_horizontalEmbed (γ t₀) v)
    have hcont : Continuous (fun t : ℝ ↦ t - t₀) := continuous_id.sub (continuous_const (y := t₀))
    have htend0 : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa only [sub_self] using hcont.tendsto t₀
    have hshift_tend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[≠] t₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (htend0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_ne_zero.mpr ht)
    exact (hasDerivAt_iff_tendsto_slope.mpr ((h0.comp hshift_tend).congr fun t ↦ by
      simp [Function.comp_apply, slope_def_module, ray])).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hray_deriv ⊢
  have hdiff_zero : Tendsto (fun t ↦ slope (HomogeneousGroup.coords ∘ γ) t₀ t - slope ray t₀ t)
      (𝓝[dom \ {t₀}] t₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_pansu := (hasCurvePansuDerivWithinAt_def γ v dom t₀).mp hγ
    have hev_close : ∀ᶠ t in 𝓝[dom \ {t₀}] t₀, |t - t₀| < 1 := by
      have hc : Continuous (fun t : ℝ ↦ |t - t₀|) :=
        continuous_abs.comp (continuous_id.sub (continuous_const (y := t₀)))
      have htend : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝 t₀) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using hc.tendsto t₀
      exact (htend.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
    have hev_pansu1 := h_pansu.eventually (Iio_mem_nhds zero_lt_one)
    have hrhs_zero : Tendsto
        (fun x ↦ (K_c : ℝ) * (dist ((γ t₀)⁻¹ * γ x) (horizontalEmbed ((x - t₀) • v)) / |x - t₀|))
        (𝓝[dom \ {t₀}] t₀) (𝓝 0) := by simpa using h_pansu.const_mul (K_c : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs_zero
    filter_upwards [self_mem_nhdsWithin, hev_close, hev_pansu1] with t ⟨_, ht_ne⟩ ht1 hp1
    have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
    have hray_t₀ : ray t₀ = HomogeneousGroup.coords (γ t₀) := by simp [ray]
    have hsl : slope (HomogeneousGroup.coords ∘ γ) t₀ t - slope ray t₀ t =
        (t - t₀)⁻¹ • (HomogeneousGroup.coords (γ t) - ray t) := by
      rw [slope_def_module, slope_def_module, Function.comp_apply, Function.comp_apply, hray_t₀,
        ← smul_sub]; congr 1; abel
    have hray_le : homNorm (γ t₀ * horizontalEmbed ((t - t₀) • v)) ≤ homNorm (γ t₀) + ‖v‖ := by
      calc homNorm (γ t₀ * horizontalEmbed ((t - t₀) • v))
        _ ≤ homNorm (γ t₀) + |t - t₀| * ‖v‖ := by
            refine (homNorm_mul_le _ _).trans_eq ?_
            rw [homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs]
        _ ≤ homNorm (γ t₀) + ‖v‖ := by nlinarith [norm_nonneg v]
    have hray_ball : γ t₀ * horizontalEmbed ((t - t₀) • v) ∈ closedBall (1 : G) R := by
      rw [mem_closedBall, dist_one_right]; dsimp [R]; linarith
    have hd_inv : dist (γ t) (γ t₀ * horizontalEmbed ((t - t₀) • v)) =
        dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v)) := by
      rw [← dist_mul_left (γ t₀) ((γ t₀)⁻¹ * γ t), mul_inv_cancel_left]
    have hd_lt1 : dist (γ t) (γ t₀ * horizontalEmbed ((t - t₀) • v)) < 1 := by
      rw [hd_inv]; have := (div_lt_iff₀ hpos).mp hp1; linarith
    have hγt_ball : γ t ∈ closedBall (1 : G) R := by
      rw [mem_closedBall]
      calc dist (γ t) 1
        _ ≤ dist (γ t) (γ t₀ * horizontalEmbed ((t - t₀) • v)) +
              dist (γ t₀ * horizontalEmbed ((t - t₀) • v)) 1 := dist_triangle _ _ _
        _ ≤ R := by rw [dist_one_right]; dsimp [R]; linarith
    have hlip_app := hLip_c.dist_le_mul (γ t) hγt_ball
      (γ t₀ * horizontalEmbed ((t - t₀) • v)) hray_ball
    rw [hd_inv] at hlip_app
    rw [hsl, norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm]
    calc |t - t₀|⁻¹ * dist (HomogeneousGroup.coords (γ t)) (ray t)
      _ ≤ |t - t₀|⁻¹ * ((K_c : ℝ) * dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v))) :=
          mul_le_mul_of_nonneg_left hlip_app (inv_nonneg.mpr hpos.le)
      _ = (K_c : ℝ) * (dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v)) / |t - t₀|) := by
          ring
  simpa using hdiff_zero.add hray_deriv

/-- Norm bound `‖curvePansuDerivWithin γ dom t₀‖ ≤ L` at any accumulation point `t₀` of `dom`. -/
theorem norm_curvePansuDerivWithin_le_of_lipschitzOnWith
    {γ : ℝ → G} {L : ℝ≥0} {dom : Set ℝ} {t₀ : ℝ}
    (hLip : LipschitzOnWith L γ dom) (ht₀ : t₀ ∈ dom) (hacc : AccPt t₀ (𝓟 dom)) :
    ‖curvePansuDerivWithin γ dom t₀‖ ≤ L := by
  by_cases hdiff : CurvePansuDifferentiableWithinAt γ dom t₀
  · have hv := hasCurvePansuDerivWithinAt_curvePansuDerivWithin hdiff
    have hnb : (𝓝[dom \ {t₀}] t₀).NeBot := by rwa [accPt_principal_iff_clusterPt] at hacc
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hv.hasDerivWithinAt_piOne
    refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with t ⟨ht, hne⟩
    have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [Function.comp_apply, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |t - t₀|⁻¹ * ‖piOne (γ t) - piOne (γ t₀)‖
      _ ≤ |t - t₀|⁻¹ * dist (γ t) (γ t₀) :=
          mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using lipschitzWith_piOne.dist_le_mul (γ t) (γ t₀))
            (inv_nonneg.mpr hpos.le)
      _ ≤ |t - t₀|⁻¹ * ((L : ℝ) * |t - t₀|) :=
          mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using hLip.dist_le_mul t ht t₀ ht₀)
            (inv_nonneg.mpr hpos.le)
      _ = L := by field_simp [hpos.ne']
  · simp [curvePansuDerivWithin_of_not_diff hdiff]

private theorem curvePansuDerivWithin_mem_albertiCone
    {γ : ℝ → G} {C : Set ℝ} {e : EuclideanSpace ℝ (Fin (horDim G))} {σ s : ℝ}
    (hcone : ∀ t' ∈ C, ∀ t ∈ C, t' < t → piOne (γ t) - piOne (γ t') ∈ albertiCone e σ)
    (hsC : s ∈ C) (hacc : AccPt s (𝓟 C))
    (hdiff : CurvePansuDifferentiableWithinAt γ C s) :
    curvePansuDerivWithin γ C s ∈ albertiCone e σ := by
  have hv := hasCurvePansuDerivWithinAt_curvePansuDerivWithin hdiff
  have hnb : (𝓝[C \ {s}] s).NeBot := by rwa [accPt_principal_iff_clusterPt] at hacc
  refine (MeasureTheory.isClosed_albertiCone e σ).mem_of_tendsto
    (hasDerivWithinAt_iff_tendsto_slope.mp hv.hasDerivWithinAt_piOne) ?_
  filter_upwards [self_mem_nhdsWithin] with t ⟨htC, hne⟩
  rw [slope_def_module, Function.comp_apply, Function.comp_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := hcone t htC s hsC hlt
    have hpos : 0 < (s - t)⁻¹ := inv_pos.mpr (sub_pos.mpr hlt)
    have heq : (t - s)⁻¹ • (piOne (γ t) - piOne (γ s)) =
        (s - t)⁻¹ • (piOne (γ s) - piOne (γ t)) := by
      rw [show (t - s)⁻¹ = -(s - t)⁻¹ by rw [← neg_sub s t, inv_neg], neg_smul, ← smul_neg, neg_sub]
    rw [heq, MeasureTheory.mem_albertiCone_iff]; rw [MeasureTheory.mem_albertiCone_iff] at hc
    rw [norm_smul, Real.norm_of_nonneg hpos.le, real_inner_smul_left]; nlinarith
  · have hc := hcone s hsC t htC hgt
    have hpos : 0 < (t - s)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
    rw [MeasureTheory.mem_albertiCone_iff] at hc ⊢
    rw [norm_smul, Real.norm_of_nonneg hpos.le, real_inner_smul_left]; nlinarith

private theorem norm_sub_norm_smul_le_of_mem_albertiCone {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e v : V} {σ : ℝ} (he : ‖e‖ = 1) (hσ0 : 0 ≤ σ) (hv : v ∈ albertiCone e σ) :
    ‖v - ‖v‖ • e‖ ≤ 2 * σ * ‖v‖ := by
  rw [MeasureTheory.mem_albertiCone_iff] at hv
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg v), he, mul_one,
    real_inner_smul_right]
  nlinarith [norm_nonneg v, sq_nonneg σ]

private theorem accPt_of_tendsto_measure_inter_div {A : Set ℝ} {u : ℝ}
    (hd : Tendsto (fun r ↦ volume (A ∩ closedBall u r) / volume (closedBall u r)) (𝓝[>] 0) (𝓝 1)) :
    AccPt u (𝓟 A) := by
  rw [accPt_principal_iff_clusterPt, clusterPt_iff_nonempty]
  intro U hU V hV; rw [mem_principal] at hV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hev := hd.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev
  let r := min (δ / 2) (δ₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hδ₂_pos)
  have hr_gt := hδ₂ (y := r)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)) hr_pos
  have hmeas_pos : 0 < volume (A ∩ closedBall u r) := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, ENNReal.zero_div] at hr_gt; exact not_lt_zero hr_gt
  have hdiff_pos : 0 < volume ((A ∩ closedBall u r) \ {u}) := by
    rw [measure_sdiff_null (measure_singleton u)]; exact hmeas_pos
  obtain ⟨y, ⟨⟨hyA, hyB⟩, hy_ne⟩⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  exact ⟨y, hδ_sub (mem_ball.mpr ((mem_closedBall.mp hyB).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)))), hV ⟨hyA, hy_ne⟩⟩

private theorem gronwallBound_zero_left {B A : ℝ} (hB : 0 < B) :
    gronwallBound 0 B A 1 = A / B * (Real.exp B - 1) := by
  rw [gronwallBound_of_K_ne_0 hB.ne']; simp

private theorem lipschitzWith_clamp {K : ℝ≥0} {a b : ℝ} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith K (fun s ↦ max a (min b (f s))) := by
  have ha : LipschitzWith 1 (fun x : ℝ ↦ max x a) := LipschitzWith.id.max_const a
  have hb : LipschitzWith 1 (fun x : ℝ ↦ min x b) := LipschitzWith.id.min_const b
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := ha.dist_le_mul (min (f x) b) (min (f y) b)
    have h2 := hb.dist_le_mul (f x) (f y)
    simp only [NNReal.coe_one, one_mul, max_comm _ a, min_comm _ b] at h1 h2
    exact (h1.trans h2).trans (hf.dist_le_mul x y)

/-- Clamped coordinate Lipschitz extension of a `K_curve`-Lipschitz map on `C_bar ⊆ [0, 1]`. -/
private theorem exists_clamped_extension {m : ℕ} {C_bar : Set ℝ} {f₀ : ℝ → (Fin m → ℝ)}
    {K_curve : ℝ≥0} (hC_sub : C_bar ⊆ Icc (0 : ℝ) 1) (h0 : (0 : ℝ) ∈ C_bar) (hf0 : f₀ 0 = 0)
    (hf_lip : LipschitzOnWith K_curve f₀ C_bar) :
    ∃ Φ : ℝ → (Fin m → ℝ),
      EqOn f₀ Φ C_bar ∧ LipschitzWith K_curve Φ ∧ ∀ s i, |Φ s i| ≤ K_curve := by
  have h_ext : ∀ i : Fin m, ∃ Φi : ℝ → ℝ, LipschitzWith K_curve Φi ∧
      EqOn (fun s ↦ f₀ s i) Φi C_bar := fun i ↦ by
    refine (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_).extend_real
    have hi : |f₀ x i - f₀ y i| ≤ ‖f₀ x - f₀ y‖ := norm_le_pi_norm (f₀ x - f₀ y) i
    rw [← Real.dist_eq, ← dist_eq_norm] at hi
    exact hi.trans (hf_lip.dist_le_mul x hx y hy)
  choose Φ_coord hΦ_lip hΦ_eq using h_ext
  let Φ : ℝ → (Fin m → ℝ) := fun s i ↦ max (-(K_curve : ℝ)) (min (K_curve : ℝ) (Φ_coord i s))
  refine ⟨Φ, fun s hs ↦ ?_, LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_, fun s i ↦ ?_⟩
  · ext i
    have hbd : |f₀ s i| ≤ K_curve := by
      have hd := hf_lip.dist_le_mul s hs 0 h0
      have h1 : |f₀ s i - f₀ 0 i| ≤ ‖f₀ s - f₀ 0‖ := norm_le_pi_norm (f₀ s - f₀ 0) i
      rw [← dist_eq_norm] at h1
      have hsIcc := hC_sub hs
      have hs1 : dist s 0 ≤ 1 := by simpa [Real.dist_eq, abs_of_nonneg hsIcc.1] using hsIcc.2
      have h0i : f₀ 0 i = 0 := congrFun hf0 i
      rw [h0i, sub_zero] at h1
      exact h1.trans (hd.trans ((mul_le_mul_of_nonneg_left hs1 K_curve.coe_nonneg).trans_eq
        (mul_one _)))
    rcases abs_le.mp hbd with ⟨hlo, hhi⟩
    dsimp [Φ]; rw [← hΦ_eq i hs, min_eq_right hhi, max_eq_right hlo]
  · rw [dist_pi_le_iff (mul_nonneg K_curve.coe_nonneg dist_nonneg)]
    exact fun i ↦ (lipschitzWith_clamp (hΦ_lip i)).dist_le_mul s₁ s₂
  · dsimp [Φ]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [K_curve.coe_nonneg]) (min_le_left _ _)⟩

/-- Measurable Lipschitz extension of `piOne ∘ γ` agreeing a.e. in derivative with
`curvePansuDerivWithin γ C`. -/
private theorem exists_ae_deriv_piOne_eq {m : ℕ} {C : Set ℝ} {π₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    {L : ℝ≥0} (hC : IsCompact C) (hπ₀_lip : LipschitzOnWith L π₀ C) :
    ∃ π_ext : ℝ → EuclideanSpace ℝ (Fin m),
      (∃ K_π : ℝ≥0, LipschitzWith K_π π_ext) ∧ EqOn π₀ π_ext C ∧
      ∀ᵐ u ∂volume, DifferentiableAt ℝ π_ext u := by
  have h_ext : ∀ j : Fin m, ∃ ψj : ℝ → ℝ,
      LipschitzWith L ψj ∧ EqOn (fun u ↦ (π₀ u).ofLp j) ψj C := fun j ↦ by
    refine (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_).extend_real
    have hj : |(π₀ x).ofLp j - (π₀ y).ofLp j| ≤ ‖π₀ x - π₀ y‖ :=
      PiLp.norm_apply_le (π₀ x - π₀ y) j
    rw [← Real.dist_eq, ← dist_eq_norm] at hj
    exact hj.trans (hπ₀_lip.dist_le_mul x hx y hy)
  choose ψ_hor hψ_lip hψ_eq using h_ext
  let e_hor : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)
  let e_symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (e_hor.symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))
  let π_ext : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ e_symm (fun j ↦ ψ_hor j u)
  have hπ_eq : EqOn π₀ π_ext C := fun u hu ↦ by ext j; exact hψ_eq j hu
  have hπ_lip : LipschitzWith (‖e_symm‖₊ * L) π_ext :=
    e_symm.lipschitzWith.comp (LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)]
      exact fun j ↦ (hψ_lip j).dist_le_mul u₁ u₂)
  have _ := hC
  exact ⟨π_ext, ⟨_, hπ_lip⟩, hπ_eq, hπ_lip.ae_differentiableAt (μ := volume)⟩

/-- Grönwall integration step for Lipschitz `Ψ : ℝ → (Fin m → ℝ)` with `Ψ 0 = 0` and piecewise
a.e. derivative bound on `Ioo 0 1`. -/
private theorem gronwall_lipschitz_unit_interval {m : ℕ} {C_bar : Set ℝ} {Ψ : ℝ → (Fin m → ℝ)}
    {K_Ψ : ℝ≥0} {A_in A_out B_const σ : ℝ} (hC_m : MeasurableSet C_bar)
    (hΨ_0 : Ψ 0 = 0) (hΨ_lip : LipschitzWith K_Ψ Ψ)
    (hAin : 0 ≤ A_in) (hAout : 0 ≤ A_out) (hB : 0 < B_const) (hσ : 0 < σ)
    (hcompl : (volume (Ioc (0 : ℝ) 1 \ C_bar)).toReal ≤ 2 * σ)
    (hderiv : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) 1 →
      ‖deriv Ψ s‖ ≤ C_bar.indicator (fun u ↦ A_in * σ + B_const * ‖Ψ u‖) s +
        C_barᶜ.indicator (fun _ ↦ A_out) s) :
    ‖Ψ 1‖ ≤ ((2 * A_out + A_in + 1) +
        B_const * gronwallBound 0 B_const (2 * A_out + A_in + 1) 1) * σ := by
  let A_const : ℝ := 2 * A_out + A_in + 1
  have hA_pos : 0 < A_const := by positivity
  have hΨ_int_ineq : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Ψ t‖ ≤ A_const * σ + B_const * ∫ s in (0 : ℝ)..t, ‖Ψ s‖ := by
    intro t ht
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hA_pos.le hσ.le)
      (mul_nonneg hB.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)))]
    intro i
    have hΨi_lip : LipschitzWith K_Ψ (fun s ↦ Ψ s i) :=
      LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        have hi : |Ψ s₁ i - Ψ s₂ i| ≤ ‖Ψ s₁ - Ψ s₂‖ := norm_le_pi_norm (Ψ s₁ - Ψ s₂) i
        rw [← Real.dist_eq, ← dist_eq_norm] at hi
        exact hi.trans (hΨ_lip.dist_le_mul s₁ s₂)
    have hΨi_ac : AbsolutelyContinuousOnInterval (fun s ↦ Ψ s i) 0 t :=
      hΨi_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hftc : ∫ s in (0 : ℝ)..t, deriv (fun u ↦ Ψ u i) s = Ψ t i := by
      rw [hΨi_ac.integral_deriv_eq_sub, hΨ_0]; simp
    rw [← hftc, Real.norm_eq_abs]
    let g_maj : ℝ → ℝ := fun s ↦ (A_in * σ + B_const * ‖Ψ s‖) + C_barᶜ.indicator (fun _ ↦ A_out) s
    have hpart1 : IntervalIntegrable (fun s ↦ A_in * σ + B_const * ‖Ψ s‖) volume 0 t :=
      (continuous_const.add (continuous_const.mul hΨ_lip.continuous.norm)).intervalIntegrable 0 t
    have hpart2 : IntervalIntegrable (C_barᶜ.indicator (fun _ ↦ A_out)) volume 0 t :=
      ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hC_m.compl,
       (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hC_m.compl⟩
    have hg_maj_int : IntervalIntegrable g_maj volume 0 t := hpart1.add hpart2
    have hderiv_le : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ‖deriv (fun u ↦ Ψ u i) s‖ ≤ g_maj s := by
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hderiv, hΨ_lip.ae_differentiableAt (μ := volume), hne1]
        with s hbound hΨd hs1 hsIoc
      have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne (hsIoc.2.trans ht.2) hs1⟩
      let proj_i : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hcoord_deriv : deriv (fun u ↦ Ψ u i) s = (deriv Ψ s) i :=
        (proj_i.hasFDerivAt.comp_hasDerivAt s hΨd.hasDerivAt).deriv
      have hg_dom : C_bar.indicator (fun u ↦ A_in * σ + B_const * ‖Ψ u‖) s +
          C_barᶜ.indicator (fun _ ↦ A_out) s ≤ g_maj s := by
        dsimp [g_maj]
        have h1 : C_bar.indicator (fun u ↦ A_in * σ + B_const * ‖Ψ u‖) s ≤
            A_in * σ + B_const * ‖Ψ s‖ := by
          by_cases hsC : s ∈ C_bar
          · simp [hsC]
          · simp only [hsC, not_false_eq_true, indicator_of_notMem]; positivity
        linarith
      rw [hcoord_deriv]
      exact ((norm_le_pi_norm (deriv Ψ s) i).trans (hbound hsIoo)).trans hg_dom
    have hint_le : |∫ s in (0 : ℝ)..t, deriv (fun u ↦ Ψ u i) s| ≤ ∫ s in (0 : ℝ)..t, g_maj s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        integral_mono_ae hΨi_ac.intervalIntegrable_deriv.1.norm hg_maj_int.1
          ((ae_restrict_iff' measurableSet_Ioc).mpr hderiv_le)
    have hsplit : ∫ s in (0 : ℝ)..t, g_maj s =
        (∫ s in (0 : ℝ)..t, (A_in * σ + B_const * ‖Ψ s‖)) +
          ∫ s in (0 : ℝ)..t, C_barᶜ.indicator (fun _ ↦ A_out) s :=
      intervalIntegral.integral_add hpart1 hpart2
    have hterm1 : ∫ s in (0 : ℝ)..t, (A_in * σ + B_const * ‖Ψ s‖) ≤
        A_in * σ + B_const * ∫ s in (0 : ℝ)..t, ‖Ψ s‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hΨ_lip.continuous.norm.intervalIntegrable 0 t).const_mul B_const),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul]
      have : t * (A_in * σ) ≤ 1 * (A_in * σ) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      linarith
    have hterm2 : ∫ s in (0 : ℝ)..t, C_barᶜ.indicator (fun _ ↦ A_out) s ≤ 2 * A_out * σ := by
      rw [intervalIntegral.integral_of_le ht.1, setIntegral_indicator hC_m.compl,
        setIntegral_const, smul_eq_mul, Measure.real]
      have hsub : Ioc (0 : ℝ) t ∩ C_barᶜ ⊆ Ioc (0 : ℝ) 1 \ C_bar := fun s ⟨hs, hnc⟩ ↦
        ⟨⟨hs.1, hs.2.trans ht.2⟩, hnc⟩
      have hvol : (volume (Ioc (0 : ℝ) t ∩ C_barᶜ)).toReal ≤ 2 * σ :=
        (ENNReal.toReal_mono (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono sdiff_subset))
          (measure_mono hsub)).trans hcompl
      have := mul_le_mul_of_nonneg_right hvol hAout
      linarith
    calc |∫ s in (0 : ℝ)..t, deriv (fun u ↦ Ψ u i) s|
      _ ≤ (A_in * σ + B_const * ∫ s in (0 : ℝ)..t, ‖Ψ s‖) + 2 * A_out * σ := by linarith
      _ ≤ A_const * σ + B_const * ∫ s in (0 : ℝ)..t, ‖Ψ s‖ := by dsimp [A_const]; nlinarith
  let G_int : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖Ψ s‖
  have hG_cont : Continuous G_int :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ hΨ_lip.continuous.norm.intervalIntegrable a b) 0
  have hG_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G_int ‖Ψ t‖ (Ici t) t := fun t _ ↦
    (intervalIntegral.integral_hasDerivAt_right (hΨ_lip.continuous.norm.intervalIntegrable 0 t)
      (hΨ_lip.continuous.norm.stronglyMeasurableAtFilter volume (𝓝 t))
      hΨ_lip.continuous.norm.continuousAt).hasDerivWithinAt
  have hG_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G_int t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  have hG0 : ‖G_int 0‖ ≤ (0 : ℝ) := by simp [G_int]
  have hG_ode : ∀ t ∈ Ico (0 : ℝ) 1, ‖‖Ψ t‖‖ ≤ B_const * ‖G_int t‖ + A_const * σ := fun t ht ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (hG_nonneg t (Ico_subset_Icc_self ht))]
    linarith [hΨ_int_ineq t (Ico_subset_Icc_self ht)]
  have hG1 := norm_le_gronwallBound_of_norm_deriv_right_le hG_cont.continuousOn hG_deriv
    hG0 hG_ode 1 (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero, Real.norm_of_nonneg (hG_nonneg 1 (right_mem_Icc.mpr zero_le_one)),
    gronwallBound_zero_left hB] at hG1
  have hG1' : G_int 1 ≤ gronwallBound 0 B_const A_const 1 * σ := by
    rw [gronwallBound_zero_left hB]; linarith [show A_const * σ / B_const * (Real.exp B_const - 1) =
      A_const / B_const * (Real.exp B_const - 1) * σ by ring]
  calc ‖Ψ 1‖ ≤ A_const * σ + B_const * G_int 1 := hΨ_int_ineq 1 (right_mem_Icc.mpr zero_le_one)
    _ ≤ A_const * σ + B_const * (gronwallBound 0 B_const A_const 1 * σ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hG1' hB.le) _
    _ = (A_const + B_const * gronwallBound 0 B_const A_const 1) * σ := by ring

private theorem complement_measure_le {C : Set ℝ} {t₀ ρ σ : ℝ} (hC : IsCompact C) (hρ : 0 < ρ)
    (hd_ρ : (1 - σ) * (2 * ρ) < (volume (ball t₀ ρ ∩ C)).toReal) :
    (volume (Ioc (0 : ℝ) 1 \ ((fun s ↦ t₀ + ρ * s) ⁻¹' C ∩ Icc 0 1))).toReal ≤ 2 * σ := by
  let aff : ℝ → ℝ := fun s ↦ t₀ + ρ * s
  let C_bar : Set ℝ := aff ⁻¹' C ∩ Icc 0 1
  have hball_eq : ball t₀ ρ = Ioo (t₀ - ρ) (t₀ + ρ) := Real.ball_eq_Ioo t₀ ρ
  have hball_vol : volume (ball t₀ ρ) = ENNReal.ofReal (2 * ρ) := by
    rw [hball_eq, Real.volume_Ioo]; ring_nf
  have hsub_compl : aff '' (Ioc (0 : ℝ) 1 \ C_bar) ⊆ ball t₀ ρ \ C ∪ {t₀ + ρ} := by
    rintro y ⟨s, ⟨hsIoc, hsNot⟩, rfl⟩
    by_cases hs1 : s = 1
    · exact Or.inr (by simp [aff, hs1])
    · refine Or.inl ⟨?_, fun hC_in ↦ hsNot ⟨hC_in, Ioc_subset_Icc_self hsIoc⟩⟩
      rw [hball_eq]; refine ⟨by dsimp [aff]; nlinarith [hsIoc.1], ?_⟩
      have hslt : s < 1 := lt_of_le_of_ne hsIoc.2 hs1; dsimp [aff]; nlinarith
  have himg_vol : volume (aff '' (Ioc (0 : ℝ) 1 \ C_bar)) =
      ENNReal.ofReal ρ * volume (Ioc (0 : ℝ) 1 \ C_bar) := by
    have haff_eq : aff '' (Ioc (0 : ℝ) 1 \ C_bar) =
        (fun x ↦ t₀ + x) '' ((ρ : ℝ) • (Ioc (0 : ℝ) 1 \ C_bar)) := by
      ext y; simp only [aff, mem_image, Set.mem_smul_set, smul_eq_mul]; aesop
    rw [haff_eq, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hρ.le]
    simp
  have hball_diff : (volume (ball t₀ ρ \ C)).toReal < 2 * σ * ρ := by
    have hfin : volume (ball t₀ ρ ∩ C) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hball_vol]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_left)
    have hfin_diff : volume (ball t₀ ρ \ C) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hball_vol]; exact ENNReal.ofReal_ne_top)
        (measure_mono sdiff_subset)
    have hsum : volume (ball t₀ ρ ∩ C) + volume (ball t₀ ρ \ C) = volume (ball t₀ ρ) := by
      rw [add_comm, measure_sdiff_add_inter (ball t₀ ρ) hC.isClosed.measurableSet]
    have hto : (volume (ball t₀ ρ ∩ C)).toReal + (volume (ball t₀ ρ \ C)).toReal = 2 * ρ := by
      rw [← ENNReal.toReal_add hfin hfin_diff, hsum, hball_vol,
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hle_enn : ENNReal.ofReal ρ * volume (Ioc (0 : ℝ) 1 \ C_bar) ≤ volume (ball t₀ ρ \ C) := by
    rw [← himg_vol]
    exact (measure_mono hsub_compl).trans ((measure_union_le _ _).trans_eq (by simp))
  have hle_real : ρ * (volume (Ioc (0 : ℝ) 1 \ C_bar)).toReal ≤
      (volume (ball t₀ ρ \ C)).toReal := by
    have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top
      (by rw [hball_vol]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le] at h1
  nlinarith

private theorem ae_norm_deriv_diff_le {m k : ℕ} {C_bar : Set ℝ}
    {Φ H_e : ℝ → (Fin m → ℝ)} {D : (Fin m → ℝ) → (EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin m → ℝ))}
    {v_raw : ℝ → EuclideanSpace ℝ (Fin k)} {e : EuclideanSpace ℝ (Fin k)}
    {spd_meas θ θ_cl : ℝ → ℝ} {K_Φ K_η Θ L : ℝ≥0} {B_coord ϑ σ : ℝ}
    (he : ‖e‖ = 1) (hσ0 : 0 ≤ σ) (hϑ_pos : 0 < ϑ)
    (hD_lip : LipschitzOnWith Θ D (closedBall 0 B_coord))
    (hD_bdd : ∀ u ∈ closedBall (0 : Fin m → ℝ) B_coord, ‖D u‖ ≤ ϑ)
    (hΦ_lip : LipschitzWith K_Φ Φ) (hΦ_B : ∀ s, Φ s ∈ closedBall 0 B_coord)
    (hη_lip : LipschitzWith K_η (H_e ∘ θ_cl))
    (hη_B : ∀ s ∈ Icc (0 : ℝ) 1, (H_e ∘ θ_cl) s ∈ closedBall 0 B_coord)
    (hHe_deriv : ∀ a, HasDerivAt H_e (D (H_e a) e) a)
    (hspd_int : IntervalIntegrable spd_meas volume 0 1)
    (hθ_eq : ∀ t, θ t = ∫ s in (0 : ℝ)..t, spd_meas s)
    (hθ_cl_eq : EqOn θ_cl θ (Icc (0 : ℝ) 1))
    (hspd_ae : C_bar.indicator (fun s ↦ ‖v_raw s‖) =ᵐ[volume] spd_meas)
    (hae_bar : ∀ᵐ s ∂volume, s ∈ C_bar →
      deriv Φ s = D (Φ s) (v_raw s) ∧ v_raw s ∈ albertiCone e σ ∧ ‖v_raw s‖ ≤ (L : ℝ)) :
    ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) 1 →
      ‖deriv (fun t ↦ Φ t - (H_e ∘ θ_cl) t) s‖ ≤
        C_bar.indicator (fun u ↦ (2 * ϑ * (L : ℝ)) * σ +
          ((Θ : ℝ) * (L : ℝ) + 1) * ‖Φ u - (H_e ∘ θ_cl) u‖) s +
        C_barᶜ.indicator (fun _ ↦ ((K_Φ : ℝ) + (K_η : ℝ))) s := by
  let η_cl : ℝ → (Fin m → ℝ) := H_e ∘ θ_cl
  let Ψ : ℝ → (Fin m → ℝ) := fun t ↦ Φ t - η_cl t
  have hΨ_lip : LipschitzWith (K_Φ + K_η) Ψ := hΦ_lip.sub hη_lip
  filter_upwards [hae_bar, hspd_int.ae_hasDerivAt_integral,
    hΦ_lip.ae_differentiableAt (μ := volume), hη_lip.ae_differentiableAt (μ := volume),
    hspd_ae] with s hbar hθd hΦd hηd hsp hsIoo
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hsIoo
  by_cases hsC : s ∈ C_bar
  · simp only [hsC, indicator_of_mem, mem_compl_iff, not_true_eq_false, not_false_eq_true,
      indicator_of_notMem, add_zero]
    obtain ⟨hΦ_eq, hv_cone, hv_le⟩ := hbar hsC
    have hθ_hd0 : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, spd_meas t) (spd_meas s) s :=
      hθd (by rw [uIcc_of_le zero_le_one]; exact hsIcc) 0
        (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
    have hθ_cl_hd : HasDerivAt θ_cl (spd_meas s) s :=
      hθ_hd0.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hsIoo.1 hsIoo.2)
        fun t ht ↦ (hθ_cl_eq (Ioo_subset_Icc_self ht)).trans (hθ_eq t))
    have hη_hd : HasDerivAt η_cl (spd_meas s • D (η_cl s) e) s :=
      (hHe_deriv (θ_cl s)).scomp s hθ_cl_hd
    have hsp_val : spd_meas s = ‖v_raw s‖ := by rw [← hsp]; simp [hsC]
    have hΨ_hd : HasDerivAt Ψ (D (Φ s) (v_raw s) - D (η_cl s) (‖v_raw s‖ • e)) s := by
      have hsub := hΦd.hasDerivAt.sub hη_hd
      rw [hΦ_eq, hsp_val, ← map_smul] at hsub; exact hsub
    change ‖deriv Ψ s‖ ≤ _
    rw [hΨ_hd.deriv]
    have hsplit : D (Φ s) (v_raw s) - D (η_cl s) (‖v_raw s‖ • e) =
        D (Φ s) (v_raw s - ‖v_raw s‖ • e) + (D (Φ s) - D (η_cl s)) (‖v_raw s‖ • e) := by
      ext i; simp only [map_sub, sub_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    have hϑ_le : ‖D (Φ s)‖ ≤ ϑ := hD_bdd (Φ s) (hΦ_B s)
    have hΘ_le : ‖D (Φ s) - D (η_cl s)‖ ≤ (Θ : ℝ) * ‖Ψ s‖ := by
      simpa [dist_eq_norm, Ψ, η_cl] using hD_lip.dist_le_mul (Φ s) (hΦ_B s) (η_cl s) (hη_B s hsIcc)
    have hcone_bd : ‖v_raw s - ‖v_raw s‖ • e‖ ≤ 2 * σ * (L : ℝ) :=
      (norm_sub_norm_smul_le_of_mem_albertiCone he hσ0 hv_cone).trans
        (mul_le_mul_of_nonneg_left hv_le (by positivity))
    have h1 : ‖D (Φ s) (v_raw s - ‖v_raw s‖ • e)‖ ≤ (2 * ϑ * (L : ℝ)) * σ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hϑ_le hcone_bd (norm_nonneg _) hϑ_pos.le).trans_eq (by ring)
    have h2 : ‖(D (Φ s) - D (η_cl s)) (‖v_raw s‖ • e)‖ ≤ ((Θ : ℝ) * (L : ℝ) + 1) * ‖Ψ s‖ := by
      calc ‖(D (Φ s) - D (η_cl s)) (‖v_raw s‖ • e)‖
        _ ≤ ‖D (Φ s) - D (η_cl s)‖ * ‖v_raw s‖ := by
            have hle := ContinuousLinearMap.le_opNorm (D (Φ s) - D (η_cl s)) (‖v_raw s‖ • e)
            rwa [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he, mul_one] at hle
        _ ≤ ((Θ : ℝ) * ‖Ψ s‖) * (L : ℝ) :=
            mul_le_mul hΘ_le hv_le (norm_nonneg _) (mul_nonneg Θ.coe_nonneg (norm_nonneg _))
        _ ≤ ((Θ : ℝ) * (L : ℝ) + 1) * ‖Ψ s‖ := by nlinarith [norm_nonneg (Ψ s)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · simp only [hsC, not_false_eq_true, indicator_of_notMem, mem_compl_iff, indicator_of_mem,
      zero_add]
    change ‖deriv Ψ s‖ ≤ _
    have hlim := hasDerivAt_iff_tendsto_slope.mp (hΦd.sub hηd).hasDerivAt
    refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr ht)
    rw [Function.comp_apply, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
    have hdist := hΨ_lip.dist_le_mul t s
    rw [dist_eq_norm, Real.dist_eq] at hdist
    calc |t - s|⁻¹ * ‖Ψ t - Ψ s‖
      _ ≤ |t - s|⁻¹ * (((K_Φ + K_η : ℝ≥0) : ℝ) * |t - s|) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hpos.le)
      _ = (K_Φ : ℝ) + (K_η : ℝ) := by push_cast; field_simp [hpos.ne']

/-- Positive-step normalized **Endpoint Drift** (`0 < ρ < R`) via McShane extension, FTC,
Grönwall's inequality, and Ball–Box Hölder comparison. -/
private theorem endpointDrift_pos_aux (L : ℝ≥0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (C : Set ℝ), IsCompact C →
      ∀ (γ : ℝ → G), LipschitzOnWith L γ C →
      ∀ (t₀ : ℝ), t₀ ∈ C →
      ∀ (e : EuclideanSpace ℝ (Fin (horDim G))), ‖e‖ = 1 →
      ∀ (σ : ℝ), σ ∈ Ioo (0 : ℝ) 1 →
      ∀ (R : ℝ), 0 < R →
      (∀ r ∈ Ioo 0 R, (1 - σ) * (2 * r) < (volume (ball t₀ r ∩ C)).toReal) →
      (∀ t' ∈ C, ∀ t ∈ C, t' < t → piOne (γ t) - piOne (γ t') ∈ albertiCone e σ) →
      (∀ᵐ τ ∂(volume.restrict C), CurvePansuDifferentiableWithinAt γ C τ) →
      ∀ (ρ : ℝ), 0 < ρ → ρ < R → t₀ + ρ ∈ C →
        dist (γ (t₀ + ρ))
          (γ t₀ * horizontalEmbed
            ((∫ τ in t₀..(t₀ + ρ),
                C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) τ) • e)) ≤
          C₁ * σ ^ (1 / (step G : ℝ)) * ρ := by
  let R_ball : ℝ := (L : ℝ) + 1
  obtain ⟨K_c, _, hLip_c⟩ := exists_lipschitzOnWith_coords_closedBall (G := G) R_ball
  obtain ⟨C_bb, hCbb_pos, hbb⟩ := exists_ballBox_holder_on_closedBall (G := G) R_ball
  let K_curve : ℝ≥0 := K_c * L
  let B_coord : ℝ := ‖HomogeneousGroup.coords (1 : G)‖ + (K_curve : ℝ) + (K_c : ℝ) * R_ball + 1
  have hBc_pos : 0 < B_coord := by positivity
  obtain ⟨ϑ₀, hϑ₀⟩ := (isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ)
    B_coord).bddAbove_image (contDiff_leftTransDiff (G := G) |>.continuous.norm.continuousOn)
  let ϑ : ℝ := max ϑ₀ 1
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le zero_lt_one (le_max_right ϑ₀ 1)
  obtain ⟨Θ, hΘ_lip⟩ := (contDiff_leftTransDiff (G := G)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord)
    (isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord)
  obtain ⟨K_emb, hK_emb⟩ := (contDiff_coords_horizontalEmbed (G := G)).contDiffOn
    |>.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (horDim G))) R_ball)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (horDim G))) R_ball)
  let A_in : ℝ := 2 * ϑ * (L : ℝ)
  let A_out : ℝ := (K_curve : ℝ) + ((K_emb * L : ℝ≥0) : ℝ)
  let B_const : ℝ := (Θ : ℝ) * (L : ℝ) + 1
  have hB_pos : 0 < B_const := by positivity
  let c_gron : ℝ := (2 * A_out + A_in + 1) +
    B_const * gronwallBound 0 B_const (2 * A_out + A_in + 1) 1
  have hc_gron_pos : 0 < c_gron := by
    have hg0 : 0 ≤ gronwallBound 0 B_const (2 * A_out + A_in + 1) 1 := by
      rw [gronwallBound_zero_left hB_pos]
      exact mul_nonneg (div_nonneg (by positivity) hB_pos.le)
        (sub_nonneg.mpr (Real.one_le_exp hB_pos.le))
    dsimp [c_gron]; nlinarith [show (0 : ℝ) < 2 * A_out + A_in + 1 by positivity]
  let C₁ : ℝ := C_bb * c_gron ^ (1 / (step G : ℝ))
  refine ⟨C₁, mul_pos hCbb_pos (Real.rpow_pos_of_pos hc_gron_pos _), ?_⟩
  intro C hC γ hLip t₀ ht₀ e he σ ⟨hσ0, _⟩ R _ hdens hcone hpansu ρ hρ hρR ht₀ρ
  let aff : ℝ → ℝ := fun s ↦ t₀ + ρ * s
  let C_full : Set ℝ := aff ⁻¹' C
  let C_bar : Set ℝ := C_full ∩ Icc 0 1
  have hC_bar_comp : IsCompact C_bar :=
    isCompact_Icc.inter_left (hC.isClosed.preimage (by fun_prop))
  have h0_mem : (0 : ℝ) ∈ C_bar := ⟨by simpa [C_full, aff] using ht₀, left_mem_Icc.mpr zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ C_bar :=
    ⟨by simpa [C_full, aff] using ht₀ρ, right_mem_Icc.mpr zero_le_one⟩
  let γ_bar : ℝ → G := fun s ↦ HomogeneousGroup.dilation ρ⁻¹ ((γ t₀)⁻¹ * γ (aff s))
  have hγ_bar_0 : γ_bar 0 = 1 := by simp [γ_bar, aff]
  have hγ_bar_lip : LipschitzOnWith L γ_bar C_full := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    dsimp [γ_bar]; rw [dist_dilation (inv_pos.mpr hρ).le, dist_mul_left]
    have hd := hLip.dist_le_mul (aff s₁) hs₁ (aff s₂) hs₂
    have haff : dist (aff s₁) (aff s₂) = ρ * dist s₁ s₂ := by
      simp [aff, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hρ]
    rw [haff] at hd
    calc ρ⁻¹ * dist (γ (aff s₁)) (γ (aff s₂))
      _ ≤ ρ⁻¹ * ((L : ℝ) * (ρ * dist s₁ s₂)) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hρ.le)
      _ = (L : ℝ) * dist s₁ s₂ := by field_simp [hρ.ne']
  have hγ_bar_ball : ∀ s ∈ C_bar, γ_bar s ∈ closedBall (1 : G) R_ball := fun s hs ↦ by
    rw [mem_closedBall, ← hγ_bar_0]
    calc dist (γ_bar s) (γ_bar 0)
      _ ≤ (L : ℝ) * dist s 0 := hγ_bar_lip.dist_le_mul s hs.1 0 h0_mem.1
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq, abs_of_nonneg hs.2.1] using hs.2.2) L.coe_nonneg
      _ ≤ R_ball := by dsimp [R_ball]; linarith
  let f₀ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := HomogeneousGroup.coords ∘ γ_bar
  have hf₀_lip : LipschitzOnWith K_curve f₀ C_bar :=
    LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
      calc dist (f₀ s₁) (f₀ s₂)
        _ ≤ (K_c : ℝ) * dist (γ_bar s₁) (γ_bar s₂) :=
            hLip_c.dist_le_mul (γ_bar s₁) (hγ_bar_ball s₁ hs₁) (γ_bar s₂) (hγ_bar_ball s₂ hs₂)
        _ ≤ (K_c : ℝ) * ((L : ℝ) * dist s₁ s₂) :=
            mul_le_mul_of_nonneg_left (hγ_bar_lip.dist_le_mul s₁ hs₁.1 s₂ hs₂.1) K_c.coe_nonneg
        _ = (K_curve : ℝ) * dist s₁ s₂ := by simp [K_curve, mul_assoc]
  obtain ⟨Φ, hΦ_eqOn_raw, hΦ_pi_lip, hΦ_abs⟩ :=
    exists_clamped_extension inter_subset_right h0_mem (by simp [f₀, hγ_bar_0]) hf₀_lip
  have hΦ_eqOn : EqOn f₀ Φ C_bar := hΦ_eqOn_raw
  have hΦ_B : ∀ s, Φ s ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord := fun s ↦ by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBc_pos.le]; intro i
    rw [Real.norm_eq_abs]
    exact (hΦ_abs s i).trans (by
      dsimp [B_coord]; linarith [norm_nonneg (HomogeneousGroup.coords (1 : G)),
        mul_nonneg K_c.coe_nonneg (by positivity : (0 : ℝ) ≤ R_ball)])
  have hderiv_scale : ∀ s, CurvePansuDifferentiableWithinAt γ C (aff s) →
      HasCurvePansuDerivWithinAt γ_bar (curvePansuDerivWithin γ C (aff s)) C_full s := by
    intro s hdiff
    let v := curvePansuDerivWithin γ C (aff s)
    have hv : HasCurvePansuDerivWithinAt γ v C (aff s) :=
      hasCurvePansuDerivWithinAt_curvePansuDerivWithin hdiff
    rw [hasCurvePansuDerivWithinAt_def] at hv ⊢
    have haff_tend : Tendsto aff (𝓝[C_full \ {s}] s) (𝓝[C \ {aff s}] (aff s)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within aff
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto s |>.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ⟨htC, ht_ne⟩
      refine ⟨htC, fun heq ↦ ht_ne ?_⟩
      rw [mem_singleton_iff] at heq ⊢; dsimp [aff] at heq; nlinarith [hρ]
    refine (hv.comp haff_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp [Function.comp_apply, γ_bar, aff]
    have hrel : (HomogeneousGroup.dilation ρ⁻¹ ((γ t₀)⁻¹ * γ (t₀ + ρ * s)))⁻¹ *
        HomogeneousGroup.dilation ρ⁻¹ ((γ t₀)⁻¹ * γ (t₀ + ρ * t)) =
        HomogeneousGroup.dilation ρ⁻¹ ((γ (t₀ + ρ * s))⁻¹ * γ (t₀ + ρ * t)) := by
      rw [← HomogeneousGroup.dilation_inv (inv_pos.mpr hρ),
        ← HomogeneousGroup.dilation_mul (inv_pos.mpr hρ)]; congr 1; group
    have hsm : horizontalEmbed ((t - s) • v) =
        HomogeneousGroup.dilation ρ⁻¹ (horizontalEmbed (((t₀ + ρ * t) - (t₀ + ρ * s)) • v)) := by
      rw [show (t₀ + ρ * t) - (t₀ + ρ * s) = ρ * (t - s) by ring, mul_smul,
        horizontalEmbed_smul hρ.le, HomogeneousGroup.dilation_inv_dilation hρ]
    rw [hrel, hsm, dist_dilation (inv_pos.mpr hρ).le,
      show |(t₀ + ρ * t) - (t₀ + ρ * s)| = ρ * |t - s| by
        rw [show (t₀ + ρ * t) - (t₀ + ρ * s) = ρ * (t - s) by ring, abs_mul, abs_of_pos hρ]]
    field_simp [hρ.ne']
  have hπ₀_lip : LipschitzOnWith L (piOne ∘ γ) C := by
    simpa using lipschitzWith_piOne.comp_lipschitzOnWith hLip
  obtain ⟨π_ext, _, hπ_eq, hπ_diff_ae⟩ := exists_ae_deriv_piOne_eq hC hπ₀_lip
  have hae_C_eq : ∀ᵐ u ∂volume, u ∈ C →
      CurvePansuDifferentiableWithinAt γ C u ∧ AccPt u (𝓟 C) ∧
        curvePansuDerivWithin γ C u = deriv π_ext u ∧
        ‖curvePansuDerivWithin γ C u‖ ≤ (L : ℝ) := by
    have hpansu' : ∀ᵐ u ∂volume, u ∈ C → CurvePansuDifferentiableWithinAt γ C u := by
      rwa [ae_restrict_iff' hC.isClosed.measurableSet] at hpansu
    have hdens_C : ∀ᵐ u ∂volume, u ∈ C →
        Tendsto (fun r ↦ volume (C ∩ closedBall u r) / volume (closedBall u r))
          (𝓝[>] 0) (𝓝 1) := by
      rw [← ae_restrict_iff' hC.isClosed.measurableSet]
      exact Besicovitch.ae_tendsto_measure_inter_div volume C
    filter_upwards [hpansu', hdens_C, hπ_diff_ae] with u hp hd hπ u_mem
    have hacc_u : AccPt u (𝓟 C) := accPt_of_tendsto_measure_inter_div (hd u_mem)
    have hp_u := hp u_mem
    have hv_u := hasCurvePansuDerivWithinAt_curvePansuDerivWithin hp_u
    have hnb : (𝓝[C \ {u}] u).NeBot := by rwa [accPt_principal_iff_clusterPt] at hacc_u
    have hd2 : HasDerivWithinAt (piOne ∘ γ) (deriv π_ext u) C u :=
      hπ.hasDerivAt.hasDerivWithinAt.congr (fun x hx ↦ hπ_eq hx) (hπ_eq u_mem)
    exact ⟨hp_u, hacc_u,
      tendsto_nhds_unique' hnb
        (hasDerivWithinAt_iff_tendsto_slope.mp hv_u.hasDerivWithinAt_piOne)
        (hasDerivWithinAt_iff_tendsto_slope.mp hd2),
      norm_curvePansuDerivWithin_le_of_lipschitzOnWith hLip u_mem hacc_u⟩
  let v_raw : ℝ → EuclideanSpace ℝ (Fin (horDim G)) := fun u ↦ curvePansuDerivWithin γ C (aff u)
  have hqmp_aff : QuasiMeasurePreserving aff volume volume := by
    have heq : aff = (fun x ↦ t₀ + x) ∘ (fun s : ℝ ↦ ρ • s) := by ext s; simp [aff]
    rw [heq]
    exact (measurePreserving_add_left volume t₀).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hρ.ne')
  have hdens_Cbar : ∀ᵐ s ∂volume, s ∈ C_bar →
      Tendsto (fun r ↦ volume (C_bar ∩ closedBall s r) / volume (closedBall s r))
        (𝓝[>] 0) (𝓝 1) := by
    rw [← ae_restrict_iff' hC_bar_comp.isClosed.measurableSet]
    exact Besicovitch.ae_tendsto_measure_inter_div volume C_bar
  have hae_bar : ∀ᵐ s ∂volume, s ∈ C_bar →
      deriv Φ s = leftTransDiff (G := G) (Φ s) (v_raw s) ∧
        v_raw s ∈ albertiCone e σ ∧ v_raw s = deriv π_ext (aff s) ∧ ‖v_raw s‖ ≤ (L : ℝ) := by
    filter_upwards [hqmp_aff.ae hae_C_eq, hΦ_pi_lip.ae_differentiableAt (μ := volume), hdens_Cbar]
      with s hs hΦd hdb hs_bar
    obtain ⟨hp_aff, hacc_C, hv_eq, hv_le⟩ := hs hs_bar.1
    have hacc_bar : AccPt s (𝓟 C_bar) := accPt_of_tendsto_measure_inter_div (hdb hs_bar)
    have hnb_bar : (𝓝[C_bar \ {s}] s).NeBot := by rwa [accPt_principal_iff_clusterPt] at hacc_bar
    have hp_bar : HasCurvePansuDerivWithinAt γ_bar (v_raw s) C_bar s :=
      (hderiv_scale s hp_aff).mono_left
        (nhdsWithin_mono s (sdiff_subset_sdiff_left inter_subset_left))
    have hd_Φ : HasDerivWithinAt f₀ (deriv Φ s) C_bar s :=
      hΦd.hasDerivAt.hasDerivWithinAt.congr (fun x hx ↦ hΦ_eqOn hx) (hΦ_eqOn hs_bar)
    have hderiv_Φ_eq : deriv Φ s = leftTransDiff (G := G) (Φ s) (v_raw s) := by
      rw [← hΦ_eqOn hs_bar]
      exact tendsto_nhds_unique' hnb_bar
        (hasDerivWithinAt_iff_tendsto_slope.mp hd_Φ)
        (hasDerivWithinAt_iff_tendsto_slope.mp hp_bar.hasDerivWithinAt_coords)
    exact ⟨hderiv_Φ_eq,
      curvePansuDerivWithin_mem_albertiCone hcone hs_bar.1 hacc_C hp_aff, hv_eq, hv_le⟩
  let spd : ℝ → ℝ := C_bar.indicator (fun s ↦ ‖v_raw s‖)
  let spd_meas : ℝ → ℝ := C_bar.indicator (fun s ↦ min (L : ℝ) ‖deriv π_ext (aff s)‖)
  have hspd_ae : spd =ᵐ[volume] spd_meas := by
    filter_upwards [hae_bar] with s hs
    by_cases hs_bar : s ∈ C_bar
    · obtain ⟨_, _, hv_eq, hv_le⟩ := hs hs_bar
      simp [spd, spd_meas, hs_bar, ← hv_eq, min_eq_right hv_le]
    · simp [spd, spd_meas, hs_bar]
  have hspd_meas_m : Measurable spd_meas :=
    (measurable_const.min ((measurable_deriv π_ext).comp (by fun_prop)).norm).indicator
      hC_bar_comp.isClosed.measurableSet
  have hspd_bdd : ∀ s, 0 ≤ spd_meas s ∧ spd_meas s ≤ (L : ℝ) := fun s ↦ by
    by_cases hs : s ∈ C_bar
    · simp only [spd_meas, hs, indicator_of_mem]
      exact ⟨le_min L.coe_nonneg (norm_nonneg _), min_le_left _ _⟩
    · simp only [spd_meas, hs, not_false_eq_true, indicator_of_notMem]
      exact ⟨le_rfl, L.coe_nonneg⟩
  have hspd_meas_int : ∀ a b : ℝ, IntervalIntegrable spd_meas volume a b := fun a b ↦
    ⟨Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hspd_meas_m.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hspd_bdd s).1]; exact (hspd_bdd s).2),
     Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hspd_meas_m.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hspd_bdd s).1]; exact (hspd_bdd s).2)⟩
  let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, spd s
  have hθ_eq : ∀ t, θ t = ∫ s in (0 : ℝ)..t, spd_meas s := fun t ↦
    intervalIntegral.integral_congr_ae (hspd_ae.mono fun _ h _ ↦ h)
  have hθ_lip : LipschitzWith L θ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [hθ_eq t₁, hθ_eq t₂, Real.dist_eq,
      ← intervalIntegral.integral_add_adjacent_intervals (hspd_meas_int 0 t₂) (hspd_meas_int t₂ t₁)]
    have hsub : ((∫ s in (0 : ℝ)..t₂, spd_meas s) + ∫ s in t₂..t₁, spd_meas s) -
        ∫ s in (0 : ℝ)..t₂, spd_meas s = ∫ s in t₂..t₁, spd_meas s := by ring
    rw [hsub, ← Real.norm_eq_abs, Real.dist_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      rw [Real.norm_of_nonneg (hspd_bdd s).1]; exact (hspd_bdd s).2
  have hθ_nonneg_le : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t ∧ θ t ≤ (L : ℝ) := fun t ht ↦ by
    rw [hθ_eq t, intervalIntegral.integral_of_le ht.1]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (hspd_bdd s).1, ?_⟩
    have hd := hθ_lip.dist_le_mul t 0
    have hθ0 : θ 0 = 0 := by simp [θ]
    rw [hθ0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg ht.1] at hd
    rw [← intervalIntegral.integral_of_le ht.1, ← hθ_eq t]
    exact (le_abs_self (θ t)).trans (hd.trans (by nlinarith [ht.2, L.coe_nonneg]))
  let H_e : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun a ↦ HomogeneousGroup.coords (horizontalEmbed (a • e))
  have hHe_deriv : ∀ a : ℝ, HasDerivAt H_e (leftTransDiff (G := G) (H_e a) e) a := fun a ↦ by
    have h0 := hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_coords_mul_horizontalEmbed (horizontalEmbed (a • e)) e)
    have hcont : Continuous (fun b : ℝ ↦ b - a) := continuous_id.sub (continuous_const (y := a))
    have htend0 : Tendsto (fun b : ℝ ↦ b - a) (𝓝 a) (𝓝 0) := by
      simpa only [sub_self] using hcont.tendsto a
    have hshift : Tendsto (fun b : ℝ ↦ b - a) (𝓝[≠] a) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (htend0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with b hb; exact sub_ne_zero.mpr hb)
    exact hasDerivAt_iff_tendsto_slope.mpr ((h0.comp hshift).congr fun b ↦ by
      simp only [Function.comp_apply, slope_def_module, zero_smul, horizontalEmbed_zero,
        mul_one, sub_zero, H_e]
      rw [← horizontalEmbed_add_smul, add_sub_cancel])
  let θ_cl : ℝ → ℝ := fun t ↦ max 0 (min (L : ℝ) (θ t))
  have hθ_cl_eq : EqOn θ_cl θ (Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp [θ_cl]; rw [min_eq_right (hθ_nonneg_le t ht).2, max_eq_right (hθ_nonneg_le t ht).1]
  have hθ_cl_lip : LipschitzWith L θ_cl := lipschitzWith_clamp hθ_lip
  have hθ_cl_ball : ∀ t, θ_cl t • e ∈ closedBall (0 : EuclideanSpace ℝ (Fin (horDim G))) R_ball :=
    fun t ↦ by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he, mul_one,
        abs_of_nonneg (le_max_left 0 _)]
      exact (max_le L.coe_nonneg (min_le_left _ _)).trans (by dsimp [R_ball]; linarith)
  let η_cl : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := H_e ∘ θ_cl
  have hη_cl_lip : LipschitzWith (K_emb * L) η_cl :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      calc dist (H_e (θ_cl t₁)) (H_e (θ_cl t₂))
        _ ≤ (K_emb : ℝ) * dist (θ_cl t₁ • e) (θ_cl t₂ • e) :=
            hK_emb.dist_le_mul (θ_cl t₁ • e) (hθ_cl_ball t₁) (θ_cl t₂ • e) (hθ_cl_ball t₂)
        _ = (K_emb : ℝ) * dist (θ_cl t₁) (θ_cl t₂) := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
        _ ≤ (K_emb : ℝ) * ((L : ℝ) * dist t₁ t₂) :=
            mul_le_mul_of_nonneg_left (hθ_cl_lip.dist_le_mul t₁ t₂) K_emb.coe_nonneg
        _ = ((K_emb * L : ℝ≥0) : ℝ) * dist t₁ t₂ := by push_cast; ring
  have hη_B : ∀ t ∈ Icc (0 : ℝ) 1,
      η_cl t ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord := fun t ht ↦ by
    have hball : horizontalEmbed (θ t • e) ∈ closedBall (1 : G) R_ball := by
      rw [mem_closedBall, dist_one_right, homNorm_horizontalEmbed, norm_smul,
        Real.norm_of_nonneg (hθ_nonneg_le t ht).1, he, mul_one]
      have := (hθ_nonneg_le t ht).2; dsimp [R_ball]; linarith
    have hd := hLip_c.dist_le_mul (horizontalEmbed (θ t • e)) hball 1
      (mem_closedBall_self (by dsimp [R_ball]; positivity))
    rw [HomogeneousGroup.coords_one, dist_zero_right, dist_one_right, homNorm_horizontalEmbed,
      norm_smul, Real.norm_of_nonneg (hθ_nonneg_le t ht).1, he, mul_one] at hd
    rw [mem_closedBall, dist_zero_right]; change ‖H_e (θ_cl t)‖ ≤ B_coord; rw [hθ_cl_eq ht]
    calc ‖H_e (θ t)‖ ≤ (K_c : ℝ) * θ t := hd
      _ ≤ (K_c : ℝ) * R_ball := mul_le_mul_of_nonneg_left
          (by have := (hθ_nonneg_le t ht).2; dsimp [R_ball]; linarith) K_c.coe_nonneg
      _ ≤ B_coord := by
          dsimp [B_coord]
          linarith [norm_nonneg (HomogeneousGroup.coords (1 : G)), K_curve.coe_nonneg]
  let Ψ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun t ↦ Φ t - η_cl t
  have hΨ_0 : Ψ 0 = 0 := by
    have hΦ0 : Φ 0 = 0 := by rw [← hΦ_eqOn h0_mem]; simp [f₀, hγ_bar_0]
    have hη0 : η_cl 0 = 0 := by simp [η_cl, H_e, hθ_cl_eq (left_mem_Icc.mpr zero_le_one), θ]
    simp [Ψ, hΦ0, hη0]
  have hΨ_lip : LipschitzWith (K_curve + K_emb * L) Ψ := hΦ_pi_lip.sub hη_cl_lip
  have hcompl_meas : (volume (Ioc (0 : ℝ) 1 \ C_bar)).toReal ≤ 2 * σ :=
    complement_measure_le hC hρ (hdens ρ ⟨hρ, hρR⟩)
  have hderiv_Ψ_ae := ae_norm_deriv_diff_le he hσ0.le hϑ_pos hΘ_lip
    (fun u hu ↦ (hϑ₀ ⟨u, hu, rfl⟩).trans (le_max_left ϑ₀ 1)) hΦ_pi_lip hΦ_B hη_cl_lip hη_B
    hHe_deriv (hspd_meas_int 0 1) hθ_eq hθ_cl_eq hspd_ae
    (hae_bar.mono fun s hs hsC ↦ ⟨(hs hsC).1, (hs hsC).2.1, (hs hsC).2.2.2⟩)
  have hΨ1_le : ‖Ψ 1‖ ≤ c_gron * σ :=
    gronwall_lipschitz_unit_interval hC_bar_comp.isClosed.measurableSet hΨ_0 hΨ_lip
      (by positivity) (by positivity) hB_pos hσ0 hcompl_meas hderiv_Ψ_ae
  have hΦ1_eq : Φ 1 = HomogeneousGroup.coords (γ_bar 1) := (hΦ_eqOn h1_mem).symm
  have hη1_eq : η_cl 1 = HomogeneousGroup.coords (horizontalEmbed (θ 1 • e)) := by
    simp [η_cl, H_e, hθ_cl_eq (right_mem_Icc.mpr zero_le_one)]
  have hhe1_ball : horizontalEmbed (θ 1 • e) ∈ closedBall (1 : G) R_ball := by
    rw [mem_closedBall, dist_one_right, homNorm_horizontalEmbed, norm_smul,
      Real.norm_of_nonneg (hθ_nonneg_le 1 (right_mem_Icc.mpr zero_le_one)).1, he, mul_one]
    have := (hθ_nonneg_le 1 (right_mem_Icc.mpr zero_le_one)).2; dsimp [R_ball]; linarith
  have hdist_bar : dist (γ_bar 1) (horizontalEmbed (θ 1 • e)) ≤ C₁ * σ ^ (1 / (step G : ℝ)) := by
    have h1 := hbb (γ_bar 1) (hγ_bar_ball 1 h1_mem) (horizontalEmbed (θ 1 • e)) hhe1_ball
    rw [← hΦ1_eq, ← hη1_eq] at h1
    have hpow : ‖Ψ 1‖ ^ (1 / (step G : ℝ)) ≤ (c_gron * σ) ^ (1 / (step G : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg (Ψ 1)) hΨ1_le (by positivity)
    calc dist (γ_bar 1) (horizontalEmbed (θ 1 • e))
      _ ≤ C_bb * ‖Ψ 1‖ ^ (1 / (step G : ℝ)) := h1
      _ ≤ C_bb * (c_gron * σ) ^ (1 / (step G : ℝ)) := mul_le_mul_of_nonneg_left hpow hCbb_pos.le
      _ = C₁ * σ ^ (1 / (step G : ℝ)) := by
          rw [Real.mul_rpow hc_gron_pos.le hσ0.le]; dsimp [C₁]; ring
  have hcov : ρ * θ 1 = ∫ τ in t₀..(t₀ + ρ),
      C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) τ := by
    have h1 : ρ * θ 1 = ρ * ∫ s in (0 : ℝ)..1,
        C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) (t₀ + ρ * s) := by
      congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hs
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      dsimp [spd, C_bar, C_full, aff, v_raw]
      by_cases hmem : t₀ + ρ * s ∈ C <;> simp [hmem, hsIcc]
    rw [h1, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul
        (fun u ↦ C.indicator (fun w ↦ ‖curvePansuDerivWithin γ C w‖) u) ρ t₀]
    simp
  have hscale_dist : dist (γ (t₀ + ρ))
      (γ t₀ * horizontalEmbed
        ((∫ τ in t₀..(t₀ + ρ),
            C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) τ) • e)) =
      ρ * dist (γ_bar 1) (horizontalEmbed (θ 1 • e)) := by
    have hlhs : γ (t₀ + ρ) = γ t₀ * HomogeneousGroup.dilation ρ (γ_bar 1) := by
      dsimp [γ_bar, aff]
      rw [mul_one, HomogeneousGroup.dilation_dilation_inv hρ, mul_inv_cancel_left]
    have hrhs : horizontalEmbed ((∫ τ in t₀..(t₀ + ρ),
        C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) τ) • e) =
        HomogeneousGroup.dilation ρ (horizontalEmbed (θ 1 • e)) := by
      rw [← hcov, mul_smul, horizontalEmbed_smul hρ.le]
    rw [hlhs, hrhs, dist_mul_left, dist_dilation hρ.le]
  rw [hscale_dist]
  calc ρ * dist (γ_bar 1) (horizontalEmbed (θ 1 • e))
    _ ≤ ρ * (C₁ * σ ^ (1 / (step G : ℝ))) := mul_le_mul_of_nonneg_left hdist_bar hρ.le
    _ = C₁ * σ ^ (1 / (step G : ℝ)) * ρ := by ring

/-- **Fragment Endpoint Drift Lemma**: for every Carnot group `G` and Lipschitz constant `L : ℝ≥0`,
there exists a uniform constant `C₁ > 0` depending only on `G` and `L` such that for any compact
`C ⊆ ℝ`, `L`-Lipschitz curve `γ : ℝ → G` on `C`, point `t₀ ∈ C`, unit horizontal direction `e`,
cone parameter `σ ∈ (0, 1)`, and radius `R > 0` satisfying the Lebesgue density condition `(i)`,
the `albertiCone e σ` monotonicity condition `(ii)`, and a.e. Pansu differentiability on `C`,
every `ρ` with `0 < |ρ| < R` and `t₀ + ρ ∈ C` satisfies
`dist (γ (t₀ + ρ)) (γ t₀ * horizontalEmbed ((∫ τ in t₀..(t₀ + ρ), 1_C ‖D_P γ‖) • e))
  ≤ C₁ * σ ^ (1 / step G) * |ρ|`. -/
theorem endpointDrift_bound (L : ℝ≥0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (C : Set ℝ), IsCompact C →
      ∀ (γ : ℝ → G), LipschitzOnWith L γ C →
      ∀ (t₀ : ℝ), t₀ ∈ C →
      ∀ (e : EuclideanSpace ℝ (Fin (horDim G))), ‖e‖ = 1 →
      ∀ (σ : ℝ), σ ∈ Ioo (0 : ℝ) 1 →
      ∀ (R : ℝ), 0 < R →
      (∀ r ∈ Ioo 0 R, (1 - σ) * (2 * r) < (volume (ball t₀ r ∩ C)).toReal) →
      (∀ t' ∈ C, ∀ t ∈ C, t' < t → piOne (γ t) - piOne (γ t') ∈ albertiCone e σ) →
      (∀ᵐ τ ∂(volume.restrict C), CurvePansuDifferentiableWithinAt γ C τ) →
      ∀ (ρ : ℝ), 0 < |ρ| → |ρ| < R → t₀ + ρ ∈ C →
        dist (γ (t₀ + ρ))
          (γ t₀ * horizontalEmbed
            ((∫ τ in t₀..(t₀ + ρ),
                C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) τ) • e)) ≤
          C₁ * σ ^ (1 / (step G : ℝ)) * |ρ| := by
  obtain ⟨C₁, hC₁_pos, hpos⟩ := endpointDrift_pos_aux (G := G) L
  refine ⟨C₁, hC₁_pos,
    fun C hC γ hLip t₀ ht₀ e he σ hσ R hR hdens hcone hpansu ρ hρ_ne hρR ht₀ρ ↦ ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hρ_ne) with hρ_neg | hρ_pos
  · let refl : ℝ → ℝ := fun u ↦ 2 * t₀ - u
    have hrefl_inv : ∀ u, refl (refl u) = u := fun u ↦ by dsimp [refl]; ring
    have hrefl_isom : Isometry refl := Isometry.of_dist_eq fun x y ↦ by
      simp only [refl, Real.dist_eq]
      rw [show (2 * t₀ - x) - (2 * t₀ - y) = -(x - y) by ring, abs_neg]
    have hrefl_mp : MeasurePreserving refl volume volume := by
      have hcomp : refl = (fun x ↦ 2 * t₀ + x) ∘ (fun x ↦ -x) := by
        ext x; simp [refl, sub_eq_add_neg]
      rw [hcomp]
      exact (measurePreserving_add_left volume (2 * t₀)).comp (Measure.measurePreserving_neg volume)
    let C_rev : Set ℝ := refl '' C
    have hC_rev_comp : IsCompact C_rev := hC.image hrefl_isom.continuous
    have hC_rev_pre : C_rev = refl ⁻¹' C := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩; simpa [hrefl_inv] using hx
      · intro hu; exact ⟨refl u, hu, hrefl_inv u⟩
    let γ_rev : ℝ → G := γ ∘ refl
    have hγ_rev_lip : LipschitzOnWith L γ_rev C_rev :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [hC_rev_pre] at hx hy
        simpa [γ_rev, hrefl_isom.dist_eq] using hLip.dist_le_mul (refl x) hx (refl y) hy
    have ht₀_rev : t₀ ∈ C_rev := ⟨t₀, ht₀, by dsimp [refl]; ring⟩
    have hdens_rev : ∀ r ∈ Ioo 0 R, (1 - σ) * (2 * r) < (volume (ball t₀ r ∩ C_rev)).toReal := by
      intro r hr
      have hpre : refl ⁻¹' (ball t₀ r ∩ C) = ball t₀ r ∩ C_rev := by
        ext u; rw [mem_preimage, mem_inter_iff, mem_inter_iff, hC_rev_pre, mem_preimage]
        refine and_congr_left' ?_
        simp only [mem_ball, Real.dist_eq]
        rw [show refl u - t₀ = -(u - t₀) by dsimp [refl]; ring, abs_neg]
      rw [← hpre, hrefl_mp.measure_preimage (isOpen_ball.measurableSet.inter
        hC.isClosed.measurableSet).nullMeasurableSet]
      exact hdens r hr
    have hcone_rev : ∀ t' ∈ C_rev, ∀ t ∈ C_rev, t' < t →
        piOne (γ_rev t) - piOne (γ_rev t') ∈ albertiCone (-e) σ := by
      intro t' ht' t ht hlt; rw [hC_rev_pre] at ht' ht
      have hc := hcone (refl t) ht (refl t') ht' (by dsimp [refl]; linarith)
      rw [MeasureTheory.mem_albertiCone_iff] at hc ⊢
      have heq : piOne (γ_rev t) - piOne (γ_rev t') =
          -(piOne (γ (refl t')) - piOne (γ (refl t))) := by simp [γ_rev]
      rw [heq, norm_neg, inner_neg_left, inner_neg_right, neg_neg]; exact hc
    have hderiv_rev : ∀ (u : ℝ) (v : EuclideanSpace ℝ (Fin (horDim G))),
        HasCurvePansuDerivWithinAt γ v C (refl u) →
        HasCurvePansuDerivWithinAt γ_rev (-v) C_rev u := by
      intro u v hv; rw [hasCurvePansuDerivWithinAt_def] at hv ⊢
      have htend : Tendsto refl (𝓝[C_rev \ {u}] u) (𝓝[C \ {refl u}] (refl u)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within refl
          (hrefl_isom.continuous.tendsto u |>.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ⟨htC, ht_ne⟩
        rw [hC_rev_pre] at htC
        refine ⟨htC, fun heq ↦ ht_ne ?_⟩
        rw [mem_singleton_iff] at heq ⊢; dsimp [refl] at heq; linarith
      refine (hv.comp htend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp [Function.comp_apply, γ_rev]
      rw [show refl t - refl u = -(t - u) by dsimp [refl]; ring, abs_neg, neg_smul, ← smul_neg]
    have hp' : ∀ᵐ τ ∂volume, τ ∈ C → CurvePansuDifferentiableWithinAt γ C τ := by
      rwa [ae_restrict_iff' hC.isClosed.measurableSet] at hpansu
    have hpansu_rev : ∀ᵐ τ ∂(volume.restrict C_rev),
        CurvePansuDifferentiableWithinAt γ_rev C_rev τ := by
      rw [ae_restrict_iff' hC_rev_comp.isClosed.measurableSet]
      filter_upwards [hrefl_mp.quasiMeasurePreserving.ae hp'] with u hu hu_rev
      rw [hC_rev_pre] at hu_rev
      obtain ⟨v, hv⟩ := hu hu_rev
      exact ⟨-v, hderiv_rev u v hv⟩
    have hbound_rev := hpos C_rev hC_rev_comp γ_rev hγ_rev_lip t₀ ht₀_rev (-e) (by simp [he])
      σ hσ R hR hdens_rev hcone_rev hpansu_rev (-ρ) (neg_pos.mpr hρ_neg)
      (by rwa [abs_of_neg hρ_neg] at hρR)
      (by rw [hC_rev_pre]; simpa [refl, show 2 * t₀ - (t₀ + -ρ) = t₀ + ρ by ring] using ht₀ρ)
    have hdens_rev_ae : ∀ᵐ u ∂volume, u ∈ C_rev →
        Tendsto (fun r ↦ volume (C_rev ∩ closedBall u r) / volume (closedBall u r))
          (𝓝[>] 0) (𝓝 1) := by
      rw [← ae_restrict_iff' hC_rev_comp.isClosed.measurableSet]
      exact Besicovitch.ae_tendsto_measure_inter_div volume C_rev
    have hnorm_deriv_eq : ∀ᵐ u ∂volume,
        C_rev.indicator (fun w ↦ ‖curvePansuDerivWithin γ_rev C_rev w‖) u =
        C.indicator (fun w ↦ ‖curvePansuDerivWithin γ C w‖) (refl u) := by
      filter_upwards [hrefl_mp.quasiMeasurePreserving.ae hp', hdens_rev_ae] with u hu hd
      by_cases hu_rev : u ∈ C_rev
      · have huC : refl u ∈ C := by rwa [hC_rev_pre] at hu_rev
        simp only [hu_rev, indicator_of_mem, huC]
        have hdiff_u := hu huC
        let v := curvePansuDerivWithin γ C (refl u)
        have hv : HasCurvePansuDerivWithinAt γ v C (refl u) :=
          hasCurvePansuDerivWithinAt_curvePansuDerivWithin hdiff_u
        have hrev_v : HasCurvePansuDerivWithinAt γ_rev (-v) C_rev u := hderiv_rev u v hv
        have hacc_u : AccPt u (𝓟 C_rev) := accPt_of_tendsto_measure_inter_div (hd hu_rev)
        have hnb : (𝓝[C_rev \ {u}] u).NeBot := by rwa [accPt_principal_iff_clusterPt] at hacc_u
        have hv' := hasCurvePansuDerivWithinAt_curvePansuDerivWithin ⟨-v, hrev_v⟩
        have hrev_eq : curvePansuDerivWithin γ_rev C_rev u = -v :=
          tendsto_nhds_unique' hnb
            (hasDerivWithinAt_iff_tendsto_slope.mp hv'.hasDerivWithinAt_piOne)
            (hasDerivWithinAt_iff_tendsto_slope.mp hrev_v.hasDerivWithinAt_piOne)
        rw [hrev_eq, norm_neg]
      · have huC : refl u ∉ C := by rwa [hC_rev_pre] at hu_rev
        simp [hu_rev, huC]
    have hint_neg : (∫ τ in t₀..(t₀ + -ρ),
        C_rev.indicator (fun w ↦ ‖curvePansuDerivWithin γ_rev C_rev w‖) τ) • (-e) =
        (∫ τ in t₀..(t₀ + ρ), C.indicator (fun w ↦ ‖curvePansuDerivWithin γ C w‖) τ) • e := by
      have h1 : ∫ τ in t₀..(t₀ + -ρ),
          C_rev.indicator (fun w ↦ ‖curvePansuDerivWithin γ_rev C_rev w‖) τ =
          ∫ τ in t₀..(t₀ + -ρ),
            C.indicator (fun w ↦ ‖curvePansuDerivWithin γ C w‖) (2 * t₀ - τ) :=
        intervalIntegral.integral_congr_ae (hnorm_deriv_eq.mono fun _ h _ ↦ h)
      rw [h1, intervalIntegral.integral_comp_sub_left
        (fun w ↦ C.indicator (fun u ↦ ‖curvePansuDerivWithin γ C u‖) w) (2 * t₀),
        show 2 * t₀ - (t₀ + -ρ) = t₀ + ρ by ring, show 2 * t₀ - t₀ = t₀ by ring,
        intervalIntegral.integral_symm t₀ (t₀ + ρ), neg_smul, smul_neg, neg_neg]
    have hγ_end : γ_rev (t₀ + -ρ) = γ (t₀ + ρ) := by dsimp [γ_rev, refl]; congr 1; ring
    have hγ_start : γ_rev t₀ = γ t₀ := by dsimp [γ_rev, refl]; congr 1; ring
    rw [hγ_end, hγ_start, hint_neg, ← abs_of_neg hρ_neg] at hbound_rev
    exact hbound_rev
  · rw [abs_of_pos hρ_pos] at hρR ⊢
    exact hpos C hC γ hLip t₀ ht₀ e he σ hσ R hR hdens hcone hpansu ρ hρ_pos hρR ht₀ρ

end EndpointDrift

end CarnotGroup
