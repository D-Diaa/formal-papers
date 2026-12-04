module

public import PaperLib.Geometry.MinimalSurface.VolumeSpectrum
public import PaperLib.Geometry.Riemannian.WarpedSurface
public import PaperLib.Geometry.Riemannian.WarpedSlice.SliceMinimal

import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Sphere.Connected

/-!
# Slice Area Scaling, Monotonicity, and Sinusoidal Witnesses for Warped Fiber Slices

Hausdorff-measure scaling, codimension-one Riemannian area scaling and strict monotonicity, and
concrete sinusoidal minimal/non-minimal hypersurface witnesses for vertical fiber slices
$S_{x_0} = \{x_0\} \times N$ in warped products $M \times_f N$ and factor-swapped warped products
$N \times M$ (proved under standard Lean axioms).

## Main definitions

- `PaperLib.Geometry.Riemannian.sinusoidalAddCircleWarp`: smooth positive `1`-periodic sinusoidal
  warping function $f([t]) = 2 + \sin(2\pi t)$ on `AddCircle (1 : ℝ)`.

## Main results

- `PaperLib.Geometry.Riemannian.riemannianHausdorffMeasure_warpedFiberSlice_eq`,
  `PaperLib.Geometry.Riemannian.riemannianArea_warpedFiberSlice_eq`: Hausdorff-measure and
  codimension-one area scaling $\mathcal{H}^d_{g_W}(S_{x_0}) = |f(x_0)|^d \mathcal{H}^d_{g_N}(N)$.
- `PaperLib.Geometry.Riemannian.riemannianArea_warpedFiberSlice_lt_of_lt`,
  `PaperLib.Geometry.Riemannian.riemannianArea_swappedWarpedFiberSlice_lt_of_lt`: strict slice
  area monotonicity from $0 < f(x_1) < f(x_2)$.
- `PaperLib.Geometry.Riemannian.sinusoidalAddCircleWarp_coe`,
  `PaperLib.Geometry.Riemannian.sinusoidalAddCircleWarp_pos`,
  `PaperLib.Geometry.Riemannian.sinusoidalAddCircleWarp_ne_zero`,
  `PaperLib.Geometry.Riemannian.contMDiff_sinusoidalAddCircleWarp`: smooth positivity API for the
  sinusoidal warping profile.
- `PaperLib.Geometry.Riemannian.isClosedConnectedMinimalSubmanifold_sinusoidalWarpedFiber_quarter`,
  `PaperLib.Geometry.Riemannian.not_isClosedMinimalSubmanifold_sinusoidalWarpedFiber_zero`:
  concrete minimal and non-minimal sinusoidal warped fiber slice witnesses.

## References

- R. L. Bishop and B. O'Neill, *Manifolds of Negative Curvature*, Trans. Amer. Math. Soc. (1969).
  DOI: `10.1090/s0002-9947-1969-0251664-4`.
- J. Cheeger and T. H. Colding, *Lower Bounds on Ricci Curvature and the Almost Rigidity of Warped
  Products*, Ann. of Math. (1996). DOI: `10.2307/2118589`.
- S. Brendle, *Constant mean curvature surfaces in warped product manifolds*, Publ. Math. IHÉS
  (2013). DOI: `10.1007/s10240-012-0047-5`.
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992. DOI: `10.1007/978-1-4757-2201-7`.
- A. L. Besse, *Einstein Manifolds*, Springer, 1987. DOI: `10.1007/978-3-540-74311-8`.
-/

public section

open PaperLib.Geometry.MinimalSurface
universe u
open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.MinimalSurface.VolumeSpectrum
open TauCeti TauCeti.Manifold
open TauCeti.WithMetric (toWithMetric ofWithMetric)
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal TauCeti
  Topology

noncomputable section
namespace PaperLib.Geometry.Riemannian

/-! ### 1. Slice Hausdorff-measure scaling and codimension-one area monotonicity -/

section SliceAreaMonotonicity

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

@[reducible] private def sliceWithMetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    MetricSpace (WithMetric g) :=
  let _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  let _ : PreconnectedSpace (WithMetric g) :=
    ⟨(WithMetric.homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (WithMetric.homeomorph g).symm.continuous⟩
  MetricSpace.ofRiemannianMetric I (WithMetric g)

private lemma riemannianHausdorffMeasure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (d : ℝ) :
    riemannianHausdorffMeasure g d =
      (let _ : MetricSpace (WithMetric g) := sliceWithMetricSpace g
      ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d)) •
        Measure.hausdorffMeasure d) :=
  riemannianHausdorffMeasure_def g d

private lemma log_lipschitzOnWith_two_near_point
    {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] [T3Space N] [PreconnectedSpace N]
    (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun y : N ↦ TangentSpace (𝓡 k) y))
    (p₀ : WithMetric g_N) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      IsNormalDomain (𝓡 k) (WithMetric g_N) p₀ (Metric.ball 0 r) ∧
      (∀ q : WithMetric g_N, Manifold.riemannianEDist (𝓡 k) q p₀ < ENNReal.ofReal δ →
        q ∈ riemannianExp (𝓡 k) (WithMetric g_N) p₀ '' Metric.ball 0 r) ∧
      ∀ {q₁ q₂ : WithMetric g_N},
        Manifold.riemannianEDist (𝓡 k) q₁ p₀ < ENNReal.ofReal (δ / 3) →
        Manifold.riemannianEDist (𝓡 k) q₂ p₀ < ENNReal.ofReal (δ / 3) →
        edist (riemannianLog (𝓡 k) (WithMetric g_N) p₀ (Metric.ball 0 r) q₁)
          (riemannianLog (𝓡 k) (WithMetric g_N) p₀ (Metric.ball 0 r) q₂) ≤
          2 * Manifold.riemannianEDist (𝓡 k) q₁ q₂ := by
  have _ : T2Space (WithMetric g_N) := (WithMetric.homeomorph g_N).symm.t2Space
  obtain ⟨r, hr, hnorm, -, hlog_b⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds
    (I := 𝓡 k) (M := WithMetric g_N) p₀ (c := 2) (by norm_num)
  have hnorm_ρ := hnorm.ball (Metric.ball_subset_ball (half_lt_self hr).le) (half_pos hr)
  obtain ⟨δ, hδ, hδ_sub_r⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q : WithMetric g_N,
      Manifold.riemannianEDist (𝓡 k) q p₀ < ENNReal.ofReal δ →
        q ∈ riemannianExp (𝓡 k) (WithMetric g_N) p₀ '' Metric.ball 0 r := by
    let _ : MetricSpace (WithMetric g_N) := sliceWithMetricSpace g_N
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.isOpen_iff.mp hnorm_ρ.isOpen_image p₀ hnorm_ρ.self_mem_image
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [← IsRiemannianManifold.out (I := 𝓡 k) q p₀, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hδ] at hq
    exact image_mono (Metric.ball_subset_ball (half_lt_self hr).le)
      (hδ_sub (Metric.mem_ball.mpr hq))
  let logF := riemannianLog (𝓡 k) (WithMetric g_N) p₀ (Metric.ball 0 r)
  refine ⟨r, δ, hr, hδ, hnorm, hδ_sub_r, fun {q₁ q₂} hq₁ hq₂ ↦ ?_⟩
  refine le_of_not_gt fun hlt_ed ↦ ?_
  have hadd_two : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) =
      ENNReal.ofReal (2 * δ / 3) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show δ / 3 + δ / 3 = 2 * δ / 3 by ring]
  have hdist_lt : Manifold.riemannianEDist (𝓡 k) q₁ q₂ < ENNReal.ofReal (2 * δ / 3) :=
    (Manifold.riemannianEDist_triangle (I := 𝓡 k) (x := q₁) (y := p₀) (z := q₂)).trans_lt
      (hadd_two ▸ ENNReal.add_lt_add hq₁
        (Manifold.riemannianEDist_comm (I := 𝓡 k) (x := q₂) (y := p₀) ▸ hq₂))
  have hdiv_lt : Manifold.riemannianEDist (𝓡 k) q₁ q₂ < edist (logF q₁) (logF q₂) / 2 :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl (by simp))).mpr
      (by simpa [mul_comm] using hlt_ed)
  obtain ⟨γ, hγ0, hγ1, hγs, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hdiv_lt hdist_lt)
  have hγW : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ riemannianExp (𝓡 k) (WithMetric g_N) p₀ '' Metric.ball 0 r := fun t ht ↦ by
    refine hδ_sub_r (γ t) ?_
    have hed : Manifold.riemannianEDist (𝓡 k) (γ 0) (γ t) < ENNReal.ofReal (2 * δ / 3) :=
      ((Manifold.riemannianEDist_le_pathELength (hγs.mono (Icc_subset_Icc_right ht.2))
        rfl rfl ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt
        (hlen.trans_le (min_le_right _ _))
    rw [hγ0, Manifold.riemannianEDist_comm] at hed
    have hadd_three : ENNReal.ofReal (2 * δ / 3) + ENNReal.ofReal (δ / 3) =
        ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show 2 * δ / 3 + δ / 3 = δ by ring]
    exact (Manifold.riemannianEDist_triangle (I := 𝓡 k) (x := γ t) (y := q₁) (z := p₀)).trans_lt
      (hadd_three ▸ ENNReal.add_lt_add hed hq₁)
  have hstep := enorm_sub_le_mul_pathELength (I := 𝓡 k) (M := WithMetric g_N)
    (F := TangentSpace (𝓡 k) p₀) (f := logF) (C := 2) zero_le_one
    (hγs.mdifferentiableOn one_ne_zero)
    ((hnorm.contMDiffOn_riemannianLog.of_le (by simp)).comp hγs hγW)
    (fun t ht ↦ hnorm.mdifferentiableAt_riemannianLog (hγW t ht)) fun t ht ↦ by
      have hb' := ENNReal.ofReal_le_ofReal
        (hlog_b (γ t) (hγW t ht) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) γ (Icc 0 1) t (1 : ℝ))).2
      rw [← ofReal_norm, ← ofReal_norm]
      rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hb'
  rw [hγ0, hγ1, ← eDist_eq_eNorm_sub, edist_comm] at hstep
  exact (hstep.trans_lt (ENNReal.mul_lt_of_lt_div' (hlen.trans_le (min_le_left _ _)))).false

private theorem riemannianHausdorffMeasure_univ_pos_and_lt_top
    {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] [T3Space N] [PreconnectedSpace N] [CompactSpace N] [Nonempty N]
    (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun y : N ↦ TangentSpace (𝓡 k) y)) :
    0 < riemannianHausdorffMeasure g_N (k : ℝ) univ ∧
      riemannianHausdorffMeasure g_N (k : ℝ) univ < ⊤ := by
  rw [riemannianHausdorffMeasure_eq g_N (k : ℝ)]
  let _ : MetricSpace (WithMetric g_N) := sliceWithMetricSpace g_N
  let c : ℝ≥0∞ := ENNReal.ofReal
    (Real.pi ^ ((k : ℝ) / 2) / (Real.Gamma ((k : ℝ) / 2 + 1) * (2 : ℝ) ^ (k : ℝ)))
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos two_pos _)))
  change 0 < (c • (Measure.hausdorffMeasure (k : ℝ) : Measure (WithMetric g_N))) univ ∧
    (c • (Measure.hausdorffMeasure (k : ℝ) : Measure (WithMetric g_N))) univ < ⊤
  rw [smul_apply, smul_eq_mul]
  set d_k : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin k))
  have hdk_cast : (d_k : ℝ) = (k : ℝ) := congrArg Nat.cast finrank_euclideanSpace_fin
  have hscalar_ne :
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d_k)))
        (Measure.hausdorffMeasure (d_k : ℝ)) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d_k)
  have hm : 0 < (Measure.hausdorffMeasure (k : ℝ) : Measure (WithMetric g_N)) univ ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (WithMetric g_N)) univ < ⊤ := by
    refine ⟨?_, ?_⟩
    · let p₀ : WithMetric g_N := toWithMetric g_N (Classical.arbitrary N)
      let _ : MeasurableSpace (TangentSpace (𝓡 k) p₀) := borel _
      have _ : BorelSpace (TangentSpace (𝓡 k) p₀) := ⟨rfl⟩
      obtain ⟨r, δ, _, hδ, hnorm, hδ_sub_r, hlip_ed⟩ := log_lipschitzOnWith_two_near_point g_N p₀
      let B₀ : Set (WithMetric g_N) := Metric.ball p₀ (δ / 3)
      let logF := riemannianLog (𝓡 k) (WithMetric g_N) p₀ (Metric.ball 0 r)
      have hB₀_ed : ∀ q ∈ B₀, Manifold.riemannianEDist (𝓡 k) q p₀ < ENNReal.ofReal (δ / 3) :=
        fun q hq ↦ by
          rw [← IsRiemannianManifold.out (I := 𝓡 k) q p₀, edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Metric.mem_ball.mp hq)
      have hB₀_sub : B₀ ⊆ riemannianExp (𝓡 k) (WithMetric g_N) p₀ '' Metric.ball 0 r :=
        fun q hq ↦ hδ_sub_r q ((hB₀_ed q hq).trans
          ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)))
      have hlip_log : LipschitzOnWith 2 logF B₀ := fun q₁ hq₁ q₂ hq₂ ↦ by
        rw [IsRiemannianManifold.out (I := 𝓡 k) q₁ q₂]
        exact hlip_ed (hB₀_ed q₁ hq₁) (hB₀_ed q₂ hq₂)
      have hlog_open : IsOpen (logF '' B₀) := by
        have heq : logF '' B₀ =
            Metric.ball 0 r ∩ riemannianExp (𝓡 k) (WithMetric g_N) p₀ ⁻¹' B₀ := by
          ext v; refine ⟨?_, fun ⟨hv, hqv⟩ ↦ ⟨_, hqv, hnorm.riemannianLog_riemannianExp hv⟩⟩
          rintro ⟨q, hq, rfl⟩
          exact ⟨riemannianLog_mem (hB₀_sub hq), by
            rw [mem_preimage]; dsimp only [logF]; rwa [riemannianExp_riemannianLog (hB₀_sub hq)]⟩
        rw [heq]
        exact ((continuousOn_riemannianExp (I := 𝓡 k) p₀).mono
          hnorm.subset_expDomain).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
      let iso : TangentSpace (𝓡 k) p₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d_k) :=
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 k) p₀)).repr
      have himg_pos : 0 < (Measure.hausdorffMeasure (k : ℝ) : Measure (TangentSpace (𝓡 k) p₀))
          (logF '' B₀) := by
        have hvol_pos : 0 < (Measure.euclideanHausdorffMeasure d_k :
            Measure (EuclideanSpace ℝ (Fin d_k))) (iso.toIsometryEquiv '' (logF '' B₀)) := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
          exact (iso.toHomeomorph.isOpenMap _ hlog_open).measure_pos volume
            ⟨iso (logF p₀), mem_image_of_mem _
              (mem_image_of_mem _ (Metric.mem_ball_self (by positivity)))⟩
        rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
          iso.toIsometryEquiv.hausdorffMeasure_image (d_k : ℝ)] at hvol_pos
        rw [← hdk_cast]; refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        rw [h0, mul_zero] at hvol_pos; exact lt_irrefl 0 hvol_pos
      refine pos_iff_ne_zero.mpr fun h0 ↦ himg_pos.ne' (le_antisymm ?_ bot_le)
      exact (hlip_log.hausdorffMeasure_image_le (Nat.cast_nonneg k)).trans
        (by rw [le_antisymm ((measure_mono (subset_univ B₀)).trans h0.le) bot_le, mul_zero])
    · choose r _hr hnorm hlip using fun p : WithMetric g_N ↦
        exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp (I := 𝓡 k) p (c := 2) (by norm_num)
      let U (p : WithMetric g_N) := riemannianExp (𝓡 k) (WithMetric g_N) p '' Metric.ball 0 (r p)
      obtain ⟨t, -, hcov⟩ := isCompact_univ.elim_nhds_subcover U fun p _ ↦ (hnorm p).image_mem_nhds
      refine lt_of_le_of_lt ((measure_mono hcov).trans (measure_biUnion_finset_le t U))
        (ENNReal.sum_lt_top.mpr fun p _ ↦ ?_)
      let _ : MeasurableSpace (TangentSpace (𝓡 k) p) := borel _
      have _ : BorelSpace (TangentSpace (𝓡 k) p) := ⟨rfl⟩
      let iso : TangentSpace (𝓡 k) p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d_k) :=
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 k) p)).repr
      have hball_fin : (Measure.hausdorffMeasure (k : ℝ) : Measure (TangentSpace (𝓡 k) p))
          (Metric.ball 0 (r p)) < ⊤ := by
        rw [← hdk_cast, ← iso.toIsometryEquiv.hausdorffMeasure_image (d_k : ℝ),
          iso.toIsometryEquiv.image_ball 0 (r p), show iso.toIsometryEquiv 0 = 0 from map_zero iso]
        have hvol : (Measure.euclideanHausdorffMeasure d_k : Measure (EuclideanSpace ℝ (Fin d_k)))
            (Metric.ball 0 (r p)) < ⊤ := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_ball_lt_top
        rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
          smul_eq_mul] at hvol
        exact ENNReal.lt_top_of_mul_ne_top_right hvol.ne hscalar_ne
      exact lt_of_le_of_lt ((hlip p).hausdorffMeasure_image_le (Nat.cast_nonneg k))
        (ENNReal.mul_lt_top (by simp) hball_fin)
  exact ⟨ENNReal.mul_pos hc_pos.ne' hm.1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2⟩

private lemma riemannianEDist_warpedFiberSlice_incl_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun y : N ↦ TangentSpace (𝓡 k) y))
    (x₀ : M) (q₁ q₂ : WithMetric g_N) :
    Manifold.riemannianEDist (I.prod (𝓡 k))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₁.ofWithMetric))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₂.ofWithMetric)) ≤
      ENNReal.ofReal |f x₀| * Manifold.riemannianEDist (𝓡 k) q₁ q₂ := by
  let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
  set ι : WithMetric g_N → WithMetric g_W := fun q ↦ toWithMetric g_W (x₀, q.ofWithMetric)
  let C_lip : ℝ≥0 := ⟨|f x₀|, abs_nonneg _⟩
  have hC_eq : ENNReal.ofReal |f x₀| = (C_lip : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hC_eq]
  have hC0 : (C_lip : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp (abs_pos.mpr (hf₀ x₀)).ne')
  have hι_cmd : ContMDiff (𝓡 k) (I.prod (𝓡 k)) 1 ι :=
    WithMetric.contMDiff_toWithMetric.comp
      (contMDiff_const.prodMk WithMetric.contMDiff_ofWithMetric)
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)]
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγs ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  refine (Manifold.riemannianEDist_le_pathELength (hι_cmd.comp_contMDiffOn hγs)
    (congrArg ι hγ0) (congrArg ι hγ1) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 k) γ t (1 : ℝ)
  have hmfd : mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 k)) (ι ∘ γ) t (1 : ℝ) =
      mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v :=
    mfderiv_comp_apply t ((hι_cmd (γ t)).mdifferentiableAt one_ne_zero)
      (((hγs t (Ioo_subset_Icc_self ht)).contMDiffAt
        (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero) 1
  have hprod : tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (x₀, (γ t).ofWithMetric)
      (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (ι (γ t))
        (mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v)) =
      (0, mfderiv (𝓡 k) (𝓡 k) ofWithMetric (γ t) v) := by
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    exact tangentSpaceProdEquiv_mfderiv_toWithMetric_prodMk_const g_W g_N x₀ (γ t) v
  have hsq : ‖mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v‖ ^ 2 = (|f x₀| * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      WithMetric.inner_def, WithMetric.inner_def]
    have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N (ι (γ t)).ofWithMetric
      (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (ι (γ t))
        (mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v))
      (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (ι (γ t))
        (mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v))
    have hprod' : tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (ι (γ t)).ofWithMetric
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (ι (γ t))
          (mfderiv (𝓡 k) (I.prod (𝓡 k)) ι (γ t) v)) =
        ((0 : TangentSpace I (ι (γ t)).ofWithMetric.1),
          mfderiv (𝓡 k) (𝓡 k) ofWithMetric (γ t) v) := hprod
    have h1 : (ι (γ t)).ofWithMetric.1 = x₀ := rfl
    have h2 : (ι (γ t)).ofWithMetric.2 = (γ t).ofWithMetric := rfl
    rw [hprod', h1, h2] at hW
    simpa [g_W] using hW
  have hnorm_eq := (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq
  change ‖mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 k)) (ι ∘ γ) t (1 : ℝ)‖ₑ ≤ (C_lip : ℝ≥0∞) * ‖v‖ₑ
  rw [hmfd, ← ofReal_norm, hnorm_eq, ← ofReal_norm, ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_coe_nnreal]; rfl

private lemma riemannianEDist_local_inverse_warpedFiberSlice_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun y : N ↦ TangentSpace (𝓡 k) y))
    (x₀ : M) {θ : ℝ} (hθ_pos : 0 < θ) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hr₀_sub : ∀ p ∈ toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) ''
        warpedFiberSlice N x₀,
      ∀ w : WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N),
        Manifold.riemannianEDist (I.prod (𝓡 k)) p w < ENNReal.ofReal (2 * r₀) →
          θ * |f x₀| < |f w.ofWithMetric.1|)
    {q₁ q₂ : WithMetric g_N}
    (hed_le : Manifold.riemannianEDist (I.prod (𝓡 k))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₁.ofWithMetric))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₂.ofWithMetric)) ≤
      ENNReal.ofReal r₀) :
    Manifold.riemannianEDist (𝓡 k) q₁ q₂ ≤ ENNReal.ofReal (θ * |f x₀|)⁻¹ *
      Manifold.riemannianEDist (I.prod (𝓡 k))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₁.ofWithMetric))
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, q₂.ofWithMetric)) := by
  let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
  let ι : WithMetric g_N → WithMetric g_W := fun q ↦ toWithMetric g_W (x₀, q.ofWithMetric)
  have hc_pos : 0 < |f x₀| := abs_pos.mpr (hf₀ x₀)
  let K : ℝ≥0 := ⟨(θ * |f x₀|)⁻¹, inv_nonneg.mpr (mul_pos hθ_pos hc_pos).le⟩
  have hK_eq : ENNReal.ofReal (θ * |f x₀|)⁻¹ = (K : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hK_eq]
  have hK0 : (K : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp (inv_pos.mpr (mul_pos hθ_pos hc_pos)).ne')
  let π_Q : WithMetric g_W → WithMetric g_N := fun w ↦ toWithMetric g_N w.ofWithMetric.2
  have hπ_cmd : ContMDiff (I.prod (𝓡 k)) (𝓡 k) 1 π_Q :=
    WithMetric.contMDiff_toWithMetric.comp (contMDiff_snd.comp WithMetric.contMDiff_ofWithMetric)
  refine le_of_not_gt fun hlt_ed ↦ ?_
  have hlt_2r₀ : Manifold.riemannianEDist (I.prod (𝓡 k)) (ι q₁) (ι q₂) <
      ENNReal.ofReal (2 * r₀) :=
    hed_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hdiv_lt : Manifold.riemannianEDist (I.prod (𝓡 k)) (ι q₁) (ι q₂) <
      Manifold.riemannianEDist (𝓡 k) q₁ q₂ / (K : ℝ≥0∞) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hK0) (Or.inl ENNReal.coe_ne_top)).mpr
      (by simpa [mul_comm] using hlt_ed)
  obtain ⟨γ, hγ0, hγ1, hγs, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hdiv_lt hlt_2r₀)
  have hγ_Ω : ∀ t ∈ Icc (0 : ℝ) 1, θ * |f x₀| < |f (γ t).ofWithMetric.1| := fun t ht ↦ by
    refine hr₀_sub (ι q₁) ⟨(x₀, q₁.ofWithMetric), mem_warpedFiberSlice_iff.mpr rfl, rfl⟩ (γ t) ?_
    rw [← hγ0]
    exact ((Manifold.riemannianEDist_le_pathELength (hγs.mono (Icc_subset_Icc_right ht.2))
      rfl rfl ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt
      (hlen.trans_le (min_le_right _ _))
  have hpath : pathELength (𝓡 k) (π_Q ∘ γ) 0 1 ≤
      (K : ℝ≥0∞) * pathELength (I.prod (𝓡 k)) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    let v := mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 k)) γ t (1 : ℝ)
    let u₂ := mfderiv (I.prod (𝓡 k)) (𝓡 k) π_Q (γ t) v
    have hmfd : mfderiv 𝓘(ℝ, ℝ) (𝓡 k) (π_Q ∘ γ) t (1 : ℝ) = u₂ :=
      mfderiv_comp_apply t ((hπ_cmd (γ t)).mdifferentiableAt one_ne_zero)
        (((hγs t (Ioo_subset_Icc_self ht)).contMDiffAt
          (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero) 1
    have hπ_v : mfderiv (𝓡 k) (𝓡 k) ofWithMetric (π_Q (γ t)) u₂ =
        (tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (γ t).ofWithMetric
          (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)).2 := by
      have h1 := mfderiv_comp_apply (γ t)
        (WithMetric.hasMFDerivAt_ofWithMetric (π_Q (γ t))).mdifferentiableAt
        ((hπ_cmd (γ t)).mdifferentiableAt one_ne_zero) v
      rw [← h1, show ofWithMetric ∘ π_Q = Prod.snd ∘ ofWithMetric from rfl,
        mfderiv_comp_apply (γ t) mdifferentiableAt_snd
          (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt v,
        tangentSpaceProdEquiv_apply]
      exact TauCeti.mfderiv_snd_apply (γ t).ofWithMetric _
    have hv_sq : ((θ * |f x₀|) * ‖u₂‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithMetric.inner_def, WithMetric.inner_def]
      have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N (γ t).ofWithMetric
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)
      change _ ≤ g_W.inner (γ t).ofWithMetric
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)
      rw [hW, show (π_Q (γ t)).ofWithMetric = (γ t).ofWithMetric.2 from rfl, hπ_v]
      let p_v := tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (γ t).ofWithMetric
        (mfderiv (I.prod (𝓡 k)) (I.prod (𝓡 k)) ofWithMetric (γ t) v)
      have hA : 0 ≤ g_M.inner (γ t).ofWithMetric.1 p_v.1 p_v.1 := by
        by_cases h0 : p_v.1 = 0
        · simp [h0]
        · exact (g_M.pos _ _ h0).le
      have hB : 0 ≤ g_N.inner (γ t).ofWithMetric.2 p_v.2 p_v.2 := by
        by_cases h0 : p_v.2 = 0
        · simp [h0]
        · exact (g_N.pos _ _ h0).le
      have hf_sq : (θ * |f x₀|) ^ 2 ≤ f (γ t).ofWithMetric.1 ^ 2 := by
        rw [← sq_abs (f (γ t).ofWithMetric.1)]
        exact pow_le_pow_left₀ (mul_pos hθ_pos hc_pos).le
          (hγ_Ω t (Ioo_subset_Icc_self ht)).le 2
      linarith [mul_le_mul_of_nonneg_right hf_sq hB]
    have hnorm_le : ‖u₂‖ ≤ (K : ℝ) * ‖v‖ := (le_inv_mul_iff₀ (mul_pos hθ_pos hc_pos)).mpr
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hv_sq)
    change ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 k) (π_Q ∘ γ) t (1 : ℝ)‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ
    rw [hmfd]; change ‖u₂‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ
    rw [← ofReal_norm, ← ofReal_norm]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hnorm_le
  have hπ0 : (π_Q ∘ γ) 0 = q₁ := by change π_Q (γ 0) = q₁; rw [hγ0]
  have hπ1 : (π_Q ∘ γ) 1 = q₂ := by change π_Q (γ 1) = q₂; rw [hγ1]
  have hstep := (Manifold.riemannianEDist_le_pathELength (hπ_cmd.comp_contMDiffOn hγs)
    hπ0 hπ1 zero_le_one).trans hpath
  exact (hstep.trans_lt (ENNReal.mul_lt_of_lt_div' (hlen.trans_le (min_le_left _ _)))).false

private lemma hausdorffMeasure_univ_le_of_local_short_embed
    {A B : Type*} [EMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [EMetricSpace B] [MeasurableSpace B] [BorelSpace B]
    (ι : A → B) {S : Set B} (hS : ι '' univ = S)
    {d : ℝ} (hd : 0 ≤ d) {K : ℝ≥0} (hK0 : (K : ℝ≥0∞) ≠ 0) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hshort : ∀ {q₁ q₂ : A}, edist (ι q₁) (ι q₂) ≤ ENNReal.ofReal r₀ →
      edist q₁ q₂ ≤ (K : ℝ≥0∞) * edist (ι q₁) (ι q₂)) :
    (Measure.hausdorffMeasure d : Measure A) univ ≤
      (K : ℝ≥0∞) ^ d * (Measure.hausdorffMeasure d : Measure B) S := by
  rw [Measure.hausdorffMeasure_apply, Measure.hausdorffMeasure_apply]
  let fQ (r : ℝ≥0∞) := ⨅ (t : ℕ → Set A) (_ : univ ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
    ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ d
  let fW (r : ℝ≥0∞) := ⨅ (t : ℕ → Set B) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
    ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ d
  change (⨆ (r : ℝ≥0∞) (_ : 0 < r), fQ r) ≤ (K : ℝ≥0∞) ^ d * (⨆ (r : ℝ≥0∞) (_ : 0 < r), fW r)
  have hfQ_anti : Antitone fQ := fun _ _ hr ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun ht ↦ ⟨fun n ↦ (ht n).trans hr, le_rfl⟩
  have hKd0 : (K : ℝ≥0∞) ^ d ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hK0) ENNReal.coe_ne_top).ne'
  have hKdt : (K : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top
  have hstep_r (r : ℝ≥0∞) (hr_le : r ≤ ENNReal.ofReal r₀) :
      fQ ((K : ℝ≥0∞) * r) ≤ (K : ℝ≥0∞) ^ d * fW r := by
    rw [ENNReal.mul_iInf_of_ne hKd0 hKdt]; refine le_iInf fun t ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hKd0 hKdt]; refine le_iInf fun hcov_S ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hKd0 hKdt]; refine le_iInf fun hdiam_t ↦ ?_
    let t' : ℕ → Set A := fun n ↦ ι ⁻¹' (t n)
    have hcov_Q : (univ : Set A) ⊆ ⋃ n, t' n := fun q _ ↦
      let ⟨n, hn⟩ := mem_iUnion.mp (hcov_S (hS ▸ mem_image_of_mem ι (mem_univ q)))
      mem_iUnion.mpr ⟨n, hn⟩
    have hdiam_n (n : ℕ) : ediam (t' n) ≤ (K : ℝ≥0∞) * ediam (t n) :=
      ediam_le fun q₁ hq₁ q₂ hq₂ ↦ by
        have hι_mem : edist (ι q₁) (ι q₂) ≤ ediam (t n) :=
          edist_le_ediam_of_mem (mem_preimage.mp hq₁) (mem_preimage.mp hq₂)
        exact (hshort ((hι_mem.trans (hdiam_t n)).trans hr_le)).trans (by gcongr)
    refine iInf_le_of_le t' (iInf_le_of_le hcov_Q (iInf_le_of_le
      (fun n ↦ (hdiam_n n).trans (by have := hdiam_t n; gcongr)) ?_))
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n ↦ ?_
    by_cases hne_n : (t' n).Nonempty
    · have ⟨q₀, hq₀⟩ := hne_n
      have htn_ne : (t n).Nonempty := ⟨ι q₀, hq₀⟩
      simp only [hne_n, htn_ne, iSup_true]
      exact (ENNReal.rpow_le_rpow (hdiam_n n) hd).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hd)
    · simp [hne_n]
  refine iSup₂_le fun R hR_pos ↦ ?_
  let r := min (R / (K : ℝ≥0∞)) (ENNReal.ofReal r₀)
  have hr_pos : 0 < r := lt_min (ENNReal.div_pos hR_pos.ne' ENNReal.coe_ne_top)
    (ENNReal.ofReal_pos.mpr hr₀_pos)
  have hKr_le : (K : ℝ≥0∞) * r ≤ R := calc
    (K : ℝ≥0∞) * r ≤ (K : ℝ≥0∞) * (R / (K : ℝ≥0∞)) := by
      have := min_le_left (R / (K : ℝ≥0∞)) (ENNReal.ofReal r₀); gcongr
    _ = R := ENNReal.mul_div_cancel hK0 ENNReal.coe_ne_top
  exact (hfQ_anti hKr_le).trans ((hstep_r r (min_le_right _ _)).trans
    (by have := le_iSup₂ (f := fun r _ ↦ fW r) r hr_pos; gcongr))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [PreconnectedSpace M]
  {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T3Space N] [PreconnectedSpace N]
  (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
  (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
    (fun y : N ↦ TangentSpace (𝓡 k) y))

/-- **Exact Hausdorff-measure scaling of warped fiber slices.** -/
theorem riemannianHausdorffMeasure_warpedFiberSlice_eq [CompactSpace N]
    {d : ℝ} (hd : 0 ≤ d) (x₀ : M) :
    riemannianHausdorffMeasure (g_M.warpedProdTangentSpace f hf hf₀ g_N) d
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀) =
      ENNReal.ofReal (|f x₀| ^ d) * riemannianHausdorffMeasure g_N d univ := by
  by_cases hN : Nonempty N
  · set g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
    rw [riemannianHausdorffMeasure_eq g_W d, riemannianHausdorffMeasure_eq g_N d]
    let _ : MetricSpace (WithMetric g_W) := sliceWithMetricSpace g_W
    let _ : MetricSpace (WithMetric g_N) := sliceWithMetricSpace g_N
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d))
    change (c • (Measure.hausdorffMeasure d : Measure (WithMetric g_W)))
        (toWithMetric g_W '' warpedFiberSlice N x₀) =
      ENNReal.ofReal (|f x₀| ^ d) *
        (c • (Measure.hausdorffMeasure d : Measure (WithMetric g_N))) univ
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    congr 1
    let ι : WithMetric g_N → WithMetric g_W := fun q ↦ toWithMetric g_W (x₀, q.ofWithMetric)
    have hι_range : ι '' univ = toWithMetric g_W '' warpedFiberSlice N x₀ := by
      ext p; simp only [ι, image_univ, mem_range, mem_image]
      refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨(x₀, q.ofWithMetric), mem_warpedFiberSlice_iff.mpr rfl, rfl⟩, ?_⟩
      rintro ⟨⟨x, y⟩, hx, rfl⟩; cases mem_warpedFiberSlice_iff.mp hx
      exact ⟨toWithMetric g_N y, rfl⟩
    have hc_pos : 0 < |f x₀| := abs_pos.mpr (hf₀ x₀)
    let C_lip : ℝ≥0 := ⟨|f x₀|, abs_nonneg _⟩
    have hC_coe : (C_lip : ℝ≥0∞) = ENNReal.ofReal |f x₀| := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    have hι_lip : LipschitzWith C_lip ι := fun q₁ q₂ ↦ by
      rw [IsRiemannianManifold.out (I := I.prod (𝓡 k)) (ι q₁) (ι q₂),
        IsRiemannianManifold.out (I := 𝓡 k) q₁ q₂, hC_coe]
      exact riemannianEDist_warpedFiberSlice_incl_le g_M f hf hf₀ g_N x₀ q₁ q₂
    have hle_upper : (Measure.hausdorffMeasure d : Measure (WithMetric g_W))
        (toWithMetric g_W '' warpedFiberSlice N x₀) ≤
        ENNReal.ofReal (|f x₀| ^ d) *
          (Measure.hausdorffMeasure d : Measure (WithMetric g_N)) univ := by
      have himg := hι_lip.hausdorffMeasure_image_le hd (univ : Set (WithMetric g_N))
      have hcoe : (C_lip : ℝ≥0∞) ^ d = ENNReal.ofReal (|f x₀| ^ d) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C_lip.coe_nonneg hd]; rfl
      rw [← hι_range, ← hcoe]; exact himg
    set S : Set (WithMetric g_W) := toWithMetric g_W '' warpedFiberSlice N x₀
    have hS_compact : IsCompact S := hι_range ▸ isCompact_univ.image hι_lip.continuous
    have hθ_all : ∀ θ : ℝ, 0 < θ → θ < 1 →
        ENNReal.ofReal ((θ * |f x₀|) ^ d) *
            (Measure.hausdorffMeasure d : Measure (WithMetric g_N)) univ ≤
          (Measure.hausdorffMeasure d : Measure (WithMetric g_W)) S := by
      intro θ hθ_pos hθ_lt1
      let Ω : Set (WithMetric g_W) := {w | θ * |f x₀| < |f w.ofWithMetric.1|}
      have hΩ_open : IsOpen Ω :=
        (isOpen_lt continuous_const (continuous_abs.comp hf.continuous)).preimage
          (continuous_fst.comp WithMetric.continuous_ofWithMetric)
      have hS_sub_Ω : S ⊆ Ω := by
        rintro _ ⟨⟨x, _⟩, hx, rfl⟩; cases mem_warpedFiberSlice_iff.mp hx
        exact mul_lt_of_lt_one_left hc_pos hθ_lt1
      choose rad hrad_pos hrad_sub using fun p : WithMetric g_W ↦ show ∃ r > 0,
          p ∈ S → Metric.ball p (3 * r) ⊆ Ω by
        by_cases hp : p ∈ S
        · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hΩ_open p (hS_sub_Ω hp)
          exact ⟨ε / 3, by positivity, fun _ ↦ by rwa [show 3 * (ε / 3) = ε by ring]⟩
        · exact ⟨1, zero_lt_one, fun h ↦ absurd h hp⟩
      obtain ⟨t_fin, ht_sub, ht_cov⟩ :=
        hS_compact.elim_nhds_subcover (fun p ↦ Metric.ball p (rad p)) fun p _ ↦
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad_pos p))
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :
          ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ p ∈ S, Metric.ball p (2 * r₀) ⊆ Ω := by
        by_cases htf : t_fin.Nonempty
        · refine ⟨t_fin.inf' htf rad, (Finset.lt_inf'_iff htf).mpr fun q _ ↦ hrad_pos q,
            fun p hp z hz ↦ ?_⟩
          obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht_cov hp)
          refine hrad_sub q (ht_sub q hqt) (Metric.mem_ball.mpr ?_)
          linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hpq, dist_triangle z p q,
            Finset.inf'_le rad hqt]
        · exact ⟨1, zero_lt_one, fun p hp ↦
            let ⟨q, hqt, _⟩ := mem_iUnion₂.mp (ht_cov hp); False.elim (htf ⟨q, hqt⟩)⟩
      let K : ℝ≥0 := ⟨(θ * |f x₀|)⁻¹, inv_nonneg.mpr (mul_pos hθ_pos hc_pos).le⟩
      have hK_coe : (K : ℝ≥0∞) = ENNReal.ofReal (θ * |f x₀|)⁻¹ := by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl
      have hK0 : (K : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp (inv_pos.mpr (mul_pos hθ_pos hc_pos)).ne')
      have hr₀_ed : ∀ p ∈ S, ∀ w : WithMetric g_W,
          Manifold.riemannianEDist (I.prod (𝓡 k)) p w < ENNReal.ofReal (2 * r₀) →
            θ * |f x₀| < |f w.ofWithMetric.1| := fun p hp w hw ↦ by
        rw [← IsRiemannianManifold.out (I := I.prod (𝓡 k)) p w, edist_dist, dist_comm,
          ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hw
        exact hr₀_sub p hp (Metric.mem_ball.mpr hw)
      have hshort : ∀ {q₁ q₂ : WithMetric g_N}, edist (ι q₁) (ι q₂) ≤ ENNReal.ofReal r₀ →
          edist q₁ q₂ ≤ (K : ℝ≥0∞) * edist (ι q₁) (ι q₂) := fun {q₁ q₂} hed ↦ by
        rw [IsRiemannianManifold.out (I := I.prod (𝓡 k)) (ι q₁) (ι q₂)] at hed ⊢
        rw [IsRiemannianManifold.out (I := 𝓡 k) q₁ q₂, hK_coe]
        exact riemannianEDist_local_inverse_warpedFiberSlice_le g_M f hf hf₀ g_N x₀
          hθ_pos hr₀_pos hr₀_ed hed
      have hcover := hausdorffMeasure_univ_le_of_local_short_embed ι hι_range hd hK0 hr₀_pos hshort
      have hK_inv : ENNReal.ofReal ((θ * |f x₀|) ^ d) * (K : ℝ≥0∞) ^ d = 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg K.coe_nonneg hd,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hθ_pos hc_pos).le d),
          ← Real.mul_rpow (mul_pos hθ_pos hc_pos).le K.coe_nonneg]
        change ENNReal.ofReal (((θ * |f x₀|) * (θ * |f x₀|)⁻¹) ^ d) = 1
        rw [mul_inv_cancel₀ (mul_pos hθ_pos hc_pos).ne', Real.one_rpow, ENNReal.ofReal_one]
      calc ENNReal.ofReal ((θ * |f x₀|) ^ d) *
              (Measure.hausdorffMeasure d : Measure (WithMetric g_N)) univ
          ≤ ENNReal.ofReal ((θ * |f x₀|) ^ d) *
              ((K : ℝ≥0∞) ^ d * (Measure.hausdorffMeasure d : Measure (WithMetric g_W)) S) := by
            gcongr
        _ = (ENNReal.ofReal ((θ * |f x₀|) ^ d) * (K : ℝ≥0∞) ^ d) *
              (Measure.hausdorffMeasure d : Measure (WithMetric g_W)) S := (mul_assoc _ _ _).symm
        _ = (Measure.hausdorffMeasure d : Measure (WithMetric g_W)) S := by rw [hK_inv, one_mul]
    have hle_lower : ENNReal.ofReal (|f x₀| ^ d) *
          (Measure.hausdorffMeasure d : Measure (WithMetric g_N)) univ ≤
        (Measure.hausdorffMeasure d : Measure (WithMetric g_W)) S := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hprod : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * |f x₀|) atTop (𝓝 |f x₀|) := by
        simpa only [sub_zero, one_mul] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := |f x₀|))
      refine le_of_tendsto (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (hprod.rpow_const (Or.inr hd)))
        (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_pos d)).ne'))
        (Eventually.of_forall fun n ↦ hθ_all (1 - ((n : ℝ) + 2)⁻¹) ?_ ?_)
      · have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [inv_lt_one_of_one_lt₀ hgt]
      · linarith [show 0 < ((n : ℝ) + 2)⁻¹ by positivity]
    exact le_antisymm hle_upper hle_lower
  · set g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
    rw [riemannianHausdorffMeasure_eq g_W d, riemannianHausdorffMeasure_eq g_N d]
    let _ : MetricSpace (WithMetric g_W) := sliceWithMetricSpace g_W
    let _ : MetricSpace (WithMetric g_N) := sliceWithMetricSpace g_N
    have hS0 : warpedFiberSlice N x₀ = ∅ := eq_empty_of_forall_notMem fun p _ ↦ hN ⟨p.2⟩
    have hU0 : (univ : Set (WithMetric g_N)) = ∅ :=
      eq_empty_of_forall_notMem fun q _ ↦ hN ⟨q.ofWithMetric⟩
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d))
    change (c • (Measure.hausdorffMeasure d : Measure (WithMetric g_W)))
        (toWithMetric g_W '' warpedFiberSlice N x₀) =
      ENNReal.ofReal (|f x₀| ^ d) *
        (c • (Measure.hausdorffMeasure d : Measure (WithMetric g_N))) univ
    rw [hS0, hU0, image_empty, measure_empty, measure_empty, mul_zero]

/-- **Codimension-one Riemannian area scaling of warped fiber slices over a $1$-D base.** -/
theorem riemannianArea_warpedFiberSlice_eq [CompactSpace N]
    (hdimM : Module.finrank ℝ E = 1) (x₀ : M) :
    riemannianArea (g_M.warpedProdTangentSpace f hf hf₀ g_N) (warpedFiberSlice N x₀) =
      |f x₀| ^ k * (riemannianHausdorffMeasure g_N (k : ℝ) univ).toReal := by
  have hdim : (Module.finrank ℝ (E × EuclideanSpace ℝ (Fin k)) : ℝ) - 1 = (k : ℝ) := by
    rw [Module.finrank_prod, hdimM, finrank_euclideanSpace_fin]; push_cast; ring
  rw [riemannianArea_def, hdim,
    riemannianHausdorffMeasure_warpedFiberSlice_eq g_M f hf hf₀ g_N (Nat.cast_nonneg k) x₀,
    Real.rpow_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) k)]

/-- **Strict slice area monotonicity for warped fiber slices over a $1$-dimensional base.** -/
theorem riemannianArea_warpedFiberSlice_lt_of_lt [CompactSpace N] [Nonempty N]
    (hdimM : Module.finrank ℝ E = 1) (hk : 1 ≤ k) {x₁ x₂ : M}
    (hx₁ : 0 < f x₁) (hlt : f x₁ < f x₂) :
    riemannianArea (g_M.warpedProdTangentSpace f hf hf₀ g_N) (warpedFiberSlice N x₁) <
      riemannianArea (g_M.warpedProdTangentSpace f hf hf₀ g_N) (warpedFiberSlice N x₂) := by
  rw [riemannianArea_warpedFiberSlice_eq g_M f hf hf₀ g_N hdimM x₁,
    riemannianArea_warpedFiberSlice_eq g_M f hf hf₀ g_N hdimM x₂,
    abs_of_pos hx₁, abs_of_pos (hx₁.trans hlt)]
  obtain ⟨hpos, hlt_top⟩ := riemannianHausdorffMeasure_univ_pos_and_lt_top g_N
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hx₁.le (by omega))
    (ENNReal.toReal_pos hpos.ne' hlt_top.ne)

/-- **Strict slice area monotonicity for factor-swapped warped fiber slices.** -/
theorem riemannianArea_swappedWarpedFiberSlice_lt_of_lt [CompactSpace N] [Nonempty N]
    (hdimM : Module.finrank ℝ E = 1) (hk : 1 ≤ k) {x₁ x₂ : M}
    (hx₁ : 0 < f x₁) (hlt : f x₁ < f x₂) :
    riemannianArea (swappedWarpedProdMetric g_M f hf hf₀ g_N) (swappedWarpedFiberSlice N x₁) <
      riemannianArea (swappedWarpedProdMetric g_M f hf hf₀ g_N) (swappedWarpedFiberSlice N x₂) := by
  have harea_eq (x₀ : M) :
      riemannianArea (swappedWarpedProdMetric g_M f hf hf₀ g_N) (swappedWarpedFiberSlice N x₀) =
        riemannianArea (g_M.warpedProdTangentSpace f hf hf₀ g_N) (warpedFiberSlice N x₀) := by
    let g_S := swappedWarpedProdMetric g_M f hf hf₀ g_N
    let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
    have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × E) =
        Module.finrank ℝ (E × EuclideanSpace ℝ (Fin k)) := by
      rw [Module.finrank_prod, Module.finrank_prod, add_comm]
    rw [riemannianArea_def, riemannianArea_def, hdim_eq,
      riemannianHausdorffMeasure_eq g_S, riemannianHausdorffMeasure_eq g_W]
    let _ : MetricSpace (WithMetric g_S) := sliceWithMetricSpace g_S
    let _ : MetricSpace (WithMetric g_W) := sliceWithMetricSpace g_W
    let Φ := swappedWarpedProdIsometry g_M f hf hf₀ g_N
    have hiso : Isometry Φ := fun p q ↦ by
      rw [IsRiemannianManifold.out (I := I.prod (𝓡 k)) (Φ p) (Φ q),
        IsRiemannianManifold.out (I := (𝓡 k).prod I) p q]
      exact Φ.riemannianEDist_eq p q
    have himg := image_swappedWarpedProdIsometry_swappedWarpedFiberSlice g_M f hf hf₀ g_N x₀
    let d := (Module.finrank ℝ (E × EuclideanSpace ℝ (Fin k)) : ℝ) - 1
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d))
    change ((c • (Measure.hausdorffMeasure d : Measure (WithMetric g_S)))
        (toWithMetric g_S '' swappedWarpedFiberSlice N x₀)).toReal =
      ((c • (Measure.hausdorffMeasure d : Measure (WithMetric g_W)))
        (toWithMetric g_W '' warpedFiberSlice N x₀)).toReal
    rw [smul_apply, smul_apply, ← himg,
      hiso.hausdorffMeasure_image (Or.inr Φ.surjective)]
  rw [harea_eq x₁, harea_eq x₂]
  exact riemannianArea_warpedFiberSlice_lt_of_lt g_M f hf hf₀ g_N hdimM hk hx₁ hlt

end SliceAreaMonotonicity

/-! ### 2. Concrete sinusoidal warped-product witnesses on `(ℝ / ℤ) ×_f S^n` -/

section SinusoidalWitnesses

private instance instFactZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma periodic_sinusoidalReal :
    Function.Periodic (fun t : ℝ ↦ 2 + Real.sin (2 * Real.pi * t)) (1 : ℝ) := fun t ↦ by
  simp only [mul_add, mul_one, Real.sin_add_two_pi]

/-- The smooth positive sinusoidal warping profile $f([t]) = 2 + \sin(2 \pi t)$ on
`AddCircle (1 : ℝ)`. -/
def sinusoidalAddCircleWarp : AddCircle (1 : ℝ) → ℝ := periodic_sinusoidalReal.lift

@[simp, grind =] theorem sinusoidalAddCircleWarp_coe (t : ℝ) :
    sinusoidalAddCircleWarp (t : AddCircle (1 : ℝ)) = 2 + Real.sin (2 * Real.pi * t) :=
  periodic_sinusoidalReal.lift_coe t

/-- `sinusoidalAddCircleWarp` is strictly positive everywhere on `AddCircle (1 : ℝ)`. -/
theorem sinusoidalAddCircleWarp_pos (θ : AddCircle (1 : ℝ)) : 0 < sinusoidalAddCircleWarp θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [sinusoidalAddCircleWarp_coe]; linarith [Real.neg_one_le_sin (2 * Real.pi * t)]

/-- `sinusoidalAddCircleWarp` is nowhere vanishing on `AddCircle (1 : ℝ)`. -/
theorem sinusoidalAddCircleWarp_ne_zero (θ : AddCircle (1 : ℝ)) :
    sinusoidalAddCircleWarp θ ≠ 0 := (sinusoidalAddCircleWarp_pos θ).ne'

/-- `sinusoidalAddCircleWarp` is smooth (`C^∞`). -/
theorem contMDiff_sinusoidalAddCircleWarp :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ sinusoidalAddCircleWarp := by
  have hlift : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 + Real.sin (2 * Real.pi * s)) :=
    contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  intro θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hloc := AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞ t
  let θ₀ : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  have heq : (sinusoidalAddCircleWarp ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) ∘ hloc.localInverse =ᶠ[𝓝 θ₀]
      sinusoidalAddCircleWarp :=
    Filter.eventually_of_mem (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
      fun z hz ↦ by simp only [Function.comp_apply, hloc.localInverse_right_inv hz]
  have hcomp_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (sinusoidalAddCircleWarp ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) := by
    rw [show sinusoidalAddCircleWarp ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
        fun s : ℝ ↦ 2 + Real.sin (2 * Real.pi * s) from funext sinusoidalAddCircleWarp_coe]
    exact contMDiff_iff_contDiff.mpr hlift
  have hcmd := (hcomp_sm (hloc.localInverse θ₀)).comp θ₀ hloc.contMDiffAt_localInverse
  exact hcmd.congr_of_eventuallyEq heq.symm

private theorem tangentSpaceCastModel_mgradient_sinusoidalAddCircleWarp (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ) (toWithMetric (flatAddCircleMetric (1 : ℝ)) (t : AddCircle (1 : ℝ)))
      (mgradient 𝓘(ℝ) (fun z : WithMetric (flatAddCircleMetric (1 : ℝ)) ↦
        sinusoidalAddCircleWarp z.ofWithMetric)
        (toWithMetric (flatAddCircleMetric (1 : ℝ)) (t : AddCircle (1 : ℝ)))) =
      2 * Real.pi * Real.cos (2 * Real.pi * t) := by
  let u : WithMetric (flatAddCircleMetric (1 : ℝ)) → ℝ :=
    fun z ↦ sinusoidalAddCircleWarp z.ofWithMetric
  have hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ u :=
    contMDiff_sinusoidalAddCircleWarp.comp WithMetric.contMDiff_ofWithMetric
  rw [mgradient_flatAddCircleMetric (1 : ℝ) (hu.mdifferentiableAt (by simp)),
    show (fun s : ℝ ↦ u (toWithMetric (flatAddCircleMetric (1 : ℝ)) (s : AddCircle (1 : ℝ)))) =
      fun s : ℝ ↦ 2 + Real.sin (2 * Real.pi * s) from funext sinusoidalAddCircleWarp_coe]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 + Real.sin (2 * Real.pi * s))
      (0 + Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1)) t :=
    (hasDerivAt_const _ 2).add
      ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id _).const_mul (2 * Real.pi)))
  rw [hd.deriv]; ring

/-- **Positive witness:** on `(AddCircle 1) ×_f S^n` (`1 ≤ n`) with $f([t]) = 2 + \sin(2 \pi t)$,
the fiber slice over $[1/4]$ is a closed connected minimal hypersurface. -/
theorem isClosedConnectedMinimalSubmanifold_sinusoidalWarpedFiber_quarter
    {n : ℕ} (hn : 1 ≤ n) :
    IsClosedConnectedMinimalSubmanifold (𝓘(ℝ).prod (𝓡 n))
      (WithMetric ((flatAddCircleMetric (1 : ℝ)).warpedProdTangentSpace
        sinusoidalAddCircleWarp contMDiff_sinusoidalAddCircleWarp sinusoidalAddCircleWarp_ne_zero
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE (m := ∞) le_top)))
      n
      (toWithMetric ((flatAddCircleMetric (1 : ℝ)).warpedProdTangentSpace
        sinusoidalAddCircleWarp contMDiff_sinusoidalAddCircleWarp sinusoidalAddCircleWarp_ne_zero
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
          (m := ∞) le_top)) ''
        warpedFiberSlice (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) := by
  have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by rw [mem_sphere_zero_iff_norm]; simp⟩⟩
  rw [isClosedConnectedMinimalSubmanifold_warpedFiberSlice_iff _ _ _ _ _ hn]
  apply (tangentSpaceCastModel 𝓘(ℝ) _).injective
  rw [map_zero, tangentSpaceCastModel_mgradient_sinusoidalAddCircleWarp (1 / 4 : ℝ),
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

/-- **Negative witness:** on `(AddCircle 1) ×_f S^n` (`1 ≤ n`) with $f([t]) = 2 + \sin(2 \pi t)$,
the fiber slice over `[0]` is NOT a closed minimal hypersurface. -/
theorem not_isClosedMinimalSubmanifold_sinusoidalWarpedFiber_zero
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsClosedMinimalSubmanifold (𝓘(ℝ).prod (𝓡 n))
      (WithMetric ((flatAddCircleMetric (1 : ℝ)).warpedProdTangentSpace
        sinusoidalAddCircleWarp contMDiff_sinusoidalAddCircleWarp sinusoidalAddCircleWarp_ne_zero
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE (m := ∞) le_top)))
      n
      (toWithMetric ((flatAddCircleMetric (1 : ℝ)).warpedProdTangentSpace
        sinusoidalAddCircleWarp contMDiff_sinusoidalAddCircleWarp sinusoidalAddCircleWarp_ne_zero
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE
          (m := ∞) le_top)) ''
        warpedFiberSlice (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          ((0 : ℝ) : AddCircle (1 : ℝ))) := by
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by rw [mem_sphere_zero_iff_norm]; simp⟩⟩
  rw [isClosedMinimalSubmanifold_warpedFiberSlice_iff _ _ _ _ _ hn]
  intro hgrad
  have hval := congrArg (tangentSpaceCastModel 𝓘(ℝ)
    (toWithMetric (flatAddCircleMetric (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ)))) hgrad
  rw [map_zero, tangentSpaceCastModel_mgradient_sinusoidalAddCircleWarp 0, mul_zero,
    Real.cos_zero, mul_one] at hval
  linarith [Real.pi_pos]

end SinusoidalWitnesses

end PaperLib.Geometry.Riemannian

end
