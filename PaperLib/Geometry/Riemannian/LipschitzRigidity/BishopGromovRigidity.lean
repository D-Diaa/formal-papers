/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.Riemannian.ProjectiveRoundMetric
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

import PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm
import PaperLib.Geometry.Riemannian.LipschitzRigidity.RiccatiCurvatureRigidity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Topology.Covering.Degree

/-!
# Bishop–Gromov Volume Comparison Equality Rigidity

Standard Lean axioms formalization of the **Bishop–Gromov volume comparison equality rigidity**
theorem (Gallot–Hulin–Lafontaine, Theorem 4.20) on complete connected boundaryless smooth
Riemannian manifolds `(M, g)` of dimension `n ≥ 2` with `Ric ≥ (n - 1) g` and `Vol(M) ≥ V_1(π)`:

1. **Small-ball volume equality**: at every basepoint `p : M`, `Vol(B(p, r)) = V_1(r)` for all
   `r ∈ (0, π + 1)`.
2. **Radial area density equality**: on any normal ball `B(p, r₀)` (`0 < r₀ < min 1 (π / 2)`),
   `radialAreaDensity I M p v r = (Real.sin r)^(n - 1)` for every unit tangent vector `v` and
   every `r ∈ (0, r₀)`.
3. **Matrix Riccati rigidity → constant sectional curvature `1`**: via
   `hasConstantSectionalCurvature_one_of_radialAreaDensity_eq_sin_pow`, `Ric ≥ (n - 1) g` and
   `V_1(π) ≤ Vol(M)` imply constant sectional curvature `1`.
4. **Covering degree `1` → global Riemannian isometry with `Sⁿ`**: applying
   `exists_spherical_covering_of_isConstantCurvatureTensor` yields a `d`-sheeted Riemannian covering
   `Sⁿ → M`; `Vol(Sⁿ) = d · Vol(M)` forces `d = 1`, giving `RiemannianIsometry` with `Sⁿ`.
5. **Witnesses and sharpness**: round unit sphere positive witness (`Sⁿ`, `n ≥ 2`) and real
   projective space sharpness witness (`RPⁿ`, `n ≥ 2`, with `Ric = (n - 1) g`,
   `Vol(RPⁿ) = V_1(π) / 2 < V_1(π)`, and `RPⁿ ≄ₜ Sⁿ`).

## Main declarations

* `TauCeti.Manifold.riemannianVolume_ball_eq_modelBallVolume_of_le_riemannianVolume`: small-ball
  volume equality `Vol(B(p, r)) = V_1(r)` under `Ric ≥ (n - 1) g` and `V_1(π) ≤ Vol(M)`.
* `TauCeti.Manifold.radialAreaDensity_eq_sin_pow_of_le_riemannianVolume`: pointwise radial area
  density equality on normal balls.
* `TauCeti.Manifold.hasConstantSectionalCurvature_one_of_le_riemannianVolume`: constant sectional
  curvature `1` under `Ric ≥ (n - 1) g` and `V_1(π) ≤ Vol(M)`.
* `TauCeti.Manifold.exists_riemannianIsometry_sphere_of_ricci_ge_of_le_riemannianVolume`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphere_of_ricci_ge_of_riemannianVolume_eq`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphere_of_ricci_ge_of_roundSphereVolume_le`,
  `exists_riemannianIsometry_sphere_of_ricci_ge_of_riemannianVolume_eq_roundSphereVolume`
  (Bishop–Gromov equality rigidity theorems: `M` globally Riemannian isometric to `Sⁿ`).
* `TauCeti.Manifold.bishopGromovRigidity_sphere_witness`,
  `TauCeti.Manifold.bishopGromovRigidity_projective_sharpness_witness`: round sphere positive
  witness and `RPⁿ` half-volume sharpness witness.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Small-ball volume equality, radial area density equality, and constant curvature `1` -/

section SmallBallAndDensity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Under `Ric ≥ (n - 1) g` (`n ≥ 2`) and `V_1(π) ≤ Vol(M)`, every geodesic ball `B(p, r)` with
`0 < r < π + 1` satisfies `Vol(B(p, r)) = V_1(r)`. -/
theorem riemannianVolume_ball_eq_modelBallVolume_of_le_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : modelBallVolume (Module.finrank ℝ E) 1 Real.pi ≤
      (TauCeti.riemannianVolume I M).real Set.univ)
    (p : M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.pi + 1) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p r) =
      modelBallVolume (Module.finrank ℝ E) 1 r := by
  have hRic1 : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (1 : ℝ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
    simpa only [mul_one] using hRic x w
  have huniv_ball : Set.univ = Metric.ball p (Real.pi + 1) := by
    ext q
    simp only [Set.mem_univ, Metric.mem_ball, true_iff, dist_comm]
    have hdist := dist_le_pi_div_sqrt_of_ricci_ge hdim one_pos hRic1 p q
    rw [Real.sqrt_one, div_one] at hdist
    linarith
  have hrad_pi1 : modelBallRadius 1 (Real.pi + 1) = modelBallRadius 1 Real.pi := by
    rw [modelBallRadius_of_pos one_pos (by linarith [Real.pi_pos]),
      modelBallRadius_of_pos one_pos Real.pi_pos.le, Real.sqrt_one, div_one,
      min_eq_right (by linarith), min_self]
  have hV_pi1 : modelBallVolume (Module.finrank ℝ E) 1 (Real.pi + 1) =
      modelBallVolume (Module.finrank ℝ E) 1 Real.pi := by
    rw [modelBallVolume_def, modelBallVolume_def, hrad_pi1]
  have hle_pi : (TauCeti.riemannianVolume I M).real Set.univ ≤
      modelBallVolume (Module.finrank ℝ E) 1 Real.pi := by
    simpa only [Real.sqrt_one, div_one] using
      riemannianVolume_univ_le_sphere hdim one_pos hRic1 p
  have hball_pi1 : (TauCeti.riemannianVolume I M).real (Metric.ball p (Real.pi + 1)) =
      modelBallVolume (Module.finrank ℝ E) 1 (Real.pi + 1) := by
    rw [← huniv_ball, hV_pi1]
    exact le_antisymm hle_pi hVol
  have hanti := riemannianVolume_ball_div_modelBallVolume_antitoneOn hdim hRic1 p
    hr0 (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi + 1) hr1.le
  have hVr : 0 < modelBallVolume (Module.finrank ℝ E) 1 r :=
    modelBallVolume_pos (by omega) hr0
  have hVpi1_pos : 0 < modelBallVolume (Module.finrank ℝ E) 1 (Real.pi + 1) :=
    modelBallVolume_pos (by omega) (by linarith [Real.pi_pos])
  change (TauCeti.riemannianVolume I M).real (Metric.ball p (Real.pi + 1)) /
      modelBallVolume (Module.finrank ℝ E) 1 (Real.pi + 1) ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball p r) /
        modelBallVolume (Module.finrank ℝ E) 1 r at hanti
  rw [hball_pi1, div_self hVpi1_pos.ne', le_div_iff₀ hVr, one_mul] at hanti
  exact le_antisymm (riemannianVolume_ball_le_modelBallVolume hdim hRic1 p hr0.le) hanti

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_radialAreaDensity (p : M) (v : TangentSpace I p) :
    Continuous (fun r : ℝ ↦ radialAreaDensity I M p v r) := by
  let e := tangentEquivEuclidean (I := I) p
  have heq : (fun r : ℝ ↦ radialAreaDensity I M p v r) = fun r ↦
      r ^ (Module.finrank ℝ E - 1) *
        LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
          (e (r • e.symm v))).toLinearMap := funext fun r ↦ by
    rw [radialAreaDensity_def, map_smul, e.apply_symm_apply]
  rw [heq]
  exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
    (continuous_id.smul continuous_const))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma continuousOn_radialAreaDensity_prod (p : M) :
    Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 × ℝ ↦
      radialAreaDensity I M p (tangentEquivEuclidean (I := I) p z.1.1) z.2) := by
  let e := tangentEquivEuclidean (I := I) p
  have heq : (fun z : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 × ℝ ↦
        radialAreaDensity I M p (e z.1.1) z.2) =
      fun z ↦ z.2 ^ (Module.finrank ℝ E - 1) *
        LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
          (e (z.2 • z.1.1))).toLinearMap := funext fun z ↦ by
    rw [radialAreaDensity_def, map_smul]
  rw [heq]
  exact (continuous_snd.pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))

private lemma toSphere_univ_toReal_eq {n : ℕ} (hn : 1 ≤ n) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ).toReal =
      unitSphereVolume n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_real_apply_univ
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin, Measure.real] at h1
  have hzero := modelBallVolume_zero_curvature hn zero_le_one
  rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl zero_le_one] at hzero
  simp_rw [modelSine_zero_left] at hzero
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [integral_pow, zero_pow (by omega), sub_zero, one_pow, hn1, one_div,
    mul_inv_eq_iff_eq_mul₀ (by positivity)] at hzero
  have h2 : ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ).toReal =
      (n : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      finrank_euclideanSpace_fin]
  linarith

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma lt_cutTime_of_isNormalDomain {p : M} {r₀ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r₀)) {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 r₀) :
    ENNReal.ofReal r < cutTime I M p v := by
  obtain ⟨r', hrr', hrr'₀⟩ := exists_between hr.2
  have hmem : r' • v ∈ Metric.ball (0 : TangentSpace I p) r₀ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr.1.trans hrr').le, hv, mul_one]
    exact hrr'₀
  have hdist : dist p (riemannianExp I M p (r' • v)) = r' := by
    rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem, norm_smul,
      Real.norm_of_nonneg (hr.1.trans hrr').le, hv, mul_one]
  exact ((ENNReal.ofReal_lt_ofReal_iff (hr.1.trans hrr')).mpr hrr').trans_le
    (le_cutTime_of_dist_eq (hr.1.trans hrr').le hdist)

/-- Under `Ric ≥ (n - 1) g` (`n ≥ 2`) and `V_1(π) ≤ Vol(M)`, on any normal ball `ball 0 r₀`
at `p` with `0 < r₀ ≤ min 1 (π / 2)`, the radial area density satisfies
`radialAreaDensity I M p v r = (Real.sin r)^(n - 1)` for every unit vector `v : TangentSpace I p`
and every `r ∈ Ioo 0 r₀`. -/
theorem radialAreaDensity_eq_sin_pow_of_le_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : modelBallVolume (Module.finrank ℝ E) 1 Real.pi ≤
      (TauCeti.riemannianVolume I M).real Set.univ)
    (p : M) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ min 1 (Real.pi / 2))
    (hU : IsNormalDomain I M p (Metric.ball 0 r₀))
    {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo 0 r₀) :
    radialAreaDensity I M p v r = (Real.sin r) ^ (Module.finrank ℝ E - 1) := by
  let n := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin n)
  let e := tangentEquivEuclidean (I := I) p
  have hr₀_pi : r₀ ≤ Real.pi / 2 := hr₀_le.trans (min_le_right _ _)
  have hr₀_lt_pi1 : r₀ < Real.pi + 1 := by linarith [Real.pi_pos]
  have hRic1 : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * (1 : ℝ) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w :=
    fun x w ↦ by simpa only [mul_one] using hRic x w
  have hball_eq := riemannianVolume_ball_eq_modelBallVolume_of_le_riemannianVolume
    hdim hRic hVol p hr₀ hr₀_lt_pi1
  have hball_enn : TauCeti.riemannianVolume I M (Metric.ball p r₀) =
      ENNReal.ofReal (modelBallVolume n 1 r₀) := by
    have hfin : TauCeti.riemannianVolume I M (Metric.ball p r₀) ≠ ⊤ := by
      have : ProperSpace M := properSpace_of_completeSpace I
      exact measure_ball_ne_top
    rw [← hball_eq, Measure.real, ENNReal.ofReal_toReal hfin]
  have hrad_eq : modelBallRadius 1 r₀ = r₀ := by
    rw [modelBallRadius_of_pos one_pos hr₀.le, Real.sqrt_one, div_one,
      min_eq_left (by linarith [Real.pi_pos])]
  have hsin_nn : ∀ t ∈ Set.Icc (0 : ℝ) r₀, 0 ≤ Real.sin t := fun t ht ↦
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
  have hsin_eq_mod : ∀ t, modelSine 1 t = Real.sin t := fun t ↦ by
    simp [modelSine_of_pos one_pos]
  let g : sphere (0 : F) 1 × ℝ → ℝ := fun z ↦
    (Real.sin z.2) ^ (n - 1) - radialAreaDensity I M p (e z.1.1) z.2
  have hg_cont : Continuous g :=
    ((Real.continuous_sin.pow _).comp continuous_snd).sub (continuousOn_radialAreaDensity_prod p)
  have hg_nn : ∀ u : sphere (0 : F) 1, ∀ t ∈ Set.Ioo (0 : ℝ) r₀, 0 ≤ g (u, t) := fun u t ht ↦ by
    have hu : ‖e u.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp u.2]
    have hcut := lt_cutTime_of_isNormalDomain hU hu ht
    have hle := radialAreaDensity_le_modelSine_pow hdim hRic1 p hu ht.1 hcut
    rw [hsin_eq_mod] at hle
    exact sub_nonneg.mpr hle
  let μS : Measure (sphere (0 : F) 1) := (volume : Measure F).toSphere
  let μR : Measure ℝ := volume
  have h_eq_lint : ∫⁻ z in Set.univ ×ˢ Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g z) ∂(μS.prod μR) =
      0 := by
    have hg_meas : Measurable fun z : sphere (0 : F) 1 × ℝ ↦ ENNReal.ofReal (g z) :=
      ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable
    rw [setLIntegral_prod _ hg_meas.aemeasurable]
    have h_inner_eq : ∀ u : sphere (0 : F) 1,
        (∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..r₀, (Real.sin t) ^ (n - 1)) -
            ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (radialAreaDensity I M p (e u.1) t) := by
      intro u
      have hu : ‖e u.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp u.2]
      have h_int_sin : IntervalIntegrable (fun t ↦ (Real.sin t) ^ (n - 1)) volume 0 r₀ :=
        (Real.continuous_sin.pow _).intervalIntegrable 0 r₀
      have h_int_A : IntervalIntegrable (fun t ↦ radialAreaDensity I M p (e u.1) t) volume 0 r₀ :=
        (continuous_radialAreaDensity p (e u.1)).intervalIntegrable 0 r₀
      have h_int_g : IntegrableOn (fun t ↦ g (u, t)) (Set.Ioc 0 r₀) volume :=
        (h_int_sin.sub h_int_A).1
      have h_A_enn : ∫⁻ t in Set.Ioo (0 : ℝ) r₀,
          ENNReal.ofReal (radialAreaDensity I M p (e u.1) t) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..r₀, radialAreaDensity I M p (e u.1) t) := by
        rw [intervalIntegral.integral_of_le hr₀.le,
          ofReal_integral_eq_lintegral_ofReal h_int_A.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
              radialAreaDensity_nonneg p (e u.1) ht.1.le),
          ← restrict_Ioo_eq_restrict_Ioc]
      have h_nonneg_A : 0 ≤ ∫ t in (0 : ℝ)..r₀, radialAreaDensity I M p (e u.1) t :=
        intervalIntegral.integral_nonneg hr₀.le fun t ht ↦ radialAreaDensity_nonneg p (e u.1) ht.1
      have h_g_nn_ioc : ∀ t ∈ Set.Ioc (0 : ℝ) r₀, 0 ≤ g (u, t) := fun t ht ↦ by
        rcases ht.2.eq_or_lt with rfl | htr
        · have h_tend : Tendsto (fun s ↦ g (u, s)) (𝓝[<] t) (𝓝 (g (u, t))) :=
            (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          exact ge_of_tendsto h_tend (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀) fun s hs ↦
            hg_nn u s hs)
        · exact hg_nn u t ⟨ht.1, htr⟩
      rw [h_A_enn, ← ENNReal.ofReal_sub _ h_nonneg_A,
        ← intervalIntegral.integral_sub h_int_sin h_int_A,
        intervalIntegral.integral_of_le hr₀.le,
        ofReal_integral_eq_lintegral_ofReal h_int_g
          (ae_restrict_of_forall_mem measurableSet_Ioc h_g_nn_ioc),
        ← restrict_Ioo_eq_restrict_Ioc]
    have h_diff_eq : ∀ u : sphere (0 : F) 1,
        (∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR) +
          ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (radialAreaDensity I M p (e u.1) t) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..r₀, (Real.sin t) ^ (n - 1)) := fun u ↦ by
      rw [h_inner_eq u]
      have h_le : ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (radialAreaDensity I M p (e u.1) t) ≤
          ENNReal.ofReal (∫ t in (0 : ℝ)..r₀, (Real.sin t) ^ (n - 1)) := by
        have h_int_sin : IntervalIntegrable (fun t ↦ (Real.sin t) ^ (n - 1)) volume 0 r₀ :=
          (Real.continuous_sin.pow _).intervalIntegrable 0 r₀
        rw [intervalIntegral.integral_of_le hr₀.le,
          ofReal_integral_eq_lintegral_ofReal h_int_sin.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
              pow_nonneg (hsin_nn t ⟨ht.1.le, ht.2⟩) _),
          ← restrict_Ioo_eq_restrict_Ioc]
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) r₀
        · simp only [Set.indicator_of_mem ht]
          exact ENNReal.ofReal_le_ofReal (by
            have := hg_nn u t ht; dsimp only [g] at this; linarith)
        · simp only [Set.indicator_of_notMem ht, le_refl]
      exact tsub_add_cancel_of_le h_le
    have h_sum_ball :
        (∫⁻ u in Set.univ, ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR ∂μS) +
        TauCeti.riemannianVolume I M (Metric.ball p r₀) =
        ENNReal.ofReal (modelBallVolume n 1 r₀) := by
      have hpol := riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p r₀
      have hpol' : TauCeti.riemannianVolume I M (Metric.ball p r₀) =
          ∫⁻ u in Set.univ, ∫⁻ t in Set.Ioo (0 : ℝ) r₀,
            ENNReal.ofReal (radialAreaDensity I M p (e u.1) t) ∂volume ∂μS := by
        rw [hpol, Measure.restrict_univ]
        refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hu : ‖e u.1‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp u.2]
        rw [ite_eq_left (lt_cutTime_of_isNormalDomain hU hu ht)]
      have hmeas1 : Measurable fun u : sphere (0 : F) 1 ↦
          ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR := by
        have hcomp : (fun u : sphere (0 : F) 1 ↦
              ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR) =
            fun u ↦ ∫⁻ t, (Set.univ ×ˢ Set.Ioo (0 : ℝ) r₀).indicator
              (fun z : sphere (0 : F) 1 × ℝ ↦ ENNReal.ofReal (g z)) (u, t) ∂μR :=
          funext fun u ↦ by
            rw [← lintegral_indicator measurableSet_Ioo (fun t ↦ ENNReal.ofReal (g (u, t)))]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht : t ∈ Set.Ioo (0 : ℝ) r₀
            · simp [Set.indicator_of_mem, ht]
            · simp [Set.indicator_of_notMem, ht]
        rw [hcomp]
        exact Measurable.lintegral_prod_right
          ((ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable).indicator
            (MeasurableSet.univ.prod measurableSet_Ioo))
      rw [hpol', ← lintegral_add_left hmeas1]
      simp_rw [h_diff_eq]
      rw [setLIntegral_const, modelBallVolume_def, hrad_eq,
        ENNReal.ofReal_mul (unitSphereVolume_pos (by omega)).le, mul_comm,
        ← toSphere_univ_toReal_eq (by omega), ENNReal.ofReal_toReal (measure_ne_top μS _)]
      congr 2
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hsin_eq_mod]
    rw [hball_enn] at h_sum_ball
    have h_sum_ball' : ENNReal.ofReal (modelBallVolume n 1 r₀) +
        (∫⁻ u in Set.univ, ∫⁻ t in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (g (u, t)) ∂μR ∂μS) =
        ENNReal.ofReal (modelBallVolume n 1 r₀) + 0 := by
      rw [add_comm, add_zero]; exact h_sum_ball
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h_sum_ball'
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have _ : (μS.prod μR).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  have h_ae_on : (fun z : sphere (0 : F) 1 × ℝ ↦ ENNReal.ofReal (g z)) =ᵐ[(μS.prod μR).restrict
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) r₀)] 0 :=
    (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable)).mp
      h_eq_lint
  have h_eqOn := Measure.eqOn_open_of_ae_eq h_ae_on (isOpen_univ.prod isOpen_Ioo)
    (ENNReal.continuous_ofReal.comp hg_cont).continuousOn continuousOn_const
  let u₀ : sphere (0 : F) 1 :=
    ⟨e.symm v, mem_sphere_zero_iff_norm.mpr (by rw [e.symm.norm_map, hv])⟩
  have hgu : ENNReal.ofReal (g (u₀, r)) = 0 := h_eqOn ⟨mem_univ u₀, hr⟩
  rw [ENNReal.ofReal_eq_zero] at hgu
  have hnn : 0 ≤ g (u₀, r) := hg_nn u₀ r hr
  have hg0 : g (u₀, r) = 0 := le_antisymm hgu hnn
  dsimp only [g, u₀] at hg0
  rw [e.apply_symm_apply] at hg0
  linarith

/-- Under `Ric ≥ (n - 1) g` (`n ≥ 2`) and `V_1(π) ≤ Vol(M)`, `(M, g)` has constant sectional
curvature `1` everywhere. -/
theorem hasConstantSectionalCurvature_one_of_le_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : modelBallVolume (Module.finrank ℝ E) 1 Real.pi ≤
      (TauCeti.riemannianVolume I M).real Set.univ) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1 :=
  hasConstantSectionalCurvature_one_of_radialAreaDensity_eq_sin_pow hdim hRic
    (fun p {_} hr₀ hr₀_le hU {_} hv _ hr ↦
      radialAreaDensity_eq_sin_pow_of_le_riemannianVolume hdim hRic hVol p hr₀ hr₀_le hU hv hr)

end SmallBallAndDensity

/-! ### 2. Covering degree `1` and global `RiemannianIsometry` with `Sⁿ` -/

private lemma riemannianVolume_univ_eq_card_fiber_mul_of_isCoveringMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [CompactSpace M'] [T2Space M']
    [IsManifold I ∞ M'] [RiemannianBundle (fun y : M' ↦ TangentSpace I y)]
    [MeasurableSpace M'] [BorelSpace M']
    [IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace J x)]
    (hdim_eq : Module.finrank ℝ E' = Module.finrank ℝ E)
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    (hsurj : Surjective proj) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ x : M, Nat.card (proj ⁻¹' {x}) = d) ∧
      TauCeti.riemannianTotalVolume I M' = (d : ℝ) * TauCeti.riemannianTotalVolume J M := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hfin_fib : ∀ x : M, (proj ⁻¹' {x}).Finite := fun x ↦ by
    have hc : IsCompact (proj ⁻¹' {x}) := (isClosed_singleton.preimage hcov.continuous).isCompact
    have hd : DiscreteTopology (proj ⁻¹' {x}) := (hcov x).discreteTopology_fiber
    exact hc.finite ⟨hd⟩
  let _ : Finite (proj ⁻¹' {x₀}) := (hfin_fib x₀).to_subtype
  let d : ℕ := Nat.card (proj ⁻¹' {x₀})
  have hd_pos : 1 ≤ d := by
    obtain ⟨y₀, hy₀⟩ := hsurj x₀
    let _ : Nonempty (proj ⁻¹' {x₀}) := ⟨⟨y₀, hy₀⟩⟩
    exact Nat.card_pos
  have hdeg : ∀ x : M, Nat.card (proj ⁻¹' {x}) = d := fun x ↦
    (hcov.isLocallyConstant_natCard_fiber).apply_eq_of_preconnectedSpace x x₀
  have hld : IsLocalDiffeomorph I J ∞ proj :=
    isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hloc.isInvertible_mfderiv
  have h_open_cov : ∀ x : M, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt H' x).source ∧
      ∃ (t : Bundle.Trivialization (proj ⁻¹' {x}) proj),
        U ⊆ t.baseSet ∧
        (∀ a : proj ⁻¹' {x},
          ContMDiffOn J I ∞ (fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)) t.baseSet) ∧
        ∀ a : proj ⁻¹' {x},
          (fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)) '' U ⊆
            (chartAt H (a : M')).source := by
    intro x
    obtain ⟨t₀, hx_t₀, ht₀_val, ht₀_sm⟩ :=
      hcov.exists_trivialization_contMDiffOn_symm hld (hsurj x)
    have hfin_x : Finite (proj ⁻¹' {x}) := (hfin_fib x).to_subtype
    let V_a : proj ⁻¹' {x} → Set M := fun a ↦
      (fun z ↦ t₀.toOpenPartialHomeomorph.symm (z, a)) ⁻¹' (chartAt H (a : M')).source
    have hVa_open : ∀ a : proj ⁻¹' {x}, IsOpen (V_a a ∩ t₀.baseSet) := fun a ↦ by
      have hcont : ContinuousOn (fun z ↦ t₀.toOpenPartialHomeomorph.symm (z, a)) t₀.baseSet :=
        (ht₀_sm a).continuousOn
      have hopen : IsOpen ((t₀.baseSet) ∩ V_a a) :=
        hcont.isOpen_inter_preimage t₀.open_baseSet (chartAt H (a : M')).open_source
      simpa only [Set.inter_comm] using hopen
    let U : Set M := (chartAt H' x).source ∩ ⋂ a : proj ⁻¹' {x}, (V_a a ∩ t₀.baseSet)
    have hU_open : IsOpen U :=
      (chartAt H' x).open_source.inter (isOpen_iInter_of_finite hVa_open)
    have hx_U : x ∈ U := by
      refine ⟨mem_chart_source H' x, Set.mem_iInter.mpr fun a ↦ ⟨?_, hx_t₀⟩⟩
      change t₀.toOpenPartialHomeomorph.symm (x, a) ∈ (chartAt H (a : M')).source
      rw [ht₀_val a]
      exact mem_chart_source H (a : M')
    have hU_sub_t₀ : U ⊆ t₀.baseSet := fun z hz ↦ by
      obtain ⟨y₀, hy₀⟩ := hsurj x
      exact (Set.mem_iInter.mp hz.2 ⟨y₀, hy₀⟩).2
    refine ⟨U, hU_open, hx_U, fun _ hz ↦ hz.1, t₀, hU_sub_t₀, ht₀_sm, fun a y hy ↦ ?_⟩
    obtain ⟨z, hzU, rfl⟩ := hy
    exact (Set.mem_iInter.mp hzU.2 a).1
  choose U hU_open hxU hU_chart t hU_sub_t ht_sm _ using h_open_cov
  obtain ⟨tfin, hcovM⟩ := isCompact_univ.elim_finite_subcover
    U hU_open fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let xs : Fin tfin.card → M := fun i ↦ (tfin.equivFin.symm i : M)
  let D : Fin tfin.card → Set M := fun i ↦
    U (xs i) \ (⋃ j : Fin tfin.card, ⋃ (_ : j < i), U (xs j))
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦
    (hU_open (xs i)).measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hU_open (xs j)).measurableSet)
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun z hzi hzj ↦ hzj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hzi.1⟩)
  have hD_union : ⋃ i, D i = Set.univ := by
    ext z
    refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
    have hzU : ∃ i : Fin tfin.card, z ∈ U (xs i) := by
      obtain ⟨x, hx_tfin, hzx⟩ := Set.mem_iUnion₂.mp (hcovM (Set.mem_univ z))
      exact ⟨tfin.equivFin ⟨x, hx_tfin⟩, by simpa [xs] using hzx⟩
    classical
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < tfin.card, z ∈ U (xs ⟨k, hk⟩)
    have hP : ∃ k, P k := let ⟨i, hi⟩ := hzU; ⟨i.1, i.2, hi⟩
    let i₀ := Nat.find hP
    obtain ⟨hi₀_lt, hzi₀⟩ := Nat.find_spec hP
    refine Set.mem_iUnion.mpr ⟨⟨i₀, hi₀_lt⟩, hzi₀, ?_⟩
    intro hmem
    obtain ⟨j, hj_lt, hzj⟩ := Set.mem_iUnion₂.mp hmem
    exact Nat.find_min hP hj_lt ⟨lt_trans hj_lt hi₀_lt, hzj⟩
  have hD_sub_U : ∀ i, D i ⊆ U (xs i) := fun i _ hz ↦ hz.1
  have h_sheet_vol : ∀ (i : Fin tfin.card) (a : proj ⁻¹' {xs i}),
      TauCeti.riemannianVolume I M' ((fun z ↦ (t (xs i)).toOpenPartialHomeomorph.symm (z, a)) ''
        D i) = TauCeti.riemannianVolume J M (D i) := by
    intro i a
    let x := xs i
    let s := fun z : M ↦ (t x).toOpenPartialHomeomorph.symm (z, a)
    let S_a : Set M' := s '' D i
    have hDi_sub_t : D i ⊆ (t x).baseSet := (hD_sub_U i).trans (hU_sub_t x)
    have hDi_sub_chart : D i ⊆ (chartAt H' x).source := (hD_sub_U i).trans (hU_chart x)
    have hs_inj : InjOn s (D i) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 : proj (s z₁) = z₁ := (t x).proj_symm_apply' (hDi_sub_t hz₁)
      have h2 : proj (s z₂) = z₂ := (t x).proj_symm_apply' (hDi_sub_t hz₂)
      rw [← h1, ← h2, heq]
    have hs_diff : ∀ z ∈ D i, MDifferentiableAt J I s z := fun z hzD ↦
      ((ht_sm x a).mdifferentiableOn (by simp) z (hDi_sub_t hzD)).mdifferentiableAt
        ((t x).open_baseSet.mem_nhds (hDi_sub_t hzD))
    have hs_inner : ∀ z ∈ D i, ∀ u w : TangentSpace J z,
        ⟪mfderiv J I s z u, mfderiv J I s z w⟫_ℝ = ⟪u, w⟫_ℝ := fun z hzD u w ↦ by
      have hp_s : proj ∘ s =ᶠ[𝓝 z] id := by
        filter_upwards [(t x).open_baseSet.mem_nhds (hDi_sub_t hzD)] with y hy
        exact (t x).proj_symm_apply' hy
      have hp_sz : proj (s z) = z := (t x).proj_symm_apply' (hDi_sub_t hzD)
      have hcomp_mf : mfderiv J J (proj ∘ s) z =
          (tangentSpaceCast J (id z) ((proj ∘ s) z)).toContinuousLinearMap := by
        rw [hp_s.mfderiv_eq, mfderiv_id]
        have h_cast_self : ∀ {q : M} (hq : id z = q),
            (tangentSpaceCast J (id z) q).toContinuousLinearMap.comp
              (ContinuousLinearMap.id ℝ (TangentSpace J z)) =
            (tangentSpaceCast J (id z) q).toContinuousLinearMap := by
          rintro q rfl; ext v; rfl
        exact h_cast_self hp_sz.symm
      have hcomp1 := mfderiv_comp z (hloc.mdifferentiableAt (s z)) (hs_diff z hzD)
      change mfderiv J J (proj ∘ s) z = _ at hcomp1
      rw [hcomp_mf] at hcomp1
      have h_id_eq : ∀ {q : M} (hq : q = z)
          (L : TangentSpace J z →L[ℝ] TangentSpace J q),
          ((tangentSpaceCast J z q).toContinuousLinearMap = L) →
          tangentSpaceCast J q z (L u) = u ∧
          tangentSpaceCast J q z (L w) = w := by
        rintro q rfl L hL; rw [← hL]; exact ⟨rfl, rfl⟩
      obtain ⟨hproj_u, hproj_w⟩ := h_id_eq hp_sz _ hcomp1
      have hcast_inner : ∀ {q : M} (hq : q = z) (a b : TangentSpace J q),
          ⟪tangentSpaceCast J q z a, tangentSpaceCast J q z b⟫_ℝ = ⟪a, b⟫_ℝ := by
        rintro q rfl a b; rfl
      have hloc_sz := hloc.inner_mfderiv (s z) (mfderiv J I s z u) (mfderiv J I s z w)
      rw [← hloc_sz]
      conv_rhs => rw [← hproj_u, ← hproj_w, hcast_inner hp_sz]
      rfl
    have hJ1 : IsManifold J 1 M := (inferInstance : IsManifold J ∞ M).of_le (by simp)
    have hI1 : IsManifold I 1 M' := (inferInstance : IsManifold I ∞ M').of_le (by simp)
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    let _ : MeasurableSpace E' := borel E'
    let _ : BorelSpace E' := ⟨rfl⟩
    let fE : E' → M' := s ∘ (extChartAt J x).symm
    let Ω : Set E' := (extChartAt J x) '' D i
    have hΩ_meas : MeasurableSet Ω :=
      (hD_meas i).image_extChartAt x (by rwa [extChartAt_source])
    have h_fE_apply : ∀ z ∈ D i, fE (extChartAt J x z) = s z := fun z hzD ↦ by
      dsimp only [fE, Function.comp_apply]
      rw [(extChartAt J x).left_inv (by rw [extChartAt_source]; exact hDi_sub_chart hzD)]
    have hfE_img : fE '' Ω = S_a := by
      ext y
      simp only [Ω, Set.mem_image, S_a]
      constructor
      · rintro ⟨w, ⟨z, hzD, rfl⟩, rfl⟩
        exact ⟨z, hzD, (h_fE_apply z hzD).symm⟩
      · rintro ⟨z, hzD, rfl⟩
        exact ⟨extChartAt J x z, ⟨z, hzD, rfl⟩, h_fE_apply z hzD⟩
    have hfE_inj : InjOn fE Ω := by
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
      rw [h_fE_apply z₁ hz₁, h_fE_apply z₂ hz₂] at heq
      rw [hs_inj hz₁ hz₂ heq]
    have hfE_diff : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, E') I fE w := by
      rintro _ ⟨z, hzD, rfl⟩
      have hz_tgt : extChartAt J x z ∈ (extChartAt J x).target :=
        (extChartAt J x).map_source (by rw [extChartAt_source]; exact hDi_sub_chart hzD)
      have hsymm_wdiff : MDifferentiableWithinAt 𝓘(ℝ, E') J (extChartAt J x).symm
          (Set.range J) (extChartAt J x z) :=
        mdifferentiableWithinAt_extChartAt_symm hz_tgt
      have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E') J (extChartAt J x).symm (extChartAt J x z) := by
        rwa [J.range_eq_univ, mdifferentiableWithinAt_univ] at hsymm_wdiff
      have hz_inv : (extChartAt J x).symm (extChartAt J x z) = z :=
        (extChartAt J x).left_inv (by rw [extChartAt_source]; exact hDi_sub_chart hzD)
      have hs_at_symm : MDifferentiableAt J I s ((extChartAt J x).symm (extChartAt J x z)) := by
        rw [hz_inv]; exact hs_diff z hzD
      exact hs_at_symm.comp (extChartAt J x z) hsymm_diff
    have hcov_lhs := Module.Basis.setLIntegral_riemannianVolume_image_of_injOn
      (I := I) (M := M') (F := E') (Module.finBasis ℝ E') hdim_eq hΩ_meas
      hfE_inj hfE_diff (fun _ ↦ 1)
    rw [hfE_img, setLIntegral_one] at hcov_lhs
    have hcov_rhs := TauCeti.setLIntegral_riemannianVolume_of_subset
      (I := J) (M := M) (α := x) hDi_sub_chart (hD_meas i) (fun _ ↦ 1)
    rw [setLIntegral_one] at hcov_rhs
    rw [hcov_lhs, hcov_rhs]
    refine setLIntegral_congr_fun hΩ_meas ?_
    rintro _ ⟨z, hzD, rfl⟩
    simp only [mul_one]
    congr 1
    have hz_src : z ∈ (chartAt H' x).source := hDi_sub_chart hzD
    have h_inv_z : (extChartAt J x).symm (extChartAt J x z) = z :=
      (extChartAt J x).left_inv (by rwa [extChartAt_source])
    have hjac_eq :
        TauCeti.riemannianJacobian (I := I) (Module.finBasis ℝ E') fE (extChartAt J x z) =
        TauCeti.chartVolumeDensity (I := J) x z := by
      let b := Module.finBasis ℝ E'
      let D_symm : TangentSpace 𝓘(ℝ, E') (extChartAt J x z) →L[ℝ] TangentSpace J z :=
        (tangentSpaceCast J ((extChartAt J x).symm (extChartAt J x z)) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, E') J (extChartAt J x).symm (extChartAt J x z))
      have h_symm_inner : ∀ i j : Fin (Module.finrank ℝ E'),
          ⟪mfderiv 𝓘(ℝ, E') I fE (extChartAt J x z) (b i),
            mfderiv 𝓘(ℝ, E') I fE (extChartAt J x z) (b j)⟫_ℝ =
          ⟪D_symm (b i), D_symm (b j)⟫_ℝ := fun i j ↦ by
        have hz_tgt : extChartAt J x z ∈ (extChartAt J x).target :=
          (extChartAt J x).map_source (by rwa [extChartAt_source])
        have hsymm_wdiff : MDifferentiableWithinAt 𝓘(ℝ, E') J (extChartAt J x).symm
            (Set.range J) (extChartAt J x z) :=
          mdifferentiableWithinAt_extChartAt_symm hz_tgt
        have hsymm_diff :
            MDifferentiableAt 𝓘(ℝ, E') J (extChartAt J x).symm (extChartAt J x z) := by
          rwa [J.range_eq_univ, mdifferentiableWithinAt_univ] at hsymm_wdiff
        have hs_at_symm : MDifferentiableAt J I s ((extChartAt J x).symm (extChartAt J x z)) := by
          rw [h_inv_z]; exact hs_diff z hzD
        have hcomp_d : mfderiv 𝓘(ℝ, E') I fE (extChartAt J x z) =
            (mfderiv J I s ((extChartAt J x).symm (extChartAt J x z))).comp
              (mfderiv 𝓘(ℝ, E') J (extChartAt J x).symm (extChartAt J x z)) :=
          mfderiv_comp (extChartAt J x z) hs_at_symm hsymm_diff
        have hinner_at : ∀ u w : TangentSpace J z,
            ⟪mfderiv J I s z u, mfderiv J I s z w⟫_ℝ = ⟪u, w⟫_ℝ := hs_inner z hzD
        have h_cast : ∀ {q : M} (hq : q = z) (u w : TangentSpace J q),
            (∀ a b : TangentSpace J z, ⟪mfderiv J I s z a, mfderiv J I s z b⟫_ℝ = ⟪a, b⟫_ℝ) →
            ⟪mfderiv J I s q u, mfderiv J I s q w⟫_ℝ =
              ⟪tangentSpaceCast J q z u, tangentSpaceCast J q z w⟫_ℝ := by
          rintro q rfl u w h; exact h u w
        rw [hcomp_d]
        exact h_cast h_inv_z _ _ hinner_at
      have hgram_eq : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E') I fE (extChartAt J x z) (b i)) =
          Matrix.gram ℝ (fun i ↦ D_symm (b i)) := by
        ext i j; simp only [Matrix.gram_apply]; exact h_symm_inner i j
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram_eq]
      have h_symmL : ∀ i, D_symm (b i) =
          Riemannian.Tensor.chartLocalFrame (I := J) x i z := fun i ↦ by
        rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hz_src,
          J.range_eq_univ, mfderivWithin_univ]
        dsimp only [D_symm, ContinuousLinearMap.comp_apply]
        have h_cast_id : ∀ {q : M} (hq : q = z) (u : TangentSpace J q) (v : TangentSpace J z),
            HEq u v → tangentSpaceCast J q z u = v := by
          rintro q rfl u v huv; exact eq_of_heq huv
        apply h_cast_id h_inv_z
        exact HEq.rfl
      have hgram_chart : Matrix.gram ℝ (fun i ↦ D_symm (b i)) =
          Riemannian.Tensor.chartGramMatrix (I := J) x z := by
        ext i j
        rw [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, h_symmL i, h_symmL j]
      rw [hgram_chart, TauCeti.chartVolumeDensity_def]
    rw [hjac_eq, h_inv_z]
  have h_tile_vol : ∀ i : Fin tfin.card,
      TauCeti.riemannianVolume I M' (proj ⁻¹' D i) =
        (d : ℝ≥0∞) * TauCeti.riemannianVolume J M (D i) := by
    intro i
    let x := xs i
    let _ : Finite (proj ⁻¹' {x}) := (hfin_fib x).to_subtype
    let s : proj ⁻¹' {x} → M → M' := fun a z ↦ (t x).toOpenPartialHomeomorph.symm (z, a)
    have hpre_eq : proj ⁻¹' D i = ⋃ a : proj ⁻¹' {x}, (s a '' D i) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, s]
      constructor
      · intro hyD
        have hy_t : y ∈ (t x).source := (t x).mem_source.mpr
          (hU_sub_t x (hD_sub_U i (Set.mem_preimage.mp hyD)))
        refine ⟨((t x) y).2, proj y, hyD, ?_⟩
        exact (t x).symm_apply_mk_proj hy_t
      · rintro ⟨a, z, hzD, rfl⟩
        have hzt : z ∈ (t x).baseSet := hU_sub_t x (hD_sub_U i hzD)
        rwa [(t x).proj_symm_apply' hzt]
    have h_disj_sheets : Pairwise (Disjoint on fun a : proj ⁻¹' {x} ↦ s a '' D i) := by
      intro a b hab
      refine Set.disjoint_left.mpr ?_
      rintro y ⟨z₁, hz₁, h_eq1⟩ ⟨z₂, hz₂, h_eq2⟩
      have h1 := (t x).apply_symm_apply' (hU_sub_t x (hD_sub_U i hz₁)) (x := a)
      have h2 := (t x).apply_symm_apply' (hU_sub_t x (hD_sub_U i hz₂)) (x := b)
      have h3 : (t x) (s a z₁) = (t x) (s b z₂) := congrArg (t x) (h_eq1.trans h_eq2.symm)
      rw [show (t x) (s a z₁) = (z₁, a) from h1, show (t x) (s b z₂) = (z₂, b) from h2] at h3
      exact hab (congrArg Prod.snd h3)
    have h_meas_sheets : ∀ a : proj ⁻¹' {x}, MeasurableSet (s a '' D i) := fun a ↦ by
      have h_eq : s a '' D i = (t x).source ∩ proj ⁻¹' D i ∩
          (fun y ↦ ((t x) y).2) ⁻¹' {a} := by
        ext y
        simp only [s, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨z, hzD, rfl⟩
          have hzt : z ∈ (t x).baseSet := hU_sub_t x (hD_sub_U i hzD)
          refine ⟨⟨(t x).map_target ((t x).mem_target.mpr hzt), ?_⟩, ?_⟩
          · rwa [(t x).proj_symm_apply' hzt]
          · exact congrArg Prod.snd ((t x).apply_symm_apply' hzt (x := a))
        · rintro ⟨⟨hy_src, hy_D⟩, hy_a⟩
          exact ⟨proj y, hy_D, by rw [← hy_a]; exact (t x).symm_apply_mk_proj hy_src⟩
      rw [h_eq]
      have hcont_snd : ContinuousOn (fun y ↦ ((t x) y).2) (t x).source :=
        continuous_snd.continuousOn.comp (t x).continuousOn_toFun (mapsTo_univ _ _)
      have hpre_open : IsOpen ((t x).source ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a}ᶜ) :=
        hcont_snd.isOpen_inter_preimage (t x).open_source isOpen_compl_singleton
      have hmeas_fib : MeasurableSet ((t x).source ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a}) := by
        have h_eq2 : (t x).source ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a} =
            (t x).source \ ((t x).source ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a}ᶜ) := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff,
            Set.mem_compl_iff, Set.mem_singleton_iff]; tauto
        rw [h_eq2]
        exact (t x).open_source.measurableSet.diff hpre_open.measurableSet
      rw [show (t x).source ∩ proj ⁻¹' D i ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a} =
          ((t x).source ∩ (fun y ↦ ((t x) y).2) ⁻¹' {a}) ∩ proj ⁻¹' D i by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto]
      exact hmeas_fib.inter ((hD_meas i).preimage hcov.continuous.measurable)
    let _ : Fintype (proj ⁻¹' {x}) := (hfin_fib x).fintype
    rw [hpre_eq, measure_iUnion h_disj_sheets h_meas_sheets]
    have h_sum_sheet : (∑' a : proj ⁻¹' {x}, TauCeti.riemannianVolume I M' (s a '' D i)) =
        ∑' _ : proj ⁻¹' {x}, TauCeti.riemannianVolume J M (D i) :=
      tsum_congr fun a ↦ h_sheet_vol i a
    rw [h_sum_sheet, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hdeg x, mul_comm]
  have hpre_disj : Pairwise (Disjoint on fun i : Fin tfin.card ↦ proj ⁻¹' D i) := fun i j hij ↦
    (hD_disj hij).preimage proj
  have hpre_meas : ∀ i : Fin tfin.card, MeasurableSet (proj ⁻¹' D i) := fun i ↦
    (hD_meas i).preimage hcov.continuous.measurable
  have hpre_union : ⋃ i : Fin tfin.card, proj ⁻¹' D i = Set.univ := by
    rw [← Set.preimage_iUnion, hD_union, Set.preimage_univ]
  have hvol_enn : TauCeti.riemannianVolume I M' Set.univ =
      (d : ℝ≥0∞) * TauCeti.riemannianVolume J M Set.univ := by
    calc TauCeti.riemannianVolume I M' Set.univ
        = TauCeti.riemannianVolume I M' (⋃ i, proj ⁻¹' D i) := by rw [hpre_union]
      _ = ∑' i, TauCeti.riemannianVolume I M' (proj ⁻¹' D i) :=
          measure_iUnion hpre_disj hpre_meas
      _ = ∑' i, (d : ℝ≥0∞) * TauCeti.riemannianVolume J M (D i) :=
          tsum_congr h_tile_vol
      _ = (d : ℝ≥0∞) * ∑' i, TauCeti.riemannianVolume J M (D i) := by
          rw [ENNReal.tsum_mul_left]
      _ = (d : ℝ≥0∞) * TauCeti.riemannianVolume J M (⋃ i, D i) := by
          rw [measure_iUnion hD_disj hD_meas]
      _ = (d : ℝ≥0∞) * TauCeti.riemannianVolume J M Set.univ := by rw [hD_union]
  refine ⟨d, hd_pos, hdeg, ?_⟩
  rw [TauCeti.riemannianTotalVolume_def, TauCeti.riemannianTotalVolume_def,
    Measure.real, Measure.real, hvol_enn, ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma modelBallVolume_pi_eq_roundSphereVolume_local {n : ℕ} (hn : 1 ≤ n) :
    modelBallVolume n 1 Real.pi = TauCeti.roundSphereVolume n := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let z₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  have hpol := TauCeti.integral_comp_sphereDist_riemannianVolume (E := E) hn z₀ (fun _ ↦ (1 : ℝ))
  have hlhs : ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ)
      ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1) = TauCeti.roundSphereVolume n := by
    rw [integral_const, smul_eq_mul, mul_one, ← TauCeti.riemannianTotalVolume_def,
      TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume]
  have hunit : unitSphereVolume n = TauCeti.roundSphereVolume (n - 1) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hzero := modelBallVolume_zero_curvature hn zero_le_one
    rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl zero_le_one] at hzero
    simp_rw [modelSine_zero_left] at hzero
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [integral_pow, zero_pow (by omega), sub_zero, one_pow, hn1, one_div,
      mul_inv_eq_iff_eq_mul₀ (by positivity)] at hzero
    have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_real_apply_univ
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin, Measure.real] at h1
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hn1]; linarith
  rw [modelBallVolume_def, modelBallRadius_of_pos zero_lt_one Real.pi_pos.le, Real.sqrt_one,
    div_one, min_self, show (fun r ↦ (modelSine 1 r) ^ (n - 1)) = fun r ↦ Real.sin r ^ (n - 1)
      from funext fun r ↦ by simp [modelSine_of_pos zero_lt_one], hunit]
  simp only [smul_eq_mul, mul_one] at hpol
  rw [hlhs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    at hpol
  exact hpol.symm

section MainRigidityTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Bishop–Gromov volume comparison equality rigidity theorem**:
Let `(M, g)` be a complete connected boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with
`Ric_g ≥ (n - 1) g` everywhere and `Vol_g(M) ≥ V_1(π)`. Then `(M, g)` is globally Riemannian
isometric to the unit round `n`-sphere `Sⁿ`. -/
theorem exists_riemannianIsometry_sphere_of_ricci_ge_of_le_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : modelBallVolume (Module.finrank ℝ E) 1 Real.pi ≤
      (TauCeti.riemannianVolume I M).real Set.univ) :
    Nonempty (RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) M) := by
  let n := Module.finrank ℝ E
  have hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1 :=
    hasConstantSectionalCurvature_one_of_le_riemannianVolume hdim hRic hVol
  have hRic1 : ∀ (x : M) (w : TangentSpace I x),
      ((n : ℝ) - 1) * (1 : ℝ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
    simpa only [mul_one] using hRic x w
  let _ : CompactSpace M := compactSpace_of_completeSpace_of_ricciTensor_ge hdim one_pos hRic1
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hgM_eq : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = gM.toRiemannianMetric := by
    have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
        gM.toRiemannianMetric.inner := by
      ext x v w
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
    cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
    cases h2 : gM.toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  have ht : (leviCivitaConnection I M).torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hgM_curv : gM.IsConstantCurvatureTensor 1 := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq hgM_eq]
    exact fun x w u v ↦ (hK.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub ht w u v
  obtain ⟨_, p, -, -, hcov, hsurj, hp_isom, -⟩ :=
    exists_spherical_covering_of_isConstantCurvatureTensor hdim rfl gM hgM_curv
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hp_loc' : IsLocalRiemannianIsometry (𝓡 n) I p := by
    refine ⟨?_, ?_, fun x v w ↦ ?_⟩
    · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
      exact hp_isom.contMDiff
    · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
      exact hp_isom.isInvertible_mfderiv
    · have h1 : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
          inner ℝ (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w)) = inner ℝ v w :=
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
        hp_isom.inner_mfderiv x v w
      change gM.inner (p x) (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w) = inner ℝ v w at h1
      have h2 : (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)).inner (p x)
          (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w) =
          gM.inner (p x) (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w) := by
        rw [hgM_eq]; rfl
      change (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)).inner (p x)
          (mfderiv (𝓡 n) I p x v) (mfderiv (𝓡 n) I p x w) = inner ℝ v w
      exact h2.trans h1
  have hdim_eq : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
  obtain ⟨d, hd_pos, hdeg, hvol_deg⟩ :=
    riemannianVolume_univ_eq_card_fiber_mul_of_isCoveringMap hdim_eq hp_loc' hcov hsurj
  have hS_vol : TauCeti.riemannianTotalVolume (𝓡 n) S = modelBallVolume n 1 Real.pi := by
    rw [TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume,
      modelBallVolume_pi_eq_roundSphereVolume_local (by omega)]
  have hM_vol : modelBallVolume n 1 Real.pi ≤ TauCeti.riemannianTotalVolume I M := by
    rwa [TauCeti.riemannianTotalVolume_def]
  have hV_pos : 0 < modelBallVolume n 1 Real.pi := modelBallVolume_pos (by omega) Real.pi_pos
  have hd_eq_one : d = 1 := by
    by_contra hd_ne
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hlt : modelBallVolume n 1 Real.pi < (d : ℝ) * TauCeti.riemannianTotalVolume I M :=
      calc modelBallVolume n 1 Real.pi
          < 2 * modelBallVolume n 1 Real.pi := by linarith
        _ ≤ (d : ℝ) * modelBallVolume n 1 Real.pi := by nlinarith
        _ ≤ (d : ℝ) * TauCeti.riemannianTotalVolume I M := by nlinarith
    have hvol_deg' : TauCeti.riemannianTotalVolume (𝓡 n) S =
        (d : ℝ) * TauCeti.riemannianTotalVolume I M := hvol_deg
    rw [hS_vol] at hvol_deg'
    linarith
  have hp_inj : Injective p := fun y₁ y₂ heq ↦ by
    have hfin : (p ⁻¹' {p y₁}).Finite := by
      have hc : IsCompact (p ⁻¹' {p y₁}) := (isClosed_singleton.preimage hcov.continuous).isCompact
      have hd : DiscreteTopology (p ⁻¹' {p y₁}) := (hcov (p y₁)).discreteTopology_fiber
      exact hc.finite ⟨hd⟩
    have hcard1 : Nat.card (p ⁻¹' {p y₁}) = 1 := (hdeg (p y₁)).trans hd_eq_one
    obtain ⟨z, hz⟩ := Nat.card_eq_one_iff_exists.mp hcard1
    exact (hz ⟨y₁, rfl⟩).trans (hz ⟨y₂, heq.symm⟩).symm |> congrArg Subtype.val
  have hp_bij : Bijective p := ⟨hp_inj, hsurj⟩
  have hp_ld : IsLocalDiffeomorph (𝓡 n) I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_loc'.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hp_loc'.isInvertible_mfderiv
  let φ : S ≃ₘ^∞⟮𝓡 n, I⟯ M := hp_ld.diffeomorphOfBijective hp_bij
  have hφ_coe : ⇑φ = p := IsLocalDiffeomorph.coe_diffeomorphOfBijective hp_ld hp_bij
  refine ⟨{ toDiffeomorph := φ
            inner_mfderiv' := fun x v w ↦ ?_ }⟩
  have hmf : mfderiv (𝓡 n) I φ x =
      (tangentSpaceCast I (p x) (φ x)).toContinuousLinearMap.comp (mfderiv (𝓡 n) I p x) := by
    have h_fn : ∀ {g₁ g₂ : S → M} (hg : g₁ = g₂) (hg1 : MDifferentiableAt (𝓡 n) I g₁ x),
        mfderiv (𝓡 n) I g₁ x =
          (tangentSpaceCast I (g₂ x) (g₁ x)).toContinuousLinearMap.comp (mfderiv (𝓡 n) I g₂ x) := by
      rintro g₁ _ rfl _; ext u; rfl
    exact h_fn hφ_coe (φ.contMDiff.mdifferentiableAt (by simp))
  have hcast_inner : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (a b : TangentSpace I q₁),
      inner ℝ (tangentSpaceCast I q₁ q₂ a) (tangentSpaceCast I q₁ q₂ b) = inner ℝ a b := by
    rintro q₁ _ rfl a b; rfl
  rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change inner ℝ (tangentSpaceCast I (p x) (φ x) (mfderiv (𝓡 n) I p x v))
      (tangentSpaceCast I (p x) (φ x) (mfderiv (𝓡 n) I p x w)) = inner ℝ v w
  rw [hcast_inner (congrFun hφ_coe x).symm]
  exact hp_loc'.inner_mfderiv x v w

/-- **Bishop–Gromov volume equality rigidity (`Vol(M) = V_1(π)` form)**. -/
theorem exists_riemannianIsometry_sphere_of_ricci_ge_of_riemannianVolume_eq
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : (TauCeti.riemannianVolume I M).real Set.univ =
      modelBallVolume (Module.finrank ℝ E) 1 Real.pi) :
    Nonempty (RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) M) :=
  exists_riemannianIsometry_sphere_of_ricci_ge_of_le_riemannianVolume hdim hRic hVol.ge

/-- **Bishop–Gromov volume equality rigidity (`roundSphereVolume n ≤ Vol(M)` form)**. -/
theorem exists_riemannianIsometry_sphere_of_ricci_ge_of_roundSphereVolume_le
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : TauCeti.roundSphereVolume (Module.finrank ℝ E) ≤
      (TauCeti.riemannianVolume I M).real Set.univ) :
    Nonempty (RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) M) :=
  exists_riemannianIsometry_sphere_of_ricci_ge_of_le_riemannianVolume hdim hRic
    (by rwa [modelBallVolume_pi_eq_roundSphereVolume_local (by omega)])

/-- **Bishop–Gromov volume equality rigidity (`Vol(M) = roundSphereVolume n` form)**. -/
theorem exists_riemannianIsometry_sphere_of_ricci_ge_of_riemannianVolume_eq_roundSphereVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hVol : (TauCeti.riemannianVolume I M).real Set.univ =
      TauCeti.roundSphereVolume (Module.finrank ℝ E)) :
    Nonempty (RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) M) :=
  exists_riemannianIsometry_sphere_of_ricci_ge_of_roundSphereVolume_le hdim hRic hVol.ge

end MainRigidityTheorems

/-! ### 3. Standard Lean Axioms Positive and Sharpness Witnesses (`Sⁿ` and `RPⁿ`) -/

section Witnesses

/-- **Positive witness on `Sⁿ` (`2 ≤ n`)**: the round unit `n`-sphere equipped with its intrinsic
Riemannian metric satisfies `Ric = (n - 1) g` and `Vol(Sⁿ) = V_1(π)`, and Bishop–Gromov equality
rigidity yields a global `RiemannianIsometry` `Sⁿ ≃ Sⁿ`. -/
theorem bishopGromovRigidity_sphere_witness {n : ℕ} (hn : 2 ≤ n) :
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
    let ms : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ms.toUniformSpace ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) _
        ms.toPseudoEMetricSpace _ _ ∧
      (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (w : TangentSpace (𝓡 n) x),
        ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * ‖w‖ ^ 2 ≤
          (leviCivitaConnection (𝓡 n)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).ricciTensor x w w) ∧
      (TauCeti.riemannianVolume (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ =
        modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi ∧
      Nonempty (RiemannianIsometry (𝓡 (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1))) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hcomp :
      @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hriem : @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
      (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) _
      ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 n) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hRic : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (w : TangentSpace (𝓡 n) x),
      ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).ricciTensor x w w := fun x w ↦ by
    rw [finrank_euclideanSpace_fin, TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq]
  have hVol : (TauCeti.riemannianVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ =
      modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi := by
    rw [finrank_euclideanSpace_fin, ← TauCeti.riemannianTotalVolume_def,
      TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume,
      modelBallVolume_pi_eq_roundSphereVolume_local (by omega)]
  refine ⟨inferInstance, inferInstance, hcomp, hriem, hRic, hVol, ?_⟩
  exact @exists_riemannianIsometry_sphere_of_ricci_ge_of_riemannianVolume_eq
    (EuclideanSpace ℝ (Fin n)) _ _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ms _ _ _ _ _ hriem hcomp _ _ _ _
    (by rw [finrank_euclideanSpace_fin]; exact hn) hRic hVol

/-- **Sharpness witness on `RPⁿ` (`2 ≤ n`)**: `RPⁿ` with `roundMetric n` satisfies
`Ric = (n - 1) g`, has half the model sphere volume `Vol(RPⁿ) = (1 / 2) * V_1(π) < V_1(π)`,
and admits neither a homeomorphism nor a Riemannian isometry onto `Sⁿ`. -/
theorem bishopGromovRigidity_projective_sharpness_witness {n : ℕ} (hn : 2 ≤ n) :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
      (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))
    CompactSpace (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n)) ∧
      ConnectedSpace (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n)) ∧
      @CompleteSpace (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))
        ms.toUniformSpace ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n)) _
        ms.toPseudoEMetricSpace _ _ ∧
      (∀ (y : TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))
          (w : TangentSpace (𝓡 n) y),
        (leviCivitaConnection (𝓡 n)
          (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))).ricciTensor y w w =
          ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * ‖w‖ ^ 2) ∧
      (TauCeti.riemannianVolume (𝓡 n)
        (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))).real Set.univ =
        (1 / 2 : ℝ) * modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi ∧
      (TauCeti.riemannianVolume (𝓡 n)
        (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))).real Set.univ <
        modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi ∧
      ¬ Nonempty (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ¬ Nonempty (RiemannianIsometry (𝓡 (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1))) 1)
        (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))) := by
  intro ms
  have hVol_eq : (TauCeti.riemannianVolume (𝓡 n)
      (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n))).real Set.univ =
      (1 / 2 : ℝ) * modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi := by
    rw [TauCeti.RealProjectiveSpace.riemannianVolume_roundMetric_univ_real (by omega),
      finrank_euclideanSpace_fin, modelBallVolume_pi_eq_roundSphereVolume_local (by omega)]
  have hV_pos : 0 < modelBallVolume (finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 Real.pi :=
    modelBallVolume_pos (by rw [finrank_euclideanSpace_fin]; omega) Real.pi_pos
  have hnot_homeo : ¬ Nonempty (TauCeti.WithMetric (TauCeti.RealProjectiveSpace.roundMetric n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.RealProjectiveSpace.not_nonempty_homeomorph_withMetric_roundMetric_sphere hn
  refine ⟨inferInstance, inferInstance,
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ),
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 n) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl),
    fun y w ↦ by
      rw [TauCeti.RealProjectiveSpace.ricciTensor_roundMetric n y w w,
        finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq],
    hVol_eq, hVol_eq ▸ by linarith, hnot_homeo, ?_⟩
  rintro ⟨Φ⟩
  rw [finrank_euclideanSpace_fin] at Φ
  exact hnot_homeo ⟨Φ.toDiffeomorph.toHomeomorph.symm⟩

end Witnesses

end TauCeti.Manifold
