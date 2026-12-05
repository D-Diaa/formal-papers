/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.RadialCurvatureComparison.LowerComparison
public import PaperLib.Geometry.Riemannian.RadialCurvatureComparison.UpperComparison

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Cartan--Hadamard Jacobian and Geodesic Ball Volume Comparison

Develops two-sided radial comparison on `d`-dimensional (`d ≥ 2`) boundaryless smooth
Cartan--Hadamard manifolds `(M, g)` satisfying `-c_m(dist o x) ≤ K(x; σ) ≤ -c_M(dist o x)` for
continuous `c_m, c_M ≥ 0` on `[0, ∞)` (in particular for positive continuous `c_m, c_M > 0`),
yielding two-sided geodesic-sphere mean curvature bounds, radial area density bounds and ratio
monotonicity/antitonicity, exponential Jacobian bounds `(ψ_M(‖u‖) / ‖u‖)^(d - 1) ≤
|det d(exp_o)_u| ≤ (ψ_m(‖u‖) / ‖u‖)^(d - 1)`, open and closed geodesic ball volume bounds
`d * ω(d) * ∫_0^r ψ_M(t)^(d - 1) dt ≤ Vol_g(B_r(o)) ≤ d * ω(d) * ∫_0^r ψ_m(t)^(d - 1) dt`, and
constant-curvature equality witnesses on Euclidean space and the rescaled hyperbolic model under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard`,
  `PaperLib.Geometry.Riemannian.monotoneOn_radialAreaDensity_div_of_isCartanHadamard`,
  `PaperLib.Geometry.Riemannian.antitoneOn_radialAreaDensity_div_of_isCartanHadamard`:
  two-sided mean curvature, area density, and ratio monotonicity on Cartan--Hadamard manifolds.
* `PaperLib.Geometry.Riemannian.normDet_mfderiv_riemannianExp_bounds_of_isCartanHadamard`:
  two-sided exponential Jacobian comparison for nonzero tangent vectors `u ∈ T_o M`.
* `PaperLib.Geometry.Riemannian.riemannianVolume_ball_bounds_of_isCartanHadamard`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_closedBall_bounds_of_isCartanHadamard`:
  two-sided Riemannian volume comparison for open and closed geodesic balls.
* `PaperLib.Geometry.Riemannian.radialCurvature_equality_of_hasConstantSectionalCurvature`:
  constant nonpositive curvature equality identities (verified on concrete Euclidean and rescaled
  hyperbolic witnesses).

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press,
  2006, Section III.4, doi:10.1017/cbo9780511616822.
* L. J. Alías, G. P. Bessa, and M. Dajczer, *The mean curvature of equidistant hypersurfaces*,
  2019 (variable radial curvature comparison framework).

## Tags

Riemannian comparison geometry, Cartan-Hadamard manifold, Jacobian comparison, geodesic ball
volume, hyperbolic model witness
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

namespace PaperLib.Geometry.Riemannian

section CartanHadamardComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsCartanHadamard I M] [IsRiemannianManifold I M]

private theorem radialCurvature_along_unit_ray
    (o : M) {c_m c_M : ℝ → ℝ}
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {v : TangentSpace I o} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (u : TangentSpace I (riemannianExp I M o (t • v)))
    (hli : LinearIndependent ℝ ![u, curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t]) :
    -c_m t ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M o (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t) ∧
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M o (t • v)) u
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t) ≤ -c_M t := by
  have hdist : dist o (riemannianExp I M o (t • v)) = t := by
    rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
      Real.norm_of_nonneg ht.le, hv, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [hdist] using hK_lower _ u _ hli
  · simpa only [hdist] using hK_upper _ u _ hli

/-- **Two-sided mean curvature and radial area density bounds on Cartan--Hadamard manifolds**:
under `-c_m(dist o x) ≤ K(x; σ) ≤ -c_M(dist o x)` (`c_m, c_M ≥ 0`), for every unit vector
`v ∈ T_o M` and `r > 0`, `(d - 1) * φ_{c_M}(r) ≤ H_o(v, r) ≤ (d - 1) * φ_{c_m}(r)` and
`ψ_{c_M}(r)^(d - 1) ≤ 𝒜_o(v, r) ≤ ψ_{c_m}(r)^(d - 1)`. -/
theorem geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_m c_M : ℝ → ℝ}
    (hc_m : ContinuousOn c_m (Ici 0)) (hc_M : ContinuousOn c_M (Ici 0))
    (hc_m_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_m t) (hc_M_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_M t)
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {v : TangentSpace I o} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c_M r ≤
        geodesicSphereMeanCurvature I M o v r ∧
      geodesicSphereMeanCurvature I M o v r ≤
        ((Module.finrank ℝ E : ℝ) - 1) * radialComparisonLogDeriv c_m r ∧
      (radialComparisonFunction c_M r) ^ (Module.finrank ℝ E - 1) ≤
        radialAreaDensity I M o v r ∧
      radialAreaDensity I M o v r ≤
        (radialComparisonFunction c_m r) ^ (Module.finrank ℝ E - 1) := by
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  have hdom : r • v ∈ expDomain I M o :=
    expDomain_eq_univ_of_isCartanHadamard (I := I) o ▸ Set.mem_univ _
  have hlt : ENNReal.ofReal r < firstConjugateTime I M o v := by
    rw [firstConjugateTime_eq_top_of_isCartanHadamard]; exact ENNReal.ofReal_lt_top
  have hRic : ∀ t ∈ Ioo 0 r, -((Module.finrank ℝ E : ℝ) - 1) * c_m t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M o (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t) := fun t ht ↦
    ricciTensor_ge_of_radialSectionalCurvature_ge_neg hdim1 hv hr hdom
      (fun s hs u hli ↦ (radialCurvature_along_unit_ray o hK_lower hK_upper hv hs.1 u hli).1) ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact radialComparisonLogDeriv_mul_le_geodesicSphereMeanCurvature hdim1 hv hr hdom hc_M hc_M_nn
      fun t ht u hli ↦ (radialCurvature_along_unit_ray o hK_lower hK_upper hv ht.1 u hli).2
  · exact geodesicSphereMeanCurvature_le_radialComparisonLogDeriv hdim1 hv hr hdom hlt hc_m hc_m_nn
      hRic
  · exact radialComparisonFunction_pow_le_radialAreaDensity hdim1 hv hr hdom hc_M hc_M_nn
      fun t ht u hli ↦ (radialCurvature_along_unit_ray o hK_lower hK_upper hv ht.1 u hli).2
  · exact radialAreaDensity_le_radialComparisonFunction_pow hdim1 hv hr hdom hlt hc_m hc_m_nn hRic

/-- Monotonicity of `t ↦ 𝒜_o(v, t) / ψ_{c_M}(t)^(d - 1)` on `(0, ∞)` on a Cartan--Hadamard
manifold. -/
theorem monotoneOn_radialAreaDensity_div_of_isCartanHadamard
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_M : ℝ → ℝ}
    (hc_M : ContinuousOn c_M (Ici 0)) (hc_M_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_M t)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {v : TangentSpace I o} (hv : ‖v‖ = 1) :
    MonotoneOn (fun t ↦ radialAreaDensity I M o v t /
      (radialComparisonFunction c_M t) ^ (Module.finrank ℝ E - 1)) (Ioi 0) := by
  intro a ha b hb hab
  have hdom : b • v ∈ expDomain I M o :=
    expDomain_eq_univ_of_isCartanHadamard (I := I) o ▸ Set.mem_univ _
  have hmono := monotoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    (by omega : 1 ≤ Module.finrank ℝ E) hv hb hdom hc_M hc_M_nn fun t ht u hli ↦ by
      have hdist : dist o (riemannianExp I M o (t • v)) = t := by
        rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
          Real.norm_of_nonneg ht.1.le, hv, mul_one]
      simpa only [hdist] using hK_upper _ u _ hli
  exact hmono ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab

/-- Antitonicity of `t ↦ 𝒜_o(v, t) / ψ_{c_m}(t)^(d - 1)` on `(0, ∞)` on a Cartan--Hadamard
manifold. -/
theorem antitoneOn_radialAreaDensity_div_of_isCartanHadamard
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_m : ℝ → ℝ}
    (hc_m : ContinuousOn c_m (Ici 0)) (hc_m_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_m t)
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    {v : TangentSpace I o} (hv : ‖v‖ = 1) :
    AntitoneOn (fun t ↦ radialAreaDensity I M o v t /
      (radialComparisonFunction c_m t) ^ (Module.finrank ℝ E - 1)) (Ioi 0) := by
  intro a ha b hb hab
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  have hdom : b • v ∈ expDomain I M o :=
    expDomain_eq_univ_of_isCartanHadamard (I := I) o ▸ Set.mem_univ _
  have hlt : ENNReal.ofReal b < firstConjugateTime I M o v := by
    rw [firstConjugateTime_eq_top_of_isCartanHadamard]; exact ENNReal.ofReal_lt_top
  have hRic : ∀ t ∈ Ioo 0 b, -((Module.finrank ℝ E : ℝ) - 1) * c_m t ≤
      (leviCivitaConnection I M).ricciTensor (riemannianExp I M o (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M o (s • v)) t) := fun t ht ↦
    ricciTensor_ge_of_radialSectionalCurvature_ge_neg hdim1 hv hb hdom
      (fun s hs u hli ↦ by
        have hdist : dist o (riemannianExp I M o (s • v)) = s := by
          rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
            Real.norm_of_nonneg hs.1.le, hv, mul_one]
        simpa only [hdist] using hK_lower _ u _ hli) ht
  exact antitoneOn_radialAreaDensity_div_radialComparisonFunction_pow
    hdim1 hv hb hdom hlt hc_m hc_m_nn hRic ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab

/-- **Two-sided exponential Jacobian comparison on Cartan--Hadamard manifolds**:
for every nonzero `u ∈ T_o M`,
`(ψ_M(‖u‖) / ‖u‖)^(d - 1) ≤ |det d(exp_o)_u| ≤ (ψ_m(‖u‖) / ‖u‖)^(d - 1)`. -/
theorem normDet_mfderiv_riemannianExp_bounds_of_isCartanHadamard
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_m c_M : ℝ → ℝ}
    (hc_m : ContinuousOn c_m (Ici 0)) (hc_M : ContinuousOn c_M (Ici 0))
    (hc_m_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_m t) (hc_M_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_M t)
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {u : TangentSpace I o} (hu : u ≠ 0) :
    (radialComparisonFunction c_M ‖u‖ / ‖u‖) ^ (Module.finrank ℝ E - 1) ≤
        LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) u).toLinearMap ∧
      LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) u).toLinearMap ≤
        (radialComparisonFunction c_m ‖u‖ / ‖u‖) ^ (Module.finrank ℝ E - 1) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : TangentSpace I o := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have huv : ‖u‖ • v = u := smul_inv_smul₀ hr.ne' u
  have hbounds := (geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard
    hdim o hc_m hc_M hc_m_nn hc_M_nn hK_lower hK_upper hv hr).2.2
  rw [radialAreaDensity_eq_pow_mul_expJacobianDensity] at hbounds
  have heq : LinearMap.normDet
      (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) u).toLinearMap =
      expJacobianDensity I M o ‖u‖ v := by
    rw [expJacobianDensity_def, huv]
  rw [heq, div_pow, div_pow]
  exact ⟨(div_le_iff₀' (pow_pos hr _)).mpr hbounds.1, (le_div_iff₀' (pow_pos hr _)).mpr hbounds.2⟩

/-- **Two-sided geodesic ball volume comparison on Cartan--Hadamard manifolds**:
for every `r ≥ 0`, `B_r(o)` has finite Riemannian volume satisfying
`d * ω(d) * ∫_0^r ψ_M(t)^(d - 1) dt ≤ Vol_g(B_r(o)) ≤ d * ω(d) * ∫_0^r ψ_m(t)^(d - 1) dt`,
where `ω(d) = Vol(B_1(ℝ^d))`. -/
theorem riemannianVolume_ball_bounds_of_isCartanHadamard
    [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_m c_M : ℝ → ℝ}
    (hc_m : ContinuousOn c_m (Ici 0)) (hc_M : ContinuousOn c_M (Ici 0))
    (hc_m_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_m t) (hc_M_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_M t)
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {r : ℝ} (hr : 0 ≤ r) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
    let d := Module.finrank ℝ E
    let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    TauCeti.riemannianVolume I M (Metric.ball o r) < ⊤ ∧
      (d : ℝ) * ωd * ∫ t in (0 : ℝ)..r, (radialComparisonFunction c_M t) ^ (d - 1) ≤
        (TauCeti.riemannianVolume I M).real (Metric.ball o r) ∧
      (TauCeti.riemannianVolume I M).real (Metric.ball o r) ≤
        (d : ℝ) * ωd * ∫ t in (0 : ℝ)..r, (radialComparisonFunction c_m t) ^ (d - 1) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  let d := Module.finrank ℝ E
  let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω : (d : ℝ) * ωd = Manifold.unitSphereVolume d := by
    have h := unitSphereVolume_div_eq_volume_ball hdim1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change Manifold.unitSphereVolume d / (d : ℝ) = ωd at h
    rw [← h]; field_simp
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  have h_enn :
      ENNReal.ofReal (Manifold.unitSphereVolume d * ∫ t in (0 : ℝ)..r,
          (radialComparisonFunction c_M t) ^ (d - 1)) ≤
        TauCeti.riemannianVolume I M (Metric.ball o r) ∧
      TauCeti.riemannianVolume I M (Metric.ball o r) ≤
        ENNReal.ofReal (Manifold.unitSphereVolume d * ∫ t in (0 : ℝ)..r,
          (radialComparisonFunction c_m t) ^ (d - 1)) := by
    let F := EuclideanSpace ℝ (Fin d)
    have : Nontrivial F :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    let ι : F ≃ₗᵢ[ℝ] TangentSpace I o := tangentEquivEuclidean (I := I) o
    have hmeas : MeasurableSet (Metric.ball o r) := Metric.isOpen_ball.measurableSet
    have hpol := lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard hdim1 o ι
      (φ := (Metric.ball o r).indicator 1) (measurable_const.indicator hmeas)
    rw [← lintegral_indicator_one hmeas]
    change _ ≤ ∫⁻ x, (Metric.ball o r).indicator 1 x ∂riemannianVolume I M ∧
      ∫⁻ x, (Metric.ball o r).indicator 1 x ∂riemannianVolume I M ≤ _
    rw [hpol]
    have htoSphere :
        (volume : Measure F).toSphere Set.univ =
          ENNReal.ofReal (Manifold.unitSphereVolume d) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.toSphere_apply_univ,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, finrank_euclideanSpace_fin,
        ← unitSphereVolume_div_eq_volume_ball hdim1, mul_div_cancel₀ _ hd_ne]
    let inner : ℝ → ℝ≥0∞ := fun ρ ↦
      ∫⁻ (θ : Metric.sphere (0 : F) 1),
        ENNReal.ofReal (expJacobianDensity I M o ρ (ι θ) * ρ ^ (d - 1)) *
          (Metric.ball o r).indicator 1 (riemannianExp I M o (ρ • ι θ))
      ∂(volume : Measure F).toSphere
    let gM : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (Manifold.unitSphereVolume d) *
      ENNReal.ofReal (radialComparisonFunction c_M ρ ^ (d - 1))
    let gm : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (Manifold.unitSphereVolume d) *
      ENNReal.ofReal (radialComparisonFunction c_m ρ ^ (d - 1))
    have hpt_lower : ∀ ρ ∈ Ioi (0 : ℝ), (Ioo 0 r).indicator gM ρ ≤ inner ρ := fun ρ _ ↦ by
      by_cases hρ_oo : ρ ∈ Ioo 0 r
      · rw [indicator_of_mem hρ_oo]
        have hconst : ∀ θ : Metric.sphere (0 : F) 1,
            ENNReal.ofReal (radialComparisonFunction c_M ρ ^ (d - 1)) ≤
              ENNReal.ofReal (expJacobianDensity I M o ρ (ι θ) * ρ ^ (d - 1)) *
                (Metric.ball o r).indicator 1 (riemannianExp I M o (ρ • ι θ)) := fun θ ↦ by
          have hv : ‖ι θ‖ = 1 := by rw [ι.norm_map, mem_sphere_zero_iff_norm.mp θ.2]
          have hdist : dist o (riemannianExp I M o (ρ • ι θ)) = ρ := by
            rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
              Real.norm_of_nonneg hρ_oo.1.le, hv, mul_one]
          have hmem : riemannianExp I M o (ρ • ι θ) ∈ Metric.ball o r := by
            simpa only [Metric.mem_ball, dist_comm, hdist] using hρ_oo.2
          rw [indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm,
            ← radialAreaDensity_eq_pow_mul_expJacobianDensity]
          exact ENNReal.ofReal_le_ofReal
            (geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard
              hdim o hc_m hc_M hc_m_nn hc_M_nn hK_lower hK_upper hv hρ_oo.1).2.2.1
        calc gM ρ
            = ENNReal.ofReal (radialComparisonFunction c_M ρ ^ (d - 1)) *
                (volume : Measure F).toSphere Set.univ := by
              rw [htoSphere, mul_comm]
          _ = ∫⁻ (_ : Metric.sphere (0 : F) 1),
                ENNReal.ofReal (radialComparisonFunction c_M ρ ^ (d - 1))
              ∂(volume : Measure F).toSphere := (lintegral_const _).symm
          _ ≤ inner ρ := lintegral_mono hconst
      · rw [indicator_of_notMem hρ_oo]
        exact zero_le
    have hpt_upper : ∀ ρ ∈ Ioi (0 : ℝ), inner ρ ≤ (Ioo 0 r).indicator gm ρ := fun ρ hρ ↦ by
      by_cases hρ_oo : ρ ∈ Ioo 0 r
      · rw [indicator_of_mem hρ_oo]
        have hconst : ∀ θ : Metric.sphere (0 : F) 1,
            ENNReal.ofReal (expJacobianDensity I M o ρ (ι θ) * ρ ^ (d - 1)) *
              (Metric.ball o r).indicator 1 (riemannianExp I M o (ρ • ι θ)) ≤
              ENNReal.ofReal (radialComparisonFunction c_m ρ ^ (d - 1)) := fun θ ↦ by
          have hv : ‖ι θ‖ = 1 := by rw [ι.norm_map, mem_sphere_zero_iff_norm.mp θ.2]
          have hdist : dist o (riemannianExp I M o (ρ • ι θ)) = ρ := by
            rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
              Real.norm_of_nonneg hρ_oo.1.le, hv, mul_one]
          have hmem : riemannianExp I M o (ρ • ι θ) ∈ Metric.ball o r := by
            simpa only [Metric.mem_ball, dist_comm, hdist] using hρ_oo.2
          rw [indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm,
            ← radialAreaDensity_eq_pow_mul_expJacobianDensity]
          exact ENNReal.ofReal_le_ofReal
            (geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard
              hdim o hc_m hc_M hc_m_nn hc_M_nn hK_lower hK_upper hv hρ_oo.1).2.2.2
        calc inner ρ
            ≤ ∫⁻ (_ : Metric.sphere (0 : F) 1),
                ENNReal.ofReal (radialComparisonFunction c_m ρ ^ (d - 1))
              ∂(volume : Measure F).toSphere := lintegral_mono hconst
          _ = gm ρ := by rw [lintegral_const, htoSphere, mul_comm]
      · rw [indicator_of_notMem hρ_oo]
        have hnot : ¬ ρ < r := fun hlt ↦ hρ_oo ⟨hρ, hlt⟩
        have hzero : ∀ θ : Metric.sphere (0 : F) 1,
            ENNReal.ofReal (expJacobianDensity I M o ρ (ι θ) * ρ ^ (d - 1)) *
              (Metric.ball o r).indicator 1 (riemannianExp I M o (ρ • ι θ)) = 0 := fun θ ↦ by
          have hv : ‖ι θ‖ = 1 := by rw [ι.norm_map, mem_sphere_zero_iff_norm.mp θ.2]
          have hdist : dist o (riemannianExp I M o (ρ • ι θ)) = ρ := by
            rw [dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
              Real.norm_of_nonneg hρ.le, hv, mul_one]
          have hnotmem : riemannianExp I M o (ρ • ι θ) ∉ Metric.ball o r := by
            simpa only [Metric.mem_ball, dist_comm, hdist] using hnot
          rw [indicator_of_notMem hnotmem, mul_zero]
        dsimp only [inner]
        simp_rw [hzero, lintegral_zero, le_refl]
    have h_eval (c : ℝ → ℝ) (hc : ContinuousOn c (Ici 0))
        (hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c t) :
        ∫⁻ ρ in Ioi (0 : ℝ), (Ioo 0 r).indicator (fun s ↦
            ENNReal.ofReal (Manifold.unitSphereVolume d) *
              ENNReal.ofReal (radialComparisonFunction c s ^ (d - 1))) ρ ∂volume =
          ENNReal.ofReal (Manifold.unitSphereVolume d *
            ∫ t in (0 : ℝ)..r, radialComparisonFunction c t ^ (d - 1)) := by
      let h : ℝ → ℝ := fun s ↦ radialComparisonFunction c s ^ (d - 1)
      have hh_cont : Continuous h := (continuous_radialComparisonFunction hc).pow (d - 1)
      have hh_meas : Measurable (fun s ↦ ENNReal.ofReal (h s)) :=
        ENNReal.continuous_ofReal.measurable.comp hh_cont.measurable
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_comm, Set.Ioi_inter_Ioo, max_self, lintegral_const_mul _ hh_meas,
        setLIntegral_congr Ioo_ae_eq_Ioc]
      have hint : IntegrableOn h (Ioc 0 r) volume :=
        hh_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : ∀ᵐ s ∂volume.restrict (Ioc 0 r), 0 ≤ h s :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
          pow_nonneg (radialComparisonFunction_nonneg hc hc_nn hs.1.le) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le hr_pos.le,
        ENNReal.ofReal_mul (Manifold.unitSphereVolume_pos hdim1).le]
    refine ⟨?_, ?_⟩
    · rw [← h_eval c_M hc_M hc_M_nn]
      exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall hpt_lower))
    · rw [← h_eval c_m hc_m hc_m_nn]
      exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall hpt_upper))
  have hlt_top : TauCeti.riemannianVolume I M (Metric.ball o r) < ⊤ :=
    h_enn.2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt_top, ?_, ?_⟩
  · rw [hω]
    exact (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp h_enn.1
  · rw [hω]
    exact (ENNReal.le_ofReal_iff_toReal_le hlt_top.ne (mul_nonneg
      (Manifold.unitSphereVolume_pos hdim1).le
      (intervalIntegral.integral_nonneg hr_pos.le fun t ht ↦
        pow_nonneg (radialComparisonFunction_nonneg hc_m hc_m_nn ht.1) _))).mp h_enn.2

/-- **Two-sided closed geodesic ball volume comparison on Cartan--Hadamard manifolds**:
because every geodesic sphere has Riemannian volume zero, the same two-sided comparison holds for
`Metric.closedBall o r` (`r ≥ 0`). -/
theorem riemannianVolume_closedBall_bounds_of_isCartanHadamard
    [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M) {c_m c_M : ℝ → ℝ}
    (hc_m : ContinuousOn c_m (Ici 0)) (hc_M : ContinuousOn c_M (Ici 0))
    (hc_m_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_m t) (hc_M_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ c_M t)
    (hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -c_m (dist o x) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w)
    (hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -c_M (dist o x))
    {r : ℝ} (hr : 0 ≤ r) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
    let d := Module.finrank ℝ E
    let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    TauCeti.riemannianVolume I M (Metric.closedBall o r) < ⊤ ∧
      (d : ℝ) * ωd * ∫ t in (0 : ℝ)..r, (radialComparisonFunction c_M t) ^ (d - 1) ≤
        (TauCeti.riemannianVolume I M).real (Metric.closedBall o r) ∧
      (TauCeti.riemannianVolume I M).real (Metric.closedBall o r) ≤
        (d : ℝ) * ωd * ∫ t in (0 : ℝ)..r, (radialComparisonFunction c_m t) ^ (d - 1) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
  have hsphere : TauCeti.riemannianVolume I M (Metric.sphere o r) = 0 :=
    riemannianVolume_sphere_eq_zero_of_isCartanHadamard (by omega) o r
  have hvol_eq :
      TauCeti.riemannianVolume I M (Metric.closedBall o r) =
        TauCeti.riemannianVolume I M (Metric.ball o r) := by
    rw [← Metric.ball_union_sphere]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hsphere]))
      (measure_mono Set.subset_union_left)
  have hreal_eq :
      (TauCeti.riemannianVolume I M).real (Metric.closedBall o r) =
        (TauCeti.riemannianVolume I M).real (Metric.ball o r) := by
    simp only [Measure.real, hvol_eq]
  have hball := riemannianVolume_ball_bounds_of_isCartanHadamard
    hdim o hc_m hc_M hc_m_nn hc_M_nn hK_lower hK_upper hr
  simpa only [hvol_eq, hreal_eq] using hball

section ConstantCurvatureWitnesses

/-- **Constant nonpositive curvature equality**: on any `d`-dimensional (`d ≥ 2`) Cartan--Hadamard
manifold of constant sectional curvature `K ≡ -b` (`b ≥ 0`), taking `c_m = c_M = fun _ ↦ b` forces
equality in the Jacobian, mean curvature, radial area density, and geodesic ball volume
comparisons, with `ψ_b(t) = t` when `b = 0` and `ψ_b(t) = sinh(√b * t) / √b` when `b > 0`. -/
theorem radialCurvature_equality_of_hasConstantSectionalCurvature
    [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {b : ℝ} (hb : 0 ≤ b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (o : M) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
    let d := Module.finrank ℝ E
    let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let c : ℝ → ℝ := fun _ ↦ b
    (∀ u : TangentSpace I o, u ≠ 0 →
      LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) u).toLinearMap =
        (radialComparisonFunction c ‖u‖ / ‖u‖) ^ (d - 1)) ∧
    (∀ v : TangentSpace I o, ‖v‖ = 1 → ∀ r : ℝ, 0 < r →
      geodesicSphereMeanCurvature I M o v r = ((d : ℝ) - 1) * radialComparisonLogDeriv c r ∧
      radialAreaDensity I M o v r = (radialComparisonFunction c r) ^ (d - 1)) ∧
    (∀ r : ℝ, 0 ≤ r →
      (TauCeti.riemannianVolume I M).real (Metric.ball o r) =
        (d : ℝ) * ωd * ∫ t in (0 : ℝ)..r, (radialComparisonFunction c t) ^ (d - 1)) ∧
    (b = 0 → ∀ t : ℝ, radialComparisonFunction c t = t) ∧
    (0 < b → ∀ t : ℝ, radialComparisonFunction c t = Real.sinh (Real.sqrt b * t) / Real.sqrt b) :=
  by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LindelofSpace M := @lindelofSpace_of_isCartanHadamard E _ _ _ H _ I _ M _ _ _ _ _ _ _
  have hc_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ (fun _ : ℝ ↦ b) t := fun _ _ ↦ hb
  have hK_lower : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      -b ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w := fun x u w huw ↦ by
    rw [(hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u w huw]
  have hK_upper : ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w ≤ -b := fun x u w huw ↦ by
    rw [(hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u w huw]
  refine ⟨fun u hu ↦ ?_, fun v hv r hr ↦ ?_, fun r hr ↦ ?_, fun hb0 t ↦ ?_, fun hb_pos t ↦ ?_⟩
  · have h := normDet_mfderiv_riemannianExp_bounds_of_isCartanHadamard hdim o
      continuousOn_const continuousOn_const hc_nn hc_nn hK_lower hK_upper hu
    exact le_antisymm h.2 h.1
  · have h := geodesicSphereMeanCurvature_and_radialAreaDensity_bounds_of_isCartanHadamard hdim o
      continuousOn_const continuousOn_const hc_nn hc_nn hK_lower hK_upper hv hr
    exact ⟨le_antisymm h.2.1 h.1, le_antisymm h.2.2.2 h.2.2.1⟩
  · have h := riemannianVolume_ball_bounds_of_isCartanHadamard hdim o
      continuousOn_const continuousOn_const hc_nn hc_nn hK_lower hK_upper hr
    exact le_antisymm h.2.2 h.2.1
  · subst hb0; exact radialComparisonFunction_zero_fun t
  · exact radialComparisonFunction_const_pos hb_pos t

/-- **Concrete flat Cartan--Hadamard equality witness**: on `EuclideanSpace ℝ (Fin (d + 1))`
(`1 ≤ d`), `ψ_0(t) = t` and all Jacobian, mean curvature, area density, and ball volume bounds
hold with equality. -/
private theorem euclideanSpace_radialCurvatureComparison_witness (d : ℕ) (hd : 1 ≤ d) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          TangentSpace (𝓡 (d + 1)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓡 (d + 1)) (n := ∞)
    let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).toReal
    Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) ∧
    (∀ (o : EuclideanSpace ℝ (Fin (d + 1))) (u : TangentSpace (𝓡 (d + 1)) o), u ≠ 0 →
      expJacobianDensity (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1))) o 1 u = 1) ∧
    (∀ (o : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ}, 0 ≤ r →
      (TauCeti.riemannianVolume (𝓡 (d + 1))
        (EuclideanSpace ℝ (Fin (d + 1)))).real (Metric.ball o r) =
        ((d + 1 : ℕ) : ℝ) * ωd * ∫ t in (0 : ℝ)..r, t ^ d) := by
  intro _ ωd
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨_, hK, hnt⟩ := euclideanSpace_cartanHadamard_witness d
  have hK0 : (leviCivitaConnection (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1))))
      |>.HasConstantSectionalCurvature (isMetricCompatible_leviCivitaConnection (𝓡 (d + 1)))
        (-(0 : ℝ)) := by simpa only [neg_zero] using hK
  have hw := radialCurvature_equality_of_hasConstantSectionalCurvature
    (I := 𝓡 (d + 1)) (M := EuclideanSpace ℝ (Fin (d + 1))) hdim le_rfl hK0
  refine ⟨hnt, fun o u hu ↦ ?_, fun o r hr ↦ ?_⟩
  · have h1 := (hw o).1 u hu
    rw [(hw o).2.2.2.1 rfl ‖u‖, div_self (norm_ne_zero_iff.mpr hu), one_pow] at h1
    rw [expJacobianDensity_def, one_smul]
    exact h1
  · have h3 := (hw o).2.2.1 r hr
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at h3
    simpa only [(hw o).2.2.2.1 rfl] using h3

/-- **Concrete hyperbolic Cartan--Hadamard equality witness (`-b`, `b > 0`)**: on the rescaled
hyperbolic model `WithMetric (hyperbolicModelMetric d (neg_lt_zero.mpr hb))` (`1 ≤ d`),
`ψ_b(t) = sinh(√b * t) / √b` and all Jacobian and geodesic ball volume comparison inequalities hold
with equality. -/
private theorem hyperbolicModel_radialCurvatureComparison_witness (d : ℕ) (hd : 1 ≤ d)
    {b : ℝ} (hb : 0 < b) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let gH := hyperbolicModelMetric d (neg_lt_zero.mpr hb)
    let N := WithMetric gH
    let _ : MetricSpace N :=
      let _ : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
      let _ : PreconnectedSpace N :=
        DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
          (WithMetric.homeomorph gH).symm.continuous
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    let _ : IsCartanHadamard 𝓘(ℝ, F) N := (isCartanHadamard_hyperbolicModel d hb).2.1
    let _ : MeasurableSpace N := borel N
    let _ : BorelSpace N := ⟨rfl⟩
    let _ : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ∞)
    let _ : LindelofSpace N :=
      @lindelofSpace_of_isCartanHadamard F _ _ _ F _ 𝓘(ℝ, F) _ N _ _ _ _ _ _ _
    let ωd := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).toReal
    Nontrivial N ∧
    (∀ (o : N) (u : TangentSpace 𝓘(ℝ, F) o), u ≠ 0 →
      expJacobianDensity 𝓘(ℝ, F) N o 1 u =
        (Real.sinh (Real.sqrt b * ‖u‖) / (Real.sqrt b * ‖u‖)) ^ d) ∧
    (∀ (o : N) {r : ℝ}, 0 ≤ r →
      (TauCeti.riemannianVolume 𝓘(ℝ, F) N).real (Metric.ball o r) =
        ((d + 1 : ℕ) : ℝ) * ωd *
          ∫ t in (0 : ℝ)..r, (Real.sinh (Real.sqrt b * t) / Real.sqrt b) ^ d) := by
  intro F gH N hMS hCH hMeas hBorel hCont hLind ωd
  obtain ⟨hdim_eq, _, hK, hnt⟩ := isCartanHadamard_hyperbolicModel d hb
  have hdim : 2 ≤ Module.finrank ℝ F := by rw [hdim_eq]; omega
  have hd_sub : Module.finrank ℝ F - 1 = d := by rw [hdim_eq]; omega
  have hw := radialCurvature_equality_of_hasConstantSectionalCurvature
    (I := 𝓘(ℝ, F)) (M := N) hdim hb.le hK
  refine ⟨hnt, fun o u hu ↦ ?_, fun o {r} hr ↦ ?_⟩
  · have h1 := (hw o).1 u hu
    rw [hd_sub, (hw o).2.2.2.2 hb ‖u‖, div_div] at h1
    rw [expJacobianDensity_def, one_smul]
    exact h1
  · refine ((hw o).2.2.1 r hr).trans ?_
    have hω_eq :
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 1)).toReal =
          ωd := by rw [hdim_eq]
    have hcast : (Module.finrank ℝ F : ℝ) = ((d + 1 : ℕ) : ℝ) := by rw [hdim_eq]
    rw [hcast, hω_eq, hd_sub]
    congr 2
    funext t
    rw [(hw o).2.2.2.2 hb t]

end ConstantCurvatureWitnesses

end CartanHadamardComparison

end PaperLib.Geometry.Riemannian

end
