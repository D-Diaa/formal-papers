/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Topology.VectorBundle.DiscSphere
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Spherical Linear-Form Averages and Exponential Jacobian Expansion

Unit-sphere averages of absolute inner products and the Riemannian exponential Jacobian expansion
on smooth finite-dimensional Hausdorff Riemannian manifolds without boundary.

## Main declarations

* `RiemannianBV.sphereVolumeRatio`, `RiemannianBV.sphereVolumeRatio_def`,
  `RiemannianBV.sphereVolumeRatio_eq_div_pi`, `RiemannianBV.sphereVolumeRatio_eq_gamma`,
  `RiemannianBV.sphereVolumeRatio_pos`, `RiemannianBV.sphereVolumeRatio_two`,
  `RiemannianBV.integral_sphere_abs_inner_eq_mul_norm`.
* `RiemannianBV.expJacobian`, `RiemannianBV.expJacobian_def`, `RiemannianBV.expJacobian_nonneg`,
  `RiemannianBV.expJacobian_sq_eq_det_gram`, `RiemannianBV.expJacobian_eq_sqrt_det_gram`,
  `RiemannianBV.expJacobian_zero`, `RiemannianBV.radialAreaDensity_eq_rpow_mul_expJacobian`.
* `RiemannianBV.expJacobian_taylor_ricci`,
  `RiemannianBV.exists_pos_abs_expJacobian_sub_one_le_mul_sq`.
* `RiemannianBV.expJacobian_euclideanFinTwo`, `RiemannianBV.expJacobian_sphereTwo_zero`,
  `RiemannianBV.ricci_sphereTwo_witness`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace RiemannianBV

/-! ### Section 1: Sphere Volume Ratio and Absolute Inner-Product Averages -/

/-- Dimensional sphere volume ratio `kₙ = (2 / (n - 1)) * (|Sⁿ⁻²| / |Sⁿ⁻¹|)` (for `n ≥ 2`; in
dimension `n ≤ 1`, division and `ℕ` subtraction follow Lean's totalized conventions). -/
def sphereVolumeRatio (n : ℕ) : ℝ :=
  (2 / ((n : ℝ) - 1)) * (TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1))

/-- Definitional formula for `sphereVolumeRatio`. -/
theorem sphereVolumeRatio_def (n : ℕ) :
    sphereVolumeRatio n = (2 / ((n : ℝ) - 1)) *
      (TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1)) := (rfl)

/-- For `n ≥ 2`, `sphereVolumeRatio n` equals `(1 / π) * (|Sⁿ| / |Sⁿ⁻¹|)`. -/
theorem sphereVolumeRatio_eq_div_pi {n : ℕ} (hn : 2 ≤ n) :
    sphereVolumeRatio n =
      (1 / Real.pi) * (TauCeti.roundSphereVolume n / TauCeti.roundSphereVolume (n - 1)) := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hn2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]; ring
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) =
      Real.pi ^ ((((n - 2 : ℕ) : ℝ) + 1) / 2) * Real.pi := by
    rw [hn2, show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring,
      Real.rpow_add_one Real.pi_pos.ne']
  have hgam : Real.Gamma (((n : ℝ) + 1) / 2) =
      (((n : ℝ) - 1) / 2) * Real.Gamma ((((n - 2 : ℕ) : ℝ) + 1) / 2) := by
    rw [hn2, show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity : ((n : ℝ) - 1) / 2 ≠ 0)]
  have hSn : TauCeti.roundSphereVolume n =
      (2 * Real.pi / ((n : ℝ) - 1)) * TauCeti.roundSphereVolume (n - 2) := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hpi, hgam]
    have := (Real.Gamma_pos_of_pos (by positivity : 0 < (((n - 2 : ℕ) : ℝ) + 1) / 2)).ne'
    field_simp
  have := Real.pi_pos.ne'; have := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  rw [sphereVolumeRatio_def, hSn]; field_simp

/-- Closed form of `sphereVolumeRatio n` (`n ≥ 2`) in terms of the Gamma function. -/
theorem sphereVolumeRatio_eq_gamma {n : ℕ} (hn : 2 ≤ n) :
    sphereVolumeRatio n =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hpi_pow : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [show ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 by ring,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [sphereVolumeRatio_eq_div_pi hn, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma n,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1), hn1, hpi_pow]
  have hpi0 := Real.pi_pos.ne'; have hsqrt := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / 2)).ne'
  have := (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne'
  have hrat : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
    rw [div_eq_div_iff hpi0 hsqrt, one_mul, ← hpi_sq]
  calc (1 / Real.pi) *
        (2 * (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi) / Real.Gamma (((n : ℝ) + 1) / 2) /
          (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)))
      = (Real.sqrt Real.pi / Real.pi) *
          (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) := by field_simp
    _ = Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
          rw [hrat]; ring

/-- Positivity of `sphereVolumeRatio n` for `n ≥ 2`. -/
theorem sphereVolumeRatio_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sphereVolumeRatio n := by
  rw [sphereVolumeRatio_def]
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have := TauCeti.roundSphereVolume_pos (n - 2); have := TauCeti.roundSphereVolume_pos (n - 1)
  positivity

/-- In dimension `2`, `sphereVolumeRatio 2 = 2 / π`. -/
theorem sphereVolumeRatio_two : sphereVolumeRatio 2 = 2 / Real.pi := by
  rw [sphereVolumeRatio_eq_gamma (by decide : 2 ≤ 2)]
  have hgam1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num [Real.Gamma_one]
  have hgam32 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  push_cast; rw [hgam1, hgam32]
  rw [show Real.sqrt Real.pi * ((1 / 2 : ℝ) * Real.sqrt Real.pi) = (1 / 2 : ℝ) * Real.pi by
    rw [mul_left_comm, Real.mul_self_sqrt Real.pi_pos.le]]; ring

private theorem integral_Ioo_sin_pow_abs_cos {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in Ioo 0 Real.pi, Real.sin r ^ (n - 1) * |Real.cos r| = 2 / (n : ℝ) := by
  let f : ℝ → ℝ := fun r ↦ Real.sin r ^ (n - 1) * |Real.cos r|
  have hcont : Continuous f := (Real.continuous_sin.pow (n - 1)).mul Real.continuous_cos.abs
  have hint_split : ∫ r in Ioo 0 Real.pi, f r =
      (∫ r in (0 : ℝ)..(Real.pi / 2), f r) + ∫ r in (Real.pi / 2)..Real.pi, f r := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.pi / 2))
        (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprim : ∀ r : ℝ, HasDerivAt (fun t ↦ Real.sin t ^ n / (n : ℝ))
      (Real.sin r ^ (n - 1) * Real.cos r) r := fun r ↦
    (((Real.hasDerivAt_sin r).pow n).div_const (n : ℝ)).congr_deriv (by field_simp)
  have hleft : ∫ r in (0 : ℝ)..(Real.pi / 2), f r = 1 / (n : ℝ) := by
    have hcongr : ∫ r in (0 : ℝ)..(Real.pi / 2), f r =
        ∫ r in (0 : ℝ)..(Real.pi / 2), Real.sin r ^ (n - 1) * Real.cos r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hr
      exact congrArg _ (abs_of_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩))
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim r)
      (((Real.continuous_sin.pow _).mul Real.continuous_cos).intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two, Real.sin_zero, zero_pow (by omega : n ≠ 0)]
  have hright : ∫ r in (Real.pi / 2)..Real.pi, f r = 1 / (n : ℝ) := by
    have hcongr : ∫ r in (Real.pi / 2)..Real.pi, f r =
        ∫ r in (Real.pi / 2)..Real.pi, -(Real.sin r ^ (n - 1) * Real.cos r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hr
      dsimp only [f]
      rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hr.1
        (by linarith [hr.2, Real.pi_pos])), mul_neg]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ (hprim r).neg)
      (((Real.continuous_sin.pow _).mul Real.continuous_cos).neg.intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two, Real.sin_pi, zero_pow (by omega : n ≠ 0)]
  rw [hint_split, hleft, hright]; ring

/-- **Spherical average of absolute inner products.** In any finite-dimensional real inner product
space `V` of dimension `n ≥ 2`, the normalized surface integral of `w ↦ |⟪u, w⟫|` over the unit
sphere equals `sphereVolumeRatio (Module.finrank ℝ V) * ‖u‖`. -/
theorem integral_sphere_abs_inner_eq_mul_norm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : 2 ≤ Module.finrank ℝ V) (u : V) :
    (TauCeti.roundSphereVolume (Module.finrank ℝ V - 1))⁻¹ *
        ∫ w : Metric.sphere (0 : V) 1, (|⟪u, (w : V)⟫_ℝ|) ∂Measure.toSphere (volume : Measure V) =
      sphereVolumeRatio (Module.finrank ℝ V) * ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : Metric.sphere (0 : V) 1 := ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hrew : (fun w : Metric.sphere (0 : V) 1 ↦ |⟪u, (w : V)⟫_ℝ|) =
      fun w : Metric.sphere (0 : V) 1 ↦ ‖u‖ * |⟪(w : V), (z : V)⟫_ℝ| := funext fun w ↦ by
    have hsm : u = ‖u‖ • (z : V) := by simp [z, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    conv_lhs => rw [hsm, real_inner_smul_left, abs_mul,
      abs_of_nonneg hnorm_pos.le, real_inner_comm]
  let n : ℕ := Module.finrank ℝ V - 1
  have hn1 : 1 ≤ n := by omega
  have : Fact (Module.finrank ℝ V = n + 1) := ⟨by omega⟩
  rw [hrew, integral_const_mul, ← TauCeti.riemannianVolume_sphere_eq_toSphere (E := V) (n := n),
    TauCeti.integral_comp_inner_riemannianVolume (E := V) (n := n) hn1 z (fun t ↦ |t|)]
  simp only [smul_eq_mul]; rw [integral_Ioo_sin_pow_abs_cos hn1, sphereVolumeRatio_def]
  have hn_sub : n - 1 = Module.finrank ℝ V - 2 := by omega
  have hn_cast : (n : ℝ) = (Module.finrank ℝ V : ℝ) - 1 := by
    rw [show n = Module.finrank ℝ V - 1 from rfl,
      Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ V), Nat.cast_one]
  rw [hn_sub, hn_cast]; ring

/-! ### Section 2: Riemannian Exponential Jacobian and Area Density -/

section ExpJacobian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian Jacobian determinant `J_p(v) = |det d(exp_p)_v|` of `exp_p` at `v ∈ T_p M`. -/
def expJacobian (p : M) (v : TangentSpace I p) : ℝ :=
  LinearMap.normDet
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap

/-- Definitional formula for `expJacobian`. -/
theorem expJacobian_def (p : M) (v : TangentSpace I p) :
    expJacobian I M p v = LinearMap.normDet
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap :=
  (rfl)

variable {I M}

/-- The exponential Jacobian is everywhere nonnegative. -/
theorem expJacobian_nonneg (p : M) (v : TangentSpace I p) : 0 ≤ expJacobian I M p v :=
  LinearMap.normDet_nonneg _

/-- The square of `expJacobian I M p v` equals the Gram determinant of `d(exp_p)_v` on any
orthonormal basis of `T_p M`. -/
theorem expJacobian_sq_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : M) (v : TangentSpace I p) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    expJacobian I M p v ^ 2 = (Matrix.gram ℝ fun i ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v (b i)).det := by
  have h := LinearMap.normDet_sq_eq_det_gram
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h; exact h

/-- `expJacobian I M p v` equals `√(det gram)` on any orthonormal basis of `T_p M`. -/
theorem expJacobian_eq_sqrt_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : M) (v : TangentSpace I p) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    expJacobian I M p v = Real.sqrt (Matrix.gram ℝ fun i ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v (b i)).det := by
  rw [← Real.sqrt_sq (expJacobian_nonneg p v), expJacobian_sq_eq_det_gram p v b]

/-- At the origin `0 ∈ T_p M`, the exponential Jacobian equals `1`. -/
@[simp] theorem expJacobian_zero [I.Boundaryless] [T2Space M] (p : M) :
    expJacobian I M p 0 = 1 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [expJacobian_eq_sqrt_det_gram p 0 b, show (Matrix.gram ℝ fun i ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) 0 (b i)) = 1 by
    ext i j
    rw [Matrix.gram_apply, TauCeti.Manifold.mfderiv_riemannianExp_apply_zero,
      TauCeti.Manifold.mfderiv_riemannianExp_apply_zero, TauCeti.Manifold.riemannianExp_zero,
      Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j, Matrix.det_one, Real.sqrt_one]

end ExpJacobian

section RadialDensityBridge

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Bridge relating `TauCeti.Manifold.radialAreaDensity` (when `[MetricSpace M]` is present) to
`expJacobian`: `radialAreaDensity I M p v r = r ^ (dim E - 1) * expJacobian I M p (r • v)`. -/
theorem radialAreaDensity_eq_rpow_mul_expJacobian (p : M) (v : TangentSpace I p) (r : ℝ) :
    TauCeti.Manifold.radialAreaDensity I M p v r =
      r ^ (Module.finrank ℝ E - 1) * expJacobian I M p (r • v) := (rfl)

end RadialDensityBridge

/-! ### Section 3: Second-Order Ricci Expansion of `expJacobian` -/

private theorem hasDerivAt_mul_of_eq_zero {p q : ℝ → ℝ} {q' : ℝ}
    (hp : ContinuousAt p 0) (hq : HasDerivAt q q' 0) (hq0 : q 0 = 0) :
    HasDerivAt (fun t ↦ p t * q t) (p 0 * q') 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hp.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hasDerivAt_iff_tendsto_slope.mp hq)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope, vsub_eq_sub, sub_zero, hq0, mul_zero, smul_eq_mul]; ring

private theorem abs_sub_le_mul_sq_of_bound {ψ ψ'' : ℝ → ℝ} {r M_bd : ℝ} (hM : 0 ≤ M_bd)
    (hψ_diff : ∀ t ∈ Icc (-|r|) |r|, DifferentiableAt ℝ ψ t)
    (hψ'_diff : ∀ t ∈ Icc (-|r|) |r|, HasDerivAt (deriv ψ) (ψ'' t) t)
    (hψ''_bd : ∀ t ∈ Icc (-|r|) |r|, |ψ'' t| ≤ M_bd) (hψ'0 : deriv ψ 0 = 0) :
    |ψ r - ψ 0| ≤ M_bd * r ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-|r|) |r| := ⟨neg_nonpos.mpr (abs_nonneg r), abs_nonneg r⟩
  have h1 : ∀ t ∈ Icc (-|r|) |r|, |deriv ψ t| ≤ M_bd * |r| := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv ψ) (f' := ψ'')
      (s := Icc (-|r|) |r|) (fun s hs ↦ (hψ'_diff s hs).hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hψ''_bd s hs) (convex_Icc (-|r|) |r|) h0 ht
    rw [hψ'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (f' := deriv ψ)
    (s := Icc (-|r|) |r|) (fun s hs ↦ (hψ_diff s hs).hasDerivAt.hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using h1 s hs)
    (convex_Icc (-|r|) |r|) h0 (abs_le.mp le_rfl)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  exact hmvt2.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

section RicciTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

open scoped Matrix.Norms.Operator in
private theorem expJacobian_smul_taylor_data (x : M) (w : TangentSpace I x) :
    ContDiffAt ℝ ∞ (fun r : ℝ ↦ expJacobian I M x (r • w)) 0 ∧
      HasDerivAt (fun r : ℝ ↦ expJacobian I M x (r • w)) 0 0 ∧
      deriv (deriv (fun r : ℝ ↦ expJacobian I M x (r • w))) 0 =
        -(1 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w := by
  let _ : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let ofMat : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let matEv (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M₀ ↦ M₀ i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let G : TangentSpace I x → Matrix ι ι ℝ := fun v ↦
    Matrix.of fun i j ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b j)
  have hpb : ContDiffAt ℝ ∞ (TauCeti.Manifold.riemannianExpPullbackMetric I M x) 0 :=
    TauCeti.Manifold.contDiffAt_riemannianExpPullbackMetric x
  have hG_entry : ∀ i j : ι, ContDiffAt ℝ ∞
      (fun v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b j)) 0 :=
    fun i j ↦ (hpb.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hG : ContDiffAt ℝ ∞ G 0 := ofMat.contDiff.contDiffAt.comp 0
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hG_entry i j)
  let A : ℝ → Matrix ι ι ℝ := fun r ↦ G (r • w)
  have hline : ContDiff ℝ ∞ (fun r : ℝ ↦ r • w) := contDiff_id.smul contDiff_const
  have hA : ContDiffAt ℝ ∞ A 0 := ContDiffAt.comp (g := G) (f := fun r : ℝ ↦ r • w) 0
    (by simpa only [zero_smul] using hG) hline.contDiffAt
  let f : ℝ → ℝ := fun r ↦ (A r).det
  have hf_cd : ContDiffAt ℝ ∞ f 0 := (Matrix.contDiff_det (𝕜 := ℝ)).contDiffAt.comp 0 hA
  have hA0 : A 0 = 1 := by
    ext i j; simp only [A, G, zero_smul, Matrix.of_apply,
      TauCeti.Manifold.riemannianExpPullbackMetric_zero, Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hf0 : f 0 = 1 := by simp [f, hA0]
  have hJ_eq : (fun r : ℝ ↦ expJacobian I M x (r • w)) = fun r ↦ Real.sqrt (f r) := funext fun r ↦
    by rw [expJacobian_eq_sqrt_det_gram x (r • w) b]; dsimp only [f]; congr 2; ext i j
       simp [A, G, Matrix.gram_apply, TauCeti.Manifold.riemannianExpPullbackMetric_apply]
  have hJ_cd : ContDiffAt ℝ ∞ (fun r : ℝ ↦ expJacobian I M x (r • w)) 0 := by
    rw [hJ_eq]; exact hf_cd.sqrt (by rw [hf0]; exact one_ne_zero)
  have hA_diff_ev : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ A r :=
    ((hA.of_le (m := 2) (by simp)).eventually (by simp)).mono fun _ hr ↦
      hr.differentiableAt (by norm_num)
  have hA_entry_cd : ∀ i j : ι, ContDiffAt ℝ ∞ (fun r ↦ A r i j) 0 := fun i j ↦
    (matEv i j).contDiff.contDiffAt.comp 0 hA
  have hA_entry_d0 : ∀ i j : ι, deriv (fun r ↦ A r i j) 0 = 0 := fun i j ↦ by
    have hsm : HasDerivAt (fun r : ℝ ↦ r • w) w (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hpb_ev : HasFDerivAt
        (fun v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b j))
        (fderiv ℝ (fun v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b j)) 0)
        ((0 : ℝ) • w) := by
      simpa only [zero_smul] using ((hG_entry i j).differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ
        (fun v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b j)) 0 = 0 := by
      ext u; rw [TauCeti.fderiv_clm_apply_const_apply₂ (hpb.differentiableAt (by simp))
        (b i) (b j) u, TauCeti.Manifold.fderiv_riemannianExpPullbackMetric_zero]; simp
    have h1d := (hpb_ev.comp_hasDerivAt (0 : ℝ) hsm).deriv
    simp only [Function.comp_def, h2, zero_apply] at h1d; exact h1d
  have hf_deriv_ev : deriv f =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ ∑ i : ι, ∑ j : ι, (A r).adjugate i j * deriv (fun s ↦ A s j i) r := by
    filter_upwards [hA_diff_ev] with r hr
    have hdf : HasDerivAt f (fderiv ℝ Matrix.det (A r) (deriv A r)) r :=
      (Matrix.differentiable_det (A r)).hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt
    rw [hdf.deriv, Matrix.fderiv_det_apply_adjugate, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg _ ((matEv j i).hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).deriv.symm
  have hf_d0 : deriv f 0 = 0 := by
    rw [show deriv f 0 = _ from hf_deriv_ev.self_of_nhds]; simp [hA_entry_d0]
  have hf_dd0 : HasDerivAt (deriv f)
      (-(2 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w) 0 := by
    have hsum' : HasDerivAt
        (∑ i : ι, ∑ j : ι, fun r ↦ (A r).adjugate i j * deriv (fun s ↦ A s j i) r)
        (∑ i : ι, ∑ j : ι, (A 0).adjugate i j * deriv (deriv (fun s ↦ A s j i)) 0) 0 := by
      refine HasDerivAt.sum fun i _ ↦ HasDerivAt.sum fun j _ ↦ ?_
      have hadj_c : ContinuousAt (fun r ↦ (A r).adjugate i j) 0 :=
        ((matEv i j).continuous.comp continuous_id.matrix_adjugate).continuousAt.comp
          hA.continuousAt
      have hcd2 : ContDiffAt ℝ 2 (fun s ↦ A s j i) 0 := (hA_entry_cd j i).of_le (by simp)
      have hd_diff := (((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))).hasDerivAt
      exact hasDerivAt_mul_of_eq_zero hadj_c hd_diff (hA_entry_d0 j i)
    have hsum : HasDerivAt
        (fun r ↦ ∑ i : ι, ∑ j : ι, (A r).adjugate i j * deriv (fun s ↦ A s j i) r)
        (∑ i : ι, ∑ j : ι, (A 0).adjugate i j * deriv (deriv (fun s ↦ A s j i)) 0) 0 :=
      hsum'.congr_of_eventuallyEq (.of_forall fun r ↦ by simp only [Finset.sum_apply])
    have hval : (∑ i : ι, ∑ j : ι, (A 0).adjugate i j * deriv (deriv (fun s ↦ A s j i)) 0) =
        -(2 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w := by
      rw [hA0, Matrix.adjugate_one]
      have hpb2 := hpb.of_le (m := 2) (by simp)
      have hdiag : ∀ i : ι, deriv (deriv (fun s ↦ A s i i)) 0 =
          -(2 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b i) w w)
            (b i) := fun i ↦ by
        have hline_dd := ContDiffAt.deriv_deriv_comp_add_smul
          (f := fun v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M x v (b i) (b i))
          (x := 0) (t := (0 : ℝ)) (y := w) (by simpa using (hG_entry i i).of_le (by simp))
        simp only [zero_add, zero_smul] at hline_dd
        change deriv (deriv (fun s ↦
          TauCeti.Manifold.riemannianExpPullbackMetric I M x (s • w) (b i) (b i))) 0 = _
        rw [hline_dd, TauCeti.fderiv_fderiv_clm_apply_const_apply₂
          ((hpb2.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
          ((hpb2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
          (b i) (b i) w w,
          TauCeti.Manifold.fderiv_fderiv_riemannianExpPullbackMetric_apply_self]
      have hric : (leviCivitaConnection I M).ricciTensor x w w =
          ∑ i : ι, inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b i) w w) (b i) := by
        rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b w w]
        exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, hdiag, ← Finset.mul_sum, hric]
    rw [hval] at hsum; exact hsum.congr_of_eventuallyEq hf_deriv_ev
  have hf_pos_ev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < f r :=
    hf_cd.continuousAt.eventually (Ioi_mem_nhds (by rw [hf0]; exact zero_lt_one))
  have hf_diff_ev : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ f r :=
    ((hf_cd.of_le (m := 2) (by simp)).eventually (by simp)).mono fun _ hr ↦
      hr.differentiableAt (by norm_num)
  have hJ_deriv_ev : deriv (fun s : ℝ ↦ expJacobian I M x (s • w)) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ (2 * Real.sqrt (f r))⁻¹ * deriv f r := by
    rw [hJ_eq]; filter_upwards [hf_diff_ev, hf_pos_ev] with r hdr hpos
    rw [(hdr.hasDerivAt.sqrt hpos.ne').deriv, inv_mul_eq_div]
  have hJ_d0 : HasDerivAt (fun r : ℝ ↦ expJacobian I M x (r • w)) 0 0 := by
    rw [hJ_eq]
    simpa [hf_d0] using (hf_diff_ev.self_of_nhds.hasDerivAt.sqrt (by rw [hf0]; exact one_ne_zero))
  have hJ_dd0 : HasDerivAt (deriv (fun r : ℝ ↦ expJacobian I M x (r • w)))
      (-(1 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w) 0 := by
    have hpc : ContinuousAt (fun r ↦ (2 * Real.sqrt (f r))⁻¹) 0 :=
      (continuousAt_const.mul (hf_cd.continuousAt.sqrt)).inv₀ (by simp [hf0])
    have hp0 : (2 * Real.sqrt (f 0))⁻¹ = (1 / 2 : ℝ) := by simp [hf0]
    have hmul := hasDerivAt_mul_of_eq_zero hpc hf_dd0 hf_d0
    rw [hp0, show (1 / 2 : ℝ) * (-(2 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w) =
      -(1 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w by ring] at hmul
    exact hmul.congr_of_eventuallyEq hJ_deriv_ev
  exact ⟨hJ_cd, hJ_d0, hJ_dd0.deriv⟩

/-- **Second-order Ricci curvature expansion of the exponential Jacobian.** Along every radial
ray `r ↦ expJacobian I M x (r • w)`,
`J_x(r w) = 1 - (1 / 6) Ric_x(w, w) r² + O(|r|³)` as `r → 0`. -/
theorem expJacobian_taylor_ricci (x : M) (w : TangentSpace I x) :
    (fun r : ℝ ↦ expJacobian I M x (r • w) -
      (1 - (1 / 6 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w * r ^ 2))
      =O[𝓝 0] fun r : ℝ ↦ |r| ^ 3 := by
  obtain ⟨hcd, hd0, hdd0⟩ := expJacobian_smul_taylor_data x w
  have ht := (hcd.of_le (by simp)).isBigO_sub_taylor_two
  have hf1 : fderiv ℝ (fun r : ℝ ↦ expJacobian I M x (r • w)) 0 = 0 :=
    ContinuousLinearMap.ext fun r ↦ by simp only [zero_apply]; rw [hd0.hasFDerivAt.fderiv]; simp
  have hf2 : ∀ r : ℝ,
      fderiv ℝ (fderiv ℝ (fun s : ℝ ↦ expJacobian I M x (s • w))) 0 r r =
        r ^ 2 * (-(1 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w) := fun r ↦ by
    have h11 : fderiv ℝ (fderiv ℝ (fun s : ℝ ↦ expJacobian I M x (s • w))) 0 1 1 =
        -(1 / 3 : ℝ) * (leviCivitaConnection I M).ricciTensor x w w := by
      have hc := ContDiffAt.deriv_deriv_comp_add_smul
        (f := fun s : ℝ ↦ expJacobian I M x (s • w)) (x := (0 : ℝ)) (t := (0 : ℝ))
        (y := (1 : ℝ)) (by simpa using hcd.of_le (by simp))
      simpa only [zero_add, zero_smul, smul_eq_mul, mul_one, hdd0] using hc.symm
    conv_lhs => rw [show r = r • (1 : ℝ) by simp]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h11]; ring
  refine ht.congr' (.of_forall fun r ↦ ?_)
    (.of_forall fun r ↦ by simp [sub_zero, Real.norm_eq_abs])
  simp only [sub_zero, zero_smul, expJacobian_zero, hf1, zero_apply, smul_eq_mul, hf2]; ring

/-! ### Section 4: Uniform Quadratic Bound on Compact Manifolds & Non-Vacuity Witnesses -/

open scoped Matrix.Norms.Operator in
private theorem exists_local_abs_expJacobian_sub_one_le_mul_sq [CompactSpace M]
    (z₀ : TangentBundle I M) :
    ∃ W ∈ 𝓝 z₀, ∃ δ > 0, ∃ M_bd > 0, ∀ z ∈ W, ∀ r : ℝ, |r| ≤ δ →
      |expJacobian I M z.proj (r • z.2) - 1| ≤ M_bd * r ^ 2 := by
  let p₀ : M := z₀.proj; let e := trivializationAt E (TangentSpace I) p₀
  let zBase : TangentBundle I M := TotalSpace.mk' E p₀ (0 : TangentSpace I p₀)
  let ψ : E × E → TangentBundle I M := (extChartAt I.tangent zBase).symm
  let U : Set (E × E) := (extChartAt I.tangent zBase).target
  have hU_open : IsOpen U := isOpen_extChartAt_target zBase
  let F : E × E → M := fun y ↦ TauCeti.Manifold.riemannianExp I M (ψ y).proj (ψ y).2
  have hF_sm : ContMDiffOn 𝓘(ℝ, E × E) I ∞ F U := by
    have hexp_sm : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M z.proj z.2) := by
      rw [← contMDiffOn_univ]
      exact TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle.mono fun z _ ↦ by
        change z.2 ∈ TauCeti.Manifold.expDomain I M z.proj
        rw [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]; exact mem_univ _
    exact hexp_sm.comp_contMDiffOn (contMDiffOn_extChartAt_symm zBase)
  let n := Module.finrank ℝ E; let bE := Module.finBasis ℝ E
  let F_eucl := EuclideanSpace ℝ (Fin n); let bF := EuclideanSpace.basisFun (Fin n) ℝ
  let L_FE : F_eucl ≃L[ℝ] E := (bF.toBasis.equiv bE (Equiv.refl _)).toContinuousLinearEquiv
  let Gexp : E × E → Matrix (Fin n) (Fin n) ℝ := fun y ↦ Matrix.of fun i j ↦
    inner ℝ (mfderiv 𝓘(ℝ, E × E) I F y (0, bE i)) (mfderiv 𝓘(ℝ, E × E) I F y (0, bE j))
  have hGexp_sm : ContDiffOn ℝ ∞ Gexp U := by
    let ofMat : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ofMat.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    exact hF_sm.contDiffOn_inner_mfderiv (m := ∞) (by simp) hU_open (0, bE i) (0, bE j)
  let D : E × E → ℝ := fun y ↦ (Gexp y).det
  have hD_sm : ContDiffOn ℝ ∞ D U := (Matrix.contDiff_det (𝕜 := ℝ)).comp_contDiffOn hGexp_sm
  have hψ_eq : ∀ (x w : E), x ∈ (extChartAt I p₀).target →
      (extChartAt I p₀).symm x ∈ e.baseSet → ψ (x, w) =
        TotalSpace.mk' E ((extChartAt I p₀).symm x) (e.symm ((extChartAt I p₀).symm x) w) := by
    intro x w _ hxb
    change ((extChartAt (I.prod 𝓘(ℝ, E)) zBase).symm (x, w)) = _
    rw [FiberBundle.extChartAt]; simp only [PartialEquiv.trans_symm_eq_symm_trans_symm,
      PartialEquiv.trans_apply, PartialEquiv.prod_symm, PartialEquiv.refl_symm]
    exact (e.mk_symm hxb w).symm
  have hD_rel : ∀ z : TangentBundle I M, z.proj ∈ (chartAt H p₀).source →
      ∃ c > 0, ∀ t : ℝ, (extChartAt I p₀ z.proj, t • (e z).2) ∈ U ∧
        D (extChartAt I p₀ z.proj, t • (e z).2) = expJacobian I M z.proj (t • z.2) ^ 2 * c := by
    intro z hzp
    let x := extChartAt I p₀ z.proj; let w := (e z).2
    have hx_t : x ∈ (extChartAt I p₀).target :=
      (extChartAt I p₀).map_source (by rwa [extChartAt_source])
    have hxz : (extChartAt I p₀).symm x = z.proj :=
      (extChartAt I p₀).left_inv (by rwa [extChartAt_source])
    have hbase : z.proj ∈ e.baseSet := by
      dsimp only [e]; rwa [TangentBundle.trivializationAt_baseSet]
    have hsymm_w : e.symm z.proj w = z.2 := by simpa [w] using e.symm_apply_apply_mk hbase z.2
    let L : E ≃L[ℝ] TangentSpace I z.proj := (e.continuousLinearEquivAt ℝ z.proj hbase).symm
    have hL_apply : ∀ u : E, L u = e.symm z.proj u := fun u ↦ by
      simp only [L, Trivialization.continuousLinearEquivAt_symm_apply]
    let S_equiv : F_eucl ≃ₗ[ℝ] TangentSpace I z.proj := L_FE.toLinearEquiv.trans L.toLinearEquiv
    let S : F_eucl →ₗ[ℝ] TangentSpace I z.proj := S_equiv.toLinearMap
    have hSb : ∀ i, S (bF i) = L (bE i) := fun i ↦ by
      change L (bF.toBasis.equiv bE (Equiv.refl _) (bF.toBasis i)) = L (bE i)
      rw [bF.toBasis.equiv_apply i bE (Equiv.refl _)]; rfl
    have hS_ne : S.normDet ≠ 0 := mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp
      (not_not.mpr (LinearMap.ker_eq_bot_of_injective S_equiv.injective))
    refine ⟨S.normDet ^ 2, sq_pos_of_ne_zero hS_ne, fun t ↦ ?_⟩
    have hmemU : (x, t • w) ∈ U := by
      change (x, t • w) ∈ (extChartAt (I.prod 𝓘(ℝ, E)) zBase).target
      rw [FiberBundle.extChartAt_target]; refine ⟨⟨hx_t, ?_⟩, mem_univ _⟩
      change (extChartAt I p₀).symm x ∈ (trivializationAt E (TangentSpace I) p₀).baseSet
      rw [hxz]; exact hbase
    let T : TangentSpace I z.proj →ₗ[ℝ]
        TangentSpace I (TauCeti.Manifold.riemannianExp I M z.proj (t • z.2)) :=
      (mfderiv 𝓘(ℝ, TangentSpace I z.proj) I
        (TauCeti.Manifold.riemannianExp I M z.proj) (t • z.2)).toLinearMap
    have hG_eq : Gexp (x, t • w) = Matrix.gram ℝ (fun i ↦ (T.comp S) (bF i)) := by
      let ι : E → E × E := fun v ↦ (x, v)
      have hι : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ι (t • w) (ContinuousLinearMap.inr ℝ E E) :=
        hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_const x (t • w)).prodMk (hasFDerivAt_id _))
      have hcomp1 := (((hF_sm.contMDiffAt (hU_open.mem_nhds hmemU)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp (t • w) hι).mfderiv
      have hFι : F ∘ ι = TauCeti.Manifold.riemannianExp I M z.proj ∘ L := funext fun v ↦ by
        simp only [F, ι, Function.comp_apply]; rw [hψ_eq x v hx_t (by rwa [hxz]), hxz, hL_apply]
      have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I z.proj) I
          (TauCeti.Manifold.riemannianExp I M z.proj) (L (t • w)) := by
        rw [map_smul, hL_apply, hsymm_w]
        exact ((TauCeti.Manifold.contMDiffOn_riemannianExp z.proj).contMDiffAt
          (by rw [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]; exact univ_mem)
          ).mdifferentiableAt (by simp)
      have hcomp2 := (hexp_d.hasMFDerivAt.comp (t • w)
        (hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt)).mfderiv
      have hslice : ∀ u : E,
          mfderiv 𝓘(ℝ, E × E) I F (x, t • w) (0, u) = mfderiv 𝓘(ℝ, E) I (F ∘ ι) (t • w) u :=
        fun u ↦ (DFunLike.congr_fun hcomp1 u).symm
      ext i j; rw [Matrix.gram_apply]
      simp only [Gexp, Matrix.of_apply, LinearMap.comp_apply, hSb, hslice (bE i), hslice (bE j)]
      refine (congrArg (fun g : E → M ↦
        ⟪mfderiv 𝓘(ℝ, E) I g (t • w) (bE i), mfderiv 𝓘(ℝ, E) I g (t • w) (bE j)⟫_ℝ) hFι).trans ?_
      rw [hcomp2]
      exact congrArg (fun v₀ : TangentSpace I z.proj ↦
        ⟪mfderiv 𝓘(ℝ, TangentSpace I z.proj) I
            (TauCeti.Manifold.riemannianExp I M z.proj) v₀ (L (bE i)),
          mfderiv 𝓘(ℝ, TangentSpace I z.proj) I
            (TauCeti.Manifold.riemannianExp I M z.proj) v₀ (L (bE j))⟫_ℝ)
        (by rw [map_smul, hL_apply, hsymm_w] : L (t • w) = t • z.2)
    have hsq_TS := LinearMap.normDet_sq_eq_det_gram (T.comp S) bF
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq_TS
    have hcomp_det : (T.comp S).normDet = expJacobian I M z.proj (t • z.2) * S.normDet :=
      LinearMap.normDet_comp_of_finrank_eq S T (by simp [F_eucl, n, TauCeti.finrank_tangentSpace])
    refine ⟨hmemU, ?_⟩
    change (Gexp (x, t • w)).det = expJacobian I M z.proj (t • z.2) ^ 2 * S.normDet ^ 2
    rw [hG_eq, ← hsq_TS, hcomp_det, mul_pow]
  let UD : Set (E × E) := {y ∈ U | 0 < D y}
  let V : Set (E × E) := UD ∩ (fun y : E × E ↦ (y.1, (0 : E))) ⁻¹' UD
  have hUD_open : IsOpen UD := hD_sm.continuousOn.isOpen_inter_preimage hU_open isOpen_Ioi
  have hV_open : IsOpen V :=
    hUD_open.inter (hUD_open.preimage (continuous_fst.prodMk continuous_const))
  let g : E × E → ℝ := fun y ↦ Real.sqrt (D y / D (y.1, 0))
  have hg_sm : ContDiffOn ℝ ∞ g V := fun y hy ↦
    (((hD_sm.contDiffAt (hU_open.mem_nhds hy.1.1)).div
      (ContDiffAt.comp (g := D) y (hD_sm.contDiffAt (hU_open.mem_nhds hy.2.1))
        ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : E × E → E)).prodMk contDiff_const).contDiffAt)
      hy.2.2.ne').sqrt (div_pos hy.1.2 hy.2.2).ne').contDiffWithinAt
  have hg_eq : ∀ (z : TangentBundle I M) (t : ℝ), z.proj ∈ (chartAt H p₀).source →
      (extChartAt I p₀ z.proj, t • (e z).2) ∈ V →
      expJacobian I M z.proj (t • z.2) = g (extChartAt I p₀ z.proj, t • (e z).2) := by
    intro z t hzp hmemV
    obtain ⟨c, hc, hrel⟩ := hD_rel z hzp; obtain ⟨_, hDt⟩ := hrel t; obtain ⟨_, hD0⟩ := hrel 0
    simp only [zero_smul, expJacobian_zero, one_pow, one_mul] at hD0
    refine (sq_eq_sq₀ (expJacobian_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
    dsimp only [g]
    rw [Real.sq_sqrt (div_pos hmemV.1.2 hmemV.2.2).le, hDt, hD0, mul_div_cancel_right₀ _ hc.ne']
  let x₀ : E := extChartAt I p₀ p₀; let w₀ : E := (e z₀).2
  have hx₀_V : (x₀, (0 : E)) ∈ V := by
    obtain ⟨c₀, hc₀, hrel₀⟩ := hD_rel z₀ (mem_chart_source H p₀); obtain ⟨hU0, hD0⟩ := hrel₀ 0
    simp only [zero_smul, expJacobian_zero, one_pow, one_mul] at hD0 hU0
    exact ⟨⟨hU0, by rw [hD0]; exact hc₀⟩, ⟨hU0, by rw [hD0]; exact hc₀⟩⟩
  let H₂ : (E × E) × E → ℝ := fun q ↦ fderiv ℝ (fderiv ℝ g) q.1 (0, q.2) (0, q.2)
  have hH₂_cont : ContinuousAt H₂ ((x₀, 0), w₀) := by
    have hf2_at :=
      ((hg_sm.fderiv_of_isOpen (m := 1) hV_open (by simp)).continuousOn_fderiv_of_isOpen
        hV_open le_rfl).continuousAt (hV_open.mem_nhds hx₀_V)
    have hfst : ContinuousAt (fun q : (E × E) × E ↦ fderiv ℝ (fderiv ℝ g) q.1) ((x₀, 0), w₀) :=
      hf2_at.comp (f := Prod.fst) continuous_fst.continuousAt
    have hvec : ContinuousAt (fun q : (E × E) × E ↦ ((0 : E), q.2)) ((x₀, 0), w₀) :=
      continuousAt_const.prodMk continuous_snd.continuousAt
    exact isBoundedBilinearMap_apply.continuous.continuousAt.comp
      ((isBoundedBilinearMap_apply.continuous.continuousAt.comp (hfst.prodMk hvec)).prodMk hvec)
  let mapXW : TangentBundle I M × ℝ → E × E := fun q ↦ (extChartAt I p₀ q.1.proj, q.2 • (e q.1).2)
  have hz₀_src : z₀ ∈ e.source := e.mem_source.mpr (mem_chart_source H p₀)
  have hcont_x : ContinuousAt (fun q : TangentBundle I M × ℝ ↦ extChartAt I p₀ q.1.proj)
      (z₀, (0 : ℝ)) :=
    ((continuousOn_extChartAt (I := I) p₀).continuousAt
      ((isOpen_extChartAt_source (I := I) p₀).mem_nhds (mem_extChartAt_source (I := I) p₀))).comp
      ((FiberBundle.continuous_proj E _).comp continuous_fst).continuousAt
  have hcont_w : ContinuousAt (fun q : TangentBundle I M × ℝ ↦ (e q.1).2) (z₀, (0 : ℝ)) :=
    continuous_snd.continuousAt.comp ((e.continuousOn.continuousAt
      (e.open_source.mem_nhds hz₀_src)).comp continuous_fst.continuousAt)
  have hcont_map : ContinuousAt mapXW (z₀, (0 : ℝ)) :=
    hcont_x.prodMk (continuous_snd.continuousAt.smul hcont_w)
  let M_bd : ℝ := |H₂ ((x₀, 0), w₀)| + 1
  have hM_pos : 0 < M_bd := by positivity
  have hP1 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, (0 : ℝ)), q.1.proj ∈ (chartAt H p₀).source :=
    ((FiberBundle.continuous_proj E _).comp continuous_fst).continuousAt.eventually
      ((chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀))
  have hP2 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, (0 : ℝ)), mapXW q ∈ V :=
    hcont_map.eventually (by simpa [mapXW, x₀] using hV_open.mem_nhds hx₀_V)
  have hP3 : ∀ᶠ q : TangentBundle I M × ℝ in 𝓝 (z₀, (0 : ℝ)),
      |H₂ (mapXW q, (e q.1).2)| ≤ M_bd := by
    have hH₂_at : ContinuousAt H₂ (mapXW (z₀, (0 : ℝ)), (e z₀).2) := by
      simpa only [mapXW, x₀, w₀, zero_smul] using hH₂_cont
    have hc : ContinuousAt (fun q : TangentBundle I M × ℝ ↦ |H₂ (mapXW q, (e q.1).2)|)
        (z₀, (0 : ℝ)) := continuous_abs.continuousAt.comp
      (ContinuousAt.comp (g := H₂) hH₂_at (hcont_map.prodMk hcont_w))
    exact (hc.eventually (Iio_mem_nhds (by
      simpa only [mapXW, x₀, w₀, zero_smul] using lt_add_one |H₂ ((x₀, 0), w₀)|))).mono fun _ ↦
      le_of_lt
  have hP := hP1.and (hP2.and hP3)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hP
  obtain ⟨P, hP_m, Q, hQ_m, hPQ⟩ := hP
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hQ_m
  refine ⟨{z | P z}, hP_m, ε / 2, half_pos hε_pos, M_bd, hM_pos, fun z hz r hr ↦ ?_⟩
  have hmem_ball : ∀ t : ℝ, |t| ≤ |r| → t ∈ Metric.ball (0 : ℝ) ε := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  let x := extChartAt I p₀ z.proj; let w := (e z).2; let φ : ℝ → ℝ := fun t ↦ g (x, t • w)
  have hz_chart : z.proj ∈ (chartAt H p₀).source := (hPQ hz (hε_ball (hmem_ball 0 (by simp)))).1
  have hφ_cd : ∀ t ∈ Metric.ball (0 : ℝ) ε, ContDiffAt ℝ ∞ φ t := fun t ht ↦
    ContDiffAt.comp (g := g) t (hg_sm.contDiffAt (hV_open.mem_nhds (hPQ hz (hε_ball ht)).2.1))
      ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ x).prodMk
        (contDiff_id.smul (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ w))).contDiffAt
  have hφ_eq_exp : φ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ expJacobian I M z.proj (t • z.2) := by
    filter_upwards [Metric.ball_mem_nhds 0 hε_pos] with t ht
    exact (hg_eq z t hz_chart (hPQ hz (hε_ball ht)).2.1).symm
  have hφ0 : φ 0 = 1 := by
    rw [hφ_eq_exp.self_of_nhds]; dsimp only; rw [zero_smul, expJacobian_zero]
  have hφ'0 : deriv φ 0 = 0 := by
    rw [hφ_eq_exp.deriv_eq, (expJacobian_smul_taylor_data z.proj z.2).2.1.deriv]
  have hφ'' : ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (deriv φ) (H₂ ((x, t • w), w)) t :=
    fun t ht ↦ by
      have hcd2 : ContDiffAt ℝ 2 g ((x, 0) + t • (0, w)) := by
        simpa only [Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero, zero_add] using
          (hg_sm.contDiffAt (hV_open.mem_nhds (hPQ hz (hε_ball ht)).2.1)).of_le (by simp)
      simpa only [φ, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero, zero_add, H₂] using
        ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt_deriv_comp_add_smul
          ((hcd2.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  rw [← hφ0, hg_eq z r hz_chart (hPQ hz (hε_ball (hmem_ball r le_rfl))).2.1]
  exact abs_sub_le_mul_sq_of_bound hM_pos.le
    (fun t ht ↦ (hφ_cd t (hmem_ball t (abs_le.mpr ht))).differentiableAt (by simp))
    (fun t ht ↦ hφ'' t (hmem_ball t (abs_le.mpr ht)))
    (fun t ht ↦ (hPQ hz (hε_ball (hmem_ball t (abs_le.mpr ht)))).2.2) hφ'0

/-- **Uniform quadratic bound on the exponential Jacobian on compact manifolds.** If `M` is a
compact boundaryless smooth finite-dimensional Hausdorff Riemannian manifold, there exist `r₀ > 0`
and `C > 0` such that for all `x ∈ M`, every unit vector `w ∈ T_x M`, and every `r ∈ [-r₀, r₀]`,
`r • w ∈ expDomain I M x` and `|expJacobian I M x (r • w) - 1| ≤ C r²`. -/
theorem exists_pos_abs_expJacobian_sub_one_le_mul_sq [CompactSpace M] :
    ∃ r₀ > 0, ∃ C > 0, ∀ (x : M) (w : TangentSpace I x), ‖w‖ = 1 → ∀ r : ℝ, |r| ≤ r₀ →
      r • w ∈ TauCeti.Manifold.expDomain I M x ∧ |expJacobian I M x (r • w) - 1| ≤ C * r ^ 2 := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ isEmptyElim x⟩
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  let S : Set (TangentBundle I M) := {z : TangentBundle I M | ‖z.2‖ = 1}
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨z_witness, hz_witness⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x w hw _ _ ↦ ?_⟩
    exfalso; have hmem : TotalSpace.mk' E x w ∈ S := hw; rw [hS_empty] at hmem; exact hmem
  have hS_closed : IsClosed S :=
    isClosed_eq (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const
  have hS_compact : IsCompact S := (TauCeti.isCompact_setOf_norm_le_bundle (B := M) (F := E)
    (V := fun x : M ↦ TangentSpace I x) continuous_const
    (r := fun _ ↦ (1 : ℝ))).of_isClosed_subset hS_closed (fun z (hz : ‖z.2‖ = 1) ↦ hz.le)
  have hloc : ∀ z₀ ∈ S, ∃ W : Set (TangentBundle I M), IsOpen W ∧ z₀ ∈ W ∧ ∃ δ > 0, ∃ M_bd > 0,
      ∀ z ∈ W, ∀ r : ℝ, |r| ≤ δ → |expJacobian I M z.proj (r • z.2) - 1| ≤ M_bd * r ^ 2 :=
    fun z₀ _ ↦ by
      obtain ⟨W₀, hW₀, δ, hδ, M_bd, hM, hbd⟩ := exists_local_abs_expJacobian_sub_one_le_mul_sq z₀
      obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := mem_nhds_iff.mp hW₀
      exact ⟨W, hW_open, hz₀W, δ, hδ, M_bd, hM, fun z hz r hr ↦ hbd z (hW_sub hz) r hr⟩
  choose W hW_open hzW δ hδ M_bd hM_bd hbd using hloc
  obtain ⟨t, ht⟩ := hS_compact.elim_nhds_subcover' W fun z hz ↦ (hW_open z hz).mem_nhds (hzW z hz)
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simpa [h] using ht hz_witness
  rcases ht_ne with ⟨z₁, hz₁⟩
  refine ⟨t.inf' ⟨z₁, hz₁⟩ fun z ↦ δ z.1 z.2,
    (Finset.lt_inf'_iff ⟨z₁, hz₁⟩).mpr fun z _ ↦ hδ z.1 z.2,
    t.sup' ⟨z₁, hz₁⟩ fun z ↦ M_bd z.1 z.2,
    (hM_bd z₁.1 z₁.2).trans_le (Finset.le_sup' (fun z ↦ M_bd z.1 z.2) hz₁), fun x w hw r hr ↦
      ⟨by rw [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]; exact mem_univ _, ?_⟩⟩
  have hmemS : TotalSpace.mk' E x w ∈ S := hw
  obtain ⟨z₂, hz₂_t, hz₂_W⟩ := Set.mem_iUnion₂.mp (ht hmemS)
  exact (hbd z₂.1 z₂.2 (TotalSpace.mk' E x w) hz₂_W r
    (hr.trans (Finset.inf'_le (fun z ↦ δ z.1 z.2) hz₂_t))).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun z ↦ M_bd z.1 z.2) hz₂_t) (sq_nonneg r))

end RicciTaylor

/-- Non-vacuity witness on flat `ℝ²`: `expJacobian` equals `1` everywhere. -/
theorem expJacobian_euclideanFinTwo (p : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    expJacobian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p v = 1 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
  rw [expJacobian_eq_sqrt_det_gram p v b, show (Matrix.gram ℝ fun i ↦
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) p) v (b i)) = 1 by
    ext i j; rw [Matrix.gram_apply, TauCeti.Manifold.inner_mfderiv_riemannianExp_model_space,
      Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j, Matrix.det_one, Real.sqrt_one]

/-- Non-vacuity witness on the round `2`-sphere `S²`: `expJacobian` at the origin equals `1`. -/
theorem expJacobian_sphereTwo_zero (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    expJacobian (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p 0 = 1 :=
  expJacobian_zero p

/-- Non-vacuity witness on the round `2`-sphere `S²`: there exist `p ∈ S²` and a unit tangent
vector `w ∈ T_p S²` with `(1 / 6) Ric_p(w, w) = 1 / 6` and `expJacobian (𝓡 2) S² p 0 = 1`. -/
theorem ricci_sphereTwo_witness :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : TangentSpace (𝓡 2) p), ‖w‖ = 1 ∧
      expJacobian (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p 0 = 1 ∧
      (1 / 6 : ℝ) * (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor p w w = 1 / 6 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hdim)
  refine ⟨p, b ⟨0, by decide⟩, b.orthonormal.1 _, expJacobian_zero p, ?_⟩
  rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, b.orthonormal.1 _]; norm_num

end RiemannianBV

end
