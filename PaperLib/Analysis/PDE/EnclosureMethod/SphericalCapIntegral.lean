/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EnclosureMethod.SphericalCap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Three-Dimensional Spherical-Cap Change of Variables and Cap Integrals

Genuine three-dimensional Lebesgue change-of-variables formula on the spherical-cap slice
$B_\delta(c_{\mathrm{tb}}(p, q, R, \delta)) \setminus \overline{B}_{R - \delta'}(p)$ via the
coordinate diffeomorphism $\Upsilon(r, s, \phi)$ with Jacobian determinant
$sr / \sqrt{r^2 - s^2}$, together with exact angular and radial evaluations for scalar and
cross-product weighted integrands, set-monotonicity into an enclosing domain $D$, and outer-layer
polynomial cap volume growth (`PaperLib.EnclosureMethod.HasPolynomialCapVolume`) for interior
touching balls ($m = 2$) and bounded three-dimensional Lipschitz domains ($m = 3$).

## Main declarations
* `PaperLib.EnclosureMethod.setIntegral_touchingBall_diff_closedBall_eq_iterated`
* `PaperLib.EnclosureMethod.integral_norm_sq_crossProduct3D_sphericalCapMap`
* `PaperLib.EnclosureMethod.integral_s_div_sqrt_sub_sq`,
  `PaperLib.EnclosureMethod.integral_s_mul_sqrt_sub_sq`,
  `PaperLib.EnclosureMethod.integral_s_cube_div_sqrt_sub_sq`
* `PaperLib.EnclosureMethod.setIntegral_touchingBall_diff_closedBall_radial`
* `PaperLib.EnclosureMethod.setIntegral_touchingBall_diff_closedBall_radial_mul_cross`
* `PaperLib.EnclosureMethod.setIntegral_touchingBall_diff_closedBall_le`
* `PaperLib.EnclosureMethod.HasPolynomialCapVolume`,
  `PaperLib.EnclosureMethod.hasPolynomialCapVolume_def`,
  `PaperLib.EnclosureMethod.hasPolynomialCapVolume_iff`,
  `PaperLib.EnclosureMethod.IsInteriorTouchingBall.hasPolynomialCapVolume`,
  `PaperLib.EnclosureMethod.hasPolynomialCapVolume_of_isLipschitzDomain`,
  `PaperLib.EnclosureMethod.exists_hasPolynomialCapVolume`,
  `PaperLib.EnclosureMethod.not_hasPolynomialCapVolume_empty`,
  `PaperLib.EnclosureMethod.not_hasPolynomialCapVolume_singleton`

## References
* V. Isakov, *Inverse Problems for Partial Differential Equations*, Springer, 1998.
  DOI: `10.1007/978-1-4899-0030-2`.
* M. Ikehata, *Reconstruction of the support function for inclusion from boundary measurements*,
  Journal of Inverse and Ill-Posed Problems 8 (2000), no. 4, 367–378.
  DOI: `10.1515/jiip.2000.8.4.367`.
* M. Ikehata and M. Kawashita, *The enclosure method for the heat equation*, Inverse Problems 25
  (2009), no. 7, 075005. DOI: `10.1088/0266-5611/25/7/075005`.
-/

public section
noncomputable section

namespace PaperLib.EnclosureMethod

open EuclideanSpace MeasureTheory Metric PaperLib.PDE Real Set TauCeti.PDE
open scoped RealInnerProductSpace Topology

/-! ### 5. Three-dimensional spherical-cap change of variables -/

section ChangeOfVariables

/-- Standard-coordinate spherical-cap map $(r, s, \phi) \mapsto (\sqrt{r^2 - s^2}, s\cos\phi,
s\sin\phi)$ on $\mathbb{R}^3$. -/
private def stdCapMap (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (u 0 ^ 2 - u 1 ^ 2), u 1 * Real.cos (u 2), u 1 * Real.sin (u 2)]

/-- Linear Jacobian matrix of `stdCapMap` at $u = (r, s, \phi)$. -/
private def stdCapMat (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2)
    | 0, 1 => -(u 1) / Real.sqrt (u 0 ^ 2 - u 1 ^ 2)
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => Real.cos (u 2)
    | 1, 2 => -(u 1) * Real.sin (u 2)
    | 2, 0 => 0
    | 2, 1 => Real.sin (u 2)
    | 2, 2 => u 1 * Real.cos (u 2)

private def stdCapDeriv (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (stdCapMat u))

private lemma hasFDerivAt_stdCapMap_aux {u : Fin 3 → ℝ} (hu : u 1 ^ 2 < u 0 ^ 2) :
    HasFDerivAt stdCapMap (stdCapDeriv u) u := by
  have hpos : 0 < u 0 ^ 2 - u 1 ^ 2 := sub_pos.mpr hu
  have hsqrt_ne : Real.sqrt (u 0 ^ 2 - u 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine hasFDerivAt_pi'' fun i ↦ ?_
  let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hp : ∀ k : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v k) (pr k) u :=
    fun k ↦ (pr k).hasFDerivAt
  fin_cases i
  · have h0 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 ^ 2) ((2 * u 0) • pr 0) u := by
      have h := (hp 0).pow 2
      have hL : ((2 : ℕ) • u 0 ^ (2 - 1)) • pr 0 = (2 * u 0) • pr 0 := by ext v; simp
      exact hL ▸ h
    have h1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 1 ^ 2) ((2 * u 1) • pr 1) u := by
      have h := (hp 1).pow 2
      have hL : ((2 : ℕ) • u 1 ^ (2 - 1)) • pr 1 = (2 * u 1) • pr 1 := by ext v; simp
      exact hL ▸ h
    have hcomp : HasFDerivAt (fun v : Fin 3 → ℝ ↦ Real.sqrt (v 0 ^ 2 - v 1 ^ 2))
        ((1 / (2 * Real.sqrt (u 0 ^ 2 - u 1 ^ 2))) • ((2 * u 0) • pr 0 - (2 * u 1) • pr 1)) u :=
      (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt u (h0.sub h1)
    have hL : pr 0 ∘L stdCapDeriv u =
        (1 / (2 * Real.sqrt (u 0 ^ 2 - u 1 ^ 2))) • ((2 * u 0) • pr 0 - (2 * u 1) • pr 1) := by
      ext v
      simp only [pr, stdCapDeriv, stdCapMat, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, FunLike.coe_smul,
        FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hsqrt_ne]; ring
    exact hL.symm ▸ hcomp
  · have hcos : HasFDerivAt (fun v : Fin 3 → ℝ ↦ Real.cos (v 2)) ((-Real.sin (u 2)) • pr 2) u :=
      (hp 2).cos
    have hL : pr 1 ∘L stdCapDeriv u =
        u 1 • ((-Real.sin (u 2)) • pr 2) + Real.cos (u 2) • pr 1 := by
      ext v
      simp only [pr, stdCapDeriv, stdCapMat, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, FunLike.coe_smul,
        FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    exact hL.symm ▸ (hp 1).mul hcos
  · have hsin : HasFDerivAt (fun v : Fin 3 → ℝ ↦ Real.sin (v 2)) (Real.cos (u 2) • pr 2) u :=
      (hp 2).sin
    have hL : pr 2 ∘L stdCapDeriv u =
        u 1 • (Real.cos (u 2) • pr 2) + Real.sin (u 2) • pr 1 := by
      ext v
      simp only [pr, stdCapDeriv, stdCapMat, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, FunLike.coe_smul,
        FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    exact hL.symm ▸ (hp 1).mul hsin

private lemma det_stdCapDeriv_aux (u : Fin 3 → ℝ) :
    (stdCapDeriv u).det = u 1 * u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2) := by
  have hlin : (stdCapDeriv u).toLinearMap = Matrix.toLin' (stdCapMat u) := rfl
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_toLin', Matrix.det_fin_three]
  simp only [stdCapMat, Matrix.of_apply]
  have htrig : Real.cos (u 2) ^ 2 + Real.sin (u 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (u 2)
  calc _ = u 1 * u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2) *
        (Real.cos (u 2) ^ 2 + Real.sin (u 2) ^ 2) := by ring
    _ = u 1 * u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2) := by rw [htrig, mul_one]

/-- Open coordinate domain $G = \{(r, s, \phi) \mid R - \delta' < r < R,\,
0 < s < \rho_{\mathrm{cap}}(r),\, 0 < \phi < 2\pi\}$. -/
private def capDomain (R δ δ' : ℝ) : Set (Fin 3 → ℝ) :=
  {u | R - δ' < u 0 ∧ u 0 < R ∧ 0 < u 1 ∧ u 1 < sphericalCapRadius R δ (u 0) ∧
    0 < u 2 ∧ u 2 < 2 * Real.pi}

private lemma isOpen_capDomain_aux {R δ δ' : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R) :
    IsOpen (capDomain R δ δ') := by
  have hcont_rad : ContinuousOn (fun u : Fin 3 → ℝ ↦ sphericalCapRadius R δ (u 0))
      {u | R - δ' < u 0} :=
    (continuousOn_sphericalCapRadius hδR (s := Set.Ioi (R - δ')) fun r hr ↦ by
      have : R - δ' < r := hr; linarith).comp (continuous_apply 0).continuousOn
      fun _ hu ↦ hu
  have hopen_base : IsOpen {u : Fin 3 → ℝ | R - δ' < u 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hopen_rad : IsOpen {u : Fin 3 → ℝ | R - δ' < u 0 ∧ u 1 < sphericalCapRadius R δ (u 0)} := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu0, hu1⟩
    have hcont_at : ContinuousAt (fun v : Fin 3 → ℝ ↦ sphericalCapRadius R δ (v 0) - v 1) u :=
      (hcont_rad.continuousAt (hopen_base.mem_nhds hu0)).sub (continuous_apply 1).continuousAt
    filter_upwards [hopen_base.mem_nhds hu0,
      hcont_at.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hu1))] with v hv0 hv1 using
      ⟨hv0, sub_pos.mp hv1⟩
  have hEq : capDomain R δ δ' =
      {u : Fin 3 → ℝ | R - δ' < u 0 ∧ u 1 < sphericalCapRadius R δ (u 0)} ∩
      {u : Fin 3 → ℝ | u 0 < R} ∩ {u : Fin 3 → ℝ | 0 < u 1} ∩
      {u : Fin 3 → ℝ | 0 < u 2} ∩ {u : Fin 3 → ℝ | u 2 < 2 * Real.pi} := by
    ext u; simp [capDomain]; tauto
  rw [hEq]
  exact (((hopen_rad.inter (isOpen_lt (continuous_apply 0) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_apply 1))).inter
    (isOpen_lt continuous_const (continuous_apply 2))).inter
    (isOpen_lt (continuous_apply 2) continuous_const)

private lemma injOn_stdCapMap_aux {R δ δ' : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) :
    Set.InjOn stdCapMap (capDomain R δ δ') := by
  intro u hu v hv heq
  have hu0_pos : 0 < u 0 := by linarith [hu.1]
  have hv0_pos : 0 < v 0 := by linarith [hv.1]
  have hu1_lt : u 1 < u 0 := lt_trans hu.2.2.2.1 (sphericalCapRadius_lt hδ'δ hδR hcos hu.1)
  have hv1_lt : v 1 < v 0 := lt_trans hv.2.2.2.1 (sphericalCapRadius_lt hδ'δ hδR hcos hv.1)
  have h0 : Real.sqrt (u 0 ^ 2 - u 1 ^ 2) = Real.sqrt (v 0 ^ 2 - v 1 ^ 2) := by
    simpa [stdCapMap] using congrFun heq 0
  have h1 : u 1 * Real.cos (u 2) = v 1 * Real.cos (v 2) := by
    simpa [stdCapMap] using congrFun heq 1
  have h2 : u 1 * Real.sin (u 2) = v 1 * Real.sin (v 2) := by
    simpa [stdCapMap] using congrFun heq 2
  have hs_sq : u 1 ^ 2 = v 1 ^ 2 := by
    nlinarith [congrArg (· ^ 2) h1, congrArg (· ^ 2) h2,
      Real.cos_sq_add_sin_sq (u 2), Real.cos_sq_add_sin_sq (v 2)]
  have hs : u 1 = v 1 := by nlinarith [hu.2.2.1, hv.2.2.1]
  have hr_sq : u 0 ^ 2 - u 1 ^ 2 = v 0 ^ 2 - v 1 ^ 2 := by
    have hsq := congrArg (· ^ 2) h0
    rw [Real.sq_sqrt (by nlinarith [hu.2.2.1]), Real.sq_sqrt (by nlinarith [hv.2.2.1])] at hsq
    exact hsq
  have hr : u 0 = v 0 := by nlinarith
  have hcos_eq : Real.cos (u 2) = Real.cos (v 2) :=
    mul_left_cancel₀ hv.2.2.1.ne' (hs ▸ h1)
  have hsin_eq : Real.sin (u 2) = Real.sin (v 2) :=
    mul_left_cancel₀ hv.2.2.1.ne' (hs ▸ h2)
  have hcos_sub : Real.cos (u 2 - v 2) = 1 := by
    rw [Real.cos_sub, hcos_eq, hsin_eq]; simpa [sq] using Real.cos_sq_add_sin_sq (v 2)
  have hsub_zero : u 2 - v 2 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hu.2.2.2.2.1, hv.2.2.2.2.2])
      (by linarith [hu.2.2.2.2.2, hv.2.2.2.2.1])).mp hcos_sub
  have hφ : u 2 = v 2 := sub_eq_zero.mp hsub_zero
  ext i; fin_cases i <;> assumption

/-- Standard-coordinate target set corresponding to $B \setminus \overline{B}'$ in the frame
$(\nu, b, c)$. -/
private def stdTarget (R δ δ' : ℝ) : Set (Fin 3 → ℝ) :=
  {t | (t 0 - (R - δ)) ^ 2 + t 1 ^ 2 + t 2 ^ 2 < δ ^ 2 ∧
    (R - δ') ^ 2 < t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2}

private lemma image_stdCapMap_subset_aux {R δ δ' : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) :
    stdCapMap '' capDomain R δ δ' ⊆
      stdTarget R δ δ' \ {t : Fin 3 → ℝ | t 2 = 0 ∧ 0 ≤ t 1} := by
  have hRδ_pos : 0 < R - δ := by linarith
  rintro _ ⟨u, hu, rfl⟩
  have hu0_pos : 0 < u 0 := by linarith [hu.1]
  have hu1_lt : u 1 < u 0 := lt_trans hu.2.2.2.1 (sphericalCapRadius_lt hδ'δ hδR hcos hu.1)
  have htrig := Real.cos_sq_add_sin_sq (u 2)
  have hsq_sum : Real.sqrt (u 0 ^ 2 - u 1 ^ 2) ^ 2 +
      (u 1 * Real.cos (u 2)) ^ 2 + (u 1 * Real.sin (u 2)) ^ 2 = u 0 ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [hu.2.2.1])]; nlinarith
  have hc_pos := sphericalCapCos_pos hδ'δ hδR hcos hu.1
  have hrad_sq : u 1 ^ 2 < u 0 ^ 2 * (1 - sphericalCapCos R δ (u 0) ^ 2) := by
    have h1 := pow_lt_pow_left₀ hu.2.2.2.1 hu.2.2.1.le (by norm_num : 2 ≠ 0)
    rw [sphericalCapRadius_def, sphericalCapSin_def, mul_pow,
      Real.sq_sqrt (by nlinarith [sphericalCapCos_lt_one hδ'δ hδR hu.1 hu.2.1])] at h1
    exact h1
  have ht0_gt : u 0 * sphericalCapCos R δ (u 0) < Real.sqrt (u 0 ^ 2 - u 1 ^ 2) :=
    (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have hmul : 2 * (R - δ) * (u 0 * sphericalCapCos R δ (u 0)) =
      u 0 ^ 2 + (R - δ) ^ 2 - δ ^ 2 := by
    rw [sphericalCapCos_def]; field_simp [hu0_pos.ne', hRδ_pos.ne']
  have hcap_ineq : (Real.sqrt (u 0 ^ 2 - u 1 ^ 2) - (R - δ)) ^ 2 +
      (u 1 * Real.cos (u 2)) ^ 2 + (u 1 * Real.sin (u 2)) ^ 2 < δ ^ 2 := by nlinarith
  have h0 : stdCapMap u 0 = Real.sqrt (u 0 ^ 2 - u 1 ^ 2) := rfl
  have h1 : stdCapMap u 1 = u 1 * Real.cos (u 2) := rfl
  have h2 : stdCapMap u 2 = u 1 * Real.sin (u 2) := rfl
  refine ⟨⟨by rw [h0, h1, h2]; exact hcap_ineq,
    by rw [h0, h1, h2, hsq_sum]; nlinarith [hu.1]⟩, ?_⟩
  rintro ⟨hsin0, hcos_nn⟩
  rw [h2] at hsin0; rw [h1] at hcos_nn
  have hsin : Real.sin (u 2) = 0 := (mul_eq_zero.mp hsin0).resolve_left hu.2.2.1.ne'
  have hcos_ge : 0 ≤ Real.cos (u 2) := nonneg_of_mul_nonneg_right hcos_nn hu.2.2.1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_int1 : 0 < k := by
    exact_mod_cast (by nlinarith [Real.pi_pos, hu.2.2.2.2.1] : (0 : ℝ) < k)
  have hk_int2 : k < 2 := by
    exact_mod_cast (by nlinarith [Real.pi_pos, hu.2.2.2.2.2] : (k : ℝ) < 2)
  have hk_eq : k = 1 := by omega
  rw [hk_eq, Int.cast_one, one_mul] at hk
  rw [← hk, Real.cos_pi] at hcos_ge; linarith

private lemma exists_angle_polar_aux {t1 t2 s : ℝ} (hs_pos : 0 < s)
    (hs_sq : s ^ 2 = t1 ^ 2 + t2 ^ 2) (hnotZ : ¬(t2 = 0 ∧ 0 ≤ t1)) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 2 * Real.pi ∧ s * Real.cos φ = t1 ∧ s * Real.sin φ = t2 := by
  let z : ℂ := ⟨t1, t2⟩
  have hz_norm : ‖z‖ = s := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : t1 * t1 + t2 * t2 = s ^ 2 := by linarith [sq t1, sq t2]
    simpa [z, this] using Real.sqrt_sq hs_pos.le
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; linarith
  set θ : ℝ := Complex.arg z
  have hθ_range := Complex.arg_mem_Ioc z
  have hcos_θ : s * Real.cos θ = t1 := by
    rw [show Real.cos θ = z.re / ‖z‖ from Complex.cos_arg hz_ne, hz_norm]
    exact mul_div_cancel₀ t1 hs_pos.ne'
  have hsin_θ : s * Real.sin θ = t2 := by
    rw [show Real.sin θ = z.im / ‖z‖ from Complex.sin_arg z, hz_norm]
    exact mul_div_cancel₀ t2 hs_pos.ne'
  by_cases hθ_pos : 0 < θ
  · exact ⟨θ, hθ_pos, lt_of_le_of_lt hθ_range.2 (by linarith [Real.pi_pos]), hcos_θ, hsin_θ⟩
  · have hθ_ne : θ ≠ 0 := fun h0 ↦ by
      rw [h0, Real.sin_zero, mul_zero] at hsin_θ
      rw [h0, Real.cos_zero, mul_one] at hcos_θ
      exact hnotZ ⟨hsin_θ.symm, hcos_θ ▸ hs_pos.le⟩
    have hθ_neg : θ < 0 := lt_of_le_of_ne (not_lt.mp hθ_pos) hθ_ne
    exact ⟨θ + 2 * Real.pi, by linarith [hθ_range.1], by linarith,
      by simpa [Real.cos_add_two_pi] using hcos_θ,
      by simpa [Real.sin_add_two_pi] using hsin_θ⟩

private lemma image_stdCapMap_eq_aux {R δ δ' : ℝ} (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) :
    stdCapMap '' capDomain R δ δ' =
      stdTarget R δ δ' \ {t : Fin 3 → ℝ | t 2 = 0 ∧ 0 ≤ t 1} := by
  refine Set.Subset.antisymm (image_stdCapMap_subset_aux hδ'δ hδR hcos) ?_
  have hδ : 0 < δ := lt_trans hδ' hδ'δ
  have hRδ_pos : 0 < R - δ := by linarith
  rintro t ⟨⟨hball, hout⟩, hnotZ⟩
  have hr_sq_pos : 0 < t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := lt_of_le_of_lt (sq_nonneg _) hout
  set r : ℝ := Real.sqrt (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := Real.sq_sqrt hr_sq_pos.le
  have hr₁ : R - δ' < r := by nlinarith [show 0 ≤ R - δ' by linarith]
  have hr₂ : r < R := by
    have hcs : t 0 ≤ r := by nlinarith [sq_nonneg (t 1), sq_nonneg (t 2)]
    have hsq_le := Real.sqrt_le_sqrt
      (show (r - (R - δ)) ^ 2 ≤ (t 0 - (R - δ)) ^ 2 + t 1 ^ 2 + t 2 ^ 2 by nlinarith)
    rw [Real.sqrt_sq_eq_abs] at hsq_le
    have hlt_δ : Real.sqrt ((t 0 - (R - δ)) ^ 2 + t 1 ^ 2 + t 2 ^ 2) < δ :=
      (Real.sqrt_lt' hδ).mpr hball
    linarith [le_abs_self (r - (R - δ))]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr₁
  have hc1 := sphericalCapCos_lt_one hδ'δ hδR hr₁ hr₂
  have ht0_gt : r * sphericalCapCos R δ r < t 0 := by
    have hmul : 2 * (R - δ) * (r * sphericalCapCos R δ r) = r ^ 2 + (R - δ) ^ 2 - δ ^ 2 := by
      rw [sphericalCapCos_def]; field_simp [hr_pos.ne', hRδ_pos.ne']
    nlinarith
  have ht0_pos : 0 < t 0 := lt_trans (mul_pos hr_pos hc0) ht0_gt
  set s : ℝ := Real.sqrt (t 1 ^ 2 + t 2 ^ 2)
  have hs_sq : s ^ 2 = t 1 ^ 2 + t 2 ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun heq ↦ by
      have ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (t 1)) (sq_nonneg (t 2))).mp heq.symm
      exact hnotZ ⟨sq_eq_zero_iff.mp h2, (sq_eq_zero_iff.mp h1).symm.le⟩))
  have hs_lt : s < sphericalCapRadius R δ r := by
    rw [sphericalCapRadius_def, sphericalCapSin_def]
    have hrad_nn : 0 ≤ r * Real.sqrt (1 - sphericalCapCos R δ r ^ 2) := by positivity
    have h1c_nn : 0 ≤ 1 - sphericalCapCos R δ r ^ 2 := by nlinarith
    have ht0_sq : (r * sphericalCapCos R δ r) ^ 2 < t 0 ^ 2 :=
      pow_lt_pow_left₀ ht0_gt (mul_nonneg hr_pos.le hc0.le) (by norm_num : 2 ≠ 0)
    have hsq_lt : s ^ 2 < (r * Real.sqrt (1 - sphericalCapCos R δ r ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1c_nn]; nlinarith
    nlinarith
  obtain ⟨φ, hφ0, hφ2π, hφc, hφs⟩ := exists_angle_polar_aux hs_pos hs_sq hnotZ
  refine ⟨![r, s, φ], ⟨hr₁, hr₂, hs_pos, hs_lt, hφ0, hφ2π⟩, ?_⟩
  ext i; fin_cases i
  · change Real.sqrt (r ^ 2 - s ^ 2) = t 0
    rw [show r ^ 2 - s ^ 2 = t 0 ^ 2 by linarith, Real.sqrt_sq ht0_pos.le]
  · exact hφc
  · exact hφs

/-- Orthogonal linear isometry mapping standard $\mathbb{R}^3$ coordinates to the right-handed
orthonormal frame $(\nu, b, c)$. -/
private def frameEquiv {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun t ↦ t 0 • ν + t 1 • b + t 2 • c
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hnorm : ∀ t : EuclideanSpace ℝ (Fin 3), ‖L t‖ = ‖t‖ := fun t ↦ by
    have h1 : ‖L t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 :=
      norm_sq_linear_comb hframe (t 0) (t 1) (t 2)
    have h2 : ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (L t), norm_nonneg t]
  let li : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := ⟨L, hnorm⟩
  exact LinearIsometryEquiv.ofSurjective li (LinearMap.surjective_of_injective li.injective)

private lemma frameEquiv_apply_aux {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) (t : EuclideanSpace ℝ (Fin 3)) :
    frameEquiv hframe t = t 0 • ν + t 1 • b + t 2 • c := rfl

/-- Measure-preserving equivalence between `Fin 3 → ℝ` and `ℝ × (ℝ × ℝ)`. -/
private def fin3ProdEquiv : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma measurePreserving_fin3ProdEquiv_aux :
    MeasurePreserving fin3ProdEquiv volume volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ))

private lemma fin3ProdEquiv_symm_apply_aux (x : ℝ × (ℝ × ℝ)) :
    fin3ProdEquiv.symm x = ![x.1, x.2.1, x.2.2] := by
  ext i
  fin_cases i <;> rfl

/-- Fubini reduction of a set integral over `capDomain R δ δ'` to iterated interval integrals. -/
private lemma setIntegral_capDomain_eq_iterated_aux {R δ δ' : ℝ}
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2)
    {F : (Fin 3 → ℝ) → ℝ} (hF : IntegrableOn F (capDomain R δ δ') volume) :
    ∫ u in capDomain R δ δ', F u =
      ∫ r in (R - δ')..R, ∫ s in (0 : ℝ)..(sphericalCapRadius R δ r),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F ![r, s, φ] := by
  have hopen_G := isOpen_capDomain_aux hδ'δ hδR
  let G' : Set (ℝ × (ℝ × ℝ)) := fin3ProdEquiv.symm ⁻¹' capDomain R δ δ'
  have hG'_meas : MeasurableSet G' := fin3ProdEquiv.symm.measurable hopen_G.measurableSet
  let H : ℝ × (ℝ × ℝ) → ℝ := G'.indicator (fun x ↦ F (fin3ProdEquiv.symm x))
  have hH_int : Integrable H volume := by
    rw [integrable_indicator_iff hG'_meas]
    exact (measurePreserving_fin3ProdEquiv_aux.symm.integrableOn_comp_preimage
      fin3ProdEquiv.symm.measurableEmbedding).mpr hF
  have hstep : ∫ u in capDomain R δ δ', F u = ∫ x, H x := by
    rw [integral_indicator hG'_meas]
    have hmp := measurePreserving_fin3ProdEquiv_aux.symm.setIntegral_preimage_emb
      fin3ProdEquiv.symm.measurableEmbedding F (capDomain R δ δ')
    exact hmp.symm
  have hH_eval : ∀ (r s φ : ℝ),
      H (r, (s, φ)) =
        if R - δ' < r ∧ r < R ∧ 0 < s ∧ s < sphericalCapRadius R δ r ∧
            0 < φ ∧ φ < 2 * Real.pi
        then F ![r, s, φ] else 0 := fun r s φ ↦ by
    have hmem : (r, (s, φ)) ∈ G' ↔
        R - δ' < r ∧ r < R ∧ 0 < s ∧ s < sphericalCapRadius R δ r ∧
          0 < φ ∧ φ < 2 * Real.pi := by
      simp [G', fin3ProdEquiv_symm_apply_aux, capDomain]
    by_cases hc : R - δ' < r ∧ r < R ∧ 0 < s ∧ s < sphericalCapRadius R δ r ∧
        0 < φ ∧ φ < 2 * Real.pi
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)]
      dsimp only [H]
      rw [Set.indicator_of_mem (hmem.mpr hc), fin3ProdEquiv_symm_apply_aux]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]
      dsimp only [H]
      exact Set.indicator_of_notMem (mt hmem.mp hc) _
  rw [hstep, show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from rfl,
    MeasureTheory.integral_prod H hH_int]
  have houter : (∫ r, ∫ y : ℝ × ℝ, H (r, y)) =
      ∫ r in Ioo (R - δ') R, ∫ y : ℝ × ℝ, H (r, y) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    have hzero : ∀ y : ℝ × ℝ, H (r, y) = 0 := fun ⟨s, φ⟩ ↦ by
      rw [hH_eval]; simp only [ite_eq_right_iff]
      intro hc; exact (hr ⟨hc.1, hc.2.1⟩).elim
    simp_rw [hzero]; exact integral_zero _ _
  rw [houter, intervalIntegral.integral_of_le (by linarith : R - δ' ≤ R),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hae_int : ∀ᵐ r ∂volume, Integrable (fun y : ℝ × ℝ ↦ H (r, y)) volume :=
    (MeasureTheory.integrable_prod_iff hH_int.aestronglyMeasurable).mp hH_int |>.1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae_int] with r hr_int hr_mem
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod (fun y : ℝ × ℝ ↦ H (r, y)) hr_int]
  have hs_pos := (sphericalCapRadius_pos hδ'δ hδR hcos hr_mem.1 hr_mem.2).le
  rw [intervalIntegral.integral_of_le hs_pos, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hmid : (∫ s, ∫ φ, H (r, (s, φ))) =
      ∫ s in Ioo (0 : ℝ) (sphericalCapRadius R δ r), ∫ φ, H (r, (s, φ)) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have hzero : ∀ φ : ℝ, H (r, (s, φ)) = 0 := fun φ ↦ by
      rw [hH_eval]; simp only [ite_eq_right_iff]
      intro hc; exact (hs ⟨hc.2.2.1, hc.2.2.2.1⟩).elim
    simp_rw [hzero]; exact integral_zero _ _
  rw [hmid]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hinner : (∫ φ, H (r, (s, φ))) = ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), H (r, (s, φ)) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun φ hφ ↦ ?_
    rw [hH_eval]; simp only [ite_eq_right_iff]
    intro hc; exact (hφ ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩).elim
  rw [hinner]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  rw [hH_eval, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hr_mem.1, hr_mem.2, hs.1, hs.2, hφ.1, hφ.2⟩).elim)]

/-- Three-dimensional Lebesgue change-of-variables formula on the spherical-cap slice
$B_\delta(c_{\mathrm{tb}}(p, q, R, \delta)) \setminus \overline{B}_{R - \delta'}(p)$:
$$
  \int_{B \setminus \overline{B}'} f(x)\,dx
  = \int_{R - \delta'}^{R} \int_{0}^{\rho_{\mathrm{cap}}(r)} \int_{0}^{2\pi}
    \frac{sr}{\sqrt{r^2 - s^2}}\, f(\Upsilon(r, s, \phi))\,d\phi\,ds\,dr.
$$ -/
theorem setIntegral_touchingBall_diff_closedBall_eq_iterated
    {p q ν b c : EuclideanSpace ℝ (Fin 3)} {R δ δ' : ℝ}
    (hframe : IsOrthonormalRightHandedFrame ν b c)
    (hq : q - p = R • ν)
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContinuousOn f
      (Metric.closedBall (touchingBallCenter p q R δ) δ \ Metric.ball p (R - δ'))) :
    ∫ x in Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ'), f x =
      ∫ r in (R - δ')..R, ∫ s in (0 : ℝ)..(sphericalCapRadius R δ r),
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (s * r / Real.sqrt (r ^ 2 - s ^ 2)) * f (sphericalCapMap p ν b c r s φ) := by
  have hR_pos : 0 < R := lt_trans (lt_trans hδ' hδ'δ) hδR
  have _hδ_pos : 0 < δ := lt_trans hδ' hδ'δ
  let Q := frameEquiv hframe
  let toE : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let T : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    toE.trans (Q.toMeasurableEquiv.trans (MeasurableEquiv.addLeft p))
  have hT_apply : ∀ t : Fin 3 → ℝ, T t = p + (t 0 • ν + t 1 • b + t 2 • c) := fun t ↦ by
    simp [T, toE, Q, frameEquiv_apply_aux]
  have hT_mp : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).trans
      (Q.measurePreserving.trans (MeasureTheory.measurePreserving_add_left volume p))
  have hc_sub : touchingBallCenter p q R δ - p = (R - δ) • ν := by
    rw [touchingBallCenter_sub_eq hR_pos.ne', hq, smul_smul, div_mul_cancel₀ _ hR_pos.ne']
  have hpre : T ⁻¹' (Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ')) =
      stdTarget R δ δ' := by
    ext t
    have h1 : ‖T t - touchingBallCenter p q R δ‖ ^ 2 =
        (t 0 - (R - δ)) ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
      have hvec : T t - touchingBallCenter p q R δ =
          (t 0 - (R - δ)) • ν + t 1 • b + t 2 • c := by
        rw [hT_apply,
          show p + (t 0 • ν + t 1 • b + t 2 • c) - touchingBallCenter p q R δ =
            (t 0 • ν + t 1 • b + t 2 • c) - (touchingBallCenter p q R δ - p) by abel,
          hc_sub, sub_smul (t 0) (R - δ) ν]; abel
      rw [hvec, norm_sq_linear_comb hframe]
    have h2 : ‖T t - p‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
      rw [show T t - p = t 0 • ν + t 1 • b + t 2 • c by rw [hT_apply]; abel,
        norm_sq_linear_comb hframe]
    simp only [mem_preimage, mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le, stdTarget,
      mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by rw [← h1]; nlinarith [norm_nonneg (T t - touchingBallCenter p q R δ)],
        by rw [← h2]; nlinarith [norm_nonneg (T t - p)]⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by nlinarith [norm_nonneg (T t - touchingBallCenter p q R δ)],
        by nlinarith [norm_nonneg (T t - p)]⟩
  have hstep1 : ∫ x in Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ'),
      f x = ∫ t in stdTarget R δ δ', f (T t) := by
    rw [← hpre, hT_mp.setIntegral_preimage_emb T.measurableEmbedding f _]
  let Z : Set (Fin 3 → ℝ) := {t | t 2 = 0 ∧ 0 ≤ t 1}
  have hZ_null : volume Z = 0 := by
    let H : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) 2)
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : (Pi.single (2 : Fin 3) (1 : ℝ)) ∈ H := by rw [htop]; trivial
      simp [H] at hmem
    exact measure_mono_null (fun _ ht ↦ by simpa [H] using ht.1)
      (MeasureTheory.Measure.addHaar_submodule volume H hH_ne)
  have hae_set : stdTarget R δ δ' =ᵐ[volume] stdTarget R δ δ' \ Z :=
    (MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hZ_null)).symm
  have hstep2 : ∫ t in stdTarget R δ δ', f (T t) =
      ∫ t in stdCapMap '' capDomain R δ δ', f (T t) := by
    rw [image_stdCapMap_eq_aux hδ' hδ'δ hδR hcos]
    exact setIntegral_congr_set hae_set
  have hopen_G := isOpen_capDomain_aux hδ'δ hδR
  have hderiv : ∀ u ∈ capDomain R δ δ', HasFDerivWithinAt stdCapMap (stdCapDeriv u)
      (capDomain R δ δ') u := fun u hu ↦ by
    have hu1_lt := lt_trans hu.2.2.2.1 (sphericalCapRadius_lt hδ'δ hδR hcos hu.1)
    exact (hasFDerivAt_stdCapMap_aux (by nlinarith [hu.2.2.1])).hasFDerivWithinAt
  let integrand : (Fin 3 → ℝ) → ℝ := fun u ↦
    (u 1 * u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2)) * f (sphericalCapMap p ν b c (u 0) (u 1) (u 2))
  have hpoint_eq : ∀ u ∈ capDomain R δ δ',
      |(stdCapDeriv u).det| • f (T (stdCapMap u)) = integrand u := fun u hu ↦ by
    have hu0_pos : 0 < u 0 := by linarith [hu.1]
    have hu1_lt := lt_trans hu.2.2.2.1 (sphericalCapRadius_lt hδ'δ hδR hcos hu.1)
    have hdet_pos : 0 < u 1 * u 0 / Real.sqrt (u 0 ^ 2 - u 1 ^ 2) :=
      div_pos (mul_pos hu.2.2.1 hu0_pos) (Real.sqrt_pos.mpr (by nlinarith [hu.2.2.1]))
    have hmap : T (stdCapMap u) = sphericalCapMap p ν b c (u 0) (u 1) (u 2) := by
      rw [hT_apply, sphericalCapMap_def]
      change p + (Real.sqrt (u 0 ^ 2 - u 1 ^ 2) • ν + (u 1 * Real.cos (u 2)) • b +
          (u 1 * Real.sin (u 2)) • c) = _
      simp only [smul_add, smul_smul]; abel
    simp only [integrand, smul_eq_mul, det_stdCapDeriv_aux, abs_of_pos hdet_pos, hmap]
  have hstep3 : ∫ t in stdCapMap '' capDomain R δ δ', f (T t) =
      ∫ u in capDomain R δ δ', integrand u := by
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hopen_G.measurableSet hderiv (injOn_stdCapMap_aux hδ'δ hδR hcos)]
    exact setIntegral_congr_fun hopen_G.measurableSet hpoint_eq
  have hf_int_slice : IntegrableOn f
      (Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ')) volume :=
    (hf.integrableOn_compact ((isCompact_closedBall _ _).diff Metric.isOpen_ball)).mono_set
      (Set.sdiff_subset_sdiff Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hfT_int_target : IntegrableOn (fun t ↦ f (T t)) (stdTarget R δ δ') volume := by
    rw [← hpre]
    exact (hT_mp.integrableOn_comp_preimage T.measurableEmbedding).mpr hf_int_slice
  have hfT_int_img : IntegrableOn (fun t ↦ f (T t)) (stdCapMap '' capDomain R δ δ') volume := by
    rw [image_stdCapMap_eq_aux hδ' hδ'δ hδR hcos]
    exact hfT_int_target.congr_set_ae hae_set.symm
  have hint_G : IntegrableOn integrand (capDomain R δ δ') volume :=
    ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hopen_G.measurableSet hderiv (injOn_stdCapMap_aux hδ'δ hδR hcos)
      (fun t ↦ f (T t))).mp hfT_int_img).congr_fun hpoint_eq hopen_G.measurableSet
  rw [hstep1, hstep2, hstep3, setIntegral_capDomain_eq_iterated_aux hδ' hδ'δ hδR hcos hint_G]
  rfl

end ChangeOfVariables

/-! ### 6. Exact angular and radial integrals and spherical-cap corollaries -/

section CapIntegrals

private lemma integral_cos_zero_two_pi_aux : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
  simp [integral_cos]

private lemma integral_sin_zero_two_pi_aux : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
  simp [integral_sin]

private lemma integral_cos_sq_zero_two_pi_aux :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
  rw [integral_cos_sq]; simp [Real.sin_two_pi]

private lemma integral_sin_sq_zero_two_pi_aux :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
  rw [integral_sin_sq]; simp [Real.sin_two_pi]

private lemma integral_cos_mul_sin_zero_two_pi_aux :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ = 0 := by
  rw [show (fun φ : ℝ ↦ Real.cos φ * Real.sin φ) = fun φ ↦ Real.sin φ * Real.cos φ from
    funext fun _ ↦ mul_comm _ _, integral_sin_mul_cos₁]; simp [Real.sin_two_pi]

private lemma crossProduct3D_add_left_aux (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3D (u + v) w = crossProduct3D u w + crossProduct3D v w := by
  ext i; fin_cases i <;> simp <;> ring

private lemma crossProduct3D_smul_left_aux (α : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3D (α • u) w = α • crossProduct3D u w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Exact angular integral of $\|(\Upsilon(r, s, \phi) - p) \times a\|^2$ over $[0, 2\pi]$:
$$
  \int_0^{2\pi} \|(\Upsilon(r, s, \phi) - p) \times a\|^2\,d\phi
  = 2\pi (r^2 - s^2) \|\nu \times a\|^2 + \pi s^2 (\|b \times a\|^2 + \|c \times a\|^2).
$$ -/
theorem integral_norm_sq_crossProduct3D_sphericalCapMap
    (p ν b c a : EuclideanSpace ℝ (Fin 3)) {r s : ℝ} (hsr : s ^ 2 ≤ r ^ 2) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ‖crossProduct3D (sphericalCapMap p ν b c r s φ - p) a‖ ^ 2 =
      2 * Real.pi * (r ^ 2 - s ^ 2) * ‖crossProduct3D ν a‖ ^ 2 +
        Real.pi * s ^ 2 * (‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2) := by
  let uν := crossProduct3D ν a
  let ub := crossProduct3D b a
  let uc := crossProduct3D c a
  let t : ℝ := Real.sqrt (r ^ 2 - s ^ 2)
  have ht_sq : t ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsr)
  have hexpand : ∀ φ : ℝ,
      ‖crossProduct3D (sphericalCapMap p ν b c r s φ - p) a‖ ^ 2 =
        t ^ 2 * ‖uν‖ ^ 2 +
        (s ^ 2 * ‖ub‖ ^ 2) * Real.cos φ ^ 2 +
        (s ^ 2 * ‖uc‖ ^ 2) * Real.sin φ ^ 2 +
        (2 * t * s * ⟪uν, ub⟫) * Real.cos φ +
        (2 * t * s * ⟪uν, uc⟫) * Real.sin φ +
        (2 * s ^ 2 * ⟪ub, uc⟫) * (Real.cos φ * Real.sin φ) := fun φ ↦ by
    have hsub : sphericalCapMap p ν b c r s φ - p =
        t • ν + (s * Real.cos φ) • b + (s * Real.sin φ) • c := by
      rw [sphericalCapMap_def]; simp only [t, smul_add, smul_smul]; abel
    have hcr : crossProduct3D (sphericalCapMap p ν b c r s φ - p) a =
        t • uν + (s * Real.cos φ) • ub + (s * Real.sin φ) • uc := by
      rw [hsub, crossProduct3D_add_left_aux, crossProduct3D_add_left_aux,
        crossProduct3D_smul_left_aux, crossProduct3D_smul_left_aux, crossProduct3D_smul_left_aux]
    rw [hcr, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      real_inner_comm ub uν, real_inner_comm uc uν, real_inner_comm uc ub]
    ring
  simp_rw [hexpand]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ t ^ 2 * ‖uν‖ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun φ : ℝ ↦ s ^ 2 * ‖ub‖ ^ 2 * Real.cos φ ^ 2) volume 0
      (2 * Real.pi) := ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun φ : ℝ ↦ s ^ 2 * ‖uc‖ ^ 2 * Real.sin φ ^ 2) volume 0
      (2 * Real.pi) := ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun φ : ℝ ↦ 2 * t * s * ⟪uν, ub⟫ * Real.cos φ) volume 0
      (2 * Real.pi) := (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have h5 : IntervalIntegrable (fun φ : ℝ ↦ 2 * t * s * ⟪uν, uc⟫ * Real.sin φ) volume 0
      (2 * Real.pi) := (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  have h6 : IntervalIntegrable (fun φ : ℝ ↦ 2 * s ^ 2 * ⟪ub, uc⟫ * (Real.cos φ * Real.sin φ))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.mul Real.continuous_sin).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((((h1.add h2).add h3).add h4).add h5) h6,
    intervalIntegral.integral_add (((h1.add h2).add h3).add h4) h5,
    intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi_aux,
    integral_sin_sq_zero_two_pi_aux, integral_cos_zero_two_pi_aux,
    integral_sin_zero_two_pi_aux, integral_cos_mul_sin_zero_two_pi_aux, ht_sq]
  ring

private lemma hasDerivAt_sqrt_sub_sq_aux {r s : ℝ} (hpos : 0 < r ^ 2 - s ^ 2) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2)) (-s / Real.sqrt (r ^ 2 - s ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ r ^ 2 - x ^ 2) (0 - 2 * s) s :=
    (hasDerivAt_const s (r ^ 2)).sub (by simpa using hasDerivAt_pow 2 s)
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2))
      (1 / (2 * Real.sqrt (r ^ 2 - s ^ 2)) * (0 - 2 * s)) s :=
    (Real.hasDerivAt_sqrt hpos.ne').comp s h1
  have hsqrt_ne : Real.sqrt (r ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : 1 / (2 * Real.sqrt (r ^ 2 - s ^ 2)) * (0 - 2 * s) =
      -s / Real.sqrt (r ^ 2 - s ^ 2) := by field_simp [hsqrt_ne]; ring
  exact heq ▸ hcomp

private lemma sub_sq_pos_on_cap_aux {r c s : ℝ} (hr : 0 < r) (hc0 : 0 < c)
    (hs : s ∈ uIcc (0 : ℝ) (r * Real.sqrt (1 - c ^ 2))) : 0 < r ^ 2 - s ^ 2 := by
  have ha_nn : 0 ≤ r * Real.sqrt (1 - c ^ 2) := by positivity
  have hsqrt : Real.sqrt (1 - c ^ 2) < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  have ha_lt : r * Real.sqrt (1 - c ^ 2) < r := by nlinarith
  rw [Set.uIcc_of_le ha_nn] at hs
  nlinarith [hs.1, hs.2]

private lemma cap_endpt_sq_aux {r c : ℝ} (hc1 : c < 1) (hc0 : 0 < c) :
    r ^ 2 - (r * Real.sqrt (1 - c ^ 2)) ^ 2 = (r * c) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - c ^ 2)]; ring

/-- Elementary radial integral $\int_0^{r\sqrt{1 - c^2}} \dfrac{s}{\sqrt{r^2 - s^2}}\,ds = r(1 - c)$
for $r > 0$ and $0 < c < 1$. -/
theorem integral_s_div_sqrt_sub_sq {r c : ℝ} (hr : 0 < r) (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ s in (0 : ℝ)..(r * Real.sqrt (1 - c ^ 2)), s / Real.sqrt (r ^ 2 - s ^ 2) = r * (1 - c) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (r * Real.sqrt (1 - c ^ 2)),
      HasDerivAt (fun x ↦ -Real.sqrt (r ^ 2 - x ^ 2)) (s / Real.sqrt (r ^ 2 - s ^ 2)) s := by
    intro s hs
    have h := (hasDerivAt_sqrt_sub_sq_aux (sub_sq_pos_on_cap_aux hr hc0 hs)).fun_neg
    have heq : -(-s / Real.sqrt (r ^ 2 - s ^ 2)) = s / Real.sqrt (r ^ 2 - s ^ 2) := by ring
    exact heq ▸ h
  have hcont : ContinuousOn (fun s ↦ s / Real.sqrt (r ^ 2 - s ^ 2))
      (uIcc 0 (r * Real.sqrt (1 - c ^ 2))) :=
    continuousOn_id.div
      (continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun _ hs ↦ (Real.sqrt_pos.mpr (sub_sq_pos_on_cap_aux hr hc0 hs)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    cap_endpt_sq_aux hc1 hc0, Real.sqrt_sq (by positivity), zero_pow (by norm_num), sub_zero,
    Real.sqrt_sq hr.le]
  ring

/-- Elementary radial integral
$\int_0^{r\sqrt{1 - c^2}} s\sqrt{r^2 - s^2}\,ds = \dfrac{r^3}{3}(1 - c^3)$ for $r > 0$ and
$0 < c < 1$. -/
theorem integral_s_mul_sqrt_sub_sq {r c : ℝ} (hr : 0 < r) (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ s in (0 : ℝ)..(r * Real.sqrt (1 - c ^ 2)), s * Real.sqrt (r ^ 2 - s ^ 2) =
      (r ^ 3 / 3) * (1 - c ^ 3) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (r * Real.sqrt (1 - c ^ 2)),
      HasDerivAt (fun x ↦ -(1 / 3) * (Real.sqrt (r ^ 2 - x ^ 2)) ^ 3)
        (s * Real.sqrt (r ^ 2 - s ^ 2)) s := by
    intro s hs
    have hpos := sub_sq_pos_on_cap_aux hr hc0 hs
    have hsqrt_ne : Real.sqrt (r ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    convert ((hasDerivAt_sqrt_sub_sq_aux hpos).pow 3).const_mul (-(1 / 3 : ℝ)) using 1
    field_simp [hsqrt_ne]; ring
  have hcont : ContinuousOn (fun s ↦ s * Real.sqrt (r ^ 2 - s ^ 2))
      (uIcc 0 (r * Real.sqrt (1 - c ^ 2))) :=
    continuousOn_id.mul
      (continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    cap_endpt_sq_aux hc1 hc0, Real.sqrt_sq (by positivity), zero_pow (by norm_num), sub_zero,
    Real.sqrt_sq hr.le]
  ring

/-- Elementary radial integral
$\int_0^{r\sqrt{1 - c^2}} \dfrac{s^3}{\sqrt{r^2 - s^2}}\,ds =
r^3\bigl((1 - c) - \frac{1}{3}(1 - c^3)\bigr)$ for $r > 0$ and $0 < c < 1$. -/
theorem integral_s_cube_div_sqrt_sub_sq {r c : ℝ} (hr : 0 < r) (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ s in (0 : ℝ)..(r * Real.sqrt (1 - c ^ 2)), s ^ 3 / Real.sqrt (r ^ 2 - s ^ 2) =
      r ^ 3 * ((1 - c) - (1 / 3) * (1 - c ^ 3)) := by
  set a : ℝ := r * Real.sqrt (1 - c ^ 2)
  have hdecomp : Set.EqOn (fun s ↦ s ^ 3 / Real.sqrt (r ^ 2 - s ^ 2))
      (fun s ↦ r ^ 2 * (s / Real.sqrt (r ^ 2 - s ^ 2)) - s * Real.sqrt (r ^ 2 - s ^ 2))
      (uIcc 0 a) := fun s hs ↦ by
    have hpos := sub_sq_pos_on_cap_aux hr hc0 hs
    have hsqrt_ne : Real.sqrt (r ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt hpos.le]; ring
  have hi1 : IntervalIntegrable (fun s ↦ r ^ 2 * (s / Real.sqrt (r ^ 2 - s ^ 2))) volume 0 a :=
    (continuousOn_const.mul (continuousOn_id.div
      (continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun _ hs ↦ (Real.sqrt_pos.mpr (sub_sq_pos_on_cap_aux hr hc0 hs)).ne')).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ s * Real.sqrt (r ^ 2 - s ^ 2)) volume 0 a :=
    (continuousOn_id.mul (continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2)))).intervalIntegrable
  rw [intervalIntegral.integral_congr hdecomp, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_s_div_sqrt_sub_sq hr hc0 hc1,
    integral_s_mul_sqrt_sub_sq hr hc0 hc1]
  ring

private lemma norm_sphericalCapMap_sub_aux {p ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) {r s φ : ℝ} (hr : 0 ≤ r) (hsr : s ^ 2 ≤ r ^ 2) :
    ‖sphericalCapMap p ν b c r s φ - p‖ = r := by
  have hvec : sphericalCapMap p ν b c r s φ - p =
      Real.sqrt (r ^ 2 - s ^ 2) • ν + (s * Real.cos φ) • b + (s * Real.sin φ) • c := by
    rw [sphericalCapMap_def]; simp only [smul_add, smul_smul]; abel
  have hsq : ‖sphericalCapMap p ν b c r s φ - p‖ ^ 2 = r ^ 2 := by
    rw [hvec, norm_sq_linear_comb hframe, Real.sq_sqrt (sub_nonneg.mpr hsr)]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  nlinarith [norm_nonneg (sphericalCapMap p ν b c r s φ - p)]

private lemma norm_sub_mem_Icc_of_mem_slice_aux {p q : EuclideanSpace ℝ (Fin 3)} {R δ δ' : ℝ}
    (hR : 0 < R) (hδR : δ ≤ R) (hq : ‖q - p‖ = R) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall (touchingBallCenter p q R δ) δ \ Metric.ball p (R - δ')) :
    ‖x - p‖ ∈ Set.Icc (R - δ') R := by
  refine ⟨by simpa [mem_ball, dist_eq_norm, not_lt] using hx.2, ?_⟩
  have h1 : ‖x - touchingBallCenter p q R δ‖ ≤ δ := by
    simpa [mem_closedBall, dist_eq_norm] using hx.1
  have htri : ‖x - p‖ ≤ ‖x - touchingBallCenter p q R δ‖ + ‖touchingBallCenter p q R δ - p‖ := by
    calc ‖x - p‖ = ‖(x - touchingBallCenter p q R δ) + (touchingBallCenter p q R δ - p)‖ := by
          abel_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_touchingBallCenter_sub hδR hR hq] at htri; linarith

/-- Exact evaluation of a radial integral over the spherical-cap slice:
$$
  \int_{B \setminus \overline{B}'} g(\|x - p\|)\,dx
  = 2\pi \int_{R - \delta'}^{R} r^2 (1 - \cos\theta(r)) g(r)\,dr.
$$ -/
theorem setIntegral_touchingBall_diff_closedBall_radial
    {p q ν b c : EuclideanSpace ℝ (Fin 3)} {R δ δ' : ℝ}
    (hframe : IsOrthonormalRightHandedFrame ν b c)
    (hq : q - p = R • ν)
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (R - δ') R)) :
    ∫ x in Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ'),
      g ‖x - p‖ =
      2 * Real.pi * ∫ r in (R - δ')..R, r ^ 2 * (1 - sphericalCapCos R δ r) * g r := by
  have hR_pos : 0 < R := by linarith
  have hq_norm : ‖q - p‖ = R := by
    rw [hq, norm_smul, (isOrthonormalRightHandedFrame_iff.mp hframe).1, mul_one,
      Real.norm_of_nonneg hR_pos.le]
  have hf_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x - p‖)
      (Metric.closedBall (touchingBallCenter p q R δ) δ \ Metric.ball p (R - δ')) :=
    hg.comp (continuous_id.sub continuous_const).norm.continuousOn fun _ hx ↦
      norm_sub_mem_Icc_of_mem_slice_aux hR_pos hδR.le hq_norm hx
  rw [setIntegral_touchingBall_diff_closedBall_eq_iterated hframe hq hδ' hδ'δ hδR hcos hf_cont,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : R - δ' ≤ R),
    intervalIntegral.integral_of_le (by linarith : R - δ' ≤ R),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr.1
  have hc1 := sphericalCapCos_lt_one hδ'δ hδR hr.1 hr.2
  have hrad_pos := sphericalCapRadius_pos hδ'δ hδR hcos hr.1 hr.2
  have hrad_lt := sphericalCapRadius_lt hδ'δ hδR hcos hr.1
  have hinner : Set.EqOn
      (fun s ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s * r / Real.sqrt (r ^ 2 - s ^ 2)) * g ‖sphericalCapMap p ν b c r s φ - p‖)
      (fun s ↦ (2 * Real.pi * r * g r) * (s / Real.sqrt (r ^ 2 - s ^ 2)))
      (uIcc 0 (sphericalCapRadius R δ r)) := fun s hs ↦ by
    rw [Set.uIcc_of_le hrad_pos.le] at hs
    have hnorm : ∀ φ : ℝ, ‖sphericalCapMap p ν b c r s φ - p‖ = r :=
      fun _ ↦ norm_sphericalCapMap_sub_aux hframe hr_pos.le (by nlinarith [hs.1, hs.2])
    simp_rw [hnorm]; rw [intervalIntegral.integral_const]; simp only [smul_eq_mul, sub_zero]; ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    sphericalCapRadius_def, sphericalCapSin_def, integral_s_div_sqrt_sub_sq hr_pos hc0 hc1]
  ring

/-- Exact evaluation of a radial cross-product weighted integral over the spherical-cap slice:
$$
  \int_{B \setminus \overline{B}'} g(\|x - p\|) \left\|\frac{x - p}{\|x - p\|} \times a\right\|^2 dx
  = 2\pi \|\nu \times a\|^2 \int_{R - \delta'}^{R} \frac{r^2}{3}(1 - \cos^3\theta(r)) g(r)\,dr
    + \pi (\|b \times a\|^2 + \|c \times a\|^2)
      \int_{R - \delta'}^{R} r^2 \left((1 - \cos\theta(r)) - \frac{1}{3}(1 - \cos^3\theta(r))\right)
      g(r)\,dr.
$$ -/
theorem setIntegral_touchingBall_diff_closedBall_radial_mul_cross
    {p q ν b c a : EuclideanSpace ℝ (Fin 3)} {R δ δ' : ℝ}
    (hframe : IsOrthonormalRightHandedFrame ν b c)
    (hq : q - p = R • ν)
    (hδ' : 0 < δ') (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (R - δ') R)) :
    ∫ x in Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - δ'),
      g ‖x - p‖ * ‖crossProduct3D (‖x - p‖⁻¹ • (x - p)) a‖ ^ 2 =
      2 * Real.pi * ‖crossProduct3D ν a‖ ^ 2 *
        (∫ r in (R - δ')..R, (r ^ 2 / 3) * (1 - sphericalCapCos R δ r ^ 3) * g r) +
      Real.pi * (‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2) *
        (∫ r in (R - δ')..R, r ^ 2 *
          ((1 - sphericalCapCos R δ r) - (1 / 3) * (1 - sphericalCapCos R δ r ^ 3)) * g r) := by
  have hR_pos : 0 < R := by linarith
  have hq_norm : ‖q - p‖ = R := by
    rw [hq, norm_smul, (isOrthonormalRightHandedFrame_iff.mp hframe).1, mul_one,
      Real.norm_of_nonneg hR_pos.le]
  let S := Metric.closedBall (touchingBallCenter p q R δ) δ \ Metric.ball p (R - δ')
  have hnorm_in : ∀ x ∈ S, ‖x - p‖ ∈ Set.Icc (R - δ') R :=
    fun _ hx ↦ norm_sub_mem_Icc_of_mem_slice_aux hR_pos hδR.le hq_norm hx
  have hcross_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ crossProduct3D v a) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).mul continuous_const).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).mul continuous_const)
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).mul continuous_const).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).mul continuous_const)
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).mul continuous_const).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).mul continuous_const)
  have hf_cont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        g ‖x - p‖ * ‖crossProduct3D (‖x - p‖⁻¹ • (x - p)) a‖ ^ 2) S := by
    have hinv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - p‖⁻¹) S :=
      ContinuousOn.inv₀ (continuous_id.sub continuous_const).norm.continuousOn fun x hx ↦ by
        linarith [(hnorm_in x hx).1]
    exact (hg.comp (continuous_id.sub continuous_const).norm.continuousOn hnorm_in).mul
      ((hcross_cont.continuousOn.comp
        (hinv.smul (continuous_id.sub continuous_const).continuousOn)
        (Set.mapsTo_univ _ _)).norm.pow 2)
  rw [setIntegral_touchingBall_diff_closedBall_eq_iterated hframe hq hδ' hδ'δ hδR hcos hf_cont]
  have hcos_cont : ContinuousOn (sphericalCapCos R δ) (Set.Icc (R - δ') R) :=
    continuousOn_sphericalCapCos hδR fun _ hr ↦ by linarith [hr.1]
  have hint1 : IntervalIntegrable
      (fun r ↦ (r ^ 2 / 3) * (1 - sphericalCapCos R δ r ^ 3) * g r) volume (R - δ') R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : R - δ' ≤ R)]
    exact ((((continuousOn_id.pow 2).div_const 3).mul
      (continuousOn_const.sub (hcos_cont.pow 3))).mul hg).integrableOn_Icc
  have hint2 : IntervalIntegrable
      (fun r ↦ r ^ 2 * ((1 - sphericalCapCos R δ r) -
        (1 / 3) * (1 - sphericalCapCos R δ r ^ 3)) * g r) volume (R - δ') R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : R - δ' ≤ R)]
    exact (((continuousOn_id.pow 2).mul ((continuousOn_const.sub hcos_cont).sub
      (continuousOn_const.mul (continuousOn_const.sub (hcos_cont.pow 3))))).mul hg).integrableOn_Icc
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_of_le (by linarith : R - δ' ≤ R),
    intervalIntegral.integral_of_le (by linarith : R - δ' ≤ R),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr.1
  have hc1 := sphericalCapCos_lt_one hδ'δ hδR hr.1 hr.2
  have hrad_pos := sphericalCapRadius_pos hδ'δ hδR hcos hr.1 hr.2
  have hrad_lt := sphericalCapRadius_lt hδ'δ hδR hcos hr.1
  have hsub_pos : ∀ s ∈ uIcc (0 : ℝ) (sphericalCapRadius R δ r), 0 < r ^ 2 - s ^ 2 := fun s hs ↦ by
    rw [Set.uIcc_of_le hrad_pos.le] at hs; nlinarith [hs.1, hs.2]
  have hphi_eval : Set.EqOn
      (fun s ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s * r / Real.sqrt (r ^ 2 - s ^ 2)) *
          (g ‖sphericalCapMap p ν b c r s φ - p‖ *
            ‖crossProduct3D (‖sphericalCapMap p ν b c r s φ - p‖⁻¹ •
              (sphericalCapMap p ν b c r s φ - p)) a‖ ^ 2))
      (fun s ↦ (2 * Real.pi * ‖crossProduct3D ν a‖ ^ 2 * (g r / r)) *
          (s * Real.sqrt (r ^ 2 - s ^ 2)) +
        (Real.pi * (‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2) * (g r / r)) *
          (s ^ 3 / Real.sqrt (r ^ 2 - s ^ 2)))
      (uIcc 0 (sphericalCapRadius R δ r)) := fun s hs ↦ by
    have hpos := hsub_pos s hs
    have hsqrt_ne : Real.sqrt (r ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsqrt_sq : Real.sqrt (r ^ 2 - s ^ 2) ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt hpos.le
    have hsr : s ^ 2 ≤ r ^ 2 := by linarith
    have hpoint : ∀ φ : ℝ,
        (s * r / Real.sqrt (r ^ 2 - s ^ 2)) *
          (g ‖sphericalCapMap p ν b c r s φ - p‖ *
            ‖crossProduct3D (‖sphericalCapMap p ν b c r s φ - p‖⁻¹ •
              (sphericalCapMap p ν b c r s φ - p)) a‖ ^ 2) =
        ((s * g r) / (r * Real.sqrt (r ^ 2 - s ^ 2))) *
          ‖crossProduct3D (sphericalCapMap p ν b c r s φ - p) a‖ ^ 2 := fun _ ↦ by
      rw [norm_sphericalCapMap_sub_aux hframe hr_pos.le hsr, crossProduct3D_smul_left_aux,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow]
      field_simp [hr_pos.ne', hsqrt_ne]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul,
      integral_norm_sq_crossProduct3D_sphericalCapMap p ν b c a hsr]
    field_simp [hr_pos.ne', hsqrt_ne]
    rw [hsqrt_sq]
  have hi_s1 : IntervalIntegrable
      (fun s ↦ (2 * Real.pi * ‖crossProduct3D ν a‖ ^ 2 * (g r / r)) *
        (s * Real.sqrt (r ^ 2 - s ^ 2))) volume 0 (sphericalCapRadius R δ r) :=
    (continuousOn_const.mul (continuousOn_id.mul (continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2))))).intervalIntegrable
  have hi_s2 : IntervalIntegrable
      (fun s ↦ (Real.pi * (‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2) * (g r / r)) *
        (s ^ 3 / Real.sqrt (r ^ 2 - s ^ 2))) volume 0 (sphericalCapRadius R δ r) :=
    (continuousOn_const.mul ((continuousOn_id.pow 3).div
      (continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun s hs ↦ (Real.sqrt_pos.mpr (hsub_pos s hs)).ne')).intervalIntegrable
  rw [intervalIntegral.integral_congr hphi_eval, intervalIntegral.integral_add hi_s1 hi_s2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    sphericalCapRadius_def, sphericalCapSin_def,
    integral_s_mul_sqrt_sub_sq hr_pos hc0 hc1,
    integral_s_cube_div_sqrt_sub_sq hr_pos hc0 hc1]
  field_simp [hr_pos.ne']

/-- Monotonicity: for an interior touching ball inside a null-measurable set $D$ and a nonnegative
integrable function $f$ on $D$, the integral over the spherical-cap slice is bounded above by the
integral over $D$. -/
theorem setIntegral_touchingBall_diff_closedBall_le
    {p q : EuclideanSpace ℝ (Fin 3)} {D : Set (EuclideanSpace ℝ (Fin 3))} {δ δ' : ℝ}
    (htb : IsInteriorTouchingBall p D q δ) (hD : NullMeasurableSet D volume)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : IntegrableOn f D volume)
    (hf_nonneg : ∀ x ∈ D, 0 ≤ f x) :
    ∫ x in Metric.ball (touchingBallCenter p q (enclosingRadius p D) δ) δ \
      Metric.closedBall p (enclosingRadius p D - δ'), f x ≤ ∫ x in D, f x :=
  MeasureTheory.setIntegral_mono_set hf_int
    ((ae_restrict_iff'₀ hD).mpr (Filter.Eventually.of_forall hf_nonneg))
    (Set.sdiff_subset.trans (isInteriorTouchingBall_iff.mp htb).2.2.2).eventuallySubset

end CapIntegrals

/-! ### 7. Outer-layer polynomial cap volume growth -/

section PolynomialCapVolume

/-- Outer-layer polynomial volume growth of $D \subseteq \mathbb{R}^3$ near its enclosing sphere
around $p$: $0 < R_D(p)$ and there exist $c > 0$, $m \in \mathbb{N}$, and
$\delta' \in (0, R_D(p))$ such that
$\mathrm{vol}(D \setminus \overline{B}_{R_D(p) - t}(p)) \ge c t^m$ for all $t \in (0, \delta')$.
Holds with $m = 2$ for domains admitting an interior touching ball and with $m = 3$ for every
nonempty bounded Lipschitz domain in $\mathbb{R}^3$. -/
def HasPolynomialCapVolume (p : EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < enclosingRadius p D ∧
    ∃ c > 0, ∃ m : ℕ, ∃ δ' ∈ Set.Ioo 0 (enclosingRadius p D),
      ∀ t ∈ Set.Ioo 0 δ',
        c * t ^ m ≤ volume.real (D \ Metric.closedBall p (enclosingRadius p D - t))

/-- Definitional unfolding of `HasPolynomialCapVolume`. -/
lemma hasPolynomialCapVolume_def (p : EuclideanSpace ℝ (Fin 3))
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    HasPolynomialCapVolume p D ↔
      0 < enclosingRadius p D ∧
        ∃ c > 0, ∃ m : ℕ, ∃ δ' ∈ Set.Ioo 0 (enclosingRadius p D),
          ∀ t ∈ Set.Ioo 0 δ',
            c * t ^ m ≤ volume.real (D \ Metric.closedBall p (enclosingRadius p D - t)) :=
  Iff.rfl

/-- Characterization of `HasPolynomialCapVolume`. -/
@[grind =]
lemma hasPolynomialCapVolume_iff {p : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} :
    HasPolynomialCapVolume p D ↔
      0 < enclosingRadius p D ∧
        ∃ c > 0, ∃ m : ℕ, ∃ δ' ∈ Set.Ioo 0 (enclosingRadius p D),
          ∀ t ∈ Set.Ioo 0 δ',
            c * t ^ m ≤ volume.real (D \ Metric.closedBall p (enclosingRadius p D - t)) :=
  Iff.rfl

private lemma volume_sdiff_ne_top_of_isBounded {D S : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : Bornology.IsBounded D) : volume (D \ S) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hD.subset_closedBall 0
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := M)).ne (measure_mono (Set.sdiff_subset.trans hM))

/-- Every bounded domain $D \subseteq \mathbb{R}^3$ admitting an interior touching ball at a
furthest point from $p$ satisfies `HasPolynomialCapVolume p D` with quadratic cap exponent
$m = 2$. -/
theorem IsInteriorTouchingBall.hasPolynomialCapVolume
    {p q : EuclideanSpace ℝ (Fin 3)} {D : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    (htb : IsInteriorTouchingBall p D q δ) (hD_bdd : Bornology.IsBounded D) :
    HasPolynomialCapVolume p D := by
  set R : ℝ := enclosingRadius p D
  obtain ⟨hδ, hδR, hq_norm, hsub_D⟩ := isInteriorTouchingBall_iff.mp htb
  change δ < R at hδR
  change ‖q - p‖ = R at hq_norm
  have hR : 0 < R := lt_trans hδ hδR
  let ν : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (q - p)
  have hν : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hq_norm,
      inv_mul_cancel₀ hR.ne']
  have hq : q - p = R • ν := by
    simp only [ν, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  obtain ⟨b, c, hframe⟩ := exists_isOrthonormalRightHandedFrame hν
  obtain ⟨δ', hδ', hδ'δ, hcos⟩ := exists_sphericalCapThickness hδ hδR
  have hδ'R : δ' < R := lt_trans hδ'δ hδR
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have _hRδ' : 0 < R - δ' := sub_pos.mpr hδ'R
  set C₀ : ℝ := Real.pi * (R - δ') ^ 2 * ((δ - δ') / (R * (R - δ)))
  have hC₀ : 0 < C₀ := by
    have _hδ_diff : 0 < δ - δ' := sub_pos.mpr hδ'δ
    positivity
  refine ⟨hR, C₀, hC₀, 2, δ', ⟨hδ', hδ'R⟩, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have htδ' : t < δ' := ht.2
  have htδ : t < δ := lt_trans htδ' hδ'δ
  have htcos : 0 < (R - t) ^ 2 + (R - δ) ^ 2 - δ ^ 2 := by nlinarith
  let S_t : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball (touchingBallCenter p q R δ) δ \ Metric.closedBall p (R - t)
  have hvol_eq : volume.real S_t = ∫ _ in S_t, (1 : ℝ) := by simp
  have hint_eq := setIntegral_touchingBall_diff_closedBall_radial hframe hq ht0 htδ hδR htcos
    (continuousOn_const (c := (1 : ℝ)))
  have hmono_int :
      ∫ r in (R - t)..R, ((R - δ') ^ 2 * ((δ - δ') / (R * (R - δ)))) * (R - r) ≤
        ∫ r in (R - t)..R, r ^ 2 * (1 - sphericalCapCos R δ r) * 1 := by
    have hcos_cont : ContinuousOn (sphericalCapCos R δ) (Set.Icc (R - t) R) :=
      continuousOn_sphericalCapCos hδR fun r hr ↦ by linarith [hr.1]
    have hi_lhs : IntervalIntegrable
        (fun r ↦ ((R - δ') ^ 2 * ((δ - δ') / (R * (R - δ)))) * (R - r))
        volume (R - t) R :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hi_rhs : IntervalIntegrable
        (fun r ↦ r ^ 2 * (1 - sphericalCapCos R δ r) * 1) volume (R - t) R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : R - t ≤ R)]
      exact (((continuousOn_id.pow 2).mul
        (continuousOn_const.sub hcos_cont)).mul continuousOn_const).integrableOn_Icc
    refine intervalIntegral.integral_mono_on (by linarith) hi_lhs hi_rhs fun r hr ↦ ?_
    simp only [mul_one]
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · rw [sub_self, mul_zero, one_sub_sphericalCapCos_eq hR.ne' hRδ.ne']
      simp
    · have hcap := one_sub_sphericalCapCos_ge hδ'δ hδR (by linarith [hr.1]) hr_lt
      have hr2 : (R - δ') ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
      have hfac_nn : 0 ≤ ((δ - δ') / (R * (R - δ))) * (R - r) :=
        mul_nonneg (div_nonneg (by linarith) (mul_nonneg hR.le hRδ.le)) (by linarith [hr.2])
      calc ((R - δ') ^ 2 * ((δ - δ') / (R * (R - δ)))) * (R - r)
          = (R - δ') ^ 2 * (((δ - δ') / (R * (R - δ))) * (R - r)) := by ring
        _ ≤ r ^ 2 * (1 - sphericalCapCos R δ r) :=
            mul_le_mul hr2 hcap hfac_nn (sq_nonneg r)
  have hlin_int : ∫ r in (R - t)..R, (R - r) = t ^ 2 / 2 := by
    have hd : ∀ r ∈ Set.uIcc (R - t) R,
        HasDerivAt (fun u : ℝ ↦ -(R - u) ^ 2 / 2) (R - r) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ R - u) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub R
      convert ((h1.pow 2).neg).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  have hvol_le : volume.real S_t ≤ volume.real (D \ Metric.closedBall p (R - t)) :=
    measureReal_mono (Set.sdiff_subset_sdiff_left hsub_D) (volume_sdiff_ne_top_of_isBounded hD_bdd)
  rw [hvol_eq, hint_eq] at hvol_le
  have hcalc : C₀ * t ^ 2 ≤
      2 * Real.pi * ∫ r in (R - t)..R, r ^ 2 * (1 - sphericalCapCos R δ r) * 1 := by
    have hmul := mul_le_mul_of_nonneg_left hmono_int (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [intervalIntegral.integral_const_mul, hlin_int] at hmul
    have heq : C₀ * t ^ 2 =
        2 * Real.pi * ((R - δ') ^ 2 * ((δ - δ') / (R * (R - δ))) * (t ^ 2 / 2)) := by
      dsimp [C₀]; ring
    exact heq.le.trans hmul
  exact hcalc.trans hvol_le

/-- Every nonempty bounded three-dimensional Lipschitz domain $D \subseteq \mathbb{R}^3$
satisfies `HasPolynomialCapVolume p D` with cubic cap exponent $m = 3$. -/
theorem hasPolynomialCapVolume_of_isLipschitzDomain
    {p : EuclideanSpace ℝ (Fin 3)} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2))) :
    HasPolynomialCapVolume p D := by
  set R : ℝ := enclosingRadius p D
  have hD_open : IsOpen D := hD_lip.isOpen
  have hR_pos : 0 < R := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD_open x₀ hx₀
    rcases eq_or_ne x₀ p with rfl | hne
    · let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hmem : x₀ + (ε / 2) • e₀ ∈ D := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hle := norm_sub_le_enclosingRadius (p := x₀) hD_bdd hmem
      rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith)] at hle
      exact lt_of_lt_of_le (by linarith) hle
    · exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        (norm_sub_le_enclosingRadius hD_bdd hx₀)
  have hcomp : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD_bdd.closure
  obtain ⟨q, hq_cl, hq_max⟩ := hcomp.exists_isMaxOn (hD_ne.mono subset_closure)
    (continuous_id.sub continuous_const).norm.continuousOn
  have hq_norm : ‖q - p‖ = R := by
    refine le_antisymm ?_ (enclosingRadius_le (norm_nonneg _) fun x hx ↦ hq_max (subset_closure hx))
    have hsub_cl : closure D ⊆ Metric.closedBall p R :=
      closure_minimal (fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact norm_sub_le_enclosingRadius hD_bdd hx) isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_cl hq_cl
  have hq_not_mem : q ∉ D := by
    intro hq_in
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD_open q hq_in
    have hhalf_R : ε / (2 * R) * R = ε / 2 := by field_simp [hR_pos.ne']
    let q' : EuclideanSpace ℝ (Fin 3) := q + (ε / (2 * R)) • (q - p)
    have hq'_mem : q' ∈ D := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖q + (ε / (2 * R)) • (q - p) - q‖ < ε
      rw [add_sub_cancel_left, norm_smul, hq_norm,
        Real.norm_of_nonneg (div_nonneg hε.le (by linarith)), hhalf_R]
      linarith
    have hq'_le := norm_sub_le_enclosingRadius (p := p) hD_bdd hq'_mem
    have hq'_sub : q' - p = (1 + ε / (2 * R)) • (q - p) := by
      dsimp [q']
      rw [add_smul, one_smul]
      abel
    rw [hq'_sub, norm_smul, hq_norm,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ε / (2 * R)), add_mul, one_mul, hhalf_R]
      at hq'_le
    linarith
  have hq_fr : q ∈ frontier D := by
    rw [frontier, hD_open.interior_eq]
    exact ⟨hq_cl, hq_not_mem⟩
  obtain ⟨e₀, γ₀, K, a₀, b₀, hc₀, hqC₀⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hD_lip q hq_fr
  obtain ⟨e, γ, a, b, hc, heq⟩ := hc₀.exists_isLipschitzChart_eq_zero hqC₀
  have ha : 0 < a := hc.height_pos
  have hb : 0 < b := hc.radius_pos
  have hγ0 : γ 0 = 0 := by
    have hqC : e q ∈ TauCeti.normalCylinder a b :=
      heq ▸ TauCeti.zero_mem_normalCylinder ha hb
    have hfst := hc.fst_apply_eq_of_mem_frontier hq_fr hqC
    rw [heq] at hfst
    simpa using hfst.symm
  set M : ℝ := (K : ℝ) + 1
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    linarith [K.coe_nonneg]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  set δ' : ℝ := min (min (a / 2) (b / 2)) (R / 2)
  have hδ'_pos : 0 < δ' := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ'_a : δ' ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'_b : δ' ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'_R : δ' ≤ R / 2 := min_le_right _ _
  set C₀ : ℝ := (1 / (4 * M)) ^ 3 * (Real.pi * 4 / 3)
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨hR_pos, C₀, hC₀, 3, δ', ⟨hδ'_pos, by linarith⟩, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have htδ' : t < δ' := ht.2
  set r_t : ℝ := t / (4 * M)
  have hr_pos : 0 < r_t := by positivity
  have hr_le : r_t ≤ t / 4 := by
    dsimp [r_t]
    exact div_le_div_of_nonneg_left ht0.le (by norm_num) (by linarith)
  let z_t : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (t / 2, 0)
  have hz_t_norm : ‖z_t‖ = t / 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [z_t, Real.norm_of_nonneg (by linarith : 0 ≤ t / 2),
      Real.sqrt_sq (by linarith : 0 ≤ t / 2)]
  let c_t : EuclideanSpace ℝ (Fin 3) := e.symm z_t
  have hball_sub : Metric.ball c_t r_t ⊆ D \ Metric.closedBall p (R - t) := by
    intro x hx
    have hdist_z : ‖e x - z_t‖ < r_t := by
      rw [Metric.mem_ball] at hx
      rw [← dist_eq_norm]
      calc dist (e x) z_t = dist (e x) (e c_t) := by simp [c_t]
        _ = dist x c_t := e.dist_map x c_t
        _ < r_t := hx
    have hdist_sq : ‖e x - z_t‖ ^ 2 < r_t ^ 2 := by nlinarith [norm_nonneg (e x - z_t)]
    have hsq : ‖e x - z_t‖ ^ 2 = ((e x).fst - t / 2) ^ 2 + ‖(e x).snd‖ ^ 2 := by
      simpa [z_t, Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (e x - z_t)
    have hfst_le : |(e x).fst - t / 2| < r_t := by
      have _h1 : ((e x).fst - t / 2) ^ 2 < r_t ^ 2 := by linarith [sq_nonneg ‖(e x).snd‖]
      nlinarith [abs_nonneg ((e x).fst - t / 2), sq_abs ((e x).fst - t / 2)]
    have hsnd_lt : ‖(e x).snd‖ < r_t := by
      have _h1 : ‖(e x).snd‖ ^ 2 < r_t ^ 2 := by linarith [sq_nonneg ((e x).fst - t / 2)]
      nlinarith [norm_nonneg (e x).snd]
    have hfst_lo : t / 4 < (e x).fst := by linarith [(abs_lt.mp hfst_le).1]
    have hfst_hi : (e x).fst < 3 * t / 4 := by linarith [(abs_lt.mp hfst_le).2]
    have hxC : e x ∈ TauCeti.normalCylinder a b := by
      rw [TauCeti.mem_normalCylinder]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hγ_lt : γ (e x).snd < (e x).fst := by
      have hlip := hc.lipschitzWith.dist_le_mul (e x).snd 0
      rw [hγ0, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at hlip
      have hKM : (K : ℝ) * ‖(e x).snd‖ < t / 4 := by
        calc (K : ℝ) * ‖(e x).snd‖
            ≤ (K : ℝ) * r_t := mul_le_mul_of_nonneg_left hsnd_lt.le K.coe_nonneg
          _ < M * r_t := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hr_pos
          _ = t / 4 := by dsimp [r_t]; field_simp [hM_pos.ne']
      linarith [le_abs_self (γ (e x).snd)]
    have hxD : x ∈ D := (hc.mem_iff hxC).mpr hγ_lt
    have hxq : ‖x - q‖ < t := by
      have h1 : ‖x - q‖ = ‖e x‖ := by
        rw [← dist_eq_norm, ← e.dist_map x q, heq, dist_zero_right]
      rw [h1]
      calc ‖e x‖ = ‖(e x - z_t) + z_t‖ := by abel_nf
        _ ≤ ‖e x - z_t‖ + ‖z_t‖ := norm_add_le _ _
        _ < t := by linarith [hz_t_norm]
    have hx_out : x ∉ Metric.closedBall p (R - t) := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le]
      have htri : ‖q - p‖ ≤ ‖q - x‖ + ‖x - p‖ := by
        calc ‖q - p‖ = ‖(q - x) + (x - p)‖ := by abel_nf
          _ ≤ ‖q - x‖ + ‖x - p‖ := norm_add_le _ _
      rw [hq_norm, norm_sub_rev q x] at htri
      linarith
    exact ⟨hxD, hx_out⟩
  have hvol_ball : volume.real (Metric.ball c_t r_t) = C₀ * t ^ 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    dsimp [r_t, C₀]
    ring
  have hmono := measureReal_mono hball_sub (volume_sdiff_ne_top_of_isBounded hD_bdd)
  rwa [hvol_ball] at hmono

/-- Positive non-vacuity witness: there exist a probing point $p$ and bounded domain $D$ in
$\mathbb{R}^3$ satisfying `HasPolynomialCapVolume p D`. -/
theorem exists_hasPolynomialCapVolume :
    ∃ (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3))),
      HasPolynomialCapVolume p D := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨0, Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, ?_⟩
  have hR : enclosingRadius 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) = 2 := by
    refine le_antisymm (enclosingRadius_le (by norm_num) fun x hx ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · have : ‖x‖ < 2 := by simpa [mem_ball, dist_eq_norm] using hx
      simpa using this.le
    · set t := min (ε / 2) 1
      have ht_pos : 0 < t := lt_min (by linarith) one_pos
      have ht_le : t ≤ ε / 2 := min_le_left _ _
      have ht_le1 : t ≤ 1 := min_le_right _ _
      have hmem : ((2 - t) • e₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
        simp [mem_ball, dist_eq_norm, norm_smul, he₀, abs_of_pos (by linarith : 0 < 2 - t), ht_pos]
      have hle := norm_sub_le_enclosingRadius (p := 0) (isBounded_ball (x := 0) (r := 2)) hmem
      have hnorm : ‖(2 - t) • e₀ - 0‖ = 2 - t := by
        simp [norm_smul, he₀, abs_of_pos (by linarith : 0 < 2 - t)]
      rw [hnorm] at hle; linarith
  have hq : ‖(2 : ℝ) • e₀ - 0‖ = 2 := by simp [norm_smul, he₀]
  have htb : IsInteriorTouchingBall 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
      ((2 : ℝ) • e₀) 1 := by
    rw [isInteriorTouchingBall_iff, hR]
    exact ⟨one_pos, by norm_num, hq, touchingBall_subset_ball (by norm_num) (by norm_num) hq⟩
  exact htb.hasPolynomialCapVolume isBounded_ball

/-- Negative witness: the empty set never satisfies `HasPolynomialCapVolume`. -/
lemma not_hasPolynomialCapVolume_empty (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ HasPolynomialCapVolume p ∅ := by
  intro h
  have h0 : enclosingRadius p ∅ = 0 := by simp [enclosingRadius_def]
  exact lt_irrefl 0 (h0 ▸ h.1)

/-- Sharp negative witness: no singleton $\{q\}$ satisfies `HasPolynomialCapVolume p {q}`, even
when $q \neq p$ so that $0 < R_{\{q\}}(p) = \|q - p\|$. -/
lemma not_hasPolynomialCapVolume_singleton (p q : EuclideanSpace ℝ (Fin 3)) :
    ¬ HasPolynomialCapVolume p {q} := by
  rintro ⟨_, c, hc, m, δ', hδ', hvol⟩
  have hhalf : δ' / 2 ∈ Set.Ioo 0 δ' := ⟨by linarith [hδ'.1], by linarith [hδ'.1]⟩
  have hpos : 0 < c * (δ' / 2) ^ m := mul_pos hc (pow_pos hhalf.1 m)
  have hle := hvol (δ' / 2) hhalf
  have hzero : volume.real ({q} \ Metric.closedBall p (enclosingRadius p {q} - δ' / 2)) = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    have hsub : {q} \ Metric.closedBall p (enclosingRadius p {q} - δ' / 2) ⊆ ({q} : Set _) :=
      Set.sdiff_subset
    have hsing : volume ({q} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := measure_singleton q
    have hmono := measureReal_mono hsub (by rw [hsing]; exact ENNReal.zero_ne_top)
    simpa [Measure.real, hsing] using hmono
  linarith

end PolynomialCapVolume

end PaperLib.EnclosureMethod
