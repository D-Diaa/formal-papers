module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Half-Space Mollifier Kernel and $C^1$ Regularity

This module defines the normalized smooth convolution kernel $\rho$ on $\mathbb{R}^2$, the vertical
cutoff $\chi$ on $\mathbb{R}$, the derivative kernel
$\Psi(z) = (-(2\rho(z) + \langle\nabla\rho(z), z\rangle), -\nabla\rho(z))$, and the half-space
convolution lifting $u(t, y) = \chi(t) \int_{\mathbb{R}^2} \rho(z)\, f(y + t z)\, dz$. It proves
$C^1$ regularity on $\{t > 0\}$, the exact gradient formula, the cancellation identity
$\int_{\mathbb{R}^2} \Psi(z)\, dz = 0$, and the difference-quotient gradient representation.

## Main declarations

* `MeasureTheory.extKernel`, `MeasureTheory.extCutoff`, `MeasureTheory.extDerivKernel`: smooth
  horizontal mollifier, vertical cutoff, and vector derivative kernel.
* `MeasureTheory.mollifierLift`, `MeasureTheory.halfSpaceLift`, `MeasureTheory.mollifierLiftGrad`:
  uncut and cutoff convolution liftings and the candidate gradient of the uncut lifting.
* `MeasureTheory.contDiffOn_mollifierLift`, `MeasureTheory.contDiffOn_halfSpaceLift`,
  `MeasureTheory.gradient_halfSpaceLift_eq`, `MeasureTheory.mollifierLiftGrad_eq_diff`: $C^1$
  regularity, gradient identity, and difference-quotient representation.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace MeasureTheory

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

private abbrev HalfSpaceAmbient := WithLp 2 (ℝ × Euclid2)

/-! ### Fixed smooth mollifier and vertical cutoff -/

private def extBump : ContDiffBump (0 : Euclid2) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized smooth radial mollifier on $\mathbb{R}^2$ supported inside the unit ball. -/
def extKernel (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  extBump.normed (volume : Measure (EuclideanSpace ℝ (Fin 2))) z

private def extCutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth vertical cutoff equal to $1$ on $[0, 1/2]$ and vanishing on $[1, \infty)$. -/
def extCutoff (t : ℝ) : ℝ := extCutoffBump t

/-- Smooth vector-valued derivative kernel
$\Psi(z) = (-(2\rho(z) + \langle\nabla\rho(z), z\rangle), -\nabla\rho(z))$. -/
def extDerivKernel (z : EuclideanSpace ℝ (Fin 2)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (-(2 * extKernel z + ⟪∇ extKernel z, z⟫_ℝ), -∇ extKernel z)

/-- Unfolding of `extDerivKernel`. -/
theorem extDerivKernel_apply (z : EuclideanSpace ℝ (Fin 2)) :
    extDerivKernel z =
      WithLp.toLp 2 (-(2 * extKernel z + ⟪∇ extKernel z, z⟫_ℝ), -∇ extKernel z) := by rfl

/-- Smoothness of `extKernel`. -/
theorem contDiff_extKernel : ContDiff ℝ ∞ extKernel :=
  extBump.contDiff_normed

/-- Unit integral normalization of `extKernel`. -/
@[simp]
theorem integral_extKernel : ∫ z : EuclideanSpace ℝ (Fin 2), extKernel z = 1 :=
  extBump.integral_normed

/-- Compact support of `extKernel`. -/
theorem hasCompactSupport_extKernel : HasCompactSupport extKernel :=
  extBump.hasCompactSupport_normed

private theorem tsupport_extKernel_subset_ball : tsupport extKernel ⊆ ball (0 : Euclid2) 1 := by
  change tsupport (extBump.normed volume) ⊆ ball (0 : Euclid2) 1
  rw [extBump.tsupport_normed_eq]
  exact closedBall_subset_ball (by simp [extBump]; norm_num)

/-- Vanishing of `extKernel` outside the open unit ball. -/
@[simp]
theorem extKernel_eq_zero_of_notMem_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : extKernel z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_extKernel_subset_ball h)

private theorem gradient_extKernel_eq_zero_of_notMem_ball {z : Euclid2}
    (hz : z ∉ ball (0 : Euclid2) 1) : ∇ extKernel z = 0 := by
  have hnot : z ∉ tsupport extKernel := fun h => hz (tsupport_extKernel_subset_ball h)
  have hzero : extKernel =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hf : fderiv ℝ extKernel z = 0 := by
    rw [hzero.fderiv_eq]
    simp
  simp [_root_.gradient, hf]

/-- Vanishing of `extDerivKernel` outside the open unit ball. -/
@[simp]
theorem extDerivKernel_eq_zero_of_notMem_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : extDerivKernel z = 0 := by
  have h1 : extKernel z = 0 := extKernel_eq_zero_of_notMem_ball hz
  have h2 : ∇ extKernel z = 0 := gradient_extKernel_eq_zero_of_notMem_ball hz
  apply (WithLp.ext_iff 2).2
  ext <;> simp [extDerivKernel, h1, h2]

/-- Continuity of `extDerivKernel`. -/
theorem continuous_extDerivKernel : Continuous extDerivKernel := by
  have hgrad : Continuous (∇ extKernel) :=
    (InnerProductSpace.toDual ℝ Euclid2).symm.continuous.comp
      (contDiff_extKernel.continuous_fderiv (by simp))
  have hfst : Continuous fun z : Euclid2 => -(2 * extKernel z + ⟪∇ extKernel z, z⟫_ℝ) :=
    ((continuous_const.mul contDiff_extKernel.continuous).add (hgrad.inner continuous_id)).neg
  have hsnd : Continuous fun z : Euclid2 => -∇ extKernel z := hgrad.neg
  exact (WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.comp (hfst.prodMk hsnd)

/-- Compact support of `extDerivKernel`. -/
theorem hasCompactSupport_extDerivKernel : HasCompactSupport extDerivKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid2) 1) ?_
  intro z hz
  by_contra hnot
  have hball : z ∉ ball (0 : Euclid2) 1 := fun hb => hnot (ball_subset_closedBall hb)
  exact hz (extDerivKernel_eq_zero_of_notMem_ball hball)

/-- Uniform pointwise bound on `|extKernel|`. -/
theorem exists_bound_extKernel :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ (Fin 2), |extKernel z| ≤ M := by
  obtain ⟨C, hC⟩ := contDiff_extKernel.continuous.norm.bddAbove_range_of_hasCompactSupport
    hasCompactSupport_extKernel.norm
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  calc |extKernel z| = ‖extKernel z‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := hC ⟨z, rfl⟩
    _ ≤ max C 0 := le_max_left _ _

/-- Uniform pointwise bound on `‖extDerivKernel‖`. -/
theorem exists_bound_extDerivKernel :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ (Fin 2), ‖extDerivKernel z‖ ≤ M := by
  obtain ⟨C, hC⟩ := continuous_extDerivKernel.norm.bddAbove_range_of_hasCompactSupport
    hasCompactSupport_extDerivKernel.norm
  exact ⟨max C 0, le_max_right _ _, fun z => (hC ⟨z, rfl⟩).trans (le_max_left _ _)⟩

/-- Smoothness of `extCutoff`. -/
theorem contDiff_extCutoff : ContDiff ℝ ∞ extCutoff :=
  extCutoffBump.contDiff

/-- `extCutoff` equals `1` on `[0, 1/2]`. -/
theorem extCutoff_eq_one_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    extCutoff t = 1 := by
  refine extCutoffBump.one_of_mem_closedBall ?_
  simp only [extCutoffBump, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

/-- `extCutoff` vanishes on `[1, ∞)`. -/
@[simp]
theorem extCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : extCutoff t = 0 := by
  refine extCutoffBump.zero_of_le_dist ?_
  have ht0 : 0 ≤ t := by linarith
  simp only [extCutoffBump, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht

/-- `deriv extCutoff` vanishes on `[1, ∞)`. -/
@[simp]
theorem deriv_extCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv extCutoff t = 0 := by
  by_cases hgt : 1 < t
  · have hzero : extCutoff =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact extCutoff_eq_zero_of_one_le (le_of_lt hs)
    rw [hzero.deriv_eq]
    simp
  · have ht1 : t = 1 := le_antisymm (le_of_not_gt hgt) ht
    subst ht1
    have hcont : Continuous (deriv extCutoff) :=
      contDiff_extCutoff.continuous_deriv (by simp)
    have hlim : Tendsto (deriv extCutoff) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hzero : extCutoff =ᶠ[𝓝 s] 0 := by
        filter_upwards [Ioi_mem_nhds hs] with r hr
        exact extCutoff_eq_zero_of_one_le (le_of_lt hr)
      rw [hzero.deriv_eq]
      simp
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

/-- Nonnegativity of `extCutoff`. -/
theorem extCutoff_nonneg (t : ℝ) : 0 ≤ extCutoff t :=
  extCutoffBump.nonneg

/-- Upper bound `extCutoff t ≤ 1`. -/
theorem extCutoff_le_one (t : ℝ) : extCutoff t ≤ 1 :=
  extCutoffBump.le_one

/-- Uniform bound on `|deriv extCutoff|`. -/
theorem exists_bound_deriv_extCutoff :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv extCutoff t| ≤ M := by
  have hcpt : HasCompactSupport (deriv extCutoff) := extCutoffBump.hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := (contDiff_extCutoff.continuous_deriv (by simp)).norm
    |>.bddAbove_range_of_hasCompactSupport hcpt.norm
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  calc |deriv extCutoff t| = ‖deriv extCutoff t‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := hC ⟨t, rfl⟩
    _ ≤ max C 0 := le_max_left _ _

/-! ### Scaled kernel and its Fréchet derivative -/

private def scaledKernel (x : HalfSpaceAmbient) (w : Euclid2) : ℝ :=
  (x.fst ^ 2)⁻¹ * extKernel (x.fst⁻¹ • (w - x.snd))

private def scaledKernelGrad (x : HalfSpaceAmbient) (w : Euclid2) : HalfSpaceAmbient :=
  (x.fst ^ 3)⁻¹ • extDerivKernel (x.fst⁻¹ • (w - x.snd))

private theorem hasFDerivAt_scaledKernel {x : HalfSpaceAmbient} (hx : 0 < x.fst) (w : Euclid2) :
    HasFDerivAt (fun x' : HalfSpaceAmbient => scaledKernel x' w)
      (innerSL ℝ (scaledKernelGrad x w)) x := by
  have ht0 : x.fst ≠ 0 := hx.ne'
  have hfst : HasFDerivAt (fun x' : HalfSpaceAmbient => x'.fst)
      (WithLp.fstL 2 ℝ ℝ Euclid2) x := (WithLp.fstL 2 ℝ ℝ Euclid2).hasFDerivAt
  have hsnd : HasFDerivAt (fun x' : HalfSpaceAmbient => x'.snd)
      (WithLp.sndL 2 ℝ ℝ Euclid2) x := (WithLp.sndL 2 ℝ ℝ Euclid2).hasFDerivAt
  have hpow2 : HasFDerivAt (fun x' : HalfSpaceAmbient => (x'.fst ^ 2)⁻¹)
      ((-((x.fst ^ 2) ^ 2)⁻¹) • (((2 : ℕ) • x.fst ^ (2 - 1)) • WithLp.fstL 2 ℝ ℝ Euclid2)) x := by
    have hsq := hfst.pow 2
    exact (hasDerivAt_inv (pow_ne_zero 2 ht0)).comp_hasFDerivAt x hsq
  have hinv : HasFDerivAt (fun x' : HalfSpaceAmbient => x'.fst⁻¹)
      ((-(x.fst ^ 2)⁻¹) • WithLp.fstL 2 ℝ ℝ Euclid2) x :=
    (hasDerivAt_inv ht0).comp_hasFDerivAt x hfst
  have hsub : HasFDerivAt (fun x' : HalfSpaceAmbient => w - x'.snd)
      (-(WithLp.sndL 2 ℝ ℝ Euclid2)) x := by
    simpa using (hasFDerivAt_const w x).fun_sub hsnd
  have harg : HasFDerivAt (fun x' : HalfSpaceAmbient => x'.fst⁻¹ • (w - x'.snd))
      (x.fst⁻¹ • (-(WithLp.sndL 2 ℝ ℝ Euclid2)) +
        ((-(x.fst ^ 2)⁻¹) • WithLp.fstL 2 ℝ ℝ Euclid2).smulRight (w - x.snd)) x :=
    hinv.smul hsub
  have hρ : HasFDerivAt extKernel (innerSL ℝ (∇ extKernel (x.fst⁻¹ • (w - x.snd))))
      (x.fst⁻¹ • (w - x.snd)) := by
    have hd : DifferentiableAt ℝ extKernel (x.fst⁻¹ • (w - x.snd)) :=
      contDiff_extKernel.differentiable (by simp) _
    have hdual : innerSL ℝ (∇ extKernel (x.fst⁻¹ • (w - x.snd))) =
        fderiv ℝ extKernel (x.fst⁻¹ • (w - x.snd)) := by
      ext v
      rw [innerSL_apply_apply, inner_gradient_left]
    rw [hdual]
    exact hd.hasFDerivAt
  have hmul := hpow2.fun_mul (hρ.comp x harg)
  refine hmul.congr_fderiv ?_
  ext v
  have hinner_sub : ⟪∇ extKernel (x.fst⁻¹ • (w - x.snd)), w - x.snd⟫_ℝ =
      x.fst * ⟪∇ extKernel (x.fst⁻¹ • (w - x.snd)), x.fst⁻¹ • (w - x.snd)⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  have hv_fst : v.ofLp.1 = v.fst := rfl
  have hv_snd : v.ofLp.2 = v.snd := rfl
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    innerSL_apply_apply, scaledKernelGrad, extDerivKernel,
    WithLp.prod_inner_apply, WithLp.ofLp_smul,
    Prod.smul_fst, Prod.smul_snd, inner_add_right, real_inner_smul_right,
    inner_neg_right, inner_neg_left, real_inner_smul_left,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Function.comp_apply, hv_fst, hv_snd]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hinner_sub]
  field_simp [ht0]
  ring

/-! ### Convolution lifting and $C^1$ regularity on the half-space -/

/-- Uncut mollifier lifting $v(t, y) = \int \rho(z)\, f(y + t z)\, dz$. -/
def mollifierLift (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), extKernel z * f (x.snd + x.fst • z)

/-- Evaluation formula for `mollifierLift`. -/
theorem mollifierLift_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    mollifierLift f x =
      ∫ z : EuclideanSpace ℝ (Fin 2), extKernel z * f (x.snd + x.fst • z) := by rfl

/-- Cutoff lifting $u(t, y) = \chi(t)\, v(t, y)$. -/
def halfSpaceLift (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  extCutoff x.fst * mollifierLift f x

/-- Evaluation formula for `halfSpaceLift`. -/
@[simp]
theorem halfSpaceLift_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    halfSpaceLift f x = extCutoff x.fst * mollifierLift f x := by rfl

/-- Candidate gradient of the uncut mollifier lifting. -/
def mollifierLiftGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  x.fst⁻¹ • ∫ z : EuclideanSpace ℝ (Fin 2), f (x.snd + x.fst • z) • extDerivKernel z

/-- Evaluation formula for `mollifierLiftGrad`. -/
theorem mollifierLiftGrad_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    mollifierLiftGrad f x =
      x.fst⁻¹ • ∫ z : EuclideanSpace ℝ (Fin 2), f (x.snd + x.fst • z) • extDerivKernel z := by rfl

private theorem mollifierLift_eq_scaledKernel (f : Euclid2 → ℝ)
    {x : HalfSpaceAmbient} (hx : 0 < x.fst) :
    mollifierLift f x = ∫ w : Euclid2, scaledKernel x w * f w := by
  have ht0 : x.fst ≠ 0 := hx.ne'
  have hrank : Module.finrank ℝ Euclid2 = 2 := by simp [Euclid2]
  have h1 : ∫ w : Euclid2, scaledKernel x w * f w =
      ∫ w : Euclid2, (x.fst ^ 2)⁻¹ * (extKernel (x.fst⁻¹ • w) * f (x.snd + w)) := by
    rw [← integral_add_left_eq_self (fun w : Euclid2 => scaledKernel x w * f w) x.snd]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [scaledKernel, add_sub_cancel_left, mul_assoc]
  rw [h1, integral_const_mul]
  have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Euclid2))
    (fun z : Euclid2 => extKernel z * f (x.snd + x.fst • z)) x.fst⁻¹ (hR := inv_nonneg.mpr hx.le)
  rw [hrank, inv_pow, inv_inv, smul_eq_mul] at h2
  have h3 : (fun w : Euclid2 => extKernel (x.fst⁻¹ • w) * f (x.snd + x.fst • (x.fst⁻¹ • w))) =
      fun w : Euclid2 => extKernel (x.fst⁻¹ • w) * f (x.snd + w) := by
    ext w
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  rw [h3] at h2
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht0), one_mul]
  rfl

private theorem mollifierLiftGrad_eq_scaledKernelGrad (f : Euclid2 → ℝ)
    {x : HalfSpaceAmbient} (hx : 0 < x.fst) :
    mollifierLiftGrad f x = ∫ w : Euclid2, f w • scaledKernelGrad x w := by
  have ht0 : x.fst ≠ 0 := hx.ne'
  have hrank : Module.finrank ℝ Euclid2 = 2 := by simp [Euclid2]
  have h1 : ∫ w : Euclid2, f w • scaledKernelGrad x w =
      ∫ w : Euclid2, (x.fst ^ 3)⁻¹ • (f (x.snd + w) • extDerivKernel (x.fst⁻¹ • w)) := by
    rw [← integral_add_left_eq_self (fun w : Euclid2 => f w • scaledKernelGrad x w) x.snd]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [scaledKernelGrad, add_sub_cancel_left, smul_comm (f (x.snd + w)) (x.fst ^ 3)⁻¹]
  rw [h1, integral_smul]
  have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Euclid2))
    (fun z : Euclid2 => f (x.snd + x.fst • z) • extDerivKernel z) x.fst⁻¹
    (hR := inv_nonneg.mpr hx.le)
  rw [hrank, inv_pow, inv_inv] at h2
  have h3 : (fun w : Euclid2 => f (x.snd + x.fst • (x.fst⁻¹ • w)) •
        extDerivKernel (x.fst⁻¹ • w)) =
      fun w : Euclid2 => f (x.snd + w) • extDerivKernel (x.fst⁻¹ • w) := by
    ext w
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  rw [h3] at h2
  rw [h2, smul_smul]
  have hcoeff : (x.fst ^ 3)⁻¹ * x.fst ^ 2 = x.fst⁻¹ := by field_simp [ht0]
  rw [hcoeff]
  rfl

private theorem scaledKernel_support_ball {x₀ x : HalfSpaceAmbient} {δ : ℝ}
    (hx₀ : 0 < x₀.fst) (hδ1 : δ ≤ x₀.fst / 2) (hδ2 : δ ≤ 1) (hx : x ∈ ball x₀ δ)
    {w : Euclid2} (hw : x.fst⁻¹ • (w - x.snd) ∈ ball (0 : Euclid2) 1) :
    w ∈ closedBall x₀.snd (x₀.fst + 2) := by
  have hdist : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx
  have hfst_diff : |x.fst - x₀.fst| < δ :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (x - x₀)) hdist
  have hsnd_diff : ‖x.snd - x₀.snd‖ < δ :=
    lt_of_le_of_lt (WithLp.norm_snd_le ℝ (x - x₀)) hdist
  have hxfst_pos : 0 < x.fst := by linarith [(abs_lt.mp hfst_diff).1]
  have hxfst_le : x.fst ≤ x₀.fst + 1 := by linarith [(abs_lt.mp hfst_diff).2]
  have hwy : ‖w - x.snd‖ < x.fst := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxfst_pos)] at hw
    rwa [inv_mul_lt_iff₀ hxfst_pos, mul_one] at hw
  rw [mem_closedBall, dist_eq_norm]
  calc ‖w - x₀.snd‖ = ‖(w - x.snd) + (x.snd - x₀.snd)‖ := by abel_nf
    _ ≤ ‖w - x.snd‖ + ‖x.snd - x₀.snd‖ := norm_add_le _ _
    _ ≤ x.fst + δ := by linarith
    _ ≤ x₀.fst + 2 := by linarith

private theorem fst_ge_half_of_mem_ball {x₀ x : HalfSpaceAmbient} {δ : ℝ}
    (hδ1 : δ ≤ x₀.fst / 2) (hx : x ∈ ball x₀ δ) : x₀.fst / 2 ≤ x.fst := by
  have hlt : |x.fst - x₀.fst| < δ :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (x - x₀))
      (by simpa [dist_eq_norm] using hx)
  linarith [(abs_lt.mp hlt).1]

private theorem norm_smul_scaledKernelGrad_le {x₀ x : HalfSpaceAmbient} {M₁ : ℝ}
    (hx₀ : 0 < x₀.fst) (hM₁_nonneg : 0 ≤ M₁) (hM₁ : ∀ z : Euclid2, ‖extDerivKernel z‖ ≤ M₁)
    (hx : x ∈ ball x₀ (min (x₀.fst / 2) 1)) (c : ℝ) (w : Euclid2) :
    ‖c • scaledKernelGrad x w‖ ≤
      (closedBall x₀.snd (x₀.fst + 2)).indicator
        (fun _ => ((x₀.fst / 2) ^ 3)⁻¹ * M₁ * ‖c‖) w := by
  have hge : x₀.fst / 2 ≤ x.fst := fst_ge_half_of_mem_ball (min_le_left _ _) hx
  have hpos : 0 < x.fst := lt_of_lt_of_le (half_pos hx₀) hge
  by_cases hw : x.fst⁻¹ • (w - x.snd) ∈ ball (0 : Euclid2) 1
  · have hwK : w ∈ closedBall x₀.snd (x₀.fst + 2) :=
      scaledKernel_support_ball hx₀ (min_le_left _ _) (min_le_right _ _) hx hw
    rw [indicator_of_mem hwK]
    simp only [scaledKernelGrad, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hpos]
    have hinv_le : (x.fst ^ 3)⁻¹ ≤ ((x₀.fst / 2) ^ 3)⁻¹ := by gcongr
    calc |c| * ((x.fst ^ 3)⁻¹ * ‖extDerivKernel (x.fst⁻¹ • (w - x.snd))‖)
        ≤ |c| * (((x₀.fst / 2) ^ 3)⁻¹ * M₁) := by gcongr; exact hM₁ _
      _ = ((x₀.fst / 2) ^ 3)⁻¹ * M₁ * |c| := by ring
  · have hd0 : extDerivKernel (x.fst⁻¹ • (w - x.snd)) = 0 :=
      extDerivKernel_eq_zero_of_notMem_ball hw
    simp only [scaledKernelGrad, hd0, smul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) w

private theorem continuous_scaledKernel_right (x : HalfSpaceAmbient) :
    Continuous (fun w : Euclid2 => scaledKernel x w) := by
  unfold scaledKernel
  have h1 : Continuous extKernel := contDiff_extKernel.continuous
  fun_prop

private theorem continuous_scaledKernelGrad_right (x : HalfSpaceAmbient) :
    Continuous (fun w : Euclid2 => scaledKernelGrad x w) := by
  unfold scaledKernelGrad
  have h1 : Continuous extDerivKernel := continuous_extDerivKernel
  fun_prop

private theorem hasFDerivAt_mollifierLift {f : Euclid2 → ℝ} (hf : LocallyIntegrable f volume)
    {x₀ : HalfSpaceAmbient} (hx₀ : 0 < x₀.fst) :
    HasFDerivAt (mollifierLift f) (innerSL ℝ (mollifierLiftGrad f x₀)) x₀ := by
  let δ : ℝ := min (x₀.fst / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hx₀) zero_lt_one
  have hsub_pos : ∀ x ∈ ball x₀ δ, 0 < x.fst := fun x hx =>
    lt_of_lt_of_le (half_pos hx₀) (fst_ge_half_of_mem_ball (min_le_left _ _) hx)
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_bound_extKernel
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_bound_extDerivKernel
  let K : Set Euclid2 := closedBall x₀.snd (x₀.fst + 2)
  have hfK : IntegrableOn f K volume := hf.integrableOn_isCompact (isCompact_closedBall _ _)
  let C : ℝ := ((x₀.fst / 2) ^ 3)⁻¹ * M₁
  let bound : Euclid2 → ℝ := K.indicator (fun w => C * ‖f w‖)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact hfK.norm.const_mul C
  let F : HalfSpaceAmbient → Euclid2 → ℝ := fun x w => scaledKernel x w * f w
  let F' : HalfSpaceAmbient → Euclid2 → (HalfSpaceAmbient →L[ℝ] ℝ) :=
    fun x w => innerSL ℝ (f w • scaledKernelGrad x w)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    filter_upwards [ball_mem_nhds x₀ hδpos] with x _
    exact (continuous_scaledKernel_right x).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hmeas : AEStronglyMeasurable (F x₀) volume :=
      (continuous_scaledKernel_right x₀).aestronglyMeasurable.mul hf.aestronglyMeasurable
    have hdom : Integrable (K.indicator (fun w => ((x₀.fst ^ 2)⁻¹ * M₀) * ‖f w‖)) volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact hfK.norm.const_mul _
    refine hdom.mono' hmeas (Eventually.of_forall fun w => ?_)
    by_cases hw : x₀.fst⁻¹ • (w - x₀.snd) ∈ ball (0 : Euclid2) 1
    · have hwK : w ∈ K := scaledKernel_support_ball hx₀ (min_le_left _ _) (min_le_right _ _)
        (mem_ball_self hδpos) hw
      rw [indicator_of_mem hwK]
      simp only [F, scaledKernel, norm_mul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hx₀]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM₀ _) (by positivity)) (abs_nonneg _)
    · have hk0 : extKernel (x₀.fst⁻¹ • (w - x₀.snd)) = 0 :=
        extKernel_eq_zero_of_notMem_ball hw
      simp only [F, scaledKernel, hk0, mul_zero, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) w
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (innerSL ℝ).continuous.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.smul (continuous_scaledKernelGrad_right x₀).aestronglyMeasurable)
  have hbound : ∀ᵐ w ∂volume, ∀ x ∈ ball x₀ δ, ‖F' x w‖ ≤ bound w := by
    refine Eventually.of_forall fun w x hx => ?_
    rw [show ‖F' x w‖ = ‖f w • scaledKernelGrad x w‖ from innerSL_apply_norm ℝ _]
    exact norm_smul_scaledKernelGrad_le hx₀ hM₁_nonneg hM₁ hx (f w) w
  have hdiff : ∀ᵐ w ∂volume, ∀ x ∈ ball x₀ δ, HasFDerivAt (F · w) (F' x w) x := by
    refine Eventually.of_forall fun w x hx => ?_
    have h1 := (hasFDerivAt_scaledKernel (hsub_pos x hx) w).mul_const (f w)
    refine h1.congr_fderiv ?_
    ext v
    simp [F', innerSL_apply_apply]
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ hδpos)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hEq : (fun x => ∫ w, F x w) =ᶠ[𝓝 x₀] mollifierLift f := by
    filter_upwards [ball_mem_nhds x₀ hδpos] with x hx
    exact (mollifierLift_eq_scaledKernel f (hsub_pos x hx)).symm
  have hgrad_int : Integrable (fun w : Euclid2 => f w • scaledKernelGrad x₀ w) volume := by
    have hmeas : AEStronglyMeasurable (fun w : Euclid2 => f w • scaledKernelGrad x₀ w) volume :=
      hf.aestronglyMeasurable.smul (continuous_scaledKernelGrad_right x₀).aestronglyMeasurable
    refine hbound_int.mono' hmeas (hbound.mono fun w hw => ?_)
    have h1 := hw x₀ (mem_ball_self hδpos)
    rwa [show ‖F' x₀ w‖ = ‖f w • scaledKernelGrad x₀ w‖ from innerSL_apply_norm ℝ _] at h1
  have hint_eq : (∫ w, F' x₀ w) = innerSL ℝ (mollifierLiftGrad f x₀) := by
    rw [mollifierLiftGrad_eq_scaledKernelGrad f hx₀]
    exact (innerSL ℝ (E := HalfSpaceAmbient)).toContinuousLinearMap.integral_comp_comm hgrad_int
  rw [hint_eq] at hderiv
  exact hderiv.congr_of_eventuallyEq hEq.symm

/-- Continuity of `mollifierLiftGrad f` on the open half-space. -/
theorem continuousOn_mollifierLiftGrad {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContinuousOn (mollifierLiftGrad f)
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
  intro x₀ hx₀
  have hx₀pos : 0 < x₀.fst := (TauCeti.mem_normalHalfSpace 0 x₀).mp hx₀
  let δ : ℝ := min (x₀.fst / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hx₀pos) zero_lt_one
  have hsub_pos : ∀ x ∈ ball x₀ δ, 0 < x.fst := fun x hx =>
    lt_of_lt_of_le (half_pos hx₀pos) (fst_ge_half_of_mem_ball (min_le_left _ _) hx)
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_bound_extDerivKernel
  let K : Set Euclid2 := closedBall x₀.snd (x₀.fst + 2)
  have hfK : IntegrableOn f K volume := hf.integrableOn_isCompact (isCompact_closedBall _ _)
  let bound : Euclid2 → ℝ := K.indicator (fun w => ((x₀.fst / 2) ^ 3)⁻¹ * M₁ * ‖f w‖)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact hfK.norm.const_mul _
  have hcontAt : ContinuousAt (fun x : HalfSpaceAmbient =>
      ∫ w : Euclid2, f w • scaledKernelGrad x w) x₀ := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [ball_mem_nhds x₀ hδpos] with x _
      exact hf.aestronglyMeasurable.smul (continuous_scaledKernelGrad_right x).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ hδpos] with x hx
      exact Eventually.of_forall fun w => norm_smul_scaledKernelGrad_le hx₀pos hM₁_nonneg hM₁ hx
        (f w) w
    · refine Eventually.of_forall fun w => ?_
      have hfst : ContinuousAt (fun x : HalfSpaceAmbient => x.fst) x₀ :=
        (WithLp.fstL 2 ℝ ℝ Euclid2).continuous.continuousAt
      have hsnd : ContinuousAt (fun x : HalfSpaceAmbient => x.snd) x₀ :=
        (WithLp.sndL 2 ℝ ℝ Euclid2).continuous.continuousAt
      have h1 : ContinuousAt (fun x : HalfSpaceAmbient => (x.fst ^ 3)⁻¹) x₀ :=
        (hfst.pow 3).inv₀ (pow_ne_zero 3 hx₀pos.ne')
      have h2 : ContinuousAt (fun x : HalfSpaceAmbient =>
          extDerivKernel (x.fst⁻¹ • (w - x.snd))) x₀ :=
        continuous_extDerivKernel.continuousAt.comp
          ((hfst.inv₀ hx₀pos.ne').smul (continuousAt_const.sub hsnd))
      exact (continuousAt_const (y := f w)).smul (h1.smul h2)
  have hEq : (fun x : HalfSpaceAmbient => ∫ w : Euclid2, f w • scaledKernelGrad x w) =ᶠ[𝓝 x₀]
      mollifierLiftGrad f := by
    filter_upwards [ball_mem_nhds x₀ hδpos] with x hx
    exact (mollifierLiftGrad_eq_scaledKernelGrad f (hsub_pos x hx)).symm
  exact (hcontAt.congr hEq).continuousWithinAt

/-- $C^1$ regularity of `mollifierLift f` on the open half-space. -/
theorem contDiffOn_mollifierLift {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiffOn ℝ 1 (mollifierLift f)
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
  have hopen : IsOpen (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient) :=
    (TauCeti.normalHalfSpace 0).isOpen
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx => (hasFDerivAt_mollifierLift hf
      ((TauCeti.mem_normalHalfSpace 0 x).mp hx)).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ((innerSL ℝ (E := HalfSpaceAmbient)).continuous.comp_continuousOn
    (continuousOn_mollifierLiftGrad hf)).congr fun x hx => ?_
  exact (hasFDerivAt_mollifierLift hf ((TauCeti.mem_normalHalfSpace 0 x).mp hx)).fderiv

/-- $C^1$ regularity of `halfSpaceLift f` on the open half-space. -/
theorem contDiffOn_halfSpaceLift {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiffOn ℝ 1 (halfSpaceLift f)
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
  have hcut : ContDiff ℝ 1 (fun x : HalfSpaceAmbient => extCutoff x.fst) :=
    (contDiff_extCutoff.of_le (by simp)).comp (WithLp.fstL 2 ℝ ℝ Euclid2).contDiff
  exact hcut.contDiffOn.mul (contDiffOn_mollifierLift hf)

/-- Exact gradient formula for `halfSpaceLift f` on `{0 < x.fst}`. -/
theorem gradient_halfSpaceLift_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) {x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hx : 0 < x.fst) :
    ∇ (halfSpaceLift f) x =
      WithLp.toLp 2 (deriv extCutoff x.fst * mollifierLift f x,
          (0 : EuclideanSpace ℝ (Fin 2))) +
        extCutoff x.fst • mollifierLiftGrad f x := by
  have hcut : HasFDerivAt (fun x' : HalfSpaceAmbient => extCutoff x'.fst)
      (deriv extCutoff x.fst • WithLp.fstL 2 ℝ ℝ Euclid2) x :=
    (contDiff_extCutoff.differentiable (by simp) x.fst).hasDerivAt.comp_hasFDerivAt x
      (WithLp.fstL 2 ℝ ℝ Euclid2).hasFDerivAt
  have hmol := hasFDerivAt_mollifierLift hf hx
  have hprod := hcut.fun_mul hmol
  have hfderiv : fderiv ℝ (halfSpaceLift f) x =
      innerSL ℝ (WithLp.toLp 2 (deriv extCutoff x.fst * mollifierLift f x, (0 : Euclid2)) +
        extCutoff x.fst • mollifierLiftGrad f x) := by
    change fderiv ℝ (fun x' : HalfSpaceAmbient => extCutoff x'.fst * mollifierLift f x') x = _
    rw [hprod.fderiv]
    ext v
    have hv_fst : v.ofLp.1 = v.fst := rfl
    have hv_snd : v.ofLp.2 = v.snd := rfl
    simp only [add_apply, smul_apply, WithLp.fstL_apply, innerSL_apply_apply,
      inner_add_left, WithLp.prod_inner_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left, inner_zero_left, add_zero, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, hv_fst, hv_snd]
    ring
  rw [_root_.gradient, hfderiv]
  exact (InnerProductSpace.toDual ℝ HalfSpaceAmbient).symm_apply_apply _

/-- Key cancellation identity: $\int_{\mathbb{R}^2} \Psi(z)\, dz = 0$. -/
@[simp]
theorem integral_extDerivKernel_eq_zero :
    ∫ z : EuclideanSpace ℝ (Fin 2), extDerivKernel z = 0 := by
  let x₁ : HalfSpaceAmbient := WithLp.toLp 2 ((1 : ℝ), (0 : Euclid2))
  have hx₁ : 0 < x₁.fst := by simp [x₁]
  have hconst : mollifierLift (fun _ : Euclid2 => (1 : ℝ)) = fun _ => (1 : ℝ) := by
    ext x
    simp only [mollifierLift, mul_one]
    exact integral_extKernel
  have h1 : HasFDerivAt (mollifierLift (fun _ : Euclid2 => (1 : ℝ)))
      (innerSL ℝ (mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁)) x₁ :=
    hasFDerivAt_mollifierLift (locallyIntegrable_const (1 : ℝ)) hx₁
  have h2 : HasFDerivAt (mollifierLift (fun _ : Euclid2 => (1 : ℝ)))
      (0 : HalfSpaceAmbient →L[ℝ] ℝ) x₁ := by
    rw [hconst]
    exact hasFDerivAt_const (1 : ℝ) x₁
  have heq : innerSL ℝ (mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁) = 0 :=
    h1.unique h2
  have hzero : mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁ = 0 := by
    have hinner : ⟪mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁,
        mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁⟫_ℝ = 0 := by
      have h := congrArg (fun L : HalfSpaceAmbient →L[ℝ] ℝ =>
        L (mollifierLiftGrad (fun _ : Euclid2 => (1 : ℝ)) x₁)) heq
      simpa [innerSL_apply_apply] using h
    exact inner_self_eq_zero.mp hinner
  simpa [mollifierLiftGrad, x₁] using hzero

private theorem quasiMeasurePreserving_add_smul {t : ℝ} (ht : t ≠ 0) (y : Euclid2) :
    QuasiMeasurePreserving (fun z : Euclid2 => y + t • z) (volume : Measure Euclid2) volume := by
  have hsmul : QuasiMeasurePreserving (fun z : Euclid2 => t • z)
      (volume : Measure Euclid2) volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul volume ht]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact (measurePreserving_add_left volume y).quasiMeasurePreserving.comp hsmul

private theorem integrable_indicator_shift_smul {f : Euclid2 → ℝ}
    (hf : LocallyIntegrable f volume) (y : Euclid2) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : Euclid2 => (closedBall y t).indicator f (y + t • z)) volume := by
  have hfk : Integrable ((closedBall y t).indicator f) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (hf.integrableOn_isCompact (isCompact_closedBall y t))
  have hshift : Integrable (fun u : Euclid2 => (closedBall y t).indicator f (y + u)) volume :=
    ((measurePreserving_add_left volume y).integrable_comp_emb (measurableEmbedding_addLeft y)).2
      hfk
  exact (integrable_comp_smul_iff (μ := (volume : Measure Euclid2))
    (f := fun u : Euclid2 => (closedBall y t).indicator f (y + u)) ht.ne').2 hshift

/-- Difference-quotient representation of `mollifierLift f (t, y) - f y` for `t > 0`. -/
theorem mollifierLift_sub_eq_diff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 2)) :
    mollifierLift f (WithLp.toLp 2 (t, y)) - f y =
      ∫ z : EuclideanSpace ℝ (Fin 2), extKernel z * (f (y + t • z) - f y) := by
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_bound_extKernel
  have hshift : Integrable (fun z : Euclid2 => extKernel z * f (y + t • z)) volume := by
    refine ((integrable_indicator_shift_smul hf y ht).norm.const_mul M₀).mono' ?_
      (Eventually.of_forall fun z => ?_)
    · exact contDiff_extKernel.continuous.aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_add_smul ht.ne' y))
    · by_cases hz : z ∈ ball (0 : Euclid2) 1
      · have hmem : y + t • z ∈ closedBall y t := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht]
          have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
          nlinarith [ht]
        rw [indicator_of_mem hmem, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM₀ z) (norm_nonneg _)
      · rw [extKernel_eq_zero_of_notMem_ball hz, zero_mul, norm_zero]
        exact mul_nonneg hM₀_nonneg (norm_nonneg _)
  have hconst : Integrable (fun z : Euclid2 => extKernel z * f y) volume :=
    (contDiff_extKernel.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_extKernel).mul_const (f y)
  have hsub : ∫ z : Euclid2, extKernel z * (f (y + t • z) - f y) =
      (∫ z : Euclid2, extKernel z * f (y + t • z)) -
        ∫ z : Euclid2, extKernel z * f y := by
    simp_rw [mul_sub]
    exact integral_sub hshift hconst
  rw [hsub, integral_mul_const, integral_extKernel, one_mul, mollifierLift_apply]
  rfl

/-- Difference-quotient representation of `mollifierLiftGrad f x` using $\int \Psi = 0$. -/
theorem mollifierLiftGrad_eq_diff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : LocallyIntegrable f volume) {x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hx : 0 < x.fst) :
    mollifierLiftGrad f x =
      x.fst⁻¹ • ∫ z : EuclideanSpace ℝ (Fin 2),
        (f (x.snd + x.fst • z) - f x.snd) • extDerivKernel z := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_bound_extDerivKernel
  have hshift_int : Integrable (fun z : Euclid2 => f (x.snd + x.fst • z) • extDerivKernel z)
      volume := by
    refine ((integrable_indicator_shift_smul hf x.snd hx).norm.const_mul M₁).mono' ?_
      (Eventually.of_forall fun z => ?_)
    · exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_smul hx.ne' x.snd)).smul
        continuous_extDerivKernel.aestronglyMeasurable
    · by_cases hz : z ∈ ball (0 : Euclid2) 1
      · have hmem : x.snd + x.fst • z ∈ closedBall x.snd x.fst := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hx]
          have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
          nlinarith [hx]
        rw [indicator_of_mem hmem, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM₁ z) (norm_nonneg _)
      · rw [extDerivKernel_eq_zero_of_notMem_ball hz, smul_zero, norm_zero]
        exact mul_nonneg hM₁_nonneg (norm_nonneg _)
  have hconst_int : Integrable (fun z : Euclid2 => f x.snd • extDerivKernel z) volume :=
    (continuous_extDerivKernel.integrable_of_hasCompactSupport
      hasCompactSupport_extDerivKernel).smul (f x.snd)
  have hsub : ∫ z : Euclid2, (f (x.snd + x.fst • z) - f x.snd) • extDerivKernel z =
      (∫ z : Euclid2, f (x.snd + x.fst • z) • extDerivKernel z) -
        ∫ z : Euclid2, f x.snd • extDerivKernel z := by
    simp_rw [sub_smul]
    exact integral_sub hshift_int hconst_int
  rw [hsub, integral_smul, integral_extDerivKernel_eq_zero, smul_zero, sub_zero,
    mollifierLiftGrad_apply]

end MeasureTheory
