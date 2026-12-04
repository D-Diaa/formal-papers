module

public import PaperLib.Analysis.PDE.EulerAlignment.SuperlevelConv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic Torus Convolution, Haar Norm Bridges, and Spacetime Calculus

Periodic convolution on `[-1/2, 1/2]` against kernels `ψ : UnitAddCircle → ℝ`, bridges to
`UnitAddCircle` Haar `L¹` and `L^∞` norms, period-average Fubini identity, spatial and temporal
differentiation under the integral sign, and joint spacetime `C^∞` regularity under standard Lean
axioms.

## Main declarations

* `PDE.EulerAlignment.torusConv`, `PDE.EulerAlignment.torusConv_def`,
  `PDE.EulerAlignment.torusConv_apply`, `PDE.EulerAlignment.torusConv_zero_left`,
  `PDE.EulerAlignment.torusConv_zero_right`, `PDE.EulerAlignment.periodic_torusConv`,
  `PDE.EulerAlignment.torusConv_eq_scalarConv_lift`
* `PDE.EulerAlignment.bddBelow_range_of_continuous_periodic`,
  `PDE.EulerAlignment.bddAbove_range_of_continuous_periodic`,
  `PDE.EulerAlignment.memLp_top_lift_of_continuous`,
  `PDE.EulerAlignment.integrable_lift_of_continuous`,
  `PDE.EulerAlignment.integral_lift_eq_intervalIntegral`,
  `PDE.EulerAlignment.lpNorm_top_lift_eq_ciSup_abs`,
  `PDE.EulerAlignment.integral_torusConv`
* `PDE.EulerAlignment.continuous_torusConv`, `PDE.EulerAlignment.hasDerivAt_torusConv_space`,
  `PDE.EulerAlignment.deriv_torusConv`, `PDE.EulerAlignment.contDiff_torusConv`,
  `PDE.EulerAlignment.hasDerivAt_torusConv_time`,
  `PDE.EulerAlignment.contDiff_torusConv_spacetime`,
  `PDE.EulerAlignment.periodic_deriv_of_periodic`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section TorusConvBasic

/-- Periodic spatial convolution `(ψ * f)(x) = ∫_{-1/2}^{1/2} ψ(y) f(x - y) dy` of a kernel
`ψ : UnitAddCircle → ℝ` against a profile `f : ℝ → ℝ` over the fundamental period `[-1/2, 1/2]`. -/
noncomputable def torusConv (ψ : UnitAddCircle → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) * f (x - y)

theorem torusConv_def (ψ : UnitAddCircle → ℝ) (f : ℝ → ℝ) :
    torusConv ψ f = fun x ↦ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) * f (x - y) :=
  by rfl

@[simp, grind =]
theorem torusConv_apply (ψ : UnitAddCircle → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    torusConv ψ f x =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) * f (x - y) := by rfl

/-- `torusConv` with the zero kernel vanishes identically. -/
theorem torusConv_zero_left (f : ℝ → ℝ) : torusConv 0 f = 0 := by ext x; simp

/-- `torusConv` against the zero profile vanishes identically. -/
theorem torusConv_zero_right (ψ : UnitAddCircle → ℝ) : torusConv ψ 0 = 0 := by ext x; simp

/-- If `f : ℝ → ℝ` is `1`-periodic, then `torusConv ψ f` is `1`-periodic. -/
theorem periodic_torusConv (ψ : UnitAddCircle → ℝ) {f : ℝ → ℝ} (hf : Periodic f 1) :
    Periodic (torusConv ψ f) 1 := by
  intro x; simp only [torusConv_apply]; congr 1; ext y
  rw [show x + 1 - y = x - y + 1 by ring, hf (x - y)]

/-- Bridge between `torusConv` on `ℝ` and group `MeasureTheory.scalarConv` on `UnitAddCircle` via
`Function.Periodic.lift`. -/
theorem torusConv_eq_scalarConv_lift (ψ : UnitAddCircle → ℝ) {f : ℝ → ℝ} (hf : Periodic f 1)
    (x : ℝ) :
    torusConv ψ f x =
      MeasureTheory.scalarConv (volume : Measure UnitAddCircle) ψ hf.lift (x : UnitAddCircle) := by
  rw [MeasureTheory.scalarConv_apply,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2)
      (fun z : UnitAddCircle ↦ ψ z * hf.lift ((x : UnitAddCircle) - z))]
  have hend : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hend, torusConv_apply]
  simp_rw [← AddCircle.coe_sub (1 : ℝ) x, hf.lift_coe]

end TorusConvBasic

section PeriodicNormBridges

private lemma continuous_lift_of_continuous {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) : Continuous hf_per.lift := by
  rw [(QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  exact hf_cont

private lemma range_eq_range_lift {f : ℝ → ℝ} (hf : Periodic f 1) : range f = range hf.lift := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(x : UnitAddCircle), hx ▸ hf.lift_coe x⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨x, hz ▸ hf.lift_coe x⟩

/-- Every continuous `1`-periodic real function has a bounded-below range on `ℝ`. -/
theorem bddBelow_range_of_continuous_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) : BddBelow (range f) := by
  rw [range_eq_range_lift hf_per]
  exact (isCompact_range (continuous_lift_of_continuous hf_cont hf_per)).bddBelow

/-- Every continuous `1`-periodic real function has a bounded-above range on `ℝ`. -/
theorem bddAbove_range_of_continuous_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) : BddAbove (range f) := by
  rw [range_eq_range_lift hf_per]
  exact (isCompact_range (continuous_lift_of_continuous hf_cont hf_per)).bddAbove

/-- The quotient lift `hf.lift : UnitAddCircle → ℝ` of a continuous `1`-periodic function `f`
belongs to `L^∞(UnitAddCircle)`. -/
theorem memLp_top_lift_of_continuous {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : Periodic f 1) : MemLp hf.lift ∞ (volume : Measure UnitAddCircle) :=
  (continuous_lift_of_continuous hf_cont hf).memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace hf.lift) volume

/-- The quotient lift `hf.lift : UnitAddCircle → ℝ` of a continuous `1`-periodic function `f`
is integrable with respect to Haar measure on `UnitAddCircle`. -/
theorem integrable_lift_of_continuous {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : Periodic f 1) : Integrable hf.lift (volume : Measure UnitAddCircle) :=
  (continuous_lift_of_continuous hf_cont hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace hf.lift)

/-- The Haar integral over `UnitAddCircle` of `hf.lift` equals the interval integral of `f` over
`[-1/2, 1/2]`. -/
theorem integral_lift_eq_intervalIntegral {f : ℝ → ℝ} (hf : Periodic f 1) :
    ∫ z : UnitAddCircle, hf.lift z = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) hf.lift]
  have hend : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hend]; rfl

/-- For a continuous `1`-periodic function `f : ℝ → ℝ`, the essential supremum norm
`lpNorm hf.lift ∞ volume` on `UnitAddCircle` equals the pointwise supremum `⨆ x : ℝ, |f x|`. -/
theorem lpNorm_top_lift_eq_ciSup_abs {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : Periodic f 1) :
    lpNorm hf.lift ∞ (volume : Measure UnitAddCircle) = ⨆ x : ℝ, |f x| := by
  have hcont_lift : Continuous hf.lift := continuous_lift_of_continuous hf_cont hf
  have hmem : MemLp hf.lift ∞ (volume : Measure UnitAddCircle) :=
    memLp_top_lift_of_continuous hf_cont hf
  have hbdd : BddAbove (range fun x : ℝ ↦ |f x|) :=
    bddAbove_range_of_continuous_periodic hf_cont.abs (hf.comp abs)
  refine le_antisymm ?_ ?_
  · let C := ⨆ x : ℝ, |f x|
    have hC_nn : 0 ≤ C := le_ciSup_of_le hbdd (0 : ℝ) (abs_nonneg (f 0))
    have hvol : (volume : Measure UnitAddCircle) ≠ 0 := by
      intro h0
      have h1 := UnitAddCircle.measure_univ
      simp [h0] at h1
    have hpt : ∀ z : UnitAddCircle, ‖hf.lift z‖ ≤ C := by
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      simpa [Real.norm_eq_abs, C] using le_ciSup hbdd x
    calc
      lpNorm hf.lift ∞ (volume : Measure UnitAddCircle) ≤
          lpNorm (fun _ : UnitAddCircle ↦ C) ∞ (volume : Measure UnitAddCircle) :=
        lpNorm_mono_real (memLp_top_const C) hpt
      _ = C := by
        rw [lpNorm_const ENNReal.top_ne_zero hvol C]
        simp [Real.norm_eq_abs, abs_of_nonneg hC_nn]
  · refine ciSup_le fun x ↦ ?_
    let U : Set UnitAddCircle :=
      {z : UnitAddCircle | lpNorm hf.lift ∞ (volume : Measure UnitAddCircle) < |hf.lift z|}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont_lift.abs
    have hU_null : (volume : Measure UnitAddCircle) U = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_le_lpNorm_exponent_top hmem] with z hz hzU
      rw [Real.norm_eq_abs] at hz
      exact not_lt_of_ge hz hzU
    have hU_empty : U = ∅ :=
      (hU_open.measure_eq_zero_iff (volume : Measure UnitAddCircle)).mp hU_null
    have hx_notMem : (x : UnitAddCircle) ∉ U := by simp [hU_empty]
    simpa [U, not_lt] using hx_notMem

/-- Period-average Fubini identity for `torusConv`: for `ψ ∈ L¹(UnitAddCircle)` and a continuous
`1`-periodic profile `f : ℝ → ℝ`, the integral of `torusConv ψ f` over `[-1/2, 1/2]` equals
`(∫ z : UnitAddCircle, ψ z) * (∫ x in (-1/2)..(1/2), f x)`. -/
theorem integral_torusConv {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hf_cont : Continuous f)
    (hf_per : Periodic f 1) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), torusConv ψ f x) =
      (∫ z : UnitAddCircle, ψ z) * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x) := by
  have hconv_per : Periodic (torusConv ψ f) 1 := periodic_torusConv ψ hf_per
  rw [← integral_lift_eq_intervalIntegral hconv_per, ← integral_lift_eq_intervalIntegral hf_per]
  have hlift_eq : hconv_per.lift =
      MeasureTheory.scalarConv (volume : Measure UnitAddCircle) ψ hf_per.lift := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hconv_per.lift_coe x).trans (torusConv_eq_scalarConv_lift ψ hf_per x)
  rw [hlift_eq]
  exact MeasureTheory.integral_scalarConv hψ (integrable_lift_of_continuous hf_cont hf_per)

end PeriodicNormBridges

section TorusConvCalculus

private lemma intervalIntegrable_coe_unitAddCircle {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable hψ
  have hend : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rwa [hend] at hint

private lemma aestronglyMeasurable_coe_unitAddCircle {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    AEStronglyMeasurable (fun y : ℝ ↦ ψ (y : UnitAddCircle))
      (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rw [uIoc_of_le hle]
  exact (intervalIntegrable_coe_unitAddCircle hψ).1.aestronglyMeasurable

/-- Periodicity of `deriv f` when `f : ℝ → ℝ` is `1`-periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℝ} (hf : Periodic f 1) :
    Periodic (deriv f) 1 := by
  intro x
  rw [← deriv_comp_add_const, hf.funext]

/-- Continuity of `torusConv ψ f` when `ψ ∈ L¹(UnitAddCircle)` and `f : ℝ → ℝ` is continuous and
`1`-periodic. -/
theorem continuous_torusConv {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hf_cont : Continuous f)
    (hf_per : Periodic f 1) : Continuous (torusConv ψ f) := by
  have heq : torusConv ψ f =
      (MeasureTheory.convolution ψ hf_per.lift (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∘
        ((↑) : ℝ → UnitAddCircle) := by
    ext x
    rw [Function.comp_apply, torusConv_eq_scalarConv_lift ψ hf_per x,
      MeasureTheory.scalarConv_eq_convolution]
  rw [heq]
  exact ((HasCompactSupport.of_compactSpace hf_per.lift).continuous_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hψ.locallyIntegrable
    (continuous_lift_of_continuous hf_cont hf_per)).comp (AddCircle.continuous_mk' 1)

/-- Spatial differentiation under the integral sign for `torusConv`: if `ψ ∈ L¹(UnitAddCircle)` and
`f` is `C¹` and `1`-periodic, then `torusConv ψ f` has derivative `torusConv ψ (deriv f) x` at
every `x : ℝ`. -/
theorem hasDerivAt_torusConv_space {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hf : ContDiff ℝ 1 f)
    (hf_per : Periodic f 1) (x : ℝ) :
    HasDerivAt (torusConv ψ f) (torusConv ψ (deriv f) x) x := by
  have hψ_int := intervalIntegrable_coe_unitAddCircle hψ
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hdf_per : Periodic (deriv f) 1 := periodic_deriv_of_periodic hf_per
  obtain ⟨M, hM⟩ := bddAbove_range_of_continuous_periodic hdf_cont.abs (hdf_per.comp abs)
  let F : ℝ → ℝ → ℝ := fun x' y ↦ ψ (y : UnitAddCircle) * f (x' - y)
  let F' : ℝ → ℝ → ℝ := fun x' y ↦ ψ (y : UnitAddCircle) * deriv f (x' - y)
  let bound : ℝ → ℝ := fun y ↦ ‖ψ (y : UnitAddCircle)‖ * M
  have h_meas_ψ := aestronglyMeasurable_coe_unitAddCircle hψ
  have hF_meas : ∀ᶠ x' in 𝓝 x,
      AEStronglyMeasurable (F x') (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) :=
    Filter.Eventually.of_forall fun _ ↦
      h_meas_ψ.mul (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x) volume (-1 / 2) (1 / 2) :=
    hψ_int.mul_continuousOn (hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) :=
    h_meas_ψ.mul (hdf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, y ∈ uIoc (-1 / 2 : ℝ) (1 / 2) → ∀ x' ∈ (univ : Set ℝ),
      ‖F' x' y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y _ x' _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM ⟨x' - y, rfl⟩)
      (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂volume, y ∈ uIoc (-1 / 2 : ℝ) (1 / 2) → ∀ x' ∈ (univ : Set ℝ),
      HasDerivAt (fun w ↦ F w y) (F' x' y) x' := by
    refine Filter.Eventually.of_forall fun y _ x' _ ↦ ?_
    have hsub : HasDerivAt (fun w : ℝ ↦ w - y) 1 x' := (hasDerivAt_id x').sub_const y
    have hf_d : HasDerivAt f (deriv f (x' - y)) (x' - y) :=
      ((hf.differentiable one_ne_zero) (x' - y)).hasDerivAt
    simpa [F, F', mul_one] using (hf_d.comp x' hsub).const_mul (ψ (y : UnitAddCircle))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    univ_mem hF_meas hF_int hF'_meas h_bound (hψ_int.norm.mul_const M) h_diff).2

/-- Derivative commutation `deriv (torusConv ψ f) = torusConv ψ (deriv f)` for
`ψ ∈ L¹(UnitAddCircle)` and `1`-periodic `C¹` profile `f`. -/
theorem deriv_torusConv {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hf : ContDiff ℝ 1 f)
    (hf_per : Periodic f 1) : deriv (torusConv ψ f) = torusConv ψ (deriv f) := by
  ext x; exact (hasDerivAt_torusConv_space hψ hf hf_per x).deriv

private lemma contDiff_nat_torusConv (n : ℕ) {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    ∀ {f : ℝ → ℝ}, ContDiff ℝ n f → Periodic f 1 → ContDiff ℝ n (torusConv ψ f) := by
  induction n with
  | zero =>
    exact fun hf hf_per ↦ contDiff_zero.mpr (continuous_torusConv hψ hf.continuous hf_per)
  | succ n ih =>
    intro f hf hf_per
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have hdf : ContDiff ℝ n (deriv f) := by
      push_cast at hf
      exact (contDiff_succ_iff_deriv.mp hf).2.2
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_torusConv_space hψ hf1 hf_per x).differentiableAt, by simp, ?_⟩
    rw [deriv_torusConv hψ hf1 hf_per]
    exact ih hdf (periodic_deriv_of_periodic hf_per)

/-- Smoothness preservation of `torusConv`: if `ψ ∈ L¹(UnitAddCircle)` and `f : ℝ → ℝ` is `C^∞`
and `1`-periodic, then `torusConv ψ f` is `C^∞`. -/
theorem contDiff_torusConv {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hf : ContDiff ℝ ∞ f)
    (hf_per : Periodic f 1) : ContDiff ℝ ∞ (torusConv ψ f) :=
  contDiff_infty.mpr fun n ↦ contDiff_nat_torusConv n hψ (hf.of_le (by simp)) hf_per

/-- Temporal differentiation under the integral sign for `torusConv`: if `ψ ∈ L¹(UnitAddCircle)`
and `F : ℝ × ℝ → ℝ` is `C¹` and `1`-periodic in its spatial variable, then at every `(t₀, x)` the
map `t ↦ torusConv ψ (fun y ↦ F (t, y)) x` has derivative
`torusConv ψ (fun y ↦ deriv (fun τ ↦ F (τ, y)) t₀) x` at `t₀`. -/
theorem hasDerivAt_torusConv_time {ψ : UnitAddCircle → ℝ} {F : ℝ × ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hF : ContDiff ℝ 1 F)
    (hF_per : ∀ t, Periodic (fun x ↦ F (t, x)) 1) (t₀ x : ℝ) :
    HasDerivAt (fun t ↦ torusConv ψ (fun y ↦ F (t, y)) x)
      (torusConv ψ (fun y ↦ deriv (fun τ ↦ F (τ, y)) t₀) x) t₀ := by
  have hψ_int := intervalIntegrable_coe_unitAddCircle hψ
  let D : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  have hD_cont : Continuous D := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_deriv_t : ∀ t y : ℝ, HasDerivAt (fun τ ↦ F (τ, y)) (D (t, y)) t := fun t y ↦
    (((hF.differentiable one_ne_zero) (t, y)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hD_eq : ∀ t y : ℝ, deriv (fun τ ↦ F (τ, y)) t = D (t, y) := fun t y ↦ (hF_deriv_t t y).deriv
  have hD_per : ∀ t : ℝ, Periodic (fun y ↦ D (t, y)) 1 := by
    intro t y; simp only [← hD_eq]
    rw [show (fun τ ↦ F (τ, y + 1)) = fun τ ↦ F (τ, y) from funext fun τ ↦ hF_per τ y]
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image hD_cont.abs.continuousOn
  let G : ℝ → ℝ → ℝ := fun t y ↦ ψ (y : UnitAddCircle) * F (t, x - y)
  let G' : ℝ → ℝ → ℝ := fun t y ↦ ψ (y : UnitAddCircle) * deriv (fun τ ↦ F (τ, x - y)) t
  let bound : ℝ → ℝ := fun y ↦ ‖ψ (y : UnitAddCircle)‖ * M
  have h_meas_ψ := aestronglyMeasurable_coe_unitAddCircle hψ
  have hG_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (G t) (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) :=
    Filter.Eventually.of_forall fun _ ↦ h_meas_ψ.mul
      (hF.continuous.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hG_int : IntervalIntegrable (G t₀) volume (-1 / 2) (1 / 2) :=
    hψ_int.mul_continuousOn (hF.continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn
  have hG'_meas : AEStronglyMeasurable (G' t₀) (volume.restrict (uIoc (-1 / 2 : ℝ) (1 / 2))) := by
    have hcont : Continuous (fun y : ℝ ↦ deriv (fun τ ↦ F (τ, x - y)) t₀) := by
      simp_rw [hD_eq]
      exact hD_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    exact h_meas_ψ.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, y ∈ uIoc (-1 / 2 : ℝ) (1 / 2) → ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1),
      ‖G' t y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y _ t ht ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, hD_eq]
    let z := toIcoMod zero_lt_one 0 (x - y)
    have hz_mem : z ∈ Icc (0 : ℝ) 1 := by
      simpa [zero_add] using Ico_subset_Icc_self (toIcoMod_mem_Ico zero_lt_one 0 (x - y))
    have hz_eq : D (t, x - y) = D (t, z) := by
      have hmod : z = (x - y) - toIcoDiv zero_lt_one 0 (x - y) • (1 : ℝ) :=
        (self_sub_toIcoDiv_zsmul zero_lt_one 0 (x - y)).symm
      rw [hmod]
      exact ((hD_per t).sub_zsmul_eq (toIcoDiv zero_lt_one 0 (x - y))).symm
    rw [hz_eq]
    exact hM ⟨(t, z), ⟨Ioo_subset_Icc_self ht, hz_mem⟩, rfl⟩
  have h_diff : ∀ᵐ y ∂volume, y ∈ uIoc (-1 / 2 : ℝ) (1 / 2) → ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1),
      HasDerivAt (fun τ ↦ G τ y) (G' t y) t :=
    Filter.Eventually.of_forall fun y _ t _ ↦ by
      simpa [G, G', hD_eq] using (hF_deriv_t t (x - y)).const_mul (ψ (y : UnitAddCircle))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) hG_meas hG_int hG'_meas h_bound
    (hψ_int.norm.mul_const M) h_diff).2

private lemma contDiff_setIntegral_Ioc_nonneg_weight {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) 1) volume) (hw_nn : ∀ y, 0 ≤ w y)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ∫ y in Ioc (0 : ℝ) 1, w y * F (q.1, q.2 - y)) := by
  let f_dens : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Ioc (0 : ℝ) 1).indicator w y)
  let ν : Measure ℝ := volume.withDensity f_dens
  have hw_ind_int : Integrable ((Ioc (0 : ℝ) 1).indicator w) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hw_int
  have hw_ind_nn : ∀ y, 0 ≤ (Ioc (0 : ℝ) 1).indicator w y :=
    fun y ↦ indicator_nonneg (fun z _ ↦ hw_nn z) y
  have hf_meas : AEMeasurable f_dens volume :=
    hw_ind_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hν_fin : ν (Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_)
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hw_ind_nn)).mp
      hw_ind_int.hasFiniteIntegral
  let H : (ℝ × ℝ) → ℝ → ℝ := fun q y ↦ F (q.1, q.2 - y)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H.uncurry :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.sub contDiff_snd))
  have hparam : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ∫ y in Ioc (0 : ℝ) 1, H q y ∂ν) :=
    ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self hν_fin hH
  have hfun : (fun q : ℝ × ℝ ↦ ∫ y in Ioc (0 : ℝ) 1, w y * F (q.1, q.2 - y)) =
      fun q : ℝ × ℝ ↦ ∫ y in Ioc (0 : ℝ) 1, H q y ∂ν := by
    ext q; symm
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_meas.restrict
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (H q) measurableSet_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      simp [f_dens, indicator_of_mem hy, ENNReal.toReal_ofReal (hw_nn y), H, smul_eq_mul]
  rwa [hfun]

/-- Joint spacetime `C^∞` regularity of `torusConv`: if `ψ ∈ L¹(UnitAddCircle)` and
`F : ℝ × ℝ → ℝ` is `C^∞` on `ℝ × ℝ` and `1`-periodic in `x`, then
`(t, x) ↦ torusConv ψ (fun y ↦ F (t, y)) x` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_torusConv_spacetime {ψ : UnitAddCircle → ℝ} {F : ℝ × ℝ → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) (hF : ContDiff ℝ ∞ F)
    (hF_per : ∀ t, Periodic (fun x ↦ F (t, x)) 1) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ torusConv ψ (fun y ↦ F (q.1, y)) q.2) := by
  let g : ℝ → ℝ := fun y ↦ ψ (y : UnitAddCircle)
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
    have hint := (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hψ
    rwa [zero_add] at hint
  let g_pos : ℝ → ℝ := fun y ↦ max (g y) 0
  let g_neg : ℝ → ℝ := fun y ↦ max (-g y) 0
  have hpos_int : IntegrableOn g_pos (Ioc (0 : ℝ) 1) volume := hg_int.sup integrableOn_zero
  have hneg_int : IntegrableOn g_neg (Ioc (0 : ℝ) 1) volume := hg_int.neg.sup integrableOn_zero
  have hpos_smooth :=
    contDiff_setIntegral_Ioc_nonneg_weight hpos_int (fun _ ↦ le_max_right _ _) hF
  have hneg_smooth :=
    contDiff_setIntegral_Ioc_nonneg_weight hneg_int (fun _ ↦ le_max_right _ _) hF
  have hshift : (fun q : ℝ × ℝ ↦ torusConv ψ (fun y ↦ F (q.1, y)) q.2) =
      fun q : ℝ × ℝ ↦
        (∫ y in Ioc (0 : ℝ) 1, g_pos y * F (q.1, q.2 - y)) -
          (∫ y in Ioc (0 : ℝ) 1, g_neg y * F (q.1, q.2 - y)) := by
    ext q
    have hper_q : Periodic (fun y : ℝ ↦ g y * F (q.1, q.2 - y)) 1 := by
      intro y; dsimp only
      have hgy : g (y + 1) = g y := by simp only [g, AddCircle.coe_add_period 1 y]
      have hFy : F (q.1, q.2 - (y + 1)) = F (q.1, q.2 - y) := by
        have hsub : q.2 - y = q.2 - (y + 1) + 1 := by ring
        conv_rhs => rw [hsub]
        exact (hF_per q.1 (q.2 - (y + 1))).symm
      rw [hgy, hFy]
    have h_int_shift := hper_q.intervalIntegral_add_eq (-1 / 2) 0
    have hend₁ : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hend₁, zero_add] at h_int_shift
    rw [torusConv_apply, show (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) *
        F (q.1, q.2 - y)) = ∫ y in (0 : ℝ)..1, g y * F (q.1, q.2 - y) from h_int_shift,
      intervalIntegral.integral_of_le zero_le_one]
    have hF_cont : ContinuousOn (fun y : ℝ ↦ F (q.1, q.2 - y)) (uIcc (0 : ℝ) 1) :=
      (hF.continuous.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id))).continuousOn
    have h1 : IntegrableOn (fun y : ℝ ↦ g_pos y * F (q.1, q.2 - y)) (Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hpos_int
      exact hi.mul_continuousOn hF_cont
    have h2 : IntegrableOn (fun y : ℝ ↦ g_neg y * F (q.1, q.2 - y)) (Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hneg_int
      exact hi.mul_continuousOn hF_cont
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    have hg_decomp : g y = g_pos y - g_neg y := by
      simp only [g_pos, g_neg]
      rcases le_total 0 (g y) with hnn | hnp
      · rw [max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn), sub_zero]
      · rw [max_eq_right hnp, max_eq_left (neg_nonneg.mpr hnp), zero_sub, neg_neg]
    rw [hg_decomp, sub_mul]
  rw [hshift]
  exact hpos_smooth.sub hneg_smooth

end TorusConvCalculus

end PDE.EulerAlignment
