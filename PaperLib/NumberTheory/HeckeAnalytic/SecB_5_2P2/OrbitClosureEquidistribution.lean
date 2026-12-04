module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_1.LinearFlow

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Orbit-Closure Subgroup, Haar Probability Measure, and Continuous Kronecker–Weyl Equidistribution

Given a finite index type `ι` and a velocity vector `τ : ι → ℝ`, the continuous one-parameter
subgroup `UnitAddTorus.linearCurve τ : ℝ → UnitAddTorus ι`,
`t ↦ fun i ↦ ((t * τ i : ℝ) : UnitAddCircle)` has a compact connected closed additive subgroup
closure `UnitAddTorus.linearFlowClosure τ` in `UnitAddTorus ι`, equipped with its canonical
normalized Haar probability measure `UnitAddTorus.linearFlowHaar τ` (`addHaarMeasure ⊤`).

This module establishes the continuous-function Kronecker–Weyl equidistribution theorem on the
orbit closure `linearFlowClosure τ` for **arbitrary** `τ : ι → ℝ` (without requiring
`ℚ`-linear independence of coordinates):

* On each monomial `mFourier k`: the one-sided average
  `T⁻¹ • ∫ t in 0..T, mFourier k (linearCurve τ t)` and two-sided average
  `(2 * T)⁻¹ • ∫ t in (-T)..T, mFourier k (linearCurve τ t)` converge to
  `∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ)` (which equals `1` if
  `∑ i, (k i : ℝ) * τ i = 0` and `0` otherwise).
* By Stone–Weierstrass density of the restricted character star-subalgebra in
  `C(linearFlowClosure τ, ℂ)`, both one-sided and two-sided continuous time averages of every
  `u : C(linearFlowClosure τ, ℂ)` (and every `u : C(UnitAddTorus ι, ℂ)`) converge to
  `∫ x, u x ∂(linearFlowHaar τ)`.
* We also prove the discrete-time counterpart along `n ↦ n • torusMk τ` on the discrete orbit
  closure `UnitAddTorus.discreteOrbitClosure τ` equipped with its normalized Haar probability
  measure `UnitAddTorus.discreteOrbitHaar τ`.

## Main declarations

* `UnitAddTorus.linearFlowAddMonoidHom`, `UnitAddTorus.linearFlowClosure`,
  `UnitAddTorus.linearFlowHaar` (built on `UnitAddTorus.linearCurve`)
* `UnitAddTorus.integral_mFourier_linearFlowHaar`: character orthogonality on `linearFlowClosure τ`
* `UnitAddTorus.tendsto_oneSided_mFourier_linearFlow`,
  `UnitAddTorus.tendsto_twoSided_mFourier_linearFlow`
* `UnitAddTorus.tendsto_oneSided_continuousMap_linearFlow`,
  `UnitAddTorus.tendsto_twoSided_continuousMap_linearFlow`
* `UnitAddTorus.tendsto_oneSided_continuousMap_ambient_linearFlow`,
  `UnitAddTorus.tendsto_twoSided_continuousMap_ambient_linearFlow`
* `UnitAddTorus.discreteOrbitClosure`, `UnitAddTorus.discreteOrbitHaar`,
  `UnitAddTorus.tendsto_cesaro_continuousMap_discreteOrbit`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace UnitAddTorus

section LinearFlowDefs

variable {ι : Type*}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- `linearCurve τ 0 = 0` (compatibility alias for `UnitAddTorus.linearCurve_zero`). -/
lemma linearFlow_zero (τ : ι → ℝ) : linearCurve τ 0 = 0 :=
  linearCurve_zero τ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- `linearCurve τ` preserves addition
(compatibility alias for `UnitAddTorus.linearCurve_add`). -/
lemma linearFlow_add (τ : ι → ℝ) (s t : ℝ) :
    linearCurve τ (s + t) = linearCurve τ s + linearCurve τ t :=
  linearCurve_add τ s t

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- `linearCurve τ` preserves negation
(compatibility alias for `UnitAddTorus.linearCurve_neg`). -/
lemma linearFlow_neg (τ : ι → ℝ) (t : ℝ) : linearCurve τ (-t) = -linearCurve τ t :=
  linearCurve_neg τ t

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- `linearCurve τ` is continuous
(compatibility alias for `UnitAddTorus.continuous_linearCurve`). -/
theorem continuous_linearFlow (τ : ι → ℝ) : Continuous (linearCurve τ) :=
  continuous_linearCurve τ

/-- The continuous one-parameter subgroup `linearCurve τ` bundled as an additive homomorphism
`ℝ →+ UnitAddTorus ι`. -/
def linearFlowAddMonoidHom (τ : ι → ℝ) : ℝ →+ UnitAddTorus ι where
  toFun := linearCurve τ
  map_zero' := linearCurve_zero τ
  map_add' := linearCurve_add τ

/-- Evaluation of `UnitAddTorus.linearFlowAddMonoidHom`. -/
@[simp, grind =]
lemma linearFlowAddMonoidHom_apply (τ : ι → ℝ) (t : ℝ) :
    linearFlowAddMonoidHom τ t = linearCurve τ t := rfl

/-- The orbit closure `G = closure (range (linearCurve τ))` as a closed additive subgroup of
`UnitAddTorus ι`. -/
def linearFlowClosure (τ : ι → ℝ) : ClosedAddSubgroup (UnitAddTorus ι) where
  toAddSubgroup := (linearFlowAddMonoidHom τ).range.topologicalClosure
  isClosed' := AddSubgroup.isClosed_topologicalClosure _

/-- The underlying set of `linearFlowClosure τ` is `closure (range (linearCurve τ))`. -/
@[simp, grind =]
theorem coe_linearFlowClosure (τ : ι → ℝ) :
    (linearFlowClosure τ : Set (UnitAddTorus ι)) = closure (range (linearCurve τ)) := by
  change ((linearFlowAddMonoidHom τ).range.topologicalClosure : Set (UnitAddTorus ι)) = _
  rw [AddSubgroup.topologicalClosure_coe]
  rfl

/-- Every point `linearCurve τ t` belongs to `linearFlowClosure τ`. -/
lemma linearFlow_mem_linearFlowClosure (τ : ι → ℝ) (t : ℝ) :
    linearCurve τ t ∈ linearFlowClosure τ := by
  change linearCurve τ t ∈ (linearFlowClosure τ : Set (UnitAddTorus ι))
  rw [coe_linearFlowClosure]
  exact subset_closure ⟨t, rfl⟩

/-- The curve `linearCurve τ` valued directly in the orbit closure `linearFlowClosure τ`. -/
def linearFlowInClosure (τ : ι → ℝ) (t : ℝ) : linearFlowClosure τ :=
  ⟨linearCurve τ t, linearFlow_mem_linearFlowClosure τ t⟩

/-- Coercion of `linearFlowInClosure τ t` back to `UnitAddTorus ι`. -/
@[simp, grind =]
lemma coe_linearFlowInClosure (τ : ι → ℝ) (t : ℝ) :
    (linearFlowInClosure τ t : UnitAddTorus ι) = linearCurve τ t := rfl

/-- `linearFlowInClosure τ` is continuous. -/
@[fun_prop]
theorem continuous_linearFlowInClosure (τ : ι → ℝ) : Continuous (linearFlowInClosure τ) :=
  (continuous_linearCurve τ).subtype_mk _

/-- `linearFlowInClosure τ` has dense range in `linearFlowClosure τ`. -/
theorem denseRange_linearFlowInClosure (τ : ι → ℝ) :
    DenseRange (linearFlowInClosure τ) := by
  rw [denseRange_iff_closure_range]
  ext ⟨x, hx⟩
  simp only [mem_univ, iff_true]
  rw [mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hVo, rfl⟩ := hU
  have hxcl : x ∈ closure (range (linearCurve τ)) := by
    rwa [← coe_linearFlowClosure]
  obtain ⟨y, hyV, ⟨t, rfl⟩⟩ := mem_closure_iff.mp hxcl V hVo hxU
  exact ⟨linearFlowInClosure τ t, hyV, ⟨t, rfl⟩⟩

/-- The orbit closure `linearFlowClosure τ` is a connected space. -/
instance instConnectedSpaceLinearFlowClosure (τ : ι → ℝ) :
    ConnectedSpace (linearFlowClosure τ) := by
  rw [connectedSpace_iff_univ]
  have hr : IsConnected (range (linearFlowInClosure τ)) :=
    isConnected_range (continuous_linearFlowInClosure τ)
  have hcl : closure (range (linearFlowInClosure τ)) = univ :=
    (denseRange_linearFlowInClosure τ).closure_eq
  rw [← hcl]
  exact hr.closure

/-- The normalized volume-1 Haar probability measure `μ_G` on the compact additive group
`linearFlowClosure τ`. -/
noncomputable def linearFlowHaar [Fintype ι] (τ : ι → ℝ) : Measure (linearFlowClosure τ) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (linearFlowClosure τ))

/-- `linearFlowHaar τ` is a probability measure on `linearFlowClosure τ`. -/
instance instIsProbabilityMeasureLinearFlowHaar [Fintype ι] (τ : ι → ℝ) :
    IsProbabilityMeasure (linearFlowHaar τ) := by
  refine ⟨?_⟩
  rw [linearFlowHaar, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

/-- `linearFlowHaar τ` is an additive Haar measure on `linearFlowClosure τ`. -/
instance instIsAddHaarMeasureLinearFlowHaar [Fintype ι] (τ : ι → ℝ) :
    Measure.IsAddHaarMeasure (linearFlowHaar τ) :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `linearFlowHaar τ` is a regular Borel measure on `linearFlowClosure τ`. -/
instance instRegularLinearFlowHaar [Fintype ι] (τ : ι → ℝ) :
    (linearFlowHaar τ).Regular :=
  Measure.regular_addHaarMeasure

end LinearFlowDefs

section ContinuousEquidistribution

variable {ι : Type*} [Fintype ι]

/-- Evaluation of `mFourier k` along `linearCurve τ`:
`mFourier k (linearCurve τ t) = exp (2πi (∑ i, k i * τ i) t)`. -/
theorem mFourier_linearFlow (k : ι → ℤ) (τ : ι → ℝ) (t : ℝ) :
    mFourier k (linearCurve τ t) =
      Complex.exp (2 * π * Complex.I * ((∑ i, (k i : ℝ) * τ i : ℝ) : ℂ) * t) := by
  rw [linearCurve_def, mFourier_torusMk]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A character `mFourier k` is identically `1` on `linearFlowClosure τ` if and only if
`∑ i, (k i : ℝ) * τ i = 0`. -/
theorem mFourier_eq_one_on_linearFlowClosure_iff (k : ι → ℤ) (τ : ι → ℝ) :
    (∀ x : linearFlowClosure τ, mFourier k x = 1) ↔ ∑ i, (k i : ℝ) * τ i = 0 := by
  constructor
  · intro hall
    by_contra hne
    set c : ℝ := ∑ i, (k i : ℝ) * τ i
    have h1 : mFourier k (linearCurve τ (1 / (2 * c))) = 1 :=
      hall (linearFlowInClosure τ (1 / (2 * c)))
    rw [mFourier_linearFlow] at h1
    have harg : 2 * (π : ℂ) * Complex.I * (c : ℂ) * ((1 / (2 * c) : ℝ) : ℂ) = π * Complex.I := by
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      push_cast
      field_simp [hcC]
    rw [harg, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · intro hzero x
    have hconst : ∀ t : ℝ, mFourier k (linearFlowInClosure τ t) = 1 := fun t ↦ by
      simp [mFourier_linearFlow, hzero]
    have hcont : Continuous (fun y : linearFlowClosure τ ↦ mFourier k y) :=
      (mFourier k).continuous.comp continuous_subtype_val
    have heq := (denseRange_linearFlowInClosure τ).equalizer hcont continuous_const
      (funext hconst)
    exact congr_fun heq x

/-- **Character orthogonality on the orbit closure**: the Haar integral of `mFourier k` over
`linearFlowClosure τ` equals `1` if `∑ i, k i * τ i = 0` and `0` otherwise. -/
theorem integral_mFourier_linearFlowHaar (k : ι → ℤ) (τ : ι → ℝ) :
    (∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ)) =
      if ∑ i, (k i : ℝ) * τ i = 0 then 1 else 0 := by
  split_ifs with hzero
  · have h1 : ∀ x : linearFlowClosure τ, mFourier k x = 1 :=
      (mFourier_eq_one_on_linearFlowClosure_iff k τ).mpr hzero
    simp [h1]
  · have hnot : ¬ ∀ x : linearFlowClosure τ, mFourier k x = 1 := by
      rwa [mFourier_eq_one_on_linearFlowClosure_iff]
    push Not at hnot
    obtain ⟨g₀, hg₀⟩ := hnot
    have hshift :
        (∫ x : linearFlowClosure τ, mFourier k (g₀ + x : linearFlowClosure τ) ∂(linearFlowHaar τ)) =
          ∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ) :=
      MeasureTheory.integral_add_left_eq_self (fun x : linearFlowClosure τ ↦ mFourier k x) g₀
    have hmul :
        (∫ x : linearFlowClosure τ, mFourier k (g₀ + x : linearFlowClosure τ) ∂(linearFlowHaar τ)) =
          mFourier k g₀ * ∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ) := by
      have hadd : ∀ x : linearFlowClosure τ,
          mFourier k ((g₀ + x : linearFlowClosure τ) : UnitAddTorus ι) =
            mFourier k g₀ * mFourier k x := fun x ↦ mFourier_apply_add k g₀.1 x.1
      simp_rw [hadd, integral_const_mul]
    have hfix : (mFourier k g₀ - 1) *
        (∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ)) = 0 := by
      have heq : mFourier k g₀ * (∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ)) =
          ∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ) := hmul.symm.trans hshift
      linear_combination heq
    exact (mul_eq_zero.mp hfix).resolve_left (sub_ne_zero.mpr hg₀)

/-- One-sided time average of `mFourier k` along `linearCurve τ` converges to its Haar integral
over `linearFlowClosure τ`. -/
theorem tendsto_oneSided_mFourier_linearFlow (k : ι → ℤ) (τ : ι → ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, mFourier k (linearCurve τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ))) := by
  rw [integral_mFourier_linearFlowHaar]
  split_ifs with hzero
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [mFourier_linearFlow, hzero, hT.ne']
  · set c : ℝ := ∑ i, (k i : ℝ) * τ i
    have ha : (2 * (π : ℂ) * Complex.I * (c : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, hzero]
    have hnorm (x : ℝ) : ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * x)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    refine squeeze_zero_norm' ?_ (zero_mul (2 / ‖2 * (π : ℂ) * Complex.I * (c : ℂ)‖) ▸
      tendsto_inv_atTop_zero.mul_const _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp_rw [mFourier_linearFlow]
    rw [integral_exp_mul_complex ha, norm_smul, norm_div,
      Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    gcongr
    calc ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * T) -
            Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * (0 : ℝ))‖
        ≤ ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * T)‖ +
          ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * (0 : ℝ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, hnorm]; norm_num

/-- Two-sided time average of `mFourier k` along `linearCurve τ` converges to its Haar integral
over `linearFlowClosure τ`. -/
theorem tendsto_twoSided_mFourier_linearFlow (k : ι → ℤ) (τ : ι → ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, mFourier k (linearCurve τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, mFourier k x ∂(linearFlowHaar τ))) := by
  rw [integral_mFourier_linearFlowHaar]
  split_ifs with hzero
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [mFourier_linearFlow, hzero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, intervalIntegral.integral_const, mul_one, Complex.real_smul]
    push_cast
    have hsub : (T : ℂ) - -(T : ℂ) = 2 * (T : ℂ) := by ring
    rw [hsub]
    field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
  · set c : ℝ := ∑ i, (k i : ℝ) * τ i
    have ha : (2 * (π : ℂ) * Complex.I * (c : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, hzero]
    have hnorm (x : ℝ) : ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * x)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hlim : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * (2 / ‖2 * (π : ℂ) * Complex.I * (c : ℂ)‖))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
      simpa using h1.mul_const (2 / ‖2 * (π : ℂ) * Complex.I * (c : ℂ)‖)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp_rw [mFourier_linearFlow]
    rw [integral_exp_mul_complex ha, norm_smul, norm_div,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * T))]
    gcongr
    calc ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * T) -
            Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * ((-T : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * T)‖ +
          ‖Complex.exp (2 * (π : ℂ) * Complex.I * (c : ℂ) * ((-T : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm T, hnorm (-T)]; norm_num

/-- Restriction of the character `mFourier k` to `linearFlowClosure τ` as a continuous map. -/
noncomputable def mFourierOnClosure (τ : ι → ℝ) (k : ι → ℤ) : C(linearFlowClosure τ, ℂ) :=
  (mFourier k).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Definitional equality for `UnitAddTorus.mFourierOnClosure`. -/
lemma mFourierOnClosure_def (τ : ι → ℝ) (k : ι → ℤ) :
    mFourierOnClosure τ k = (mFourier k).comp ⟨Subtype.val, continuous_subtype_val⟩ := rfl

/-- Evaluation of `UnitAddTorus.mFourierOnClosure`. -/
@[simp, grind =]
lemma mFourierOnClosure_apply (τ : ι → ℝ) (k : ι → ℤ) (x : linearFlowClosure τ) :
    mFourierOnClosure τ k x = mFourier k x := rfl

/-- The star-subalgebra of `C(linearFlowClosure τ, ℂ)` generated by the restricted torus
characters `mFourierOnClosure τ k`. -/
private noncomputable def mFourierClosureSubalgebra (τ : ι → ℝ) :
    StarSubalgebra ℂ C(linearFlowClosure τ, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (mFourierOnClosure τ))
  star_mem' := by
    change Algebra.adjoin ℂ (range (mFourierOnClosure τ)) ≤
      star (Algebra.adjoin ℂ (range (mFourierOnClosure τ)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k, ?_⟩
    ext x
    simp [mFourierOnClosure, mFourier_neg]

private lemma mFourierClosureSubalgebra_coe (τ : ι → ℝ) :
    (mFourierClosureSubalgebra τ).toSubalgebra.toSubmodule =
      Submodule.span ℂ (range (mFourierOnClosure τ)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · ext z
    simp [mFourierOnClosure, mFourier_zero]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext z
    simp [mFourierOnClosure, mFourier_add]

private lemma mFourierClosureSubalgebra_separatesPoints (τ : ι → ℝ) :
    (mFourierClosureSubalgebra τ).SeparatesPoints := by
  classical
  intro x y hxy
  have hval : (x : UnitAddTorus ι) ≠ (y : UnitAddTorus ι) := fun h ↦ hxy (Subtype.ext h)
  rw [Ne, funext_iff, not_forall] at hval
  obtain ⟨i, hi⟩ := hval
  refine ⟨_, ⟨mFourierOnClosure τ (Pi.single i 1),
    Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only [mFourierOnClosure, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [mFourier_single, mFourier_single, fourier_one, fourier_one]
  intro heq
  exact hi (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))

/-- Stone–Weierstrass density: the linear span of restricted torus characters is uniformly dense
in `C(linearFlowClosure τ, ℂ)`. -/
theorem span_mFourier_linearFlowClosure_topologicalClosure_eq_top (τ : ι → ℝ) :
    (Submodule.span ℂ (range (mFourierOnClosure τ))).topologicalClosure = ⊤ := by
  rw [← mFourierClosureSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (mFourierClosureSubalgebra_separatesPoints τ))

private lemma integrable_continuousMap_linearFlowHaar (τ : ι → ℝ)
    (f : C(linearFlowClosure τ, ℂ)) : Integrable f (linearFlowHaar τ) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma tendsto_oneSided_span_linearFlow (τ : ι → ℝ) {g : C(linearFlowClosure τ, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourierOnClosure τ))) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, g (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, g x ∂(linearFlowHaar τ))) := by
  have hint (f : C(linearFlowClosure τ, ℂ)) (T : ℝ) :
      IntervalIntegrable (fun t ↦ f (linearFlowInClosure τ t)) volume 0 T :=
    (f.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable _ _
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact tendsto_oneSided_mFourier_linearFlow k τ
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    simp only [ContinuousMap.add_apply,
      intervalIntegral.integral_add (hint f₁ _) (hint f₂ _),
      integral_add (integrable_continuousMap_linearFlowHaar τ f₁)
        (integrable_continuousMap_linearFlowHaar τ f₂), smul_add]
    exact hf₁.add hf₂
  | smul c f _ hf =>
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, integral_smul]
    exact (hf.const_smul c).congr fun T ↦ smul_comm c T⁻¹ _

private lemma tendsto_twoSided_span_linearFlow (τ : ι → ℝ) {g : C(linearFlowClosure τ, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourierOnClosure τ))) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, g (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, g x ∂(linearFlowHaar τ))) := by
  have hint (f : C(linearFlowClosure τ, ℂ)) (T : ℝ) :
      IntervalIntegrable (fun t ↦ f (linearFlowInClosure τ t)) volume (-T) T :=
    (f.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable _ _
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact tendsto_twoSided_mFourier_linearFlow k τ
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    simp only [ContinuousMap.add_apply,
      intervalIntegral.integral_add (hint f₁ _) (hint f₂ _),
      integral_add (integrable_continuousMap_linearFlowHaar τ f₁)
        (integrable_continuousMap_linearFlowHaar τ f₂), smul_add]
    exact hf₁.add hf₂
  | smul c f _ hf =>
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, integral_smul]
    exact (hf.const_smul c).congr fun T ↦ smul_comm c (2 * T)⁻¹ _

/-- **Continuous Kronecker–Weyl theorem on the orbit closure (one-sided average)**: for any
`τ : ι → ℝ` and any `u : C(linearFlowClosure τ, ℂ)`, the one-sided time average
`T⁻¹ • ∫ t in 0..T, u (linearFlowInClosure τ t)` converges to `∫ x, u x ∂(linearFlowHaar τ)`. -/
theorem tendsto_oneSided_continuousMap_linearFlow (τ : ι → ℝ) (u : C(linearFlowClosure τ, ℂ)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  have hint (f : C(linearFlowClosure τ, ℂ)) (T : ℝ) :
      IntervalIntegrable (fun t ↦ f (linearFlowInClosure τ t)) volume 0 T :=
    (f.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable _ _
  have havg (f : C(linearFlowClosure τ, ℂ)) {T : ℝ} (hT : 0 < T) :
      ‖T⁻¹ • ∫ t in (0 : ℝ)..T, f (linearFlowInClosure τ t)‖ ≤ ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      fun t _ ↦ f.norm_coe_le_norm (linearFlowInClosure τ t)) (inv_nonneg.mpr hT.le)).trans_eq ?_
    rw [sub_zero, abs_of_pos hT]
    field_simp
  have hmean (f : C(linearFlowClosure τ, ℂ)) :
      ‖∫ x : linearFlowClosure τ, f x ∂(linearFlowHaar τ)‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := linearFlowHaar τ)
      (Eventually.of_forall f.norm_coe_le_norm)
  have hu : u ∈ closure (Submodule.span ℂ (range (mFourierOnClosure τ)) :
      Set C(linearFlowClosure τ, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,
      span_mFourier_linearFlowClosure_topologicalClosure_eq_top]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_oneSided_span_linearFlow τ hv) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := one_pos.trans_le (le_of_max_le_right hT)
  have h1 := havg (u - v) hTpos
  have h2 := hmean (u - v)
  have h3 := hT₀ T (le_of_max_le_left hT)
  rw [dist_eq_norm] at huv h3 ⊢
  have e1 : (T⁻¹ • ∫ t in (0 : ℝ)..T, (u - v) (linearFlowInClosure τ t)) =
      (T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t)) -
      (T⁻¹ • ∫ t in (0 : ℝ)..T, v (linearFlowInClosure τ t)) := by
    simp only [ContinuousMap.sub_apply, intervalIntegral.integral_sub (hint u T) (hint v T),
      smul_sub]
  have e2 : (∫ x : linearFlowClosure τ, (u - v) x ∂(linearFlowHaar τ)) =
      (∫ x, u x ∂(linearFlowHaar τ)) - ∫ x, v x ∂(linearFlowHaar τ) :=
    integral_sub (integrable_continuousMap_linearFlowHaar τ u)
      (integrable_continuousMap_linearFlowHaar τ v)
  calc ‖(T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t)) -
          ∫ x, u x ∂(linearFlowHaar τ)‖
      = ‖(T⁻¹ • ∫ t in (0 : ℝ)..T, (u - v) (linearFlowInClosure τ t)) +
          ((T⁻¹ • ∫ t in (0 : ℝ)..T, v (linearFlowInClosure τ t)) -
            ∫ x, v x ∂(linearFlowHaar τ)) -
          ∫ x, (u - v) x ∂(linearFlowHaar τ)‖ := by
        rw [e1, e2]; congr 1; abel
    _ ≤ ‖T⁻¹ • ∫ t in (0 : ℝ)..T, (u - v) (linearFlowInClosure τ t)‖ +
        ‖(T⁻¹ • ∫ t in (0 : ℝ)..T, v (linearFlowInClosure τ t)) -
          ∫ x, v x ∂(linearFlowHaar τ)‖ +
        ‖∫ x, (u - v) x ∂(linearFlowHaar τ)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- **Continuous Kronecker–Weyl theorem on the orbit closure (two-sided average)**: for any
`τ : ι → ℝ` and any `u : C(linearFlowClosure τ, ℂ)`, the two-sided time average
`(2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t)` converges to
`∫ x, u x ∂(linearFlowHaar τ)`. -/
theorem tendsto_twoSided_continuousMap_linearFlow (τ : ι → ℝ) (u : C(linearFlowClosure τ, ℂ)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  have hint (f : C(linearFlowClosure τ, ℂ)) (T : ℝ) :
      IntervalIntegrable (fun t ↦ f (linearFlowInClosure τ t)) volume (-T) T :=
    (f.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable _ _
  have havg (f : C(linearFlowClosure τ, ℂ)) {T : ℝ} (hT : 0 < T) :
      ‖(2 * T)⁻¹ • ∫ t in (-T)..T, f (linearFlowInClosure τ t)‖ ≤ ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * T))]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      fun t _ ↦ f.norm_coe_le_norm (linearFlowInClosure τ t))
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * T))).trans_eq ?_
    have hsub : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hsub]
    field_simp
  have hmean (f : C(linearFlowClosure τ, ℂ)) :
      ‖∫ x : linearFlowClosure τ, f x ∂(linearFlowHaar τ)‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := linearFlowHaar τ)
      (Eventually.of_forall f.norm_coe_le_norm)
  have hu : u ∈ closure (Submodule.span ℂ (range (mFourierOnClosure τ)) :
      Set C(linearFlowClosure τ, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,
      span_mFourier_linearFlowClosure_topologicalClosure_eq_top]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_twoSided_span_linearFlow τ hv) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := one_pos.trans_le (le_of_max_le_right hT)
  have h1 := havg (u - v) hTpos
  have h2 := hmean (u - v)
  have h3 := hT₀ T (le_of_max_le_left hT)
  rw [dist_eq_norm] at huv h3 ⊢
  have e1 : ((2 * T)⁻¹ • ∫ t in (-T)..T, (u - v) (linearFlowInClosure τ t)) =
      ((2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t)) -
      ((2 * T)⁻¹ • ∫ t in (-T)..T, v (linearFlowInClosure τ t)) := by
    simp only [ContinuousMap.sub_apply, intervalIntegral.integral_sub (hint u T) (hint v T),
      smul_sub]
  have e2 : (∫ x : linearFlowClosure τ, (u - v) x ∂(linearFlowHaar τ)) =
      (∫ x, u x ∂(linearFlowHaar τ)) - ∫ x, v x ∂(linearFlowHaar τ) :=
    integral_sub (integrable_continuousMap_linearFlowHaar τ u)
      (integrable_continuousMap_linearFlowHaar τ v)
  calc ‖((2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t)) -
          ∫ x, u x ∂(linearFlowHaar τ)‖
      = ‖((2 * T)⁻¹ • ∫ t in (-T)..T, (u - v) (linearFlowInClosure τ t)) +
          (((2 * T)⁻¹ • ∫ t in (-T)..T, v (linearFlowInClosure τ t)) -
            ∫ x, v x ∂(linearFlowHaar τ)) -
          ∫ x, (u - v) x ∂(linearFlowHaar τ)‖ := by
        rw [e1, e2]; congr 1; abel
    _ ≤ ‖(2 * T)⁻¹ • ∫ t in (-T)..T, (u - v) (linearFlowInClosure τ t)‖ +
        ‖((2 * T)⁻¹ • ∫ t in (-T)..T, v (linearFlowInClosure τ t)) -
          ∫ x, v x ∂(linearFlowHaar τ)‖ +
        ‖∫ x, (u - v) x ∂(linearFlowHaar τ)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- Real-valued one-sided continuous Kronecker–Weyl equidistribution on `linearFlowClosure τ`. -/
theorem tendsto_oneSided_continuousMap_real_linearFlow (τ : ι → ℝ) (u : C(linearFlowClosure τ, ℝ)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  let uc : C(linearFlowClosure τ, ℂ) :=
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hlim := tendsto_oneSided_continuousMap_linearFlow τ uc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hgoal : (∫ x : linearFlowClosure τ, uc x ∂(linearFlowHaar τ)).re =
      ∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ) := by
    have hcomp : ∫ x : linearFlowClosure τ, Complex.reCLM (uc x) ∂(linearFlowHaar τ) =
        Complex.reCLM (∫ x : linearFlowClosure τ, uc x ∂(linearFlowHaar τ)) :=
      Complex.reCLM.integral_comp_comm (integrable_continuousMap_linearFlowHaar τ uc)
    simpa [uc] using hcomp.symm
  rw [hgoal] at hre
  refine hre.congr fun T ↦ ?_
  change (T⁻¹ • ∫ t in (0 : ℝ)..T, (u (linearFlowInClosure τ t) : ℂ)).re = _
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real-valued two-sided continuous Kronecker–Weyl equidistribution on `linearFlowClosure τ`. -/
theorem tendsto_twoSided_continuousMap_real_linearFlow (τ : ι → ℝ) (u : C(linearFlowClosure τ, ℝ)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  let uc : C(linearFlowClosure τ, ℂ) :=
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hlim := tendsto_twoSided_continuousMap_linearFlow τ uc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hgoal : (∫ x : linearFlowClosure τ, uc x ∂(linearFlowHaar τ)).re =
      ∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ) := by
    have hcomp : ∫ x : linearFlowClosure τ, Complex.reCLM (uc x) ∂(linearFlowHaar τ) =
        Complex.reCLM (∫ x : linearFlowClosure τ, uc x ∂(linearFlowHaar τ)) :=
      Complex.reCLM.integral_comp_comm (integrable_continuousMap_linearFlowHaar τ uc)
    simpa [uc] using hcomp.symm
  rw [hgoal] at hre
  refine hre.congr fun T ↦ ?_
  change ((2 * T)⁻¹ • ∫ t in (-T)..T, (u (linearFlowInClosure τ t) : ℂ)).re = _
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Ambient `C(UnitAddTorus ι, ℂ)` form of one-sided continuous Kronecker–Weyl equidistribution. -/
theorem tendsto_oneSided_continuousMap_ambient_linearFlow (τ : ι → ℝ) (u : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) :=
  tendsto_oneSided_continuousMap_linearFlow τ (u.comp ⟨Subtype.val, continuous_subtype_val⟩)

/-- Ambient `C(UnitAddTorus ι, ℂ)` form of two-sided continuous Kronecker–Weyl equidistribution. -/
theorem tendsto_twoSided_continuousMap_ambient_linearFlow (τ : ι → ℝ) (u : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) :=
  tendsto_twoSided_continuousMap_linearFlow τ (u.comp ⟨Subtype.val, continuous_subtype_val⟩)

/-- **Poisson summation / annihilator sum formula for trigonometric polynomials**: for any finite
linear combination `u(ξ) = ∑ b ∈ s, c b * mFourier b ξ`, its Haar integral over the orbit closure
`G = linearFlowClosure τ` equals the sum of coefficients over the annihilator
`G⊥ = {b ∈ ℤ^ι | ∑ i, b i * τ i = 0}`. -/
theorem integral_finsetSum_mFourier_linearFlowHaar (τ : ι → ℝ)
    (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) :
    (∫ x : linearFlowClosure τ, (∑ b ∈ s, c b * mFourier b x) ∂(linearFlowHaar τ)) =
      ∑ b ∈ s, if ∑ i, (b i : ℝ) * τ i = 0 then c b else 0 := by
  classical
  have hint : ∀ b ∈ s, Integrable (fun x : linearFlowClosure τ ↦ c b * mFourier b x)
      (linearFlowHaar τ) := fun b _ ↦ by
    have hcont : Continuous (fun x : linearFlowClosure τ ↦ c b * mFourier b x) :=
      continuous_const.mul ((mFourier b).continuous.comp continuous_subtype_val)
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, integral_mFourier_linearFlowHaar]
  split_ifs <;> simp

end ContinuousEquidistribution

section DiscreteEquidistribution

variable {ι : Type*}

/-- The discrete orbit closure `closure {n • torusMk τ | n : ℤ}` as a closed additive subgroup of
`UnitAddTorus ι`. -/
def discreteOrbitClosure (τ : ι → ℝ) : ClosedAddSubgroup (UnitAddTorus ι) where
  toAddSubgroup := (AddSubgroup.zmultiples (torusMk τ)).topologicalClosure
  isClosed' := AddSubgroup.isClosed_topologicalClosure _

/-- The underlying set of `discreteOrbitClosure τ` is
`closure (range (fun n : ℤ ↦ n • torusMk τ))`. -/
@[simp, grind =]
theorem coe_discreteOrbitClosure (τ : ι → ℝ) :
    (discreteOrbitClosure τ : Set (UnitAddTorus ι)) =
      closure (range fun n : ℤ ↦ n • torusMk τ) := by
  change ((AddSubgroup.zmultiples (torusMk τ)).topologicalClosure : Set (UnitAddTorus ι)) = _
  rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]

/-- The point `torusMk τ` belongs to `discreteOrbitClosure τ`. -/
lemma torusMk_mem_discreteOrbitClosure (τ : ι → ℝ) :
    torusMk τ ∈ discreteOrbitClosure τ := by
  change torusMk τ ∈ (discreteOrbitClosure τ : Set (UnitAddTorus ι))
  rw [coe_discreteOrbitClosure]
  exact subset_closure ⟨1, one_zsmul _⟩

/-- The generator `⟨torusMk τ, _⟩` inside `discreteOrbitClosure τ`. -/
def discreteOrbitGen (τ : ι → ℝ) : discreteOrbitClosure τ :=
  ⟨torusMk τ, torusMk_mem_discreteOrbitClosure τ⟩

/-- Coercion of `discreteOrbitGen τ` to `UnitAddTorus ι`. -/
@[simp, grind =]
lemma coe_discreteOrbitGen (τ : ι → ℝ) :
    (discreteOrbitGen τ : UnitAddTorus ι) = torusMk τ := rfl

/-- The `ℤ`-multiples of `discreteOrbitGen τ` are dense in `discreteOrbitClosure τ`. -/
theorem denseRange_zsmul_discreteOrbitGen (τ : ι → ℝ) :
    DenseRange (fun n : ℤ ↦ n • discreteOrbitGen τ) := by
  rw [denseRange_iff_closure_range]
  ext ⟨x, hx⟩
  simp only [mem_univ, iff_true]
  rw [mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hVo, rfl⟩ := hU
  have hxcl : x ∈ closure (range fun n : ℤ ↦ n • torusMk τ) := by
    rwa [← coe_discreteOrbitClosure]
  obtain ⟨y, hyV, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hxcl V hVo hxU
  exact ⟨n • discreteOrbitGen τ, hyV, ⟨n, rfl⟩⟩

/-- The normalized volume-1 Haar probability measure on `discreteOrbitClosure τ`. -/
noncomputable def discreteOrbitHaar [Fintype ι] (τ : ι → ℝ) : Measure (discreteOrbitClosure τ) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (discreteOrbitClosure τ))

/-- `discreteOrbitHaar τ` is a probability measure on `discreteOrbitClosure τ`. -/
instance instIsProbabilityMeasureDiscreteOrbitHaar [Fintype ι] (τ : ι → ℝ) :
    IsProbabilityMeasure (discreteOrbitHaar τ) := by
  refine ⟨?_⟩
  rw [discreteOrbitHaar, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

/-- `discreteOrbitHaar τ` is an additive Haar measure on `discreteOrbitClosure τ`. -/
instance instIsAddHaarMeasureDiscreteOrbitHaar [Fintype ι] (τ : ι → ℝ) :
    Measure.IsAddHaarMeasure (discreteOrbitHaar τ) :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `discreteOrbitHaar τ` is a regular Borel measure on `discreteOrbitClosure τ`. -/
instance instRegularDiscreteOrbitHaar [Fintype ι] (τ : ι → ℝ) :
    (discreteOrbitHaar τ).Regular :=
  Measure.regular_addHaarMeasure

variable [Fintype ι]

/-- `mFourier k` is identically `1` on `discreteOrbitClosure τ` iff `mFourier k (torusMk τ) = 1`. -/
theorem mFourier_eq_one_on_discreteOrbitClosure_iff (k : ι → ℤ) (τ : ι → ℝ) :
    (∀ x : discreteOrbitClosure τ, mFourier k x = 1) ↔ mFourier k (torusMk τ) = 1 := by
  constructor
  · intro hall
    exact hall (discreteOrbitGen τ)
  · intro h1 x
    have hneg1 : mFourier k (-torusMk τ) = 1 := by
      have hmul : mFourier k (torusMk τ) * mFourier k (-torusMk τ) = 1 := by
        rw [← mFourier_apply_add, add_neg_cancel]
        simp [mFourier]
      simpa [h1] using hmul
    have hz : ∀ n : ℤ, mFourier k (n • torusMk τ) = 1 := by
      intro n
      induction n using Int.induction_on with
      | zero => simp [mFourier]
      | succ m ih =>
        rw [add_zsmul, one_zsmul, mFourier_apply_add, ih, h1, mul_one]
      | pred m ih =>
        have hstep : ((-(m : ℤ) - 1) • torusMk τ) = (-(m : ℤ)) • torusMk τ + (-torusMk τ) := by
          rw [sub_zsmul, one_zsmul]
        rw [hstep, mFourier_apply_add, ih, hneg1, mul_one]
    have hz' : ∀ n : ℤ, mFourier k (n • discreteOrbitGen τ : discreteOrbitClosure τ) = 1 :=
      fun n ↦ hz n
    have hcont : Continuous (fun y : discreteOrbitClosure τ ↦ mFourier k y) :=
      (mFourier k).continuous.comp continuous_subtype_val
    have heq := (denseRange_zsmul_discreteOrbitGen τ).equalizer hcont continuous_const (funext hz')
    exact congr_fun heq x

/-- Character orthogonality on `discreteOrbitClosure τ`. -/
theorem integral_mFourier_discreteOrbitHaar (k : ι → ℤ) (τ : ι → ℝ) :
    (∫ x : discreteOrbitClosure τ, mFourier k x ∂(discreteOrbitHaar τ)) =
      if mFourier k (torusMk τ) = 1 then 1 else 0 := by
  split_ifs with h1
  · have hall : ∀ x : discreteOrbitClosure τ, mFourier k x = 1 :=
      (mFourier_eq_one_on_discreteOrbitClosure_iff k τ).mpr h1
    simp [hall]
  · have hshift :
        (∫ x : discreteOrbitClosure τ,
          mFourier k (discreteOrbitGen τ + x : discreteOrbitClosure τ) ∂(discreteOrbitHaar τ)) =
          ∫ x : discreteOrbitClosure τ, mFourier k x ∂(discreteOrbitHaar τ) :=
      MeasureTheory.integral_add_left_eq_self (fun x : discreteOrbitClosure τ ↦ mFourier k x)
        (discreteOrbitGen τ)
    have hmul :
        (∫ x : discreteOrbitClosure τ,
          mFourier k (discreteOrbitGen τ + x : discreteOrbitClosure τ) ∂(discreteOrbitHaar τ)) =
          mFourier k (torusMk τ) *
            ∫ x : discreteOrbitClosure τ, mFourier k x ∂(discreteOrbitHaar τ) := by
      have hadd : ∀ x : discreteOrbitClosure τ,
          mFourier k ((discreteOrbitGen τ + x : discreteOrbitClosure τ) : UnitAddTorus ι) =
            mFourier k (torusMk τ) * mFourier k x := fun x ↦ mFourier_apply_add k (torusMk τ) x.1
      simp_rw [hadd, integral_const_mul]
    have hfix : (mFourier k (torusMk τ) - 1) *
        (∫ x : discreteOrbitClosure τ, mFourier k x ∂(discreteOrbitHaar τ)) = 0 := by
      have heq := hmul.symm.trans hshift
      linear_combination heq
    exact (mul_eq_zero.mp hfix).resolve_left (sub_ne_zero.mpr h1)

/-- Discrete Cesàro average of `mFourier k` along `n ↦ n • discreteOrbitGen τ` converges to its
Haar integral over `discreteOrbitClosure τ`. -/
theorem tendsto_cesaro_mFourier_discreteOrbit (k : ι → ℤ) (τ : ι → ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        mFourier k (n • discreteOrbitGen τ : discreteOrbitClosure τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, mFourier k x ∂(discreteOrbitHaar τ))) := by
  rw [integral_mFourier_discreteOrbitHaar]
  split_ifs with h1
  · have hall : ∀ n : ℕ, mFourier k (n • discreteOrbitGen τ : discreteOrbitClosure τ) = 1 := by
      intro n
      have hcoe : ((n • discreteOrbitGen τ : discreteOrbitClosure τ) : UnitAddTorus ι) =
          n • torusMk τ := rfl
      rw [hcoe, mFourier_nsmul, h1, one_pow]
    simp_rw [hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm
  · set z : ℂ := mFourier k (torusMk τ)
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
    have hbound : ∀ N : ℕ,
        ‖∑ n ∈ Finset.range N, mFourier k (n • discreteOrbitGen τ : discreteOrbitClosure τ)‖ ≤
          2 / ‖1 - z‖ := by
      intro N
      have hterm : ∀ n : ℕ,
          mFourier k (n • discreteOrbitGen τ : discreteOrbitClosure τ) = z ^ n := by
        intro n
        have hcoe : ((n • discreteOrbitGen τ : discreteOrbitClosure τ) : UnitAddTorus ι) =
            n • torusMk τ := rfl
        rw [hcoe, mFourier_nsmul]
      simp_rw [hterm]
      have hgeom : (z - 1) * ∑ n ∈ Finset.range N, z ^ n = z ^ N - 1 := by
        simpa [mul_comm] using geom_sum_mul z N
      rw [le_div_iff₀ hpos, mul_comm, norm_sub_rev 1 z, ← norm_mul, hgeom]
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          have hz1 : ‖z‖ = 1 := by
            rw [show z = mFourier k (torusMk τ) from rfl, mFourier_torusMk, Complex.norm_exp]
            simp
          rw [norm_pow, hz1, one_pow, norm_one]
          norm_num
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖1 - z‖)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖1 - z‖)
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hlim
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hbound N) (by positivity)

private noncomputable def mFourierOnDiscreteClosure (τ : ι → ℝ) (k : ι → ℤ) :
    C(discreteOrbitClosure τ, ℂ) :=
  (mFourier k).comp ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def mFourierDiscreteSubalgebra (τ : ι → ℝ) :
    StarSubalgebra ℂ C(discreteOrbitClosure τ, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (mFourierOnDiscreteClosure τ))
  star_mem' := by
    change Algebra.adjoin ℂ (range (mFourierOnDiscreteClosure τ)) ≤
      star (Algebra.adjoin ℂ (range (mFourierOnDiscreteClosure τ)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k, ?_⟩
    ext x
    simp [mFourierOnDiscreteClosure, mFourier_neg]

private lemma mFourierDiscreteSubalgebra_coe (τ : ι → ℝ) :
    (mFourierDiscreteSubalgebra τ).toSubalgebra.toSubmodule =
      Submodule.span ℂ (range (mFourierOnDiscreteClosure τ)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · ext z; simp [mFourierOnDiscreteClosure, mFourier_zero]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext z; simp [mFourierOnDiscreteClosure, mFourier_add]

private lemma mFourierDiscreteSubalgebra_separatesPoints (τ : ι → ℝ) :
    (mFourierDiscreteSubalgebra τ).SeparatesPoints := by
  classical
  intro x y hxy
  have hval : (x : UnitAddTorus ι) ≠ (y : UnitAddTorus ι) := fun h ↦ hxy (Subtype.ext h)
  rw [Ne, funext_iff, not_forall] at hval
  obtain ⟨i, hi⟩ := hval
  refine ⟨_, ⟨mFourierOnDiscreteClosure τ (Pi.single i 1),
    Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only [mFourierOnDiscreteClosure, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [mFourier_single, mFourier_single, fourier_one, fourier_one]
  intro heq
  exact hi (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))

private lemma span_mFourier_discreteOrbitClosure_topologicalClosure_eq_top (τ : ι → ℝ) :
    (Submodule.span ℂ (range (mFourierOnDiscreteClosure τ))).topologicalClosure = ⊤ := by
  rw [← mFourierDiscreteSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (mFourierDiscreteSubalgebra_separatesPoints τ))

private lemma integrable_continuousMap_discreteOrbitHaar (τ : ι → ℝ)
    (f : C(discreteOrbitClosure τ, ℂ)) : Integrable f (discreteOrbitHaar τ) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma tendsto_cesaro_span_discreteOrbit (τ : ι → ℝ) {g : C(discreteOrbitClosure τ, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourierOnDiscreteClosure τ))) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • discreteOrbitGen τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, g x ∂(discreteOrbitHaar τ))) := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact tendsto_cesaro_mFourier_discreteOrbit k τ
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add,
      integral_add (integrable_continuousMap_discreteOrbitHaar τ f₁)
        (integrable_continuousMap_discreteOrbitHaar τ f₂)]
    exact hf₁.add hf₂
  | smul c f _ hf =>
    have h_int : (∫ x : discreteOrbitClosure τ, (c • f) x ∂(discreteOrbitHaar τ)) =
        c * ∫ x, f x ∂(discreteOrbitHaar τ) := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        integral_const_mul c (fun x : discreteOrbitClosure τ ↦ f x)
    rw [h_int]
    refine (hf.const_mul c).congr fun N ↦ ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- **Discrete Kronecker–Weyl theorem on the orbit closure**: for any `τ : ι → ℝ` (allowing
arbitrary rational relations among coordinates) and any `u : C(discreteOrbitClosure τ, ℂ)`, the
Cesàro averages `N⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ)` converge to
`∫ x, u x ∂(discreteOrbitHaar τ)`. -/
theorem tendsto_cesaro_continuousMap_discreteOrbit (τ : ι → ℝ)
    (u : C(discreteOrbitClosure τ, ℂ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, u x ∂(discreteOrbitHaar τ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu : u ∈ closure (Submodule.span ℂ (range (mFourierOnDiscreteClosure τ)) :
      Set C(discreteOrbitClosure τ, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,
      span_mFourier_discreteOrbitClosure_topologicalClosure_eq_top]
    trivial
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by positivity)
  rw [dist_eq_norm] at huv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_cesaro_span_discreteOrbit τ hv) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_of_max_le_right hN))
  have hvN : ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, v (n • discreteOrbitGen τ)) -
      ∫ x, v x ∂(discreteOrbitHaar τ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N (le_of_max_le_left hN)
  have h1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (u - v) (n • discreteOrbitGen τ)‖ ≤ ‖u - v‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ n ∈ Finset.range N, (u - v) (n • discreteOrbitGen τ)‖ ≤ (N : ℝ) * ‖u - v‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ (u - v).norm_coe_le_norm _).trans_eq
        (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  have h2 : ‖∫ x : discreteOrbitClosure τ, (u - v) x ∂(discreteOrbitHaar τ)‖ ≤ ‖u - v‖ := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := discreteOrbitHaar τ)
        (C := ‖u - v‖) (Eventually.of_forall fun x ↦ (u - v).norm_coe_le_norm x)
  have e1 : (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (u - v) (n • discreteOrbitGen τ) =
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ)) -
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, v (n • discreteOrbitGen τ)) := by
    simp only [ContinuousMap.sub_apply, Finset.sum_sub_distrib, mul_sub]
  have e2 : (∫ x : discreteOrbitClosure τ, (u - v) x ∂(discreteOrbitHaar τ)) =
      (∫ x, u x ∂(discreteOrbitHaar τ)) - ∫ x, v x ∂(discreteOrbitHaar τ) :=
    integral_sub (integrable_continuousMap_discreteOrbitHaar τ u)
      (integrable_continuousMap_discreteOrbitHaar τ v)
  rw [dist_eq_norm]
  calc ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ)) -
          ∫ x, u x ∂(discreteOrbitHaar τ)‖
      = ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (u - v) (n • discreteOrbitGen τ)) +
          ((N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, v (n • discreteOrbitGen τ)) -
            ∫ x, v x ∂(discreteOrbitHaar τ)) -
          ∫ x, (u - v) x ∂(discreteOrbitHaar τ)‖ := by rw [e1, e2]; congr 1; abel
    _ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (u - v) (n • discreteOrbitGen τ)‖ +
        ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, v (n • discreteOrbitGen τ)) -
          ∫ x, v x ∂(discreteOrbitHaar τ)‖ +
        ‖∫ x, (u - v) x ∂(discreteOrbitHaar τ)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- Real-valued discrete Kronecker–Weyl equidistribution on `discreteOrbitClosure τ`. -/
theorem tendsto_cesaro_continuousMap_real_discreteOrbit (τ : ι → ℝ)
    (u : C(discreteOrbitClosure τ, ℝ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, u x ∂(discreteOrbitHaar τ))) := by
  let uc : C(discreteOrbitClosure τ, ℂ) :=
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hlim := tendsto_cesaro_continuousMap_discreteOrbit τ uc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hgoal : (∫ x : discreteOrbitClosure τ, uc x ∂(discreteOrbitHaar τ)).re =
      ∫ x : discreteOrbitClosure τ, u x ∂(discreteOrbitHaar τ) := by
    have hcomp : ∫ x : discreteOrbitClosure τ, Complex.reCLM (uc x) ∂(discreteOrbitHaar τ) =
        Complex.reCLM (∫ x : discreteOrbitClosure τ, uc x ∂(discreteOrbitHaar τ)) :=
      Complex.reCLM.integral_comp_comm (integrable_continuousMap_discreteOrbitHaar τ uc)
    simpa [uc] using hcomp.symm
  rw [hgoal] at hre
  refine hre.congr fun N ↦ ?_
  change ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (u (n • discreteOrbitGen τ) : ℂ)).re = _
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end DiscreteEquidistribution

end UnitAddTorus
