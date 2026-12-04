module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Group Scalar Convolution, Superlevel Splitting, and Tail Thresholds

Measure-theoretic group scalar convolution, superlevel-set splitting estimates, and tail-integral
thresholds for nonnegative integrable kernels on measurable additive groups.

On an additive group `X` equipped with a left- and negation-invariant measure `μ`,
`MeasureTheory.scalarConv` defines `(ψ * f)(x) = ∫ y, ψ y * f (x - y) ∂μ`, bridged to
`MeasureTheory.convolution` with `ContinuousLinearMap.lsmul ℝ ℝ`. Splitting an integrable
nonnegative kernel `ψ` across `MeasureTheory.superlevelSet ψ k = {y | k ≤ ψ y}` yields the
fundamental estimate
`scalarConv μ ψ ρ x ≤ lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + M * k`
and characterizes the critical cut height `MeasureTheory.superlevelThreshold μ ψ C₀` under
standard Lean axioms.

## Main declarations

* `MeasureTheory.scalarConv`, `MeasureTheory.scalarConv_def`, `MeasureTheory.scalarConv_apply`,
  `MeasureTheory.scalarConv_zero_left`, `MeasureTheory.scalarConv_zero_right`,
  `MeasureTheory.scalarConv_eq_convolution`, `MeasureTheory.scalarConv_nonneg_of_nonneg_right`
* `MeasureTheory.superlevelSet`, `MeasureTheory.superlevelSet_def`,
  `MeasureTheory.mem_superlevelSet_iff`, `MeasureTheory.superlevelSet_antitone`,
  `MeasureTheory.superlevelSet_eq_univ_of_nonneg`, `MeasureTheory.nullMeasurableSet_superlevelSet`,
  `MeasureTheory.Integrable.nullMeasurableSet_superlevelSet`,
  `MeasureTheory.superlevelSet_ae_eq_univ_of_nonneg`,
  `MeasureTheory.measure_superlevelSet_eq_zero_of_gt_lpNorm_top`,
  `MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg`
* `MeasureTheory.integrable_scalarConv_integrand_of_memLp_top`,
  `MeasureTheory.scalarConv_nonneg`,
  `MeasureTheory.abs_scalarConv_le_lpNorm_one_mul_lpNorm_top`,
  `MeasureTheory.abs_scalarConv_le_lpNorm_top_mul_lpNorm_one`,
  `MeasureTheory.scalarConv_le_superlevel_split`,
  `MeasureTheory.scalarConv_le_superlevel_split_eq`,
  `MeasureTheory.integral_scalarConv`
* `MeasureTheory.antitone_setIntegral_superlevelSet`,
  `MeasureTheory.antitoneOn_setIntegral_superlevelSet_Ici`,
  `MeasureTheory.tendsto_setIntegral_superlevelSet_atTop`,
  `MeasureTheory.exists_setIntegral_superlevelSet_lt`,
  `MeasureTheory.tendsto_setIntegral_superlevelSet_nhdsLT`,
  `MeasureTheory.superlevelThreshold`, `MeasureTheory.superlevelThreshold_def`,
  `MeasureTheory.superlevelThreshold_nonneg`, `MeasureTheory.superlevelThreshold_eq_zero_of_lt`,
  `MeasureTheory.mem_admissible_iff_gt_superlevelThreshold`,
  `MeasureTheory.superlevelThreshold_eq_sSup_ge`,
  `MeasureTheory.setIntegral_superlevelSet_lt_iff_nonneg_and_lt`
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BasicDefs

variable {X : Type*}

/-- Scalar convolution `(ψ * f)(x) = ∫ y, ψ y * f (x - y) ∂μ` of two real-valued functions on a
measurable type equipped with subtraction. -/
noncomputable def scalarConv [Sub X] [MeasurableSpace X] (μ : Measure X) (ψ f : X → ℝ)
    (x : X) : ℝ :=
  ∫ y, ψ y * f (x - y) ∂μ

theorem scalarConv_def [Sub X] [MeasurableSpace X] (μ : Measure X) (ψ f : X → ℝ) :
    scalarConv μ ψ f = fun x ↦ ∫ y, ψ y * f (x - y) ∂μ := by rfl

@[simp, grind =]
theorem scalarConv_apply [Sub X] [MeasurableSpace X] (μ : Measure X) (ψ f : X → ℝ) (x : X) :
    scalarConv μ ψ f x = ∫ y, ψ y * f (x - y) ∂μ := by rfl

/-- Scalar convolution with the zero kernel on the left vanishes identically. -/
theorem scalarConv_zero_left [Sub X] [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    scalarConv μ 0 f = 0 := by ext x; simp

/-- Scalar convolution against the zero function on the right vanishes identically. -/
theorem scalarConv_zero_right [Sub X] [MeasurableSpace X] (μ : Measure X) (ψ : X → ℝ) :
    scalarConv μ ψ 0 = 0 := by ext x; simp

/-- `scalarConv μ ψ f` coincides with `MeasureTheory.convolution` with respect to real scalar
multiplication `ContinuousLinearMap.lsmul ℝ ℝ`. -/
theorem scalarConv_eq_convolution [Sub X] [MeasurableSpace X] (μ : Measure X) (ψ f : X → ℝ) :
    scalarConv μ ψ f = MeasureTheory.convolution ψ f (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
  ext x; simp [MeasureTheory.convolution_lsmul]

/-- Pointwise nonnegativity of `scalarConv μ ψ f x` when `ψ` is `μ`-almost everywhere nonnegative
and `f` is everywhere nonnegative. -/
theorem scalarConv_nonneg_of_nonneg_right [Sub X] [MeasurableSpace X] {μ : Measure X}
    {ψ f : X → ℝ} (hψ : 0 ≤ᵐ[μ] ψ) (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ scalarConv μ ψ f x :=
  integral_nonneg_of_ae (hψ.mono fun y hy ↦ mul_nonneg hy (hf (x - y)))

/-- The closed superlevel set `{x : X | k ≤ ψ x}` of a real-valued function `ψ` at height `k`. -/
def superlevelSet (ψ : X → ℝ) (k : ℝ) : Set X := {x : X | k ≤ ψ x}

theorem superlevelSet_def (ψ : X → ℝ) (k : ℝ) : superlevelSet ψ k = {x : X | k ≤ ψ x} := by rfl

@[simp, grind =]
theorem mem_superlevelSet_iff {ψ : X → ℝ} {k : ℝ} {x : X} :
    x ∈ superlevelSet ψ k ↔ k ≤ ψ x := Iff.rfl

/-- Inclusion monotonicity of superlevel sets: if `k₁ ≤ k₂`, then
`superlevelSet ψ k₂ ⊆ superlevelSet ψ k₁`. -/
theorem superlevelSet_antitone {ψ : X → ℝ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    superlevelSet ψ k₂ ⊆ superlevelSet ψ k₁ := fun _ hx ↦ hk.trans hx

/-- For a pointwise nonnegative function `ψ`, `superlevelSet ψ k = univ` whenever `k ≤ 0`. -/
theorem superlevelSet_eq_univ_of_nonneg {ψ : X → ℝ} {k : ℝ} (hψ : ∀ x, 0 ≤ ψ x) (hk : k ≤ 0) :
    superlevelSet ψ k = Set.univ := eq_univ_of_forall fun x ↦ hk.trans (hψ x)

end BasicDefs

section SuperlevelMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : X → ℝ}

/-- Every superlevel set of a `μ`-a.e. measurable real-valued function is `μ`-null measurable. -/
theorem nullMeasurableSet_superlevelSet (hψ : AEMeasurable ψ μ) (k : ℝ) :
    NullMeasurableSet (superlevelSet ψ k) μ := hψ.nullMeasurable measurableSet_Ici

/-- Every superlevel set of a `μ`-integrable real-valued function is `μ`-null measurable. -/
theorem Integrable.nullMeasurableSet_superlevelSet (hψ : Integrable ψ μ) (k : ℝ) :
    NullMeasurableSet (superlevelSet ψ k) μ :=
  MeasureTheory.nullMeasurableSet_superlevelSet hψ.aemeasurable k

/-- For a `μ`-almost everywhere nonnegative function `ψ`, `superlevelSet ψ k =ᵐ[μ] univ` whenever
`k ≤ 0`. -/
theorem superlevelSet_ae_eq_univ_of_nonneg {k : ℝ} (hψ : 0 ≤ᵐ[μ] ψ) (hk : k ≤ 0) :
    superlevelSet ψ k =ᵐ[μ] (Set.univ : Set X) :=
  ae_eq_univ.mpr (hψ.mono fun _ hx ↦ hk.trans hx)

/-- If `ψ ∈ L^∞(μ)` and `lpNorm ψ ∞ μ < k`, then `superlevelSet ψ k` has `μ`-measure zero. -/
theorem measure_superlevelSet_eq_zero_of_gt_lpNorm_top {k : ℝ} (hψ : MemLp ψ ∞ μ)
    (hk : lpNorm ψ ∞ μ < k) : μ (superlevelSet ψ k) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_le_lpNorm_exponent_top hψ] with x hx hkx
  exact not_lt_of_ge ((hkx.trans (le_abs_self _)).trans hx) hk

/-- For a `μ`-almost everywhere nonnegative integrable function `ψ`, `lpNorm ψ 1 μ = ∫ x, ψ x ∂μ`.
-/
theorem lpNorm_one_eq_integral_of_ae_nonneg (hψ_int : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) :
    lpNorm ψ 1 μ = ∫ x, ψ x ∂μ := by
  rw [lpNorm_one_eq_integral_norm hψ_int.aestronglyMeasurable]
  refine integral_congr_ae (hψ_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg hx]

end SuperlevelMeasure

section GroupBounds

variable {X : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableAdd X] [MeasurableNeg X]
  {μ : Measure X} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- If `ψ ∈ L¹(μ)` and `f ∈ L^∞(μ)` on a group with a left- and negation-invariant measure `μ`,
then for every `x : X` the convolution integrand `y ↦ ψ y * f (x - y)` is `μ`-integrable. -/
theorem integrable_scalarConv_integrand_of_memLp_top {ψ f : X → ℝ} (hψ : Integrable ψ μ)
    (hf : MemLp f ∞ μ) (x : X) : Integrable (fun y ↦ ψ y * f (x - y)) μ := by
  have hf_sub : MemLp (fun y ↦ f (x - y)) ∞ μ :=
    hf.comp_measurePreserving (μ.measurePreserving_sub_left x)
  exact hψ.mul_bdd hf_sub.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf_sub)

/-- Nonnegativity of `scalarConv μ ψ f x` when both `ψ` and `f` are `μ`-almost everywhere
nonnegative. -/
theorem scalarConv_nonneg {ψ f : X → ℝ} (hψ : 0 ≤ᵐ[μ] ψ) (hf : 0 ≤ᵐ[μ] f) (x : X) :
    0 ≤ scalarConv μ ψ f x := by
  have hf_sub : ∀ᵐ y ∂μ, 0 ≤ f (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf
  exact integral_nonneg_of_ae (hψ.mp (hf_sub.mono fun y hfy hψy ↦ mul_nonneg hψy hfy))

/-- Young's `L¹`-`L^∞` convolution inequality with `ψ ∈ L¹(μ)` and `f ∈ L^∞(μ)`:
`|scalarConv μ ψ f x| ≤ lpNorm ψ 1 μ * lpNorm f ∞ μ`. -/
theorem abs_scalarConv_le_lpNorm_one_mul_lpNorm_top {ψ f : X → ℝ} (hψ : Integrable ψ μ)
    (hf : MemLp f ∞ μ) (x : X) :
    |scalarConv μ ψ f x| ≤ lpNorm ψ 1 μ * lpNorm f ∞ μ := by
  have hmp := μ.measurePreserving_sub_left x
  have hf_sub : MemLp (fun y ↦ f (x - y)) ∞ μ := hf.comp_measurePreserving hmp
  have hlp_eq : lpNorm (fun y ↦ f (x - y)) ∞ μ = lpNorm f ∞ μ :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp)
  have hae : ∀ᵐ y ∂μ, ‖ψ y * f (x - y)‖ ≤ ‖ψ y‖ * lpNorm f ∞ μ := by
    filter_upwards [ae_le_lpNorm_exponent_top hf_sub] with y hy
    rw [hlp_eq] at hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  calc
    |scalarConv μ ψ f x| = ‖∫ y, ψ y * f (x - y) ∂μ‖ := by simp [Real.norm_eq_abs]
    _ ≤ ∫ y, ‖ψ y‖ * lpNorm f ∞ μ ∂μ := norm_integral_le_of_norm_le (hψ.norm.mul_const _) hae
    _ = (∫ y, ‖ψ y‖ ∂μ) * lpNorm f ∞ μ := integral_mul_const _ _
    _ = lpNorm ψ 1 μ * lpNorm f ∞ μ := by rw [lpNorm_one_eq_integral_norm hψ.aestronglyMeasurable]

/-- Young's `L^∞`-`L¹` convolution inequality with `ψ ∈ L^∞(μ)` and `f ∈ L¹(μ)`:
`|scalarConv μ ψ f x| ≤ lpNorm ψ ∞ μ * lpNorm f 1 μ`. -/
theorem abs_scalarConv_le_lpNorm_top_mul_lpNorm_one {ψ f : X → ℝ} (hψ : MemLp ψ ∞ μ)
    (hf : Integrable f μ) (x : X) :
    |scalarConv μ ψ f x| ≤ lpNorm ψ ∞ μ * lpNorm f 1 μ := by
  have hf_sub : Integrable (fun y ↦ f (x - y)) μ := hf.comp_sub_left x
  have hae : ∀ᵐ y ∂μ, ‖ψ y * f (x - y)‖ ≤ lpNorm ψ ∞ μ * ‖f (x - y)‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top hψ] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc
    |scalarConv μ ψ f x| = ‖∫ y, ψ y * f (x - y) ∂μ‖ := by simp [Real.norm_eq_abs]
    _ ≤ ∫ y, lpNorm ψ ∞ μ * ‖f (x - y)‖ ∂μ :=
      norm_integral_le_of_norm_le (hf_sub.norm.const_mul _) hae
    _ = lpNorm ψ ∞ μ * ∫ y, ‖f (x - y)‖ ∂μ := integral_const_mul _ _
    _ = lpNorm ψ ∞ μ * ∫ y, ‖f y‖ ∂μ := by rw [integral_sub_left_eq_self (fun y ↦ ‖f y‖) μ x]
    _ = lpNorm ψ ∞ μ * lpNorm f 1 μ := by rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]

/-- Superlevel-set splitting bound for scalar convolution: for a nonnegative integrable kernel `ψ`
and a nonnegative density `ρ ∈ L¹(μ) ∩ L^∞(μ)` of total mass `∫ x, ρ x ∂μ ≤ M`, at every cut
height `k ≥ 0` and every `x : X`,
`scalarConv μ ψ ρ x ≤ lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + M * k`. -/
theorem scalarConv_le_superlevel_split {ψ ρ : X → ℝ} {M k : ℝ} (hψ : Integrable ψ μ)
    (hψ_nn : 0 ≤ᵐ[μ] ψ) (hρ_int : Integrable ρ μ) (hρ_top : MemLp ρ ∞ μ)
    (hρ_nn : 0 ≤ᵐ[μ] ρ) (hM : ∫ x, ρ x ∂μ ≤ M) (hk : 0 ≤ k) (x : X) :
    scalarConv μ ψ ρ x ≤ lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + M * k := by
  have hmp := μ.measurePreserving_sub_left x
  have hρ_sub_top : MemLp (fun y ↦ ρ (x - y)) ∞ μ := hρ_top.comp_measurePreserving hmp
  have hlp_eq : lpNorm (fun y ↦ ρ (x - y)) ∞ μ = lpNorm ρ ∞ μ :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hρ_top.aestronglyMeasurable hmp)
  have hρ_sub_nn : ∀ᵐ y ∂μ, 0 ≤ ρ (x - y) := hmp.quasiMeasurePreserving.ae hρ_nn
  have hρ_sub_int : Integrable (fun y ↦ ρ (x - y)) μ := hρ_int.comp_sub_left x
  have hS_meas : NullMeasurableSet (superlevelSet ψ k) μ := hψ.nullMeasurableSet_superlevelSet k
  have hS_int : Integrable ((superlevelSet ψ k).indicator ψ) μ :=
    hψ.integrableOn.integrable_indicator₀ hS_meas
  have h_ae : ∀ᵐ y ∂μ, ψ y * ρ (x - y) ≤
      lpNorm ρ ∞ μ * (superlevelSet ψ k).indicator ψ y + k * ρ (x - y) := by
    filter_upwards [hψ_nn, hρ_sub_nn, ae_le_lpNorm_exponent_top hρ_sub_top] with y hψy hρy hρ_le
    rw [hlp_eq, Real.norm_eq_abs] at hρ_le
    by_cases hy : y ∈ superlevelSet ψ k
    · rw [indicator_of_mem hy]
      have h1 : ψ y * ρ (x - y) ≤ lpNorm ρ ∞ μ * ψ y := by
        rw [mul_comm (lpNorm ρ ∞ μ) (ψ y)]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hρ_le) hψy
      linarith [mul_nonneg hk hρy]
    · rw [indicator_of_notMem hy, mul_zero, zero_add]
      rw [mem_superlevelSet_iff, not_le] at hy
      exact mul_le_mul_of_nonneg_right hy.le hρy
  have hint_lhs := integrable_scalarConv_integrand_of_memLp_top hψ hρ_top x
  have hint_rhs := (hS_int.const_mul (lpNorm ρ ∞ μ)).add (hρ_sub_int.const_mul k)
  calc
    scalarConv μ ψ ρ x = ∫ y, ψ y * ρ (x - y) ∂μ := rfl
    _ ≤ ∫ y, (lpNorm ρ ∞ μ * (superlevelSet ψ k).indicator ψ y + k * ρ (x - y)) ∂μ :=
      integral_mono_ae hint_lhs hint_rhs h_ae
    _ = lpNorm ρ ∞ μ * (∫ y, (superlevelSet ψ k).indicator ψ y ∂μ) +
        k * ∫ y, ρ (x - y) ∂μ := by
      rw [integral_add (hS_int.const_mul _) (hρ_sub_int.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + (∫ y, ρ y ∂μ) * k := by
      rw [integral_indicator₀ hS_meas, integral_sub_left_eq_self ρ μ x, mul_comm k]
    _ ≤ lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + M * k := by gcongr

/-- Equality-mass specialization of `scalarConv_le_superlevel_split` when `∫ x, ρ x ∂μ = M`. -/
theorem scalarConv_le_superlevel_split_eq {ψ ρ : X → ℝ} {M k : ℝ} (hψ : Integrable ψ μ)
    (hψ_nn : 0 ≤ᵐ[μ] ψ) (hρ_int : Integrable ρ μ) (hρ_top : MemLp ρ ∞ μ)
    (hρ_nn : 0 ≤ᵐ[μ] ρ) (hM : ∫ x, ρ x ∂μ = M) (hk : 0 ≤ k) (x : X) :
    scalarConv μ ψ ρ x ≤ lpNorm ρ ∞ μ * (∫ y in superlevelSet ψ k, ψ y ∂μ) + M * k :=
  scalarConv_le_superlevel_split hψ hψ_nn hρ_int hρ_top hρ_nn hM.le hk x

end GroupBounds

section Fubini

variable {X : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  {μ : Measure X} [SFinite μ] [μ.IsAddRightInvariant]

/-- Total-mass Fubini identity for scalar convolution:
`∫ x, scalarConv μ ψ f x ∂μ = (∫ x, ψ x ∂μ) * (∫ x, f x ∂μ)`. -/
theorem integral_scalarConv {ψ f : X → ℝ} (hψ : Integrable ψ μ) (hf : Integrable f μ) :
    ∫ x, scalarConv μ ψ f x ∂μ = (∫ x, ψ x ∂μ) * (∫ x, f x ∂μ) := by
  simp_rw [congrFun (scalarConv_eq_convolution μ ψ f)]
  simpa using integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hψ hf

end Fubini

section TailThreshold

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : X → ℝ}

/-- For a `μ`-almost everywhere nonnegative integrable function `ψ`, the tail integral
`k ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ` is antitone on all of `ℝ`. -/
theorem antitone_setIntegral_superlevelSet (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) :
    Antitone (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ) := by
  intro k₁ k₂ hk
  dsimp only
  have hm₁ := hψ.nullMeasurableSet_superlevelSet k₁
  have hm₂ := hψ.nullMeasurableSet_superlevelSet k₂
  rw [← integral_indicator₀ hm₁, ← integral_indicator₀ hm₂]
  refine integral_mono_ae (hψ.integrableOn.integrable_indicator₀ hm₂)
    (hψ.integrableOn.integrable_indicator₀ hm₁) ?_
  filter_upwards [hψ_nn] with x hx
  exact indicator_le_indicator_of_subset (superlevelSet_antitone hk) (fun _ ↦ hx) x

/-- Without sign assumptions on `ψ`, the superlevel tail integral
`k ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ` is antitone on `[0, +∞)`. -/
theorem antitoneOn_setIntegral_superlevelSet_Ici (hψ : Integrable ψ μ) :
    AntitoneOn (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ) (Ici 0) := by
  intro k₁ hk₁ k₂ _ hk
  dsimp only
  have hm₁ := hψ.nullMeasurableSet_superlevelSet k₁
  have hm₂ := hψ.nullMeasurableSet_superlevelSet k₂
  rw [← integral_indicator₀ hm₁, ← integral_indicator₀ hm₂]
  refine integral_mono (hψ.integrableOn.integrable_indicator₀ hm₂)
    (hψ.integrableOn.integrable_indicator₀ hm₁) fun x ↦ ?_
  by_cases hx₂ : x ∈ superlevelSet ψ k₂
  · rw [indicator_of_mem hx₂, indicator_of_mem (superlevelSet_antitone hk hx₂)]
  · rw [indicator_of_notMem hx₂]
    by_cases hx₁ : x ∈ superlevelSet ψ k₁
    · rw [indicator_of_mem hx₁]; exact (mem_Ici.mp hk₁).trans hx₁
    · rw [indicator_of_notMem hx₁]

/-- Dominated convergence vanishing of superlevel tail integrals: for `ψ ∈ L¹(μ)`,
`∫ x in superlevelSet ψ k, ψ x ∂μ → 0` as `k → +∞`. -/
theorem tendsto_setIntegral_superlevelSet_atTop (hψ : Integrable ψ μ) :
    Tendsto (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ) atTop (𝓝 0) := by
  have h_eq : (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ) =
      fun k : ℝ ↦ ∫ x, (superlevelSet ψ k).indicator ψ x ∂μ := by
    ext k; exact (integral_indicator₀ (hψ.nullMeasurableSet_superlevelSet k)).symm
  rw [h_eq, ← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ψ x‖) ?_ ?_ hψ.norm ?_
  · exact Filter.Eventually.of_forall fun k ↦
      hψ.aestronglyMeasurable.indicator₀ (hψ.nullMeasurableSet_superlevelSet k)
  · exact Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _
  · refine Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (ψ x)] with k hk
    exact (indicator_of_notMem (not_le_of_gt hk) _).symm

/-- For `ψ ∈ L¹(μ)` and any `C > 0`, there exists `K ≥ 0` such that
`∫ x in superlevelSet ψ k, ψ x ∂μ < C` for all `k ≥ K`. -/
theorem exists_setIntegral_superlevelSet_lt (hψ : Integrable ψ μ) {C : ℝ} (hC : 0 < C) :
    ∃ K ≥ 0, ∀ k ≥ K, (∫ x in superlevelSet ψ k, ψ x ∂μ) < C := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_setIntegral_superlevelSet_atTop hψ).eventually (Iio_mem_nhds hC))
  exact ⟨max K₀ 0, le_max_right K₀ 0, fun k hk ↦ hK₀ k ((le_max_left K₀ 0).trans hk)⟩

/-- Left-continuity of the superlevel tail integral: for `ψ ∈ L¹(μ)` and every `k₀ : ℝ`,
`∫ x in superlevelSet ψ k, ψ x ∂μ` converges to `∫ x in superlevelSet ψ k₀, ψ x ∂μ` along
`𝓝[<] k₀`. -/
theorem tendsto_setIntegral_superlevelSet_nhdsLT (hψ : Integrable ψ μ) (k₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ)
      (𝓝[<] k₀) (𝓝 (∫ x in superlevelSet ψ k₀, ψ x ∂μ)) := by
  have h_eq : (fun k : ℝ ↦ ∫ x in superlevelSet ψ k, ψ x ∂μ) =
      fun k : ℝ ↦ ∫ x, (superlevelSet ψ k).indicator ψ x ∂μ := by
    ext k; exact (integral_indicator₀ (hψ.nullMeasurableSet_superlevelSet k)).symm
  rw [h_eq, ← integral_indicator₀ (hψ.nullMeasurableSet_superlevelSet k₀)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ψ x‖) ?_ ?_ hψ.norm ?_
  · exact Filter.Eventually.of_forall fun k ↦
      hψ.aestronglyMeasurable.indicator₀ (hψ.nullMeasurableSet_superlevelSet k)
  · exact Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : k₀ ≤ ψ x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [indicator_of_mem hx, indicator_of_mem ((mem_Iio.mp hk).le.trans hx)]
    · rw [not_le] at hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with k hk
      rw [indicator_of_notMem (not_le_of_gt hx), indicator_of_notMem (not_le_of_gt hk)]

/-- The critical superlevel cut threshold
`superlevelThreshold μ ψ C₀ = sInf {k : ℝ | 0 ≤ k ∧ (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀}`
above which the superlevel tail mass of `ψ` drops strictly below `C₀`. -/
noncomputable def superlevelThreshold (μ : Measure X) (ψ : X → ℝ) (C₀ : ℝ) : ℝ :=
  sInf {k : ℝ | 0 ≤ k ∧ (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀}

theorem superlevelThreshold_def (μ : Measure X) (ψ : X → ℝ) (C₀ : ℝ) :
    superlevelThreshold μ ψ C₀ =
      sInf {k : ℝ | 0 ≤ k ∧ (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀} := by rfl

/-- Nonnegativity of `superlevelThreshold μ ψ C₀` for `ψ ∈ L¹(μ)` and `0 < C₀`. -/
theorem superlevelThreshold_nonneg {C₀ : ℝ} (hψ : Integrable ψ μ) (hC₀ : 0 < C₀) :
    0 ≤ superlevelThreshold μ ψ C₀ := by
  obtain ⟨K, hK_nn, hK⟩ := exists_setIntegral_superlevelSet_lt hψ hC₀
  exact le_csInf ⟨K, hK_nn, hK K le_rfl⟩ fun _ hk ↦ hk.1

/-- When `ψ` is `μ`-almost everywhere nonnegative and `∫ x, ψ x ∂μ < C₀`, the threshold `k = 0`
is already admissible, so `superlevelThreshold μ ψ C₀ = 0`. -/
theorem superlevelThreshold_eq_zero_of_lt {C₀ : ℝ} (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ)
    (hC₀ : ∫ x, ψ x ∂μ < C₀) : superlevelThreshold μ ψ C₀ = 0 := by
  have hC₀_pos : 0 < C₀ := (integral_nonneg_of_ae hψ_nn).trans_lt hC₀
  refine le_antisymm ?_ (superlevelThreshold_nonneg hψ hC₀_pos)
  refine csInf_le ⟨0, fun _ hk ↦ hk.1⟩ ⟨le_rfl, ?_⟩
  rwa [setIntegral_congr_set (superlevelSet_ae_eq_univ_of_nonneg hψ_nn le_rfl), setIntegral_univ]

/-- In the nontrivial tail regime `0 < C₀ ≤ ∫ x, ψ x ∂μ` for a nonnegative integrable kernel `ψ`,
a cut level `k` satisfies `0 ≤ k` and `∫ x in superlevelSet ψ k, ψ x ∂μ < C₀` if and only if
`superlevelThreshold μ ψ C₀ < k`. -/
theorem mem_admissible_iff_gt_superlevelThreshold {C₀ : ℝ} (hψ : Integrable ψ μ)
    (hψ_nn : 0 ≤ᵐ[μ] ψ) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ ∫ x, ψ x ∂μ) (k : ℝ) :
    (0 ≤ k ∧ (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀) ↔ superlevelThreshold μ ψ C₀ < k := by
  let A : Set ℝ := {k' : ℝ | 0 ≤ k' ∧ (∫ x in superlevelSet ψ k', ψ x ∂μ) < C₀}
  have h0_int : ∫ x in superlevelSet ψ 0, ψ x ∂μ = ∫ x, ψ x ∂μ := by
    rw [setIntegral_congr_set (superlevelSet_ae_eq_univ_of_nonneg hψ_nn le_rfl), setIntegral_univ]
  have h0_notMem : (0 : ℝ) ∉ A := fun ⟨_, hlt⟩ ↦ not_lt_of_ge hC₀_le (h0_int ▸ hlt)
  have hbdd : BddBelow A := ⟨0, fun _ hk' ↦ hk'.1⟩
  have hkstar_notMem : superlevelThreshold μ ψ C₀ ∉ A := by
    intro hkstar
    have hkstar_pos : 0 < superlevelThreshold μ ψ C₀ :=
      lt_of_le_of_ne hkstar.1 fun h ↦ h0_notMem (h ▸ hkstar)
    have hev₁ :=
      (tendsto_setIntegral_superlevelSet_nhdsLT hψ _).eventually (Iio_mem_nhds hkstar.2)
    have hev₂ : ∀ᶠ k' in 𝓝[<] (superlevelThreshold μ ψ C₀), 0 < k' :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hkstar_pos)
    obtain ⟨k', ⟨⟨hk'_int, hk'_pos⟩, hk'_lt⟩⟩ := (hev₁.and hev₂ |>.and self_mem_nhdsWithin).exists
    exact not_lt_of_ge (csInf_le hbdd ⟨hk'_pos.le, hk'_int⟩) hk'_lt
  constructor
  · exact fun hk ↦ lt_of_le_of_ne (csInf_le hbdd hk) fun h ↦ hkstar_notMem (h ▸ hk)
  · intro hk_gt
    have hk_nn : 0 ≤ k := (superlevelThreshold_nonneg hψ hC₀_pos).trans hk_gt.le
    obtain ⟨K, hK_nn, hK⟩ := exists_setIntegral_superlevelSet_lt hψ hC₀_pos
    have hA_ne : A.Nonempty := ⟨K, hK_nn, hK K le_rfl⟩
    obtain ⟨k₁, hk₁_mem, hk₁_lt⟩ := exists_lt_of_csInf_lt hA_ne hk_gt
    exact ⟨hk_nn, (antitone_setIntegral_superlevelSet hψ hψ_nn hk₁_lt.le).trans_lt hk₁_mem.2⟩

/-- Dual supremum representation of `superlevelThreshold`: when `0 < C₀ ≤ ∫ x, ψ x ∂μ` for a
nonnegative integrable kernel `ψ`, `superlevelThreshold μ ψ C₀` equals the supremum of all
`k ≥ 0` with `C₀ ≤ ∫ x in superlevelSet ψ k, ψ x ∂μ`. -/
theorem superlevelThreshold_eq_sSup_ge {C₀ : ℝ} (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ ∫ x, ψ x ∂μ) :
    superlevelThreshold μ ψ C₀ =
      sSup {k : ℝ | 0 ≤ k ∧ C₀ ≤ ∫ x in superlevelSet ψ k, ψ x ∂μ} := by
  let k₀ := superlevelThreshold μ ψ C₀
  have hk₀_nn : 0 ≤ k₀ := superlevelThreshold_nonneg hψ hC₀_pos
  have hk₀_not : ¬ (0 ≤ k₀ ∧ (∫ x in superlevelSet ψ k₀, ψ x ∂μ) < C₀) := by
    rw [mem_admissible_iff_gt_superlevelThreshold hψ hψ_nn hC₀_pos hC₀_le k₀]
    exact lt_irrefl k₀
  have hk₀_ge : C₀ ≤ ∫ x in superlevelSet ψ k₀, ψ x ∂μ :=
    not_lt.mp fun hlt ↦ hk₀_not ⟨hk₀_nn, hlt⟩
  symm
  refine IsGreatest.csSup_eq ⟨⟨hk₀_nn, hk₀_ge⟩, fun k hk ↦ ?_⟩
  by_contra! hlt
  have hadm := (mem_admissible_iff_gt_superlevelThreshold hψ hψ_nn hC₀_pos hC₀_le k).mpr hlt
  exact not_lt_of_ge hk.2 hadm.2

/-- Whenever `ψ ∈ L¹(μ)` is `μ`-a.e. nonnegative and `C₀ ≤ lpNorm ψ 1 μ`, every real height `k`
with `(∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀` automatically satisfies `0 ≤ k` (indeed `0 < k`). -/
theorem setIntegral_superlevelSet_lt_iff_nonneg_and_lt {C₀ k : ℝ} (hψ : Integrable ψ μ)
    (hψ_nn : 0 ≤ᵐ[μ] ψ) (hC₀ : ¬ lpNorm ψ 1 μ < C₀) :
    (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀ ↔
      0 ≤ k ∧ (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀ := by
  refine ⟨fun hlt ↦ ⟨?_, hlt⟩, And.right⟩
  by_contra! hk_neg
  rw [setIntegral_congr_set (superlevelSet_ae_eq_univ_of_nonneg hψ_nn hk_neg.le), setIntegral_univ,
    ← lpNorm_one_eq_integral_of_ae_nonneg hψ hψ_nn] at hlt
  exact hC₀ hlt

end TailThreshold

end MeasureTheory
