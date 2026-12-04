module

public import PaperLib.Analysis.Sobolev.IntervalRegularity.Basic
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Zero-Boundary Subinterval Restriction, Interior-Point Gluing, and Stampacchia Positivity

This module develops the gluing, zero-extension, level-set vanishing, and distributional
positivity toolkit for interval Sobolev spaces on canonical `TauCeti.W1p`, `TauCeti.W1p0`, and
`TauCeti.Wkp` carriers:

1. **Zero-boundary subinterval restriction and zero extension**: for `a ≤ c < d ≤ b`, restricting
   `u ∈ W^{1,p}(a, b)` to `(c, d)` commutes with taking continuous representatives; for
   `1 ≤ p < ∞`, `u|_{(c, d)} ∈ W^{1,p}_0(c, d)` iff the continuous representative of `u` vanishes
   at `c` and `d`. Conversely, for every `1 ≤ p ≤ ∞` and `ξ ∈ W^{1,p}_0(c, d)`,
   `TauCeti.W1p0.extendByZeroL` yields an isometric zero extension in `W^{1,p}_0(a, b)` whose
   value and gradient agree a.e. with `(Ioo c d).indicator` of those of `ξ`, preserving set and
   interval integral pairings and extending the continuous representative by zero outside `[c, d]`.
2. **Interior-point gluing in `W^{1,p}` and piecewise-affine tent functions**: for `a < c < b`
   and `1 ≤ p ≤ ∞`, `u₁ ∈ W^{1,p}(a, c)` and `u₂ ∈ W^{1,p}(c, b)` with matching continuous
   representatives at `c` glue uniquely via `TauCeti.W1p.glueAt` to an element of `W^{1,p}(a, b)`
   restricting to `u₁` and `u₂` and pasting their continuous representatives and weak gradients.
   We also construct the symmetric tent function `TauCeti.W1p0.tent` in `W^{1,p}_0(a, b)`
   (`1 ≤ p < ∞`) with exact value, gradient, and integral identities.
3. **Interior-point gluing in `W^{2,p}`**: for `a < c < b` and `1 ≤ p ≤ ∞`, `u₁ ∈ W^{2,p}(a, c)`
   and `u₂ ∈ W^{2,p}(c, b)` with matching continuous representatives and matching continuous first
   derivatives at `c` glue uniquely via `TauCeti.Wkp.glueTwoAt` to `W^{2,p}(a, b)` with a
   `C¹([a, b])` representative and pasted weak second derivative.
4. **Stampacchia level-set vanishing (`W^{1,∞}`, `W^{2,p}`) and nonnegative test-function
   positivity**: on finite-measure open sets `Ω`, weak gradients vanish a.e. on level sets for
   all `1 ≤ p ≤ ∞`; for `v ∈ W^{2,p}(a, b)`, the weak second derivative vanishes a.e. on level
   sets of `v'` and `v` (and on `{y = 0}` when `y ≤ 0`). Finally, a locally integrable function
   with nonnegative integral against every nonnegative test function is nonnegative a.e.

## Main declarations

* `TauCeti.W1p.intervalRepresentativeL_restrictL`,
  `TauCeti.W1p.restrictL_mem_w1p0Submodule_iff_intervalRepresentativeL_eq_zero`,
  `TauCeti.W1p.restrictL_mem_w1p0Submodule_of_intervalRepresentativeL_eq_zero`,
  `TauCeti.W1p0.value_extendByZeroL_ae`, `TauCeti.W1p0.gradient_extendByZeroL_ae`,
  `TauCeti.W1p0.setIntegral_value_extendByZeroL_mul`,
  `TauCeti.W1p0.setIntegral_gradient_extendByZeroL_mul`,
  `TauCeti.W1p0.intervalIntegral_value_extendByZeroL_mul`,
  `TauCeti.W1p0.intervalIntegral_gradient_extendByZeroL_mul`,
  `TauCeti.W1p0.intervalRepresentativeL_extendByZeroL_eq_projIcc`,
  `TauCeti.W1p0.intervalRepresentativeL_extendByZeroL_of_mem`,
  `TauCeti.W1p0.intervalRepresentativeL_extendByZeroL_of_le`,
  `TauCeti.W1p0.intervalRepresentativeL_extendByZeroL_of_ge`.
* `TauCeti.W1p.glueAt`, `TauCeti.W1p.restrictL_left_glueAt`,
  `TauCeti.W1p.restrictL_right_glueAt`, `TauCeti.W1p.intervalRepresentativeL_glueAt_of_le`,
  `TauCeti.W1p.intervalRepresentativeL_glueAt_of_ge`, `TauCeti.W1p.value_glueAt_ae_left`,
  `TauCeti.W1p.value_glueAt_ae_right`, `TauCeti.W1p.gradient_glueAt_ae_left`,
  `TauCeti.W1p.gradient_glueAt_ae_right`, `TauCeti.W1p.existsUnique_glueAt`,
  `TauCeti.W1p0.tent`, `TauCeti.W1p0.intervalRepresentativeL_tent`,
  `TauCeti.W1p0.gradient_tent_ae`, `TauCeti.W1p0.setIntegral_mul_gradient_tent`.
* `TauCeti.Wkp.contDiffOn_Icc_intervalRepresentativeL`,
  `TauCeti.Wkp.derivWithin_Icc_intervalRepresentativeL`,
  `TauCeti.Wkp.glueTwoAt`, `TauCeti.Wkp.restrictL_left_glueTwoAt`,
  `TauCeti.Wkp.restrictL_right_glueTwoAt`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_glueTwoAt_of_le`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_glueTwoAt_of_ge`,
  `TauCeti.Wkp.contDiffOn_Icc_intervalRepresentativeL_glueTwoAt`,
  `TauCeti.Wkp.iteratedGradient_glueTwoAt_ae_left`,
  `TauCeti.Wkp.iteratedGradient_glueTwoAt_ae_right`, `TauCeti.Wkp.existsUnique_glueTwoAt`.
* `TauCeti.W1p.gradient_ae_eq_zero_on_level_set_of_measure_ne_top`,
  `TauCeti.W1p.gradient_ae_eq_zero_on_level_set_top`,
  `TauCeti.Wkp.iteratedGradient_one_apply_one_ae_eq_zero_on_deriv_level_set`,
  `TauCeti.Wkp.iteratedGradient_one_ae_eq_zero_on_deriv_level_set`,
  `TauCeti.Wkp.iteratedGradient_one_ae_eq_zero_on_value_level_set`,
  `TauCeti.Wkp.iteratedGradient_one_ae_eq_on_value_eq`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_eq_zero_of_nonpos_eq_zero`,
  `TauCeti.Wkp.iteratedGradient_one_ae_eq_zero_on_nonpos_zero_set`,
  `MeasureTheory.ae_nonneg_of_forall_setIntegral_mul_nonneg`,
  `MeasureTheory.ae_nonneg_Ioo_of_forall_setIntegral_mul_nonneg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

local instance instIsFiniteMeasureIooGluing (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### Section 1: Zero-Boundary Subinterval Restriction and Zero Extension -/

section GeneralExtendByZero

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega Omega' : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p0

/-- Almost everywhere on `Ω'`, the value of `W1p0.extendByZeroL hsub ξ` is the indicator of `Ω`
times the value of `ξ`. -/
theorem value_extendByZeroL_ae (hsub : Omega ≤ Omega') (ξ : W1p0 mu Omega p) :
    (W1p.value (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) : E → ℝ) =ᵐ[mu.restrict Omega']
      (Omega : Set E).indicator (W1p.value (ξ : W1p mu Omega p) : E → ℝ) := by
  rw [W1p0.value_extendByZeroL]
  exact coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (W1p.value (ξ : W1p mu Omega p))

/-- Almost everywhere on `Ω'`, the weak gradient of `W1p0.extendByZeroL hsub ξ` is the indicator
of `Ω` times the weak gradient of `ξ`. -/
theorem gradient_extendByZeroL_ae (hsub : Omega ≤ Omega') (ξ : W1p0 mu Omega p) :
    (W1p.gradient (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) : E → E) =ᵐ[mu.restrict Omega']
      (Omega : Set E).indicator (W1p.gradient (ξ : W1p mu Omega p) : E → E) := by
  rw [W1p0.gradient_extendByZeroL]
  exact coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (W1p.gradient (ξ : W1p mu Omega p))

/-- Set integral of `(value (extendByZeroL hsub ξ)) * f` over `Ω'` equals that over `Ω`. -/
theorem setIntegral_value_extendByZeroL_mul (hsub : Omega ≤ Omega') (ξ : W1p0 mu Omega p)
    (f : E → ℝ) :
    ∫ x in Omega', W1p.value (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) x * f x ∂mu =
      ∫ x in Omega, W1p.value (ξ : W1p mu Omega p) x * f x ∂mu := by
  have hae : (fun x ↦ W1p.value (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) x * f x)
      =ᵐ[mu.restrict Omega']
      (Omega : Set E).indicator (fun x ↦ W1p.value (ξ : W1p mu Omega p) x * f x) := by
    filter_upwards [W1p0.value_extendByZeroL_ae hsub ξ] with x hx
    by_cases hxΩ : x ∈ (Omega : Set E)
    · rw [hx, indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    · rw [hx, indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, zero_mul]
  rw [integral_congr_ae hae, MeasureTheory.integral_indicator Omega.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)]

/-- Set integral of `f * (value (extendByZeroL hsub ξ))` over `Ω'` equals that over `Ω`. -/
theorem setIntegral_mul_value_extendByZeroL (hsub : Omega ≤ Omega') (ξ : W1p0 mu Omega p)
    (f : E → ℝ) :
    ∫ x in Omega', f x * W1p.value (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) x ∂mu =
      ∫ x in Omega, f x * W1p.value (ξ : W1p mu Omega p) x ∂mu := by
  simpa only [mul_comm] using W1p0.setIntegral_value_extendByZeroL_mul hsub ξ f

/-- Set integral of `⟪gradient (extendByZeroL hsub ξ), f⟫` over `Ω'` equals that over `Ω`. -/
theorem setIntegral_inner_gradient_extendByZeroL (hsub : Omega ≤ Omega') (ξ : W1p0 mu Omega p)
    (f : E → E) :
    ∫ x in Omega', ⟪W1p.gradient (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) x, f x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪W1p.gradient (ξ : W1p mu Omega p) x, f x⟫_ℝ ∂mu := by
  have hae : (fun x ↦ ⟪W1p.gradient (W1p0.extendByZeroL hsub ξ : W1p mu Omega' p) x, f x⟫_ℝ)
      =ᵐ[mu.restrict Omega']
      (Omega : Set E).indicator (fun x ↦ ⟪W1p.gradient (ξ : W1p mu Omega p) x, f x⟫_ℝ) := by
    filter_upwards [W1p0.gradient_extendByZeroL_ae hsub ξ] with x hx
    by_cases hxΩ : x ∈ (Omega : Set E)
    · rw [hx, indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    · rw [hx, indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, inner_zero_left]
  rw [integral_congr_ae hae, MeasureTheory.integral_indicator Omega.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)]

end TauCeti.W1p0

end GeneralExtendByZero

section IntervalRestrictionAndExtension

variable {a b c d : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p

/-- Restricting a `W^{1,p}(a, b)` function to `(c, d) ⊆ (a, b)` restricts its canonical continuous
representative from `[a, b]` to `[c, d]`. -/
theorem intervalRepresentativeL_restrictL (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (t : Icc c d) :
    W1p.intervalRepresentativeL hcd (W1p.restrictL hsub u) t =
      W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
        ⟨t.1, hac.trans t.2.1, t.2.2.trans hdb⟩ := by
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  let emb : C(Icc c d, Icc a b) := ⟨fun s ↦ ⟨s.1, hac.trans s.2.1, s.2.2.trans hdb⟩,
    continuous_subtype_val.subtype_mk fun s ↦ ⟨hac.trans s.2.1, s.2.2.trans hdb⟩⟩
  let w : C(Icc c d, ℝ) := (W1p.intervalRepresentativeL hab u).comp emb
  have hw : W1p.intervalRepresentativeL hcd (W1p.restrictL hsub u) = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hcd _ w).2 ?_
    have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac hdb)
      (W1p.value_ae_eq_intervalRepresentativeL hab u)
    filter_upwards [W1p.value_restrictL_ae hsub u, hae, ae_restrict_mem measurableSet_Ioo]
      with x hres hval hxIoo
    rw [hres, hval, projIcc_of_mem hab.le (Ioo_subset_Icc_self (Ioo_subset_Ioo hac hdb hxIoo)),
      projIcc_of_mem hcd.le (Ioo_subset_Icc_self hxIoo)]; rfl
  exact DFunLike.congr_fun hw t

/-- For `1 ≤ p < ∞` and `a ≤ c < d ≤ b`, `W1p.restrictL hsub u ∈ W^{1,p}_0(c, d)` iff the
continuous representative of `u` vanishes at `c` and `d`. -/
theorem restrictL_mem_w1p0Submodule_iff_intervalRepresentativeL_eq_zero
    (hp : p ≠ ⊤) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.restrictL hsub u ∈ w1p0Submodule volume ⟨Ioo c d, isOpen_Ioo⟩ p ↔
      W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
          ⟨c, hac, hcd.le.trans hdb⟩ = 0 ∧
        W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
          ⟨d, hac.trans hcd.le, hdb⟩ = 0 := by
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp hcd, W1p.intervalTraceL_apply,
    Prod.mk_eq_zero, W1p.intervalRepresentativeL_restrictL hac hcd hdb hsub u,
    W1p.intervalRepresentativeL_restrictL hac hcd hdb hsub u]

/-- **Zero-boundary subinterval restriction.** For `1 ≤ p < ∞` and `a ≤ c < d ≤ b`, if
`u ∈ W^{1,p}(a, b)` has continuous representative vanishing at `c` and `d`, then its restriction
to `(c, d)` belongs to `W^{1,p}_0(c, d)`. -/
theorem restrictL_mem_w1p0Submodule_of_intervalRepresentativeL_eq_zero
    (hp : p ≠ ⊤) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
    (hc : W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
      ⟨c, hac, hcd.le.trans hdb⟩ = 0)
    (hd : W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
      ⟨d, hac.trans hcd.le, hdb⟩ = 0) :
    W1p.restrictL hsub u ∈ w1p0Submodule volume ⟨Ioo c d, isOpen_Ioo⟩ p :=
  (W1p.restrictL_mem_w1p0Submodule_iff_intervalRepresentativeL_eq_zero hp hac hcd hdb hsub u).2
    ⟨hc, hd⟩

end TauCeti.W1p

namespace TauCeti.W1p0

/-- Set integral of `(gradient (extendByZeroL hsub ξ)) * f` on `(a, b)` equals that on `(c, d)`. -/
theorem setIntegral_gradient_extendByZeroL_mul
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, W1p.gradient (W1p0.extendByZeroL hsub ξ).1 x * f x =
      ∫ x in Ioo c d, W1p.gradient ξ.1 x * f x := by
  simpa only [Opens.coe_mk, RCLike.inner_apply, conj_trivial, mul_comm] using
    W1p0.setIntegral_inner_gradient_extendByZeroL hsub ξ f

/-- Set integral of `f * (gradient (extendByZeroL hsub ξ))` on `(a, b)` equals that on `(c, d)`. -/
theorem setIntegral_mul_gradient_extendByZeroL
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x * W1p.gradient (W1p0.extendByZeroL hsub ξ).1 x =
      ∫ x in Ioo c d, f x * W1p.gradient ξ.1 x := by
  simpa only [mul_comm] using W1p0.setIntegral_gradient_extendByZeroL_mul hsub ξ f

/-- Interval integral of `(value (extendByZeroL hsub ξ)) * f` on `a..b` equals that on `c..d`. -/
theorem intervalIntegral_value_extendByZeroL_mul (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) (f : ℝ → ℝ) :
    ∫ x in a..b, W1p.value (W1p0.extendByZeroL hsub ξ).1 x * f x =
      ∫ x in c..d, W1p.value ξ.1 x * f x := by
  rw [intervalIntegral.integral_of_le (hac.trans (hcd.le.trans hdb)),
    intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact W1p0.setIntegral_value_extendByZeroL_mul hsub ξ f

/-- Interval integral of `(gradient (extendByZeroL hsub ξ)) * f` on `a..b` equals that on
`c..d`. -/
theorem intervalIntegral_gradient_extendByZeroL_mul (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) (f : ℝ → ℝ) :
    ∫ x in a..b, W1p.gradient (W1p0.extendByZeroL hsub ξ).1 x * f x =
      ∫ x in c..d, W1p.gradient ξ.1 x * f x := by
  rw [intervalIntegral.integral_of_le (hac.trans (hcd.le.trans hdb)),
    intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact W1p0.setIntegral_gradient_extendByZeroL_mul hsub ξ f

/-- On `[a, b]`, the continuous representative of `W1p0.extendByZeroL hsub ξ` equals that of `ξ`
composed with `projIcc c d`, for every `1 ≤ p ≤ ∞`. -/
theorem intervalRepresentativeL_extendByZeroL_eq_projIcc
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) (t : Icc a b) :
    W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb))
        (W1p0.extendByZeroL hsub ξ).1 t =
      W1p.intervalRepresentativeL hcd ξ.1 (projIcc c d hcd.le t.1) := by
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hcd ξ.2
  rw [W1p.intervalTraceL_apply] at htr
  let w : C(Icc a b, ℝ) := ⟨fun s ↦ W1p.intervalRepresentativeL hcd ξ.1 (projIcc c d hcd.le s.1),
    (W1p.intervalRepresentativeL hcd ξ.1).continuous.comp
      (continuous_projIcc.comp continuous_subtype_val)⟩
  have hw : W1p.intervalRepresentativeL hab (W1p0.extendByZeroL hsub ξ).1 = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hab _ w).2 ?_
    have hξae := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL hcd ξ.1)
    filter_upwards [W1p0.value_extendByZeroL_ae hsub ξ, ae_restrict_of_ae hξae,
      ae_restrict_mem measurableSet_Ioo] with x hval hξx hxab
    have hproj : (projIcc a b hab.le x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hxab))
    have hval' : W1p.value (W1p0.extendByZeroL hsub ξ).1 x =
        (Ioo c d).indicator (W1p.value ξ.1 : ℝ → ℝ) x := hval
    change W1p.value _ x =
      W1p.intervalRepresentativeL hcd ξ.1 (projIcc c d hcd.le (projIcc a b hab.le x))
    rw [hval', hproj]
    by_cases hxcd : x ∈ Ioo c d
    · rw [indicator_of_mem hxcd, hξx hxcd]
    · rw [indicator_of_notMem hxcd]
      rcases (by by_contra h; push Not at h; exact hxcd h : x ≤ c ∨ d ≤ x) with hxc | hdx
      · rw [projIcc_of_le_left hcd.le hxc]; exact (congrArg Prod.fst htr).symm
      · rw [projIcc_of_right_le hcd.le hdx]; exact (congrArg Prod.snd htr).symm
  exact DFunLike.congr_fun hw t

/-- On `[c, d]`, the continuous representative of `W1p0.extendByZeroL hsub ξ` agrees with that of
`ξ`. -/
theorem intervalRepresentativeL_extendByZeroL_of_mem
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) {t : Icc a b} (ht : t.1 ∈ Icc c d) :
    W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb))
        (W1p0.extendByZeroL hsub ξ).1 t =
      W1p.intervalRepresentativeL hcd ξ.1 ⟨t.1, ht⟩ := by
  rw [W1p0.intervalRepresentativeL_extendByZeroL_eq_projIcc hac hcd hdb hsub ξ t,
    projIcc_of_mem hcd.le ht]

/-- On `[a, c]`, the continuous representative of `W1p0.extendByZeroL hsub ξ` vanishes. -/
theorem intervalRepresentativeL_extendByZeroL_of_le
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) {t : Icc a b} (ht : t.1 ≤ c) :
    W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb))
        (W1p0.extendByZeroL hsub ξ).1 t = 0 := by
  rw [W1p0.intervalRepresentativeL_extendByZeroL_eq_projIcc hac hcd hdb hsub ξ t,
    projIcc_of_le_left hcd.le ht]
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hcd ξ.2
  rw [W1p.intervalTraceL_apply] at htr; exact congrArg Prod.fst htr

/-- On `[d, b]`, the continuous representative of `W1p0.extendByZeroL hsub ξ` vanishes. -/
theorem intervalRepresentativeL_extendByZeroL_of_ge
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) {t : Icc a b} (ht : d ≤ t.1) :
    W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb))
        (W1p0.extendByZeroL hsub ξ).1 t = 0 := by
  rw [W1p0.intervalRepresentativeL_extendByZeroL_eq_projIcc hac hcd hdb hsub ξ t,
    projIcc_of_right_le hcd.le ht]
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hcd ξ.2
  rw [W1p.intervalTraceL_apply] at htr; exact congrArg Prod.snd htr

/-- Outside `(c, d)`, the continuous representative of `W1p0.extendByZeroL hsub ξ` vanishes. -/
theorem intervalRepresentativeL_extendByZeroL_of_notMem
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (ξ : W1p0 volume ⟨Ioo c d, isOpen_Ioo⟩ p) {t : Icc a b} (ht : t.1 ∉ Ioo c d) :
    W1p.intervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb))
        (W1p0.extendByZeroL hsub ξ).1 t = 0 := by
  rcases (by by_contra h; push Not at h; exact ht h : t.1 ≤ c ∨ d ≤ t.1) with hle | hge
  · exact W1p0.intervalRepresentativeL_extendByZeroL_of_le hac hcd hdb hsub ξ hle
  · exact W1p0.intervalRepresentativeL_extendByZeroL_of_ge hac hcd hdb hsub ξ hge

end TauCeti.W1p0

end IntervalRestrictionAndExtension

/-! ### Section 2: Interior-Point Gluing in `W^{1,p}` and Symmetric Tent Functions -/

section W1pGluing

variable {a c b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Combine almost-everywhere properties on `(a, c)` and `(c, b)` into one on `(a, b)`. -/
private lemma ae_restrict_Ioo_split {P : ℝ → Prop}
    (hL : ∀ᵐ x ∂volume.restrict (Ioo a c), P x)
    (hR : ∀ᵐ x ∂volume.restrict (Ioo c b), P x) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), P x := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hL hR ⊢
  filter_upwards [hL, hR, volume.ae_ne c] with x hxL hxR hxc hx
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · exact hxL ⟨hx.1, hlt⟩
  · exact hxR ⟨hgt, hx.2⟩

namespace TauCeti.W1p

/-- Two `W^{1,p}(a, b)` functions agreeing on `(a, c)` and `(c, b)` (`a < c < b`) are equal. -/
theorem ext_of_restrictL_split (hac : a < c) (hcb : c < b)
    {hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hL : W1p.restrictL hsubL u = W1p.restrictL hsubL v)
    (hR : W1p.restrictL hsubR u = W1p.restrictL hsubR v) : u = v := by
  apply W1p.intervalRepresentativeL_injective (hac.trans hcb); ext t
  rcases le_total t.1 c with hle | hge
  · have h1 := W1p.intervalRepresentativeL_restrictL le_rfl hac hcb.le hsubL u ⟨t.1, t.2.1, hle⟩
    have h2 := W1p.intervalRepresentativeL_restrictL le_rfl hac hcb.le hsubL v ⟨t.1, t.2.1, hle⟩
    rw [hL] at h1; exact h1.symm.trans h2
  · have h1 := W1p.intervalRepresentativeL_restrictL hac.le hcb le_rfl hsubR u ⟨t.1, hge, t.2.2⟩
    have h2 := W1p.intervalRepresentativeL_restrictL hac.le hcb le_rfl hsubR v ⟨t.1, hge, t.2.2⟩
    rw [hR] at h1; exact h1.symm.trans h2

end TauCeti.W1p

section W1pGlueDef

variable (hac : a < c) (hcb : c < b)
  (u₁ : W1p volume ⟨Ioo a c, isOpen_Ioo⟩ p)
  (u₂ : W1p volume ⟨Ioo c b, isOpen_Ioo⟩ p)

private def glueValFun : ℝ → ℝ :=
  fun x ↦ if x ≤ c then
      W1p.intervalRepresentativeL hac u₁ (projIcc a c hac.le x)
    else
      W1p.intervalRepresentativeL hcb u₂ (projIcc c b hcb.le x)

private lemma continuous_glueValFun
    (hmatch : W1p.intervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩) :
    Continuous (glueValFun hac hcb u₁ u₂) := by
  refine Continuous.if_le
    ((W1p.intervalRepresentativeL hac u₁).continuous.comp continuous_projIcc)
    ((W1p.intervalRepresentativeL hcb u₂).continuous.comp continuous_projIcc)
    continuous_id continuous_const fun x hx ↦ ?_
  change x = c at hx; subst hx; simpa only [projIcc_right, projIcc_left] using hmatch

private def glueGradLp : Lp ℝ p (volume.restrict (Ioo a b)) :=
  extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
    (Ioo_subset_Ioo_right hcb.le) (W1p.gradient u₁) +
  extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
    (Ioo_subset_Ioo_left hac.le) (W1p.gradient u₂)

private lemma glueGradLp_ae_indicator :
    (glueGradLp hac hcb u₁ u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo a c).indicator (W1p.gradient u₁ : ℝ → ℝ) +
        (Ioo c b).indicator (W1p.gradient u₂ : ℝ → ℝ) := by
  have hm {x y : ℝ} : NullMeasurableSet (Ioo x y) volume := measurableSet_Ioo.nullMeasurableSet
  filter_upwards [Lp.coeFn_add
      (extendByZeroLpₗᵢ ℝ volume hm (Ioo_subset_Ioo_right hcb.le) (W1p.gradient u₁))
      (extendByZeroLpₗᵢ ℝ volume hm (Ioo_subset_Ioo_left hac.le) (W1p.gradient u₂)),
    coeFn_extendByZeroLpₗᵢ ℝ hm (Ioo_subset_Ioo_right hcb.le) (W1p.gradient u₁),
    coeFn_extendByZeroLpₗᵢ ℝ hm (Ioo_subset_Ioo_left hac.le) (W1p.gradient u₂)]
    with x hadd h1 h2
  rw [glueGradLp, hadd, Pi.add_apply, h1, h2, Pi.add_apply]

private lemma glueGradLp_ae_left :
    (glueGradLp hac hcb u₁ u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a c)] W1p.gradient u₁ := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hcb.le)
      (glueGradLp_ae_indicator hac hcb u₁ u₂),
    ae_restrict_mem measurableSet_Ioo] with x hx hxac
  rw [hx, Pi.add_apply, indicator_of_mem hxac,
    indicator_of_notMem (fun hcbx : x ∈ Ioo c b ↦ lt_asymm hxac.2 hcbx.1), add_zero]

private lemma glueGradLp_ae_right :
    (glueGradLp hac hcb u₁ u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c b)] W1p.gradient u₂ := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hac.le)
      (glueGradLp_ae_indicator hac hcb u₁ u₂),
    ae_restrict_mem measurableSet_Ioo] with x hx hxcb
  rw [hx, Pi.add_apply,
    indicator_of_notMem (fun hacx : x ∈ Ioo a c ↦ lt_asymm hacx.2 hxcb.1),
    indicator_of_mem hxcb, zero_add]

private lemma glueValFun_eq_primitive
    (hmatch : W1p.intervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩)
    {t : ℝ} (ht : t ∈ Icc a b) :
    glueValFun hac hcb u₁ u₂ t =
      glueValFun hac hcb u₁ u₂ a + ∫ s in a..t, glueGradLp hac hcb u₁ u₂ s := by
  have hgInt : IntegrableOn (glueGradLp hac hcb u₁ u₂ : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp (glueGradLp hac hcb u₁ u₂)).integrable Fact.out
  have hga : glueValFun hac hcb u₁ u₂ a =
      W1p.intervalRepresentativeL hac u₁ ⟨a, left_mem_Icc.2 hac.le⟩ := by
    simp only [glueValFun, hac.le, ↓reduceIte, projIcc_left]
  have hint_left : ∀ (r : ℝ) (hr : r ∈ Icc a c),
      ∫ s in a..r, glueGradLp hac hcb u₁ u₂ s =
        W1p.intervalRepresentativeL hac u₁ ⟨r, hr⟩ -
          W1p.intervalRepresentativeL hac u₁ ⟨a, left_mem_Icc.2 hac.le⟩ := fun r hr ↦ by
    rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hac u₁
      ⟨a, left_mem_Icc.2 hac.le⟩ ⟨r, hr⟩]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (glueGradLp_ae_left hac hcb u₁ u₂),
      volume.ae_ne c] with s hs hsc hsI
    rw [uIoc_of_le hr.1] at hsI
    exact hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans hr.2) hsc⟩
  rcases le_or_gt t c with htc | hct
  · have hgt : glueValFun hac hcb u₁ u₂ t =
        W1p.intervalRepresentativeL hac u₁ ⟨t, ht.1, htc⟩ := by
      simp only [glueValFun, htc, ↓reduceIte, projIcc_of_mem hac.le ⟨ht.1, htc⟩]
    rw [hgt, hga, hint_left t ⟨ht.1, htc⟩]; ring
  · have hgt : glueValFun hac hcb u₁ u₂ t =
        W1p.intervalRepresentativeL hcb u₂ ⟨t, hct.le, ht.2⟩ := by
      simp only [glueValFun, not_le_of_gt hct, ↓reduceIte, projIcc_of_mem hcb.le ⟨hct.le, ht.2⟩]
    have hint_right : ∫ s in c..t, glueGradLp hac hcb u₁ u₂ s =
        W1p.intervalRepresentativeL hcb u₂ ⟨t, hct.le, ht.2⟩ -
          W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩ := by
      rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hcb u₂
        ⟨c, left_mem_Icc.2 hcb.le⟩ ⟨t, hct.le, ht.2⟩]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (glueGradLp_ae_right hac hcb u₁ u₂),
        volume.ae_ne b] with s hs hsb hsI
      rw [uIoc_of_le hct.le] at hsI
      exact hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans ht.2) hsb⟩
    have hsplit : ∫ s in a..t, glueGradLp hac hcb u₁ u₂ s =
        (∫ s in a..c, glueGradLp hac hcb u₁ u₂ s) + ∫ s in c..t, glueGradLp hac hcb u₁ u₂ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).2
          (hgInt.mono_set (Ioo_subset_Ioo_right hcb.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hct.le).2
          (hgInt.mono_set (Ioo_subset_Ioo hac.le ht.2)))).symm
    rw [hsplit, hint_left c (right_mem_Icc.2 hac.le), hint_right, hgt, hga, hmatch]; ring

private lemma hasWeakFDerivOn_glueAt
    (hmatch : W1p.intervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩)
    (huMem : MemLp (glueValFun hac hcb u₁ u₂) p (volume.restrict (Ioo a b))) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (huMem.toLp (glueValFun hac hcb u₁ u₂))
      (fun x ↦ innerSL ℝ (glueGradLp hac hcb u₁ u₂ x)) := by
  have hgInt : IntegrableOn (glueGradLp hac hcb u₁ u₂ : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp (glueGradLp hac hcb u₁ u₂)).integrable Fact.out
  have hprim : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ glueValFun hac hcb u₁ u₂ a + ∫ s in a..t, glueGradLp hac hcb u₁ u₂ s)
      (glueGradLp hac hcb u₁ u₂) 1 :=
    ((hasWeakLineDerivOn_const (glueValFun hac hcb u₁ u₂ a)).add
      (hasWeakLineDerivOn_intervalIntegral_left hgInt)).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add _))
  have hae : (huMem.toLp (glueValFun hac hcb u₁ u₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ glueValFun hac hcb u₁ u₂ a + ∫ s in a..t, glueGradLp hac hcb u₁ u₂ s := by
    filter_upwards [huMem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht]; exact glueValFun_eq_primitive hac hcb u₁ u₂ hmatch (Ioo_subset_Icc_self htIoo)
  have hline := hprim.congr_ae hae.symm
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hline.smul_direction v
  rw [show v • (1 : ℝ) = v from mul_one v] at hsmul
  refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

namespace TauCeti.W1p

/-- **Interior-point gluing in `W^{1,p}`.** Given `a < c < b`, `1 ≤ p ≤ ∞`, and functions
`u₁ ∈ W^{1,p}(a, c)` and `u₂ ∈ W^{1,p}(c, b)` whose continuous representatives agree at `c`,
`W1p.glueAt hac hcb u₁ u₂ hmatch` is the unique element of `W^{1,p}(a, b)` restricting to `u₁`
on `(a, c)` and to `u₂` on `(c, b)`. -/
def glueAt
    (hmatch : W1p.intervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  let huMem : MemLp (glueValFun hac hcb u₁ u₂) p (volume.restrict (Ioo a b)) :=
    (continuous_glueValFun hac hcb u₁ u₂ hmatch).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p
  W1p.mk (huMem.toLp (glueValFun hac hcb u₁ u₂)) (glueGradLp hac hcb u₁ u₂)
    (hasWeakFDerivOn_glueAt hac hcb u₁ u₂ hmatch huMem)

variable (hmatch : W1p.intervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
  W1p.intervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩)

/-- Formula for the continuous representative of `W1p.glueAt` on `[a, b]`. -/
theorem intervalRepresentativeL_glueAt (t : Icc a b) :
    W1p.intervalRepresentativeL (hac.trans hcb) (W1p.glueAt hac hcb u₁ u₂ hmatch) t =
      if t.1 ≤ c then
        W1p.intervalRepresentativeL hac u₁ (projIcc a c hac.le t.1)
      else
        W1p.intervalRepresentativeL hcb u₂ (projIcc c b hcb.le t.1) := by
  have hab : a < b := hac.trans hcb
  let w : C(Icc a b, ℝ) := ⟨fun s ↦ glueValFun hac hcb u₁ u₂ s.1,
    (continuous_glueValFun hac hcb u₁ u₂ hmatch).comp continuous_subtype_val⟩
  have hw : W1p.intervalRepresentativeL hab (W1p.glueAt hac hcb u₁ u₂ hmatch) = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hab _ w).2 ?_
    have hval : (W1p.value (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        glueValFun hac hcb u₁ u₂ := by
      dsimp only [W1p.glueAt]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxab
    change W1p.value _ x = glueValFun hac hcb u₁ u₂ (projIcc a b hab.le x)
    rw [hx, congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hxab))]
  exact DFunLike.congr_fun hw t

/-- On `[a, c]`, the continuous representative of `W1p.glueAt` agrees with that of `u₁`. -/
theorem intervalRepresentativeL_glueAt_of_le {t : Icc a b} (ht : t.1 ≤ c) :
    W1p.intervalRepresentativeL (hac.trans hcb) (W1p.glueAt hac hcb u₁ u₂ hmatch) t =
      W1p.intervalRepresentativeL hac u₁ ⟨t.1, t.2.1, ht⟩ := by
  simp only [W1p.intervalRepresentativeL_glueAt, ht, ↓reduceIte, projIcc_of_mem hac.le ⟨t.2.1, ht⟩]

/-- On `[c, b]`, the continuous representative of `W1p.glueAt` agrees with that of `u₂`. -/
theorem intervalRepresentativeL_glueAt_of_ge {t : Icc a b} (ht : c ≤ t.1) :
    W1p.intervalRepresentativeL (hac.trans hcb) (W1p.glueAt hac hcb u₁ u₂ hmatch) t =
      W1p.intervalRepresentativeL hcb u₂ ⟨t.1, ht, t.2.2⟩ := by
  rcases eq_or_lt_of_le ht with hEq | hlt
  · rw [W1p.intervalRepresentativeL_glueAt_of_le hac hcb u₁ u₂ hmatch hEq.symm.le]
    convert hmatch using 2 <;> exact Subtype.ext hEq.symm
  · simp only [W1p.intervalRepresentativeL_glueAt, not_le_of_gt hlt, ↓reduceIte,
      projIcc_of_mem hcb.le ⟨ht, t.2.2⟩]

/-- Restricting `W1p.glueAt hac hcb u₁ u₂ hmatch` to `(a, c)` recovers `u₁`. -/
theorem restrictL_left_glueAt
    (hsub : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    W1p.restrictL hsub (W1p.glueAt hac hcb u₁ u₂ hmatch) = u₁ := by
  apply W1p.intervalRepresentativeL_injective hac; ext t
  rw [W1p.intervalRepresentativeL_restrictL le_rfl hac hcb.le hsub,
    W1p.intervalRepresentativeL_glueAt_of_le hac hcb u₁ u₂ hmatch t.2.2]

/-- Restricting `W1p.glueAt hac hcb u₁ u₂ hmatch` to `(c, b)` recovers `u₂`. -/
theorem restrictL_right_glueAt
    (hsub : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    W1p.restrictL hsub (W1p.glueAt hac hcb u₁ u₂ hmatch) = u₂ := by
  apply W1p.intervalRepresentativeL_injective hcb; ext t
  rw [W1p.intervalRepresentativeL_restrictL hac.le hcb le_rfl hsub,
    W1p.intervalRepresentativeL_glueAt_of_ge hac hcb u₁ u₂ hmatch t.2.1]

/-- The value of `W1p.glueAt` agrees almost everywhere on `(a, c)` with that of `u₁`. -/
theorem value_glueAt_ae_left :
    (W1p.value (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a c)]
      W1p.value u₁ := by
  have hsub : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_right hcb.le
  have h := W1p.value_restrictL_ae hsub (W1p.glueAt hac hcb u₁ u₂ hmatch)
  rw [W1p.restrictL_left_glueAt] at h; exact h.symm

/-- The value of `W1p.glueAt` agrees almost everywhere on `(c, b)` with that of `u₂`. -/
theorem value_glueAt_ae_right :
    (W1p.value (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c b)]
      W1p.value u₂ := by
  have hsub : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_left hac.le
  have h := W1p.value_restrictL_ae hsub (W1p.glueAt hac hcb u₁ u₂ hmatch)
  rw [W1p.restrictL_right_glueAt] at h; exact h.symm

/-- Almost everywhere on `(a, b)`, the weak gradient of `W1p.glueAt` equals the sum of the
indicator gradients on `(a, c)` and `(c, b)`. -/
theorem gradient_glueAt_ae_indicator :
    (W1p.gradient (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo a c).indicator (W1p.gradient u₁ : ℝ → ℝ) +
        (Ioo c b).indicator (W1p.gradient u₂ : ℝ → ℝ) := by
  have hgrad : W1p.gradient (W1p.glueAt hac hcb u₁ u₂ hmatch) = glueGradLp hac hcb u₁ u₂ := by
    dsimp only [W1p.glueAt]; exact W1p.gradient_mk _ _ _
  rw [hgrad]; exact glueGradLp_ae_indicator hac hcb u₁ u₂

/-- The weak gradient of `W1p.glueAt` agrees almost everywhere on `(a, c)` with that of `u₁`. -/
theorem gradient_glueAt_ae_left :
    (W1p.gradient (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a c)]
      W1p.gradient u₁ := by
  have hsub : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_right hcb.le
  have h := W1p.gradient_restrictL_ae hsub (W1p.glueAt hac hcb u₁ u₂ hmatch)
  rw [W1p.restrictL_left_glueAt] at h; exact h.symm

/-- The weak gradient of `W1p.glueAt` agrees almost everywhere on `(c, b)` with that of `u₂`. -/
theorem gradient_glueAt_ae_right :
    (W1p.gradient (W1p.glueAt hac hcb u₁ u₂ hmatch) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c b)]
      W1p.gradient u₂ := by
  have hsub : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_left hac.le
  have h := W1p.gradient_restrictL_ae hsub (W1p.glueAt hac hcb u₁ u₂ hmatch)
  rw [W1p.restrictL_right_glueAt] at h; exact h.symm

/-- Uniqueness of `W1p.glueAt`: any `w ∈ W^{1,p}(a, b)` restricting to `u₁` on `(a, c)` and to
`u₂` on `(c, b)` equals `W1p.glueAt hac hcb u₁ u₂ hmatch`. -/
theorem eq_glueAt_of_restrictL_eq
    {hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hL : W1p.restrictL hsubL w = u₁) (hR : W1p.restrictL hsubR w = u₂) :
    w = W1p.glueAt hac hcb u₁ u₂ hmatch :=
  W1p.ext_of_restrictL_split hac hcb
    (hL.trans (W1p.restrictL_left_glueAt hac hcb u₁ u₂ hmatch hsubL).symm)
    (hR.trans (W1p.restrictL_right_glueAt hac hcb u₁ u₂ hmatch hsubR).symm)

include hac hcb hmatch in
/-- Existence and uniqueness of the interior-point glued function in `W^{1,p}(a, b)`. -/
theorem existsUnique_glueAt
    (hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    ∃! u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p,
      W1p.restrictL hsubL u = u₁ ∧ W1p.restrictL hsubR u = u₂ :=
  ⟨W1p.glueAt hac hcb u₁ u₂ hmatch,
    ⟨W1p.restrictL_left_glueAt hac hcb u₁ u₂ hmatch hsubL,
      W1p.restrictL_right_glueAt hac hcb u₁ u₂ hmatch hsubR⟩,
    fun _ ⟨hL, hR⟩ ↦ W1p.eq_glueAt_of_restrictL_eq hac hcb u₁ u₂ hmatch hL hR⟩

/-- For `1 ≤ p < ∞`, if `u₁` vanishes at `a` and `u₂` vanishes at `b`, then their gluing
`W1p.glueAt hac hcb u₁ u₂ hmatch` belongs to `W^{1,p}_0(a, b)`. -/
theorem glueAt_mem_w1p0Submodule (hp : p ≠ ⊤)
    (ha : W1p.intervalRepresentativeL hac u₁ ⟨a, left_mem_Icc.2 hac.le⟩ = 0)
    (hb : W1p.intervalRepresentativeL hcb u₂ ⟨b, right_mem_Icc.2 hcb.le⟩ = 0) :
    W1p.glueAt hac hcb u₁ u₂ hmatch ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p := by
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp (hac.trans hcb),
    W1p.intervalTraceL_apply, Prod.mk_eq_zero]
  exact ⟨(W1p.intervalRepresentativeL_glueAt_of_le hac hcb u₁ u₂ hmatch hac.le).trans ha,
    (W1p.intervalRepresentativeL_glueAt_of_ge hac hcb u₁ u₂ hmatch hcb.le).trans hb⟩

end TauCeti.W1p

end W1pGlueDef

section TentFunction

variable {δ : ℝ}

private def tentLeftPiece (c δ : ℝ) : W1p volume ⟨Ioo (c - δ) c, isOpen_Ioo⟩ p :=
  δ⁻¹ • (W1p.intervalCoord - W1p.const (c - δ))

private def tentRightPiece (c δ : ℝ) : W1p volume ⟨Ioo c (c + δ), isOpen_Ioo⟩ p :=
  (-δ⁻¹) • (W1p.intervalCoord - W1p.const (c + δ))

private lemma intervalRepresentativeL_tentLeftPiece (hδ : 0 < δ) (t : Icc (c - δ) c) :
    W1p.intervalRepresentativeL (sub_lt_self c hδ) (tentLeftPiece (p := p) c δ) t =
      (t.1 - (c - δ)) / δ := by
  simp only [tentLeftPiece, map_smul, map_sub, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    W1p.intervalRepresentativeL_intervalCoord, W1p.intervalRepresentativeL_const,
    ContinuousMap.const_apply, smul_eq_mul]
  ring

private lemma intervalRepresentativeL_tentRightPiece (hδ : 0 < δ) (t : Icc c (c + δ)) :
    W1p.intervalRepresentativeL (lt_add_of_pos_right c hδ) (tentRightPiece (p := p) c δ) t =
      (c + δ - t.1) / δ := by
  simp only [tentRightPiece, map_smul, map_sub, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    W1p.intervalRepresentativeL_intervalCoord, W1p.intervalRepresentativeL_const,
    ContinuousMap.const_apply, smul_eq_mul]
  ring

private lemma tentPieces_match (hδ : 0 < δ) :
    W1p.intervalRepresentativeL (sub_lt_self c hδ) (tentLeftPiece (p := p) c δ)
        ⟨c, right_mem_Icc.2 (sub_le_self c hδ.le)⟩ =
      W1p.intervalRepresentativeL (lt_add_of_pos_right c hδ) (tentRightPiece (p := p) c δ)
        ⟨c, left_mem_Icc.2 (le_add_of_nonneg_right hδ.le)⟩ := by
  rw [intervalRepresentativeL_tentLeftPiece hδ, intervalRepresentativeL_tentRightPiece hδ]
  simp only [sub_sub_cancel, add_sub_cancel_left]

private lemma gradient_tentLeftPiece_ae (c δ : ℝ) :
    (W1p.gradient (tentLeftPiece (p := p) c δ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (c - δ) c)]
      fun _ ↦ δ⁻¹ := by
  rw [tentLeftPiece, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, W1p.gradient_sub,
    W1p.gradient_const, sub_zero]
  filter_upwards [Lp.coeFn_smul δ⁻¹
      (W1p.gradient (W1p.intervalCoord (a := c - δ) (b := c) (p := p))),
    W1p.gradient_intervalCoord (a := c - δ) (b := c) (p := p)] with x hsmul hc
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hc, mul_one]

private lemma gradient_tentRightPiece_ae (c δ : ℝ) :
    (W1p.gradient (tentRightPiece (p := p) c δ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c (c + δ))]
      fun _ ↦ -δ⁻¹ := by
  rw [tentRightPiece, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, W1p.gradient_sub,
    W1p.gradient_const, sub_zero]
  filter_upwards [Lp.coeFn_smul (-δ⁻¹)
      (W1p.gradient (W1p.intervalCoord (a := c) (b := c + δ) (p := p))),
    W1p.gradient_intervalCoord (a := c) (b := c + δ) (p := p)] with x hsmul hc
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hc, mul_one]

private def tentLocal (hp : p ≠ ⊤) (hδ : 0 < δ) (c : ℝ) :
    W1p0 volume ⟨Ioo (c - δ) (c + δ), isOpen_Ioo⟩ p :=
  ⟨W1p.glueAt (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)
      (tentLeftPiece c δ) (tentRightPiece c δ) (tentPieces_match hδ),
    W1p.glueAt_mem_w1p0Submodule (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)
      (tentLeftPiece c δ) (tentRightPiece c δ) (tentPieces_match hδ) hp
      (by rw [intervalRepresentativeL_tentLeftPiece hδ]; simp)
      (by rw [intervalRepresentativeL_tentRightPiece hδ]; simp)⟩

namespace TauCeti.W1p0

/-- **Symmetric piecewise-affine tent function in `W^{1,p}_0(a, b)` (`1 ≤ p < ∞`).**
For `0 < δ` with `a ≤ c - δ` and `c + δ ≤ b`, `W1p0.tent hp hδ hL hR` is the element of
`W^{1,p}_0(a, b)` represented continuously on `[a, b]` by `x ↦ max (1 - |x - c| / δ) 0`, with
weak derivative `δ⁻¹ 1_{(c - δ, c)} - δ⁻¹ 1_{(c, c + δ)}`. -/
def tent (hp : p ≠ ⊤) (hδ : 0 < δ) (hL : a ≤ c - δ) (hR : c + δ ≤ b) :
    W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  W1p0.extendByZeroL (Ioo_subset_Ioo hL hR) (tentLocal hp hδ c)

/-- On `[a, b]`, the continuous representative of `W1p0.tent` is `t ↦ max (1 - |t - c| / δ) 0`. -/
theorem intervalRepresentativeL_tent (hp : p ≠ ⊤) (hδ : 0 < δ) (hL : a ≤ c - δ)
    (hR : c + δ ≤ b) (t : Icc a b) :
    W1p.intervalRepresentativeL (hL.trans_lt ((sub_lt_self c hδ).trans
        ((lt_add_of_pos_right c hδ).trans_le hR)))
        (W1p0.tent (p := p) hp hδ hL hR).1 t =
      max (1 - |t.1 - c| / δ) 0 := by
  have hsub : c - δ < c + δ := (sub_lt_self c hδ).trans (lt_add_of_pos_right c hδ)
  have hleO : (⟨Ioo (c - δ) (c + δ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hL hR
  dsimp only [W1p0.tent, tentLocal]
  by_cases hlt : t.1 ≤ c - δ
  · rw [W1p0.intervalRepresentativeL_extendByZeroL_of_le hL hsub hR hleO _ hlt]
    exact (max_eq_right (by
      rw [abs_of_nonpos (by linarith), sub_nonpos, one_le_div hδ]; linarith)).symm
  · by_cases hgt : c + δ ≤ t.1
    · rw [W1p0.intervalRepresentativeL_extendByZeroL_of_ge hL hsub hR hleO _ hgt]
      exact (max_eq_right (by
        rw [abs_of_nonneg (by linarith), sub_nonpos, one_le_div hδ]; linarith)).symm
    · push Not at hlt hgt
      rw [W1p0.intervalRepresentativeL_extendByZeroL_of_mem hL hsub hR hleO _ ⟨hlt.le, hgt.le⟩]
      rcases le_total t.1 c with htc | hct
      · rw [W1p.intervalRepresentativeL_glueAt_of_le (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)
          _ _ _ htc, intervalRepresentativeL_tentLeftPiece hδ, abs_of_nonpos (sub_nonpos.2 htc)]
        have hEq : (t.1 - (c - δ)) / δ = 1 - -(t.1 - c) / δ := by field_simp [hδ.ne']; ring
        rw [← hEq, max_eq_left (div_nonneg (by linarith) hδ.le)]
      · rw [W1p.intervalRepresentativeL_glueAt_of_ge (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)
          _ _ _ hct, intervalRepresentativeL_tentRightPiece hδ, abs_of_nonneg (sub_nonneg.2 hct)]
        have hEq : (c + δ - t.1) / δ = 1 - (t.1 - c) / δ := by field_simp [hδ.ne']; ring
        rw [← hEq, max_eq_left (div_nonneg (by linarith) hδ.le)]

/-- The continuous representative of `W1p0.tent` is everywhere nonnegative on `[a, b]`. -/
theorem intervalRepresentativeL_tent_nonneg (hp : p ≠ ⊤) (hδ : 0 < δ)
    (hL : a ≤ c - δ) (hR : c + δ ≤ b) (t : Icc a b) :
    0 ≤ W1p.intervalRepresentativeL (hL.trans_lt ((sub_lt_self c hδ).trans
        ((lt_add_of_pos_right c hδ).trans_le hR)))
        (W1p0.tent (p := p) hp hδ hL hR).1 t := by
  rw [W1p0.intervalRepresentativeL_tent]; exact le_max_right _ _

/-- The continuous representative of `W1p0.tent` is bounded above by `1` on `[a, b]`. -/
theorem intervalRepresentativeL_tent_le_one (hp : p ≠ ⊤) (hδ : 0 < δ)
    (hL : a ≤ c - δ) (hR : c + δ ≤ b) (t : Icc a b) :
    W1p.intervalRepresentativeL (hL.trans_lt ((sub_lt_self c hδ).trans
        ((lt_add_of_pos_right c hδ).trans_le hR)))
        (W1p0.tent (p := p) hp hδ hL hR).1 t ≤ 1 := by
  rw [W1p0.intervalRepresentativeL_tent]
  exact max_le (sub_le_self 1 (div_nonneg (abs_nonneg _) hδ.le)) zero_le_one

/-- Almost everywhere on `(a, b)`, the value of `W1p0.tent` is `max (1 - |x - c| / δ) 0`. -/
theorem value_tent_ae (hp : p ≠ ⊤) (hδ : 0 < δ) (hL : a ≤ c - δ) (hR : c + δ ≤ b) :
    (W1p.value (W1p0.tent (p := p) hp hδ hL hR).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ max (1 - |x - c| / δ) 0 := by
  have hab : a < b :=
    hL.trans_lt ((sub_lt_self c hδ).trans ((lt_add_of_pos_right c hδ).trans_le hR))
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (W1p0.tent (p := p) hp hδ hL hR).1,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  rw [hx, W1p0.intervalRepresentativeL_tent,
    congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hxab))]

/-- Almost everywhere on `(a, b)`, the weak gradient of `W1p0.tent` is
`δ⁻¹ 1_{(c - δ, c)} - δ⁻¹ 1_{(c, c + δ)}`. -/
theorem gradient_tent_ae (hp : p ≠ ⊤) (hδ : 0 < δ) (hL : a ≤ c - δ) (hR : c + δ ≤ b) :
    (W1p.gradient (W1p0.tent (p := p) hp hδ hL hR).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo (c - δ) c).indicator (fun _ ↦ δ⁻¹) + (Ioo c (c + δ)).indicator (fun _ ↦ -δ⁻¹) := by
  have hga := (ae_restrict_iff' measurableSet_Ioo).1 (W1p.gradient_glueAt_ae_indicator
    (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)
    (tentLeftPiece (p := p) c δ) (tentRightPiece (p := p) c δ) (tentPieces_match hδ))
  have hL_ae := (ae_restrict_iff' measurableSet_Ioo).1 (gradient_tentLeftPiece_ae (p := p) c δ)
  have hR_ae := (ae_restrict_iff' measurableSet_Ioo).1 (gradient_tentRightPiece_ae (p := p) c δ)
  have hsub : (⟨Ioo (c - δ) (c + δ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hL hR
  dsimp only [W1p0.tent]
  filter_upwards [W1p0.gradient_extendByZeroL_ae (p := p) hsub (tentLocal hp hδ c),
    ae_restrict_of_ae hga, ae_restrict_of_ae hL_ae, ae_restrict_of_ae hR_ae] with x h1 h2 h3 h4
  change W1p.gradient (W1p0.extendByZeroL hsub (tentLocal hp hδ c)).1 x = _
  dsimp only [Opens.coe_mk] at h1; rw [h1]
  by_cases hx : x ∈ Ioo (c - δ) (c + δ)
  · rw [indicator_of_mem hx]; dsimp only [tentLocal]; rw [h2 hx, Pi.add_apply, Pi.add_apply]
    congr 1
    · by_cases hxL : x ∈ Ioo (c - δ) c
      · rw [indicator_of_mem hxL, indicator_of_mem hxL, h3 hxL]
      · rw [indicator_of_notMem hxL, indicator_of_notMem hxL]
    · by_cases hxR : x ∈ Ioo c (c + δ)
      · rw [indicator_of_mem hxR, indicator_of_mem hxR, h4 hxR]
      · rw [indicator_of_notMem hxR, indicator_of_notMem hxR]
  · have hxL : x ∉ Ioo (c - δ) c := fun h ↦ hx ⟨h.1, h.2.trans (lt_add_of_pos_right c hδ)⟩
    have hxR : x ∉ Ioo c (c + δ) := fun h ↦ hx ⟨(sub_lt_self c hδ).trans h.1, h.2⟩
    rw [indicator_of_notMem hx, Pi.add_apply, indicator_of_notMem hxL,
      indicator_of_notMem hxR, add_zero]

/-- Exact pairing of an integrable function `g` with the weak gradient of `W1p0.tent`:
`∫_{(a, b)} g * tent' = δ⁻¹ ∫_{c - δ}^c g - δ⁻¹ ∫_c^{c + δ} g`. -/
theorem setIntegral_mul_gradient_tent (hp : p ≠ ⊤) (hδ : 0 < δ)
    (hL : a ≤ c - δ) (hR : c + δ ≤ b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (c - δ) (c + δ)) volume) :
    ∫ x in Ioo a b, g x * W1p.gradient (W1p0.tent (p := p) hp hδ hL hR).1 x =
      δ⁻¹ * (∫ x in (c - δ)..c, g x) - δ⁻¹ * (∫ x in c..(c + δ), g x) := by
  have hsubL : Ioo (c - δ) c ⊆ Ioo a b :=
    Ioo_subset_Ioo hL ((le_add_of_nonneg_right hδ.le).trans hR)
  have hsubR : Ioo c (c + δ) ⊆ Ioo a b := Ioo_subset_Ioo (hL.trans (sub_le_self c hδ.le)) hR
  have hintL : IntegrableOn ((Ioo (c - δ) c).indicator (fun x ↦ g x * δ⁻¹)) (Ioo a b) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsubL]
    exact (hg.mono_set (Ioo_subset_Ioo_right (le_add_of_nonneg_right hδ.le))).mul_const δ⁻¹
  have hintR :
      IntegrableOn ((Ioo c (c + δ)).indicator (fun x ↦ g x * (-δ⁻¹))) (Ioo a b) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsubR]
    exact (hg.mono_set (Ioo_subset_Ioo_left (sub_le_self c hδ.le))).mul_const (-δ⁻¹)
  have hae : (fun x ↦ g x * W1p.gradient (W1p0.tent (p := p) hp hδ hL hR).1 x)
      =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (Ioo (c - δ) c).indicator (fun y ↦ g y * δ⁻¹) x +
        (Ioo c (c + δ)).indicator (fun y ↦ g y * (-δ⁻¹)) x := by
    filter_upwards [W1p0.gradient_tent_ae (p := p) hp hδ hL hR] with x hx
    rw [hx, Pi.add_apply, mul_add]
    congr 1
    · by_cases h : x ∈ Ioo (c - δ) c <;> simp [h]
    · by_cases h : x ∈ Ioo c (c + δ) <;> simp [h]
  rw [integral_congr_ae hae, integral_add hintL hintR,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsubL, Measure.restrict_restrict_of_subset hsubR,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    intervalIntegral.integral_of_le (sub_le_self c hδ.le),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hδ.le),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  ring

/-- `L^∞` pairing bound for `W1p0.tent`: if `|z x| ≤ M` a.e. on `(a, b)` with `0 ≤ M`, then
`|∫_{(a, b)} z * tent| ≤ 2 * M * δ`. -/
theorem abs_setIntegral_mul_value_tent_le (hp : p ≠ ⊤) (hδ : 0 < δ)
    (hL : a ≤ c - δ) (hR : c + δ ≤ b) {M : ℝ} (hM : 0 ≤ M) {z : ℝ → ℝ}
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M) :
    |∫ x in Ioo a b, z x * W1p.value (W1p0.tent (p := p) hp hδ hL hR).1 x| ≤ 2 * M * δ := by
  have hsub : Ioo (c - δ) (c + δ) ⊆ Ioo a b := Ioo_subset_Ioo hL hR
  have hsupp : (fun x ↦ z x * W1p.value (W1p0.tent (p := p) hp hδ hL hR).1 x)
      =ᵐ[volume.restrict (Ioo a b)]
      (Ioo (c - δ) (c + δ)).indicator (fun x ↦ z x * max (1 - |x - c| / δ) 0) := by
    filter_upwards [W1p0.value_tent_ae (p := p) hp hδ hL hR] with x hx
    rw [hx]
    by_cases hxI : x ∈ Ioo (c - δ) (c + δ)
    · rw [indicator_of_mem hxI]
    · rw [indicator_of_notMem hxI, max_eq_right (by
        rw [sub_nonpos, one_le_div hδ, le_abs]; by_contra h; push Not at h
        exact hxI ⟨by linarith, by linarith⟩), mul_zero]
  rw [integral_congr_ae hsupp, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub]
  have hpt : ∀ᵐ x ∂volume.restrict (Ioo (c - δ) (c + δ)),
      ‖z x * max (1 - |x - c| / δ) 0‖ ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz_bound] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (1 - |x - c| / δ) 0)]
    exact (mul_le_mul hx (max_le (sub_le_self 1 (div_nonneg (abs_nonneg _) hδ.le))
      zero_le_one) (le_max_right _ _) hM).trans_eq (mul_one M)
  have hnorm := norm_setIntegral_le_of_norm_le_const_ae
    (measure_Ioo_lt_top (μ := volume) (a := c - δ) (b := c + δ)) hpt
  rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le (by linarith)] at hnorm
  linarith

end TauCeti.W1p0

end TentFunction

end W1pGluing

/-! ### Section 3: Interior-Point Gluing in `W^{2,p}` -/

section W2pGluing

variable {a b c d : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.Wkp

/-- Restricting a `W^{2,p}(a, b)` function to `(c, d)` commutes with `Wkp.derivW1pL`. -/
theorem derivW1pL_restrictL
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivW1pL c d p (Wkp.restrictL hsub 2 u) = W1p.restrictL hsub (Wkp.derivW1pL a b p u) := by
  apply W1p.ext_value; apply Lp.ext
  rw [Wkp.value_derivW1pL, Wkp.lowerOrder_restrictL hsub 1 u, Wkp.restrictL_one]
  refine (W1p.gradient_restrictL_ae hsub (Wkp.lowerOrder 1 u)).trans ?_
  rw [← Wkp.value_derivW1pL u]
  exact (W1p.value_restrictL_ae hsub (Wkp.derivW1pL a b p u)).symm

/-- Restricting a `W^{2,p}(a, b)` function to `(c, d)` restricts its continuous first-derivative
representative from `[a, b]` to `[c, d]`. -/
theorem derivIntervalRepresentativeL_restrictL (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hsub : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (t : Icc c d) :
    Wkp.derivIntervalRepresentativeL hcd (Wkp.restrictL hsub 2 u) t =
      Wkp.derivIntervalRepresentativeL (hac.trans_lt (hcd.trans_le hdb)) u
        ⟨t.1, hac.trans t.2.1, t.2.2.trans hdb⟩ := by
  rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivW1pL_restrictL hsub u,
    W1p.intervalRepresentativeL_restrictL hac hcd hdb hsub, Wkp.derivIntervalRepresentativeL_def]

end TauCeti.Wkp

/-- Helper: on `[a, b]` (`a < b`), any `u ∈ W^{2,p}(a, b)` has `C¹([a, b])` canonical
representative whose derivative within `[a, b]` equals `Wkp.derivIntervalRepresentativeL hab u`. -/
private lemma contDiffOn_Icc_and_derivWithin_intervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ContDiffOn ℝ 1
        (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
        (Icc a b) ∧
      EqOn (derivWithin
          (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
          (Icc a b))
        (fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)) (Icc a b) := by
  set F : ℝ → ℝ :=
    fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)
  have hGcont : ContinuousOn G (Icc a b) :=
    ((Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
  have hprim : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, G s := fun t ht ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    have hint :
        ∫ s in a..t, (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) s = ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u),
        volume.ae_ne b] with s hs hsb hsI
      rw [uIoc_of_le ht.1] at hsI
      exact hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans ht.2) hsb⟩
    simp only [F, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), projIcc_of_mem hab.le ht]
    linarith
  obtain ⟨H, _, hHderiv, hHinc⟩ := TauCeti.intervalIntegral.exists_continuous_primitive_Icc hGcont
  have hFH : EqOn F (fun t ↦ F a + (H t - H a)) (Icc a b) := fun t ht ↦ by
    rw [hprim t ht, ← hHinc a (left_mem_Icc.2 hab.le) t ht]
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt F (G t) (Icc a b) t := fun t ht ↦
    (by simpa using ((hHderiv t ht).sub_const (H a)).const_add (F a) :
      HasDerivAt (fun x ↦ F a + (H x - H a)) (G t) t).hasDerivWithinAt.congr hFH (hFH ht)
  have hEq : EqOn (derivWithin F (Icc a b)) G (Icc a b) := fun t ht ↦
    (hderiv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  refine ⟨?_, hEq⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, by simp,
    by rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]; exact hGcont.congr hEq⟩

namespace TauCeti.Wkp

/-- The canonical continuous representative of any `u ∈ W^{2,p}(a, b)` belongs to `C¹([a, b])`. -/
theorem contDiffOn_Icc_intervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ContDiffOn ℝ 1
      (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
      (Icc a b) :=
  (contDiffOn_Icc_and_derivWithin_intervalRepresentativeL hab u).1

/-- On `[a, b]`, `derivWithin` of the canonical representative of `u ∈ W^{2,p}(a, b)` agrees with
`Wkp.derivIntervalRepresentativeL hab u`. -/
theorem derivWithin_Icc_intervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin
        (fun s ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le s))
        (Icc a b) t =
      Wkp.derivIntervalRepresentativeL hab u ⟨t, ht⟩ := by
  simpa only [projIcc_of_mem hab.le ht] using
    (contDiffOn_Icc_and_derivWithin_intervalRepresentativeL hab u).2 ht

/-- Two `W^{2,p}(a, b)` functions agreeing on `(a, c)` and `(c, b)` (`a < c < b`) are equal. -/
theorem ext_of_restrictL_split (hac : a < c) (hcb : c < b)
    {hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hL : Wkp.restrictL hsubL 2 u = Wkp.restrictL hsubL 2 v)
    (hR : Wkp.restrictL hsubR 2 u = Wkp.restrictL hsubR 2 v) : u = v := by
  apply Wkp.ext_lowerOrder 1
  apply W1p.ext_of_restrictL_split hac hcb (hsubL := hsubL) (hsubR := hsubR)
  · have h := congrArg (Wkp.lowerOrder 1) hL
    rwa [Wkp.lowerOrder_restrictL hsubL 1 u, Wkp.lowerOrder_restrictL hsubL 1 v,
      Wkp.restrictL_one] at h
  · have h := congrArg (Wkp.lowerOrder 1) hR
    rwa [Wkp.lowerOrder_restrictL hsubR 1 u, Wkp.lowerOrder_restrictL hsubR 1 v,
      Wkp.restrictL_one] at h

end TauCeti.Wkp

private def smulOneCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)

section W2pGlueDef

variable (hac : a < c) (hcb : c < b)
  (u₁ : Wkp volume ⟨Ioo a c, isOpen_Ioo⟩ p 2)
  (u₂ : Wkp volume ⟨Ioo c b, isOpen_Ioo⟩ p 2)
  (hval : W1p.intervalRepresentativeL hac (Wkp.lowerOrder 1 u₁) ⟨c, right_mem_Icc.2 hac.le⟩ =
    W1p.intervalRepresentativeL hcb (Wkp.lowerOrder 1 u₂) ⟨c, left_mem_Icc.2 hcb.le⟩)
  (hderiv : Wkp.derivIntervalRepresentativeL hac u₁ ⟨c, right_mem_Icc.2 hac.le⟩ =
    Wkp.derivIntervalRepresentativeL hcb u₂ ⟨c, left_mem_Icc.2 hcb.le⟩)

include hderiv in
private lemma hderiv_w1p :
    W1p.intervalRepresentativeL hac (Wkp.derivW1pL a c p u₁) ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb (Wkp.derivW1pL c b p u₂) ⟨c, left_mem_Icc.2 hcb.le⟩ := by
  rw [← Wkp.derivIntervalRepresentativeL_def, ← Wkp.derivIntervalRepresentativeL_def]
  exact hderiv

private lemma glueTwoAt_gradient_ae_eq_value :
    (W1p.gradient (W1p.glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
      W1p.value (W1p.glueAt hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
        (hderiv_w1p hac hcb u₁ u₂ hderiv)) := by
  refine ae_restrict_Ioo_split (c := c) ?_ ?_
  · filter_upwards [W1p.gradient_glueAt_ae_left hac hcb (Wkp.lowerOrder 1 u₁)
        (Wkp.lowerOrder 1 u₂) hval,
      W1p.value_glueAt_ae_left hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
        (hderiv_w1p hac hcb u₁ u₂ hderiv)] with x h1 h2
    rw [h1, h2, Wkp.value_derivW1pL]
  · filter_upwards [W1p.gradient_glueAt_ae_right hac hcb (Wkp.lowerOrder 1 u₁)
        (Wkp.lowerOrder 1 u₂) hval,
      W1p.value_glueAt_ae_right hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
        (hderiv_w1p hac hcb u₁ u₂ hderiv)] with x h1 h2
    rw [h1, h2, Wkp.value_derivW1pL]

private lemma hasWeakFDerivOn_glueTwoAt :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.iteratedGradient 0
        (W1p.glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval :
          Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1))
      (smulOneCLM.compLpL p (volume.restrict (Ioo a b))
        (W1p.gradient (W1p.glueAt hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
          (hderiv_w1p hac hcb u₁ u₂ hderiv)))) := by
  let v := W1p.glueAt hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
    (hderiv_w1p hac hcb u₁ u₂ hderiv)
  rw [Wkp.iteratedGradient_zero
    (W1p.glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval :
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1)]
  refine ((W1p.hasWeakFDerivOn v).congr_ae
    (glueTwoAt_gradient_ae_eq_value hac hcb u₁ u₂ hval hderiv).symm).congr_ae_deriv ?_
  filter_upwards [smulOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (W1p.gradient v)] with x hx
  rw [hx]; ext
  simp [smulOneCLM, innerSL_apply_apply, RCLike.inner_apply]

namespace TauCeti.Wkp

/-- **Interior-point gluing in `W^{2,p}`.** Given `a < c < b`, `1 ≤ p ≤ ∞`, and functions
`u₁ ∈ W^{2,p}(a, c)` and `u₂ ∈ W^{2,p}(c, b)` whose continuous representatives and continuous
first-derivative representatives both agree at `c`, `Wkp.glueTwoAt` is the unique element of
`W^{2,p}(a, b)` restricting to `u₁` on `(a, c)` and to `u₂` on `(c, b)`. -/
def glueTwoAt : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  Wkp.mk 0
    (W1p.glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval)
    (smulOneCLM.compLpL p (volume.restrict (Ioo a b))
      (W1p.gradient (W1p.glueAt hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
        (hderiv_w1p hac hcb u₁ u₂ hderiv))))
    (hasWeakFDerivOn_glueTwoAt hac hcb u₁ u₂ hval hderiv)

/-- The first-order part of `Wkp.glueTwoAt` is `W1p.glueAt` of the first-order parts. -/
@[simp]
theorem lowerOrder_glueTwoAt :
    Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) =
      W1p.glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval :=
  Wkp.lowerOrder_mk 0 _ _ _

/-- The `W^{1,p}` first derivative of `Wkp.glueTwoAt` is `W1p.glueAt` of the first derivatives. -/
theorem derivW1pL_glueTwoAt :
    Wkp.derivW1pL a b p (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) =
      W1p.glueAt hac hcb (Wkp.derivW1pL a c p u₁) (Wkp.derivW1pL c b p u₂)
        (by rw [← Wkp.derivIntervalRepresentativeL_def, ← Wkp.derivIntervalRepresentativeL_def]
            exact hderiv) := by
  apply W1p.ext_value; apply Lp.ext
  rw [Wkp.value_derivW1pL, Wkp.lowerOrder_glueTwoAt]
  exact glueTwoAt_gradient_ae_eq_value hac hcb u₁ u₂ hval hderiv

/-- Restricting `Wkp.glueTwoAt` to `(a, c)` recovers `u₁`. -/
theorem restrictL_left_glueTwoAt
    (hsub : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    Wkp.restrictL hsub 2 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) = u₁ := by
  apply Wkp.ext_lowerOrder 1
  rw [Wkp.lowerOrder_restrictL hsub 1, Wkp.restrictL_one, Wkp.lowerOrder_glueTwoAt]
  exact W1p.restrictL_left_glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval hsub

/-- Restricting `Wkp.glueTwoAt` to `(c, b)` recovers `u₂`. -/
theorem restrictL_right_glueTwoAt
    (hsub : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    Wkp.restrictL hsub 2 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) = u₂ := by
  apply Wkp.ext_lowerOrder 1
  rw [Wkp.lowerOrder_restrictL hsub 1, Wkp.restrictL_one, Wkp.lowerOrder_glueTwoAt]
  exact W1p.restrictL_right_glueAt hac hcb (Wkp.lowerOrder 1 u₁) (Wkp.lowerOrder 1 u₂) hval hsub

/-- On `[a, c]`, the continuous representative of `Wkp.glueTwoAt` agrees with that of `u₁`. -/
theorem intervalRepresentativeL_glueTwoAt_of_le {t : Icc a b} (ht : t.1 ≤ c) :
    W1p.intervalRepresentativeL (hac.trans hcb)
        (Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv)) t =
      W1p.intervalRepresentativeL hac (Wkp.lowerOrder 1 u₁) ⟨t.1, t.2.1, ht⟩ := by
  rw [Wkp.lowerOrder_glueTwoAt, W1p.intervalRepresentativeL_glueAt_of_le hac hcb _ _ hval ht]

/-- On `[c, b]`, the continuous representative of `Wkp.glueTwoAt` agrees with that of `u₂`. -/
theorem intervalRepresentativeL_glueTwoAt_of_ge {t : Icc a b} (ht : c ≤ t.1) :
    W1p.intervalRepresentativeL (hac.trans hcb)
        (Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv)) t =
      W1p.intervalRepresentativeL hcb (Wkp.lowerOrder 1 u₂) ⟨t.1, ht, t.2.2⟩ := by
  rw [Wkp.lowerOrder_glueTwoAt, W1p.intervalRepresentativeL_glueAt_of_ge hac hcb _ _ hval ht]

/-- On `[a, c]`, the continuous first-derivative representative of `Wkp.glueTwoAt` agrees with
that of `u₁`. -/
theorem derivIntervalRepresentativeL_glueTwoAt_of_le {t : Icc a b} (ht : t.1 ≤ c) :
    Wkp.derivIntervalRepresentativeL (hac.trans hcb)
        (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) t =
      Wkp.derivIntervalRepresentativeL hac u₁ ⟨t.1, t.2.1, ht⟩ := by
  rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivW1pL_glueTwoAt,
    W1p.intervalRepresentativeL_glueAt_of_le hac hcb _ _ _ ht,
    ← Wkp.derivIntervalRepresentativeL_def]

/-- On `[c, b]`, the continuous first-derivative representative of `Wkp.glueTwoAt` agrees with
that of `u₂`. -/
theorem derivIntervalRepresentativeL_glueTwoAt_of_ge {t : Icc a b} (ht : c ≤ t.1) :
    Wkp.derivIntervalRepresentativeL (hac.trans hcb)
        (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) t =
      Wkp.derivIntervalRepresentativeL hcb u₂ ⟨t.1, ht, t.2.2⟩ := by
  rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivW1pL_glueTwoAt,
    W1p.intervalRepresentativeL_glueAt_of_ge hac hcb _ _ _ ht,
    ← Wkp.derivIntervalRepresentativeL_def]

/-- The canonical continuous representative of `Wkp.glueTwoAt` is `C¹([a, b])`. -/
theorem contDiffOn_Icc_intervalRepresentativeL_glueTwoAt :
    ContDiffOn ℝ 1
      (fun t ↦ W1p.intervalRepresentativeL (hac.trans hcb)
        (Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv))
        (projIcc a b (hac.trans hcb).le t))
      (Icc a b) :=
  Wkp.contDiffOn_Icc_intervalRepresentativeL (hac.trans hcb) _

/-- On `[a, c]`, `derivWithin` of the canonical representative of `Wkp.glueTwoAt` agrees with
`Wkp.derivIntervalRepresentativeL hac u₁`. -/
theorem derivWithin_Icc_intervalRepresentativeL_glueTwoAt_of_le {t : ℝ} (ht : t ∈ Icc a c) :
    derivWithin
        (fun s ↦ W1p.intervalRepresentativeL (hac.trans hcb)
          (Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv))
          (projIcc a b (hac.trans hcb).le s))
        (Icc a b) t =
      Wkp.derivIntervalRepresentativeL hac u₁ ⟨t, ht⟩ := by
  rw [Wkp.derivWithin_Icc_intervalRepresentativeL (hac.trans hcb) _ ⟨ht.1, ht.2.trans hcb.le⟩,
    Wkp.derivIntervalRepresentativeL_glueTwoAt_of_le hac hcb u₁ u₂ hval hderiv ht.2]

/-- On `[c, b]`, `derivWithin` of the canonical representative of `Wkp.glueTwoAt` agrees with
`Wkp.derivIntervalRepresentativeL hcb u₂`. -/
theorem derivWithin_Icc_intervalRepresentativeL_glueTwoAt_of_ge {t : ℝ} (ht : t ∈ Icc c b) :
    derivWithin
        (fun s ↦ W1p.intervalRepresentativeL (hac.trans hcb)
          (Wkp.lowerOrder 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv))
          (projIcc a b (hac.trans hcb).le s))
        (Icc a b) t =
      Wkp.derivIntervalRepresentativeL hcb u₂ ⟨t, ht⟩ := by
  rw [Wkp.derivWithin_Icc_intervalRepresentativeL (hac.trans hcb) _ ⟨hac.le.trans ht.1, ht.2⟩,
    Wkp.derivIntervalRepresentativeL_glueTwoAt_of_ge hac hcb u₁ u₂ hval hderiv ht.1]

/-- The weak second derivative of `Wkp.glueTwoAt` agrees almost everywhere on `(a, c)` with that
of `u₁`. -/
theorem iteratedGradient_glueTwoAt_ae_left :
    (Wkp.iteratedGradient 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) : ℝ → ℝ →L[ℝ] ℝ)
      =ᵐ[volume.restrict (Ioo a c)] Wkp.iteratedGradient 1 u₁ := by
  have hsub : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_right hcb.le
  have h := Wkp.iteratedGradient_restrictL_ae hsub 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv)
  rw [Wkp.restrictL_left_glueTwoAt] at h; exact h.symm

/-- The weak second derivative of `Wkp.glueTwoAt` agrees almost everywhere on `(c, b)` with that
of `u₂`. -/
theorem iteratedGradient_glueTwoAt_ae_right :
    (Wkp.iteratedGradient 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv) : ℝ → ℝ →L[ℝ] ℝ)
      =ᵐ[volume.restrict (Ioo c b)] Wkp.iteratedGradient 1 u₂ := by
  have hsub : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo_left hac.le
  have h := Wkp.iteratedGradient_restrictL_ae hsub 1 (Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv)
  rw [Wkp.restrictL_right_glueTwoAt] at h; exact h.symm

/-- Uniqueness of `Wkp.glueTwoAt`: any `w ∈ W^{2,p}(a, b)` restricting to `u₁` on `(a, c)` and
to `u₂` on `(c, b)` equals `Wkp.glueTwoAt`. -/
theorem eq_glueTwoAt_of_restrictL_eq
    {hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩}
    {w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hL : Wkp.restrictL hsubL 2 w = u₁) (hR : Wkp.restrictL hsubR 2 w = u₂) :
    w = Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv :=
  Wkp.ext_of_restrictL_split hac hcb
    (hL.trans (Wkp.restrictL_left_glueTwoAt hac hcb u₁ u₂ hval hderiv hsubL).symm)
    (hR.trans (Wkp.restrictL_right_glueTwoAt hac hcb u₁ u₂ hval hderiv hsubR).symm)

include hac hcb hval hderiv in
/-- Existence and uniqueness of the interior-point glued function in `W^{2,p}(a, b)`. -/
theorem existsUnique_glueTwoAt
    (hsubL : (⟨Ioo a c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩)
    (hsubR : (⟨Ioo c b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) :
    ∃! u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.restrictL hsubL 2 u = u₁ ∧ Wkp.restrictL hsubR 2 u = u₂ :=
  ⟨Wkp.glueTwoAt hac hcb u₁ u₂ hval hderiv,
    ⟨Wkp.restrictL_left_glueTwoAt hac hcb u₁ u₂ hval hderiv hsubL,
      Wkp.restrictL_right_glueTwoAt hac hcb u₁ u₂ hval hderiv hsubR⟩,
    fun _ ⟨hL, hR⟩ ↦ Wkp.eq_glueTwoAt_of_restrictL_eq hac hcb u₁ u₂ hval hderiv hL hR⟩

end TauCeti.Wkp

end W2pGlueDef

end W2pGluing

/-! ### Section 4: Stampacchia Level-Set Vanishing and Nonnegative Test-Function Positivity -/

section LevelSetGeneral

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p

/-- **Stampacchia level-set vanishing on finite-measure domains for all `1 ≤ p ≤ ∞`.**
On an open set `Ω` with `μ(Ω) < ∞`, the weak gradient of any `u ∈ W^{1,p}(Ω, μ)` vanishes almost
everywhere on every level set `{u = c}`. -/
theorem gradient_ae_eq_zero_on_level_set_of_measure_ne_top (hfin : mu Omega ≠ ⊤)
    (u : W1p mu Omega p) (c : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = c → W1p.gradient u x = 0 := by
  let u₁ : W1p mu Omega 1 := W1p.exponentInclusionL hfin (Fact.out : (1 : ℝ≥0∞) ≤ p) u
  filter_upwards [W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u₁ c,
    W1p.value_exponentInclusionL_ae hfin (Fact.out : (1 : ℝ≥0∞) ≤ p) u,
    W1p.gradient_exponentInclusionL_ae hfin (Fact.out : (1 : ℝ≥0∞) ≤ p) u]
    with x hx hv hg hval
  rw [← hg]; exact hx (hv.trans hval)

/-- **Stampacchia level-set vanishing in `W^{1,∞}(Ω, μ)`.** On an open set `Ω` with `μ(Ω) < ∞`,
the weak gradient of any `u ∈ W^{1,∞}(Ω, μ)` vanishes almost everywhere on every level set
`{u = c}`. -/
theorem gradient_ae_eq_zero_on_level_set_top (hfin : mu Omega ≠ ⊤)
    (u : W1p mu Omega ⊤) (c : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = c → W1p.gradient u x = 0 :=
  W1p.gradient_ae_eq_zero_on_level_set_of_measure_ne_top hfin u c

/-- On a finite-measure open set `Ω`, for any `1 ≤ p ≤ ∞` (including `p = ∞`), weak gradients of
`u, v ∈ W^{1,p}(Ω, μ)` agree almost everywhere on `{u = v}`. -/
theorem gradient_ae_eq_on_eq_of_measure_ne_top (hfin : mu Omega ≠ ⊤)
    (u v : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x = W1p.value v x → W1p.gradient u x = W1p.gradient v x := by
  have hgrad : (W1p.gradient (u - v) : E → E) =ᵐ[mu.restrict Omega]
      W1p.gradient u - W1p.gradient v := by
    rw [W1p.gradient_sub]; exact Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)
  filter_upwards [W1p.gradient_ae_eq_zero_on_level_set_of_measure_ne_top hfin (u - v) 0,
    W1p.value_sub_ae u v, hgrad] with x hx hv hg heq
  rw [← sub_eq_zero, ← Pi.sub_apply, ← hg]; exact hx (by rw [hv, Pi.sub_apply, heq, sub_self])

end TauCeti.W1p

end LevelSetGeneral

section LevelSetW2p

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.Wkp

/-- **Stampacchia level-set vanishing in `W^{2,p}(a, b)` (scalar form).** For `a < b`,
`1 ≤ p ≤ ∞`, `v ∈ W^{2,p}(a, b)`, and `c : ℝ`, the scalar weak second derivative `v''(x)(1)`
vanishes almost everywhere on `{x ∈ (a, b) : v'(x) = c}`. -/
theorem iteratedGradient_one_apply_one_ae_eq_zero_on_deriv_level_set (hab : a < b)
    (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) = c →
        Wkp.iteratedGradient 1 v x 1 = 0 := by
  have hfin : volume ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ≠ ⊤ := by simp [Real.volume_Ioo]
  filter_upwards
    [W1p.gradient_ae_eq_zero_on_level_set_of_measure_ne_top hfin (Wkp.derivW1pL a b p v) c,
      W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b p v),
      Wkp.gradient_derivW1pL_ae v] with x hx hval hgrad heq
  rw [← hgrad]; rw [Wkp.derivIntervalRepresentativeL_def] at heq; exact hx (hval.trans heq)

/-- **Stampacchia level-set vanishing in `W^{2,p}(a, b)` (operator form).** For `a < b`,
`1 ≤ p ≤ ∞`, `v ∈ W^{2,p}(a, b)`, and `c : ℝ`, the weak second derivative `iteratedGradient 1 v`
vanishes almost everywhere on `{x ∈ (a, b) : v'(x) = c}`. -/
theorem iteratedGradient_one_ae_eq_zero_on_deriv_level_set (hab : a < b)
    (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) = c →
        Wkp.iteratedGradient 1 v x = 0 := by
  filter_upwards [Wkp.iteratedGradient_one_apply_one_ae_eq_zero_on_deriv_level_set hab v c]
    with x hx heq
  ext; simpa only [zero_apply] using hx heq

/-- **Second-order Stampacchia level-set vanishing on value level sets.** For `a < b`,
`1 ≤ p ≤ ∞`, `v ∈ W^{2,p}(a, b)`, and `c : ℝ`, the weak second derivative vanishes almost
everywhere on `{x ∈ (a, b) : v(x) = c}`. -/
theorem iteratedGradient_one_ae_eq_zero_on_value_level_set (hab : a < b)
    (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) = c →
        Wkp.iteratedGradient 1 v x = 0 := by
  have hfin : volume ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ≠ ⊤ := by simp [Real.volume_Ioo]
  filter_upwards
    [W1p.gradient_ae_eq_zero_on_level_set_of_measure_ne_top hfin (Wkp.lowerOrder 1 v) c,
      W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 v),
      Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v,
      Wkp.iteratedGradient_one_ae_eq_zero_on_deriv_level_set hab v 0]
    with x hx1 hval hgrad hx2 heq
  exact hx2 (hgrad.symm.trans (hx1 (hval.trans heq)))

/-- For `v₁, v₂ ∈ W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`), their weak second derivatives agree almost
everywhere on the set where their continuous representatives coincide. -/
theorem iteratedGradient_one_ae_eq_on_value_eq (hab : a < b)
    (v₁ v₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v₁) (projIcc a b hab.le x) =
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v₂) (projIcc a b hab.le x) →
        Wkp.iteratedGradient 1 v₁ x = Wkp.iteratedGradient 1 v₂ x := by
  have hsub_grad : (Wkp.iteratedGradient 1 (v₁ - v₂) : ℝ → ℝ →L[ℝ] ℝ)
      =ᵐ[volume.restrict (Ioo a b)] Wkp.iteratedGradient 1 v₁ - Wkp.iteratedGradient 1 v₂ := by
    rw [show Wkp.iteratedGradient 1 (v₁ - v₂) =
        Wkp.iteratedGradient 1 v₁ - Wkp.iteratedGradient 1 v₂ from
      (by simp only [← Wkp.iteratedGradientL_apply, map_sub])]
    exact Lp.coeFn_sub (Wkp.iteratedGradient 1 v₁) (Wkp.iteratedGradient 1 v₂)
  filter_upwards [Wkp.iteratedGradient_one_ae_eq_zero_on_value_level_set hab (v₁ - v₂) 0,
    hsub_grad] with x hx hg heq
  have hdiff := hx (by
    rw [← Wkp.firstOrder_one (v₁ - v₂), ← Wkp.firstOrderL_apply 1 (v₁ - v₂), map_sub, map_sub,
      ContinuousMap.sub_apply, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one,
      Wkp.firstOrder_one, heq, sub_self])
  rw [hg, Pi.sub_apply, sub_eq_zero] at hdiff; exact hdiff

/-- At every interior zero of a nonpositive `W^{2,p}(a, b)` function (`1 ≤ p ≤ ∞`), the continuous
first-derivative representative vanishes pointwise. -/
theorem derivIntervalRepresentativeL_eq_zero_of_nonpos_eq_zero (hab : a < b)
    {y : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 y) t ≤ 0)
    {x : ℝ} (hx : x ∈ Ioo a b)
    (hzero : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 y)
      ⟨x, Ioo_subset_Icc_self hx⟩ = 0) :
    Wkp.derivIntervalRepresentativeL hab y ⟨x, Ioo_subset_Icc_self hx⟩ = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t ↦ ?_)
    (Wkp.hasDerivAt_intervalRepresentativeL hab y hx)
  rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx), hzero]
  exact hnonpos (projIcc a b hab.le t)

/-- For a nonpositive `y ∈ W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`), the weak second derivative vanishes
almost everywhere on the contact set `{y = 0}`. -/
theorem iteratedGradient_one_ae_eq_zero_on_nonpos_zero_set (hab : a < b)
    {y : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 y) t ≤ 0) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 y) (projIcc a b hab.le x) = 0 →
        Wkp.iteratedGradient 1 y x = 0 := by
  filter_upwards [Wkp.iteratedGradient_one_ae_eq_zero_on_deriv_level_set hab y 0,
    ae_restrict_mem measurableSet_Ioo] with x hx hxIoo hzero
  have hd0 := Wkp.derivIntervalRepresentativeL_eq_zero_of_nonpos_eq_zero hab hnonpos hxIoo
    (by rwa [projIcc_of_mem hab.le (Ioo_subset_Icc_self hxIoo)] at hzero)
  rw [← projIcc_of_mem hab.le (Ioo_subset_Icc_self hxIoo)] at hd0; exact hx hd0

end TauCeti.Wkp

end LevelSetW2p

section NonnegativeTestFunctionPositivity

namespace MeasureTheory

/-- **Nonnegative test-function positivity on open subsets of finite-dimensional spaces.**
If `h : E → ℝ` is locally integrable on an open set `Ω` with respect to a Borel measure `μ` and
`0 ≤ ∫ x in Ω, ψ x * h x ∂μ` for every nonnegative test function `ψ ∈ C_c^∞(Ω)`, then
`0 ≤ h x` for `μ`-almost every `x ∈ Ω`. -/
theorem ae_nonneg_of_forall_setIntegral_mul_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
    {h : E → ℝ} (hh : LocallyIntegrableOn h Ω μ)
    (H : ∀ ψ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x in Ω, ψ x * h x ∂μ) :
    ∀ᵐ x ∂μ.restrict Ω, 0 ≤ h x := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  exact (ae_restrict_iff_subtype hΩm).2 (ae_nonneg_of_forall_integral_mul_nonneg
    ((locallyIntegrable_comap hΩm).2 hh) fun ψ hψ ↦ le_of_le_of_eq (H ψ hψ)
      (integral_subtype_comap hΩm fun x ↦ ψ x * h x).symm)

/-- **Nonnegative test-function positivity on `(a, b)`.** If `h ∈ L¹_loc(a, b)` satisfies
`0 ≤ ∫ x in Ioo a b, ψ x * h x` for every nonnegative test function `ψ ∈ C_c^∞(a, b)`, then
`0 ≤ h x` for almost every `x ∈ (a, b)`. -/
theorem ae_nonneg_Ioo_of_forall_setIntegral_mul_nonneg {a b : ℝ} {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h (Ioo a b) volume)
    (H : ∀ ψ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x in Ioo a b, ψ x * h x) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ h x :=
  ae_nonneg_of_forall_setIntegral_mul_nonneg (Ω := ⟨Ioo a b, isOpen_Ioo⟩) hh H

/-- Interval-integral form of nonnegative test-function positivity on `(a, b)` (`a < b`). -/
theorem ae_nonneg_Ioo_of_forall_intervalIntegral_mul_nonneg {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h (Ioo a b) volume)
    (H : ∀ ψ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x in a..b, ψ x * h x) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ h x :=
  ae_nonneg_Ioo_of_forall_setIntegral_mul_nonneg hh fun ψ hψ ↦ by
    simpa only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] using H ψ hψ

end MeasureTheory

end NonnegativeTestFunctionPositivity

end
