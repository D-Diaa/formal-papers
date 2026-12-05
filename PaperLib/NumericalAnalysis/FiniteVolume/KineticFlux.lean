module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kinetic Flux Splitting, Hydrostatic Reconstruction, and Finite-Volume Stability

Reusable kinetic finite-volume theory for hyperbolic shallow-water and multilayer conservation
laws on $\mathbb{R}$: kinetic kernels, Gibbs--Maxwellian velocity moments, half-line kinetic mass
and momentum flux splitting, exact uniform-kernel closed forms across all three Mach regimes,
upwind interfacial fluxes, Audusse--Perthame hydrostatic reconstruction, CFL positivity, and the
5-point discrete maximum principle (DMP).

## Main declarations

* `IsKineticKernel`, `uniformKineticKernel`, `isKineticKernel_uniformKineticKernel`,
  `not_isKineticKernel_zero`, `not_isKineticKernel_unitBox`
* `gibbsMaxwellian`, `integral_gibbsMaxwellian`, `integral_mul_gibbsMaxwellian`,
  `integral_sq_mul_gibbsMaxwellian`
* `kineticFluxPos`, `kineticFluxNeg`, `kineticTotalMassFlux`, `kineticMomFluxPos`,
  `kineticMomFluxNeg`, `kineticFluxPos_nonneg`, `kineticFluxNeg_nonpos`,
  `kineticFluxPos_add_kineticFluxNeg`, `kineticMomFluxPos_add_kineticMomFluxNeg`
* `kineticFluxPos_uniform_subsonic`, `kineticFluxNeg_uniform_subsonic`,
  `kineticFluxPos_uniform_supersonic_right`, `kineticFluxNeg_uniform_supersonic_right`,
  `kineticFluxPos_uniform_supersonic_left`, `kineticFluxNeg_uniform_supersonic_left`
* `upwindInterfacialFlux`, `upwindInterfacialFlux_eq_max_min`, `upwindInterfacialFlux_neg_flux`
* `hydrostaticDepthLeft`, `hydrostaticDepthRight`, `hydrostaticSourceLeft`,
  `hydrostaticSourceRight`, `hydrostaticCellSource`, `hydrostaticDepth_lake_at_rest`,
  `hydrostaticPressure_sub_eq_cellSource_lake_at_rest`, `hydrostaticCellSource_eq_wet_consistent`
* `fvMassUpdate`, `fvCellMassUpdate`, `fvTracerMassUpdate`, `fvTracerUpdate`,
  `fvMassUpdate_kinetic_nonneg`, `fvTracerUpdate_eq_convex_comb`, `min_le_fvTracerUpdate`,
  `fvTracerUpdate_le_max`, `fvTracerUpdate_nonneg`
-/

@[expose] public section

open MeasureTheory Set

namespace NumericalAnalysis.FiniteVolume

/-! ### Private Measure-Theory Helpers -/

section Helpers
private lemma integral_comp_neg (f : ℝ → ℝ) : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  simpa [div_neg, div_one] using Measure.integral_comp_div f (-1)

private lemma integral_comp_sub_div (f : ℝ → ℝ) (u : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ ξ : ℝ, f ((ξ - u) / c)) = c * ∫ w : ℝ, f w := by
  rw [integral_sub_right_eq_self (fun ξ : ℝ ↦ f (ξ / c)) u,
    Measure.integral_comp_div f c, smul_eq_mul, abs_of_pos hc]

private lemma integrable_comp_sub_div {f : ℝ → ℝ} (hf : Integrable f volume) (u : ℝ) {c : ℝ}
    (hc : 0 < c) : Integrable (fun ξ : ℝ ↦ f ((ξ - u) / c)) volume :=
  (hf.comp_div hc.ne').comp_sub_right u

private lemma setIntegral_Ici_add_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ ξ in Ici (0 : ℝ), f ξ) + (∫ ξ in Iic (0 : ℝ), f ξ) = ∫ ξ : ℝ, f ξ := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← compl_Ici]
  exact integral_add_compl measurableSet_Ici hf

private lemma integral_indicator_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ w : ℝ, (Icc a b).indicator f w) = ∫ w in a..b, f w := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

private lemma mul_indicator_Icc_const {a b c : ℝ} (p : ℝ → ℝ) :
    (fun w : ℝ ↦ p w * (Icc a b).indicator (fun _ ↦ c) w) =
      (Icc a b).indicator (fun w ↦ p w * c) := by
  funext w; by_cases hw : w ∈ Icc a b <;> simp [indicator, hw]
end Helpers

/-! ### Kinetic Kernels -/

section KineticKernel

/-- A **kinetic equilibrium kernel** $\chi : \mathbb{R} \to \mathbb{R}$ is measurable, non-negative,
even, with integrable zeroth, first, and second moments and $\int \chi = \int w^2 \chi = 1$. -/
def IsKineticKernel (χ : ℝ → ℝ) : Prop :=
  Measurable χ ∧ (∀ w : ℝ, 0 ≤ χ w) ∧ (∀ w : ℝ, χ (-w) = χ w) ∧
    Integrable χ volume ∧ (∫ w : ℝ, χ w) = 1 ∧
    Integrable (fun w : ℝ ↦ w * χ w) volume ∧
    Integrable (fun w : ℝ ↦ w ^ 2 * χ w) volume ∧ (∫ w : ℝ, w ^ 2 * χ w) = 1

theorem isKineticKernel_def (χ : ℝ → ℝ) :
    IsKineticKernel χ ↔
      Measurable χ ∧ (∀ w : ℝ, 0 ≤ χ w) ∧ (∀ w : ℝ, χ (-w) = χ w) ∧
        Integrable χ volume ∧ (∫ w : ℝ, χ w) = 1 ∧ Integrable (fun w : ℝ ↦ w * χ w) volume ∧
        Integrable (fun w : ℝ ↦ w ^ 2 * χ w) volume ∧ (∫ w : ℝ, w ^ 2 * χ w) = 1 := Iff.rfl

namespace IsKineticKernel
variable {χ : ℝ → ℝ}
lemma measurable (hχ : IsKineticKernel χ) : Measurable χ := hχ.1

lemma nonneg (hχ : IsKineticKernel χ) (w : ℝ) : 0 ≤ χ w := hχ.2.1 w

lemma even (hχ : IsKineticKernel χ) (w : ℝ) : χ (-w) = χ w := hχ.2.2.1 w

lemma integrable (hχ : IsKineticKernel χ) : Integrable χ volume := hχ.2.2.2.1

lemma integral_eq_one (hχ : IsKineticKernel χ) : (∫ w : ℝ, χ w) = 1 := hχ.2.2.2.2.1

lemma integrable_mul (hχ : IsKineticKernel χ) :
    Integrable (fun w ↦ w * χ w) volume := hχ.2.2.2.2.2.1

lemma integrable_sq_mul (hχ : IsKineticKernel χ) :
    Integrable (fun w ↦ w ^ 2 * χ w) volume := hχ.2.2.2.2.2.2.1

lemma integral_sq_mul_eq_one (hχ : IsKineticKernel χ) :
    (∫ w : ℝ, w ^ 2 * χ w) = 1 := hχ.2.2.2.2.2.2.2

/-- The first velocity moment of any kinetic kernel vanishes by evenness. -/
theorem integral_mul_eq_zero (hχ : IsKineticKernel χ) : (∫ w : ℝ, w * χ w) = 0 := by
  have hneg := integral_comp_neg (fun w : ℝ ↦ w * χ w)
  simp_rw [show ∀ w : ℝ, (-w) * χ (-w) = -(w * χ w) from fun w ↦ by rw [hχ.even]; ring] at hneg
  rw [integral_neg] at hneg; linarith
end IsKineticKernel

/-- The compactly supported uniform kinetic kernel
$\chi_{\mathrm{unif}}(w) = \frac{1}{2\sqrt{3}}\,\mathbf{1}_{[-\sqrt{3}, \sqrt{3}]}(w)$. -/
noncomputable def uniformKineticKernel (w : ℝ) : ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ ↦ (1 : ℝ) / (2 * Real.sqrt 3)) w

theorem uniformKineticKernel_def (w : ℝ) :
    uniformKineticKernel w =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ ↦ (1 : ℝ) / (2 * Real.sqrt 3)) w := rfl

@[simp] lemma uniformKineticKernel_of_mem_Icc {w : ℝ}
    (hw : w ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)) :
    uniformKineticKernel w = 1 / (2 * Real.sqrt 3) := by
  rw [uniformKineticKernel_def, indicator_of_mem hw]

@[simp] lemma uniformKineticKernel_of_notMem_Icc {w : ℝ}
    (hw : w ∉ Icc (-Real.sqrt 3) (Real.sqrt 3)) : uniformKineticKernel w = 0 := by
  rw [uniformKineticKernel_def, indicator_of_notMem hw]

/-- `uniformKineticKernel` has compact support contained in $[-\sqrt{3}, \sqrt{3}]$. -/
theorem hasCompactSupport_uniformKineticKernel : HasCompactSupport uniformKineticKernel :=
  HasCompactSupport.intro (K := Icc (-Real.sqrt 3) (Real.sqrt 3)) isCompact_Icc fun _ hw ↦
    uniformKineticKernel_of_notMem_Icc hw

/-- The uniform indicator kernel $\chi_{\mathrm{unif}}$ satisfies `IsKineticKernel`. -/
theorem isKineticKernel_uniformKineticKernel : IsKineticKernel uniformKineticKernel := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt_pos.ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hab : -Real.sqrt 3 ≤ Real.sqrt 3 := by linarith
  have hdef : uniformKineticKernel =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ ↦ 1 / (2 * Real.sqrt 3)) := rfl
  refine ⟨measurable_const.indicator measurableSet_Icc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; by_cases hw : w ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · rw [uniformKineticKernel_of_mem_Icc hw]; positivity
    · rw [uniformKineticKernel_of_notMem_Icc hw]
  · intro w
    have hmem : -w ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ↔ w ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
      simp only [mem_Icc, neg_le, neg_neg, and_comm]
    by_cases hw : w ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · rw [uniformKineticKernel_of_mem_Icc (hmem.mpr hw), uniformKineticKernel_of_mem_Icc hw]
    · rw [uniformKineticKernel_of_notMem_Icc (mt hmem.mp hw), uniformKineticKernel_of_notMem_Icc hw]
  · rw [hdef, integrable_indicator_iff measurableSet_Icc]; exact continuous_const.integrableOn_Icc
  · rw [hdef, integral_indicator_Icc_eq_intervalIntegral hab, intervalIntegral.integral_const,
      smul_eq_mul]; field_simp; ring
  · rw [hdef, mul_indicator_Icc_const (fun w : ℝ ↦ w), integrable_indicator_iff measurableSet_Icc]
    exact (continuous_id.mul continuous_const).integrableOn_Icc
  · rw [hdef, mul_indicator_Icc_const (fun w : ℝ ↦ w ^ 2),
      integrable_indicator_iff measurableSet_Icc]
    exact ((continuous_pow 2).mul continuous_const).integrableOn_Icc
  · rw [hdef, mul_indicator_Icc_const (fun w : ℝ ↦ w ^ 2),
      integral_indicator_Icc_eq_intervalIntegral hab, intervalIntegral.integral_mul_const,
      integral_pow, show (2 : ℕ) + 1 = 3 by norm_num, Odd.neg_pow (by decide : Odd 3),
      pow_succ, hsq]
    push_cast; field_simp; ring

/-- Positive non-vacuity witness: there exists a kinetic equilibrium kernel. -/
theorem exists_isKineticKernel : ∃ χ : ℝ → ℝ, IsKineticKernel χ :=
  ⟨uniformKineticKernel, isKineticKernel_uniformKineticKernel⟩

/-- Negative witness: the identically zero function is not a kinetic kernel. -/
theorem not_isKineticKernel_zero : ¬ IsKineticKernel (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h.integral_eq_one; simp at h1

/-- Negative witness for unit-variance independence: $\frac{1}{2}\mathbf{1}_{[-1, 1]}$ has unit
mass and is even, non-negative, and compactly supported, yet its second moment is $\frac{1}{3}$. -/
theorem not_isKineticKernel_unitBox :
    ¬ IsKineticKernel ((Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ) / 2)) := fun h ↦ by
  have h2 := h.integral_sq_mul_eq_one
  rw [mul_indicator_Icc_const (fun w : ℝ ↦ w ^ 2),
    integral_indicator_Icc_eq_intervalIntegral (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_mul_const, integral_pow] at h2; norm_num at h2

/-- Negative non-tautology witness: there exists a function failing `IsKineticKernel`. -/
theorem exists_not_isKineticKernel : ∃ χ : ℝ → ℝ, ¬ IsKineticKernel χ :=
  ⟨fun _ ↦ 0, not_isKineticKernel_zero⟩
end KineticKernel

/-! ### Gibbs--Maxwellian Equilibria and Velocity Moments -/

section GibbsMaxwellian
/-- The **Gibbs--Maxwellian equilibrium density**
$M(\chi, h, u, c, \xi) = \frac{h}{c}\,\chi\!\left(\frac{\xi - u}{c}\right)$. -/
noncomputable def gibbsMaxwellian (χ : ℝ → ℝ) (h u c ξ : ℝ) : ℝ := (h / c) * χ ((ξ - u) / c)

theorem gibbsMaxwellian_def (χ : ℝ → ℝ) (h u c ξ : ℝ) :
    gibbsMaxwellian χ h u c ξ = (h / c) * χ ((ξ - u) / c) := rfl

@[simp, grind =] lemma gibbsMaxwellian_zero_height (χ : ℝ → ℝ) (u c ξ : ℝ) :
    gibbsMaxwellian χ 0 u c ξ = 0 := by rw [gibbsMaxwellian_def, zero_div, zero_mul]

lemma gibbsMaxwellian_scale_height (χ : ℝ → ℝ) (α h u c ξ : ℝ) :
    gibbsMaxwellian χ (α * h) u c ξ = α * gibbsMaxwellian χ h u c ξ := by
  rw [gibbsMaxwellian_def, gibbsMaxwellian_def]; ring

variable {χ : ℝ → ℝ}
/-- Non-negativity of `gibbsMaxwellian` for a kinetic kernel $\chi$, $h \ge 0$, and $c > 0$. -/
theorem gibbsMaxwellian_nonneg (hχ : IsKineticKernel χ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) {c : ℝ}
    (hc : 0 < c) (ξ : ℝ) : 0 ≤ gibbsMaxwellian χ h u c ξ := by
  rw [gibbsMaxwellian_def]; exact mul_nonneg (div_nonneg hh hc.le) (hχ.nonneg _)

/-- Reflection symmetry of `gibbsMaxwellian` under $(u, \xi) \mapsto (-u, -\xi)$. -/
theorem gibbsMaxwellian_neg_vel (hχ : IsKineticKernel χ) (h u c ξ : ℝ) :
    gibbsMaxwellian χ h (-u) c (-ξ) = gibbsMaxwellian χ h u c ξ := by
  rw [gibbsMaxwellian_def, gibbsMaxwellian_def,
    show (-ξ - -u) / c = -((ξ - u) / c) by ring, hχ.even]

private lemma mul_gibbsMaxwellian_eq (φ χ : ℝ → ℝ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun ξ : ℝ ↦ φ ξ * gibbsMaxwellian χ h u c ξ) =
      fun ξ : ℝ ↦ (h / c) * (φ (u + ((ξ - u) / c) * c) * χ ((ξ - u) / c)) := by
  funext ξ; rw [gibbsMaxwellian_def, div_mul_cancel₀ _ hc.ne', show u + (ξ - u) = ξ by ring]; ring

/-- Integrability of $\xi \mapsto M(\chi, h, u, c, \xi)$ on $\mathbb{R}$ for $c > 0$. -/
theorem integrable_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (gibbsMaxwellian χ h u c) volume :=
  (integrable_comp_sub_div hχ.integrable u hc).const_mul (h / c)

/-- Integrability of $\xi \mapsto \xi\,M(\chi, h, u, c, \xi)$ on $\mathbb{R}$ for $c > 0$. -/
theorem integrable_mul_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ ↦ ξ * gibbsMaxwellian χ h u c ξ) volume := by
  have h0 : Integrable (fun w : ℝ ↦ (u + w * c) * χ w) volume :=
    ((hχ.integrable.const_mul u).add (hχ.integrable_mul.const_mul c)).congr
      (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring)
  rw [mul_gibbsMaxwellian_eq (fun ξ ↦ ξ) χ h u hc]
  exact (integrable_comp_sub_div h0 u hc).const_mul (h / c)

/-- Integrability of $\xi \mapsto \xi^2\,M(\chi, h, u, c, \xi)$ on $\mathbb{R}$ for $c > 0$. -/
theorem integrable_sq_mul_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2 * gibbsMaxwellian χ h u c ξ) volume := by
  have h0 : Integrable (fun w : ℝ ↦ (u + w * c) ^ 2 * χ w) volume :=
    (((hχ.integrable.const_mul (u ^ 2)).add (hχ.integrable_mul.const_mul (2 * u * c))).add
      (hχ.integrable_sq_mul.const_mul (c ^ 2))).congr
      (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring)
  rw [mul_gibbsMaxwellian_eq (fun ξ ↦ ξ ^ 2) χ h u hc]
  exact (integrable_comp_sub_div h0 u hc).const_mul (h / c)

/-- Zeroth velocity moment: $\int_{\mathbb{R}} M(\chi, h, u, c, \xi)\,\mathrm{d}\xi = h$. -/
theorem integral_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ ξ : ℝ, gibbsMaxwellian χ h u c ξ) = h := by
  change (∫ ξ : ℝ, (h / c) * χ ((ξ - u) / c)) = h
  rw [integral_const_mul, integral_comp_sub_div χ u hc, hχ.integral_eq_one]; field_simp [hc.ne']

/-- First velocity moment: $\int_{\mathbb{R}} \xi\,M(\chi, h, u, c, \xi)\,\mathrm{d}\xi = h u$. -/
theorem integral_mul_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ ξ : ℝ, ξ * gibbsMaxwellian χ h u c ξ) = h * u := by
  rw [mul_gibbsMaxwellian_eq (fun ξ ↦ ξ) χ h u hc, integral_const_mul,
    integral_comp_sub_div (fun w : ℝ ↦ (u + w * c) * χ w) u hc,
    show (fun w : ℝ ↦ (u + w * c) * χ w) = fun w ↦ u * χ w + c * (w * χ w) by funext w; ring,
    integral_add (hχ.integrable.const_mul u) (hχ.integrable_mul.const_mul c),
    integral_const_mul, integral_const_mul, hχ.integral_eq_one, hχ.integral_mul_eq_zero]
  field_simp [hc.ne']; ring

/-- Second velocity moment: $\int_{\mathbb{R}} \xi^2 M\,\mathrm{d}\xi = h (u^2 + c^2)$. -/
theorem integral_sq_mul_gibbsMaxwellian (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ ξ : ℝ, ξ ^ 2 * gibbsMaxwellian χ h u c ξ) = h * (u ^ 2 + c ^ 2) := by
  rw [mul_gibbsMaxwellian_eq (fun ξ ↦ ξ ^ 2) χ h u hc, integral_const_mul,
    integral_comp_sub_div (fun w : ℝ ↦ (u + w * c) ^ 2 * χ w) u hc]
  have h12 : Integrable (fun w : ℝ ↦ u ^ 2 * χ w + (2 * u * c) * (w * χ w)) volume :=
    (hχ.integrable.const_mul (u ^ 2)).add (hχ.integrable_mul.const_mul (2 * u * c))
  rw [show (fun w : ℝ ↦ (u + w * c) ^ 2 * χ w) =
      fun w ↦ (u ^ 2 * χ w + (2 * u * c) * (w * χ w)) + c ^ 2 * (w ^ 2 * χ w) by funext w; ring,
    integral_add h12 (hχ.integrable_sq_mul.const_mul (c ^ 2)),
    integral_add (hχ.integrable.const_mul (u ^ 2)) (hχ.integrable_mul.const_mul (2 * u * c)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hχ.integral_eq_one, hχ.integral_mul_eq_zero, hχ.integral_sq_mul_eq_one]
  field_simp [hc.ne']; ring
end GibbsMaxwellian

/-! ### Half-Line Kinetic Flux Splitting -/

section KineticFluxSplitting

/-- Positive half-line kinetic mass flux $\int_{\xi \ge 0} \xi M\,\mathrm{d}\xi$. -/
noncomputable def kineticFluxPos (χ : ℝ → ℝ) (h u c : ℝ) : ℝ :=
  ∫ ξ in Ici (0 : ℝ), ξ * gibbsMaxwellian χ h u c ξ

/-- Negative half-line kinetic mass flux $\int_{\xi \le 0} \xi M\,\mathrm{d}\xi$. -/
noncomputable def kineticFluxNeg (χ : ℝ → ℝ) (h u c : ℝ) : ℝ :=
  ∫ ξ in Iic (0 : ℝ), ξ * gibbsMaxwellian χ h u c ξ

/-- Total kinetic interface mass flux $F^+(\chi, h_L, u_L, c_L) + F^-(\chi, h_R, u_R, c_R)$. -/
noncomputable def kineticTotalMassFlux (χ : ℝ → ℝ) (hL uL cL hR uR cR : ℝ) : ℝ :=
  kineticFluxPos χ hL uL cL + kineticFluxNeg χ hR uR cR

/-- Positive half-line kinetic momentum flux $\int_{\xi \ge 0} \xi^2 M\,\mathrm{d}\xi$. -/
noncomputable def kineticMomFluxPos (χ : ℝ → ℝ) (h u c : ℝ) : ℝ :=
  ∫ ξ in Ici (0 : ℝ), ξ ^ 2 * gibbsMaxwellian χ h u c ξ

/-- Negative half-line kinetic momentum flux $\int_{\xi \le 0} \xi^2 M\,\mathrm{d}\xi$. -/
noncomputable def kineticMomFluxNeg (χ : ℝ → ℝ) (h u c : ℝ) : ℝ :=
  ∫ ξ in Iic (0 : ℝ), ξ ^ 2 * gibbsMaxwellian χ h u c ξ

theorem kineticFluxPos_def (χ : ℝ → ℝ) (h u c : ℝ) :
    kineticFluxPos χ h u c = ∫ ξ in Ici (0 : ℝ), ξ * gibbsMaxwellian χ h u c ξ := rfl

theorem kineticFluxNeg_def (χ : ℝ → ℝ) (h u c : ℝ) :
    kineticFluxNeg χ h u c = ∫ ξ in Iic (0 : ℝ), ξ * gibbsMaxwellian χ h u c ξ := rfl

theorem kineticTotalMassFlux_def (χ : ℝ → ℝ) (hL uL cL hR uR cR : ℝ) :
    kineticTotalMassFlux χ hL uL cL hR uR cR =
      kineticFluxPos χ hL uL cL + kineticFluxNeg χ hR uR cR := rfl

theorem kineticMomFluxPos_def (χ : ℝ → ℝ) (h u c : ℝ) :
    kineticMomFluxPos χ h u c = ∫ ξ in Ici (0 : ℝ), ξ ^ 2 * gibbsMaxwellian χ h u c ξ := rfl

theorem kineticMomFluxNeg_def (χ : ℝ → ℝ) (h u c : ℝ) :
    kineticMomFluxNeg χ h u c = ∫ ξ in Iic (0 : ℝ), ξ ^ 2 * gibbsMaxwellian χ h u c ξ := rfl

private lemma setIntegral_preimage_mul_gibbsMaxwellian {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (φ χ : ℝ → ℝ) (h u : ℝ) {c : ℝ}
    (hc : 0 < c) (hiff : ∀ ξ : ℝ, ξ ∈ S ↔ (ξ - u) / c ∈ T) :
    (∫ ξ in S, φ ξ * gibbsMaxwellian χ h u c ξ) = h * ∫ w in T, φ (u + w * c) * χ w := by
  let G : ℝ → ℝ := T.indicator (fun w ↦ (h / c) * (φ (u + w * c) * χ w))
  have hcongr : S.indicator (fun ξ ↦ φ ξ * gibbsMaxwellian χ h u c ξ) =
      fun ξ ↦ G ((ξ - u) / c) := by
    funext ξ; dsimp only [G]; by_cases hξ : ξ ∈ S
    · rw [indicator_of_mem hξ, indicator_of_mem ((hiff ξ).mp hξ), gibbsMaxwellian_def,
        div_mul_cancel₀ _ hc.ne', show u + (ξ - u) = ξ by ring]; ring
    · rw [indicator_of_notMem hξ, indicator_of_notMem (mt (hiff ξ).mpr hξ)]
  rw [← integral_indicator hS, hcongr, integral_comp_sub_div G u hc]
  dsimp only [G]; rw [integral_indicator hT, integral_const_mul]; field_simp [hc.ne']

private lemma mem_Ici_zero_iff_div (u : ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    ξ ∈ Ici (0 : ℝ) ↔ (ξ - u) / c ∈ Ici (-u / c) := by
  simp only [mem_Ici, div_le_div_iff_of_pos_right hc]; constructor <;> intro h <;> linarith

private lemma mem_Iic_zero_iff_div (u : ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    ξ ∈ Iic (0 : ℝ) ↔ (ξ - u) / c ∈ Iic (-u / c) := by
  simp only [mem_Iic, div_le_div_iff_of_pos_right hc]; constructor <;> intro h <;> linarith

/-- Change-of-variables representation of `kineticFluxPos` for $c > 0$. -/
theorem kineticFluxPos_eq_integral_Ici (χ : ℝ → ℝ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    kineticFluxPos χ h u c = h * ∫ w in Ici (-u / c), (u + w * c) * χ w :=
  setIntegral_preimage_mul_gibbsMaxwellian measurableSet_Ici measurableSet_Ici
    (fun ξ ↦ ξ) χ h u hc (mem_Ici_zero_iff_div u hc)

/-- Change-of-variables representation of `kineticFluxNeg` for $c > 0$. -/
theorem kineticFluxNeg_eq_integral_Iic (χ : ℝ → ℝ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    kineticFluxNeg χ h u c = h * ∫ w in Iic (-u / c), (u + w * c) * χ w :=
  setIntegral_preimage_mul_gibbsMaxwellian measurableSet_Iic measurableSet_Iic
    (fun ξ ↦ ξ) χ h u hc (mem_Iic_zero_iff_div u hc)

@[simp, grind =] lemma kineticFluxPos_zero_height (χ : ℝ → ℝ) (u c : ℝ) :
    kineticFluxPos χ 0 u c = 0 := by simp [kineticFluxPos_def]

@[simp, grind =] lemma kineticFluxNeg_zero_height (χ : ℝ → ℝ) (u c : ℝ) :
    kineticFluxNeg χ 0 u c = 0 := by simp [kineticFluxNeg_def]

private lemma setIntegral_scale_height {S : Set ℝ} (hS : MeasurableSet S) (χ : ℝ → ℝ)
    (α h u c : ℝ) :
    (∫ ξ in S, ξ * gibbsMaxwellian χ (α * h) u c ξ) =
      α * ∫ ξ in S, ξ * gibbsMaxwellian χ h u c ξ := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun hS fun ξ _ ↦ by rw [gibbsMaxwellian_scale_height]; ring

/-- Linear scaling of `kineticFluxPos` in height $h$. -/
theorem kineticFluxPos_scale_height (χ : ℝ → ℝ) (α h u c : ℝ) :
    kineticFluxPos χ (α * h) u c = α * kineticFluxPos χ h u c :=
  setIntegral_scale_height measurableSet_Ici χ α h u c

/-- Linear scaling of `kineticFluxNeg` in height $h$. -/
theorem kineticFluxNeg_scale_height (χ : ℝ → ℝ) (α h u c : ℝ) :
    kineticFluxNeg χ (α * h) u c = α * kineticFluxNeg χ h u c :=
  setIntegral_scale_height measurableSet_Iic χ α h u c

variable {χ : ℝ → ℝ}
/-- **Sign rigidity**: for a kinetic kernel $\chi$, $h \ge 0$, and $c > 0$, $0 \le F^+$. -/
theorem kineticFluxPos_nonneg (hχ : IsKineticKernel χ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) {c : ℝ}
    (hc : 0 < c) : 0 ≤ kineticFluxPos χ h u c :=
  setIntegral_nonneg measurableSet_Ici fun ξ hξ ↦
    mul_nonneg hξ (gibbsMaxwellian_nonneg hχ hh u hc ξ)

/-- **Sign rigidity**: for a kinetic kernel $\chi$, $h \ge 0$, and $c > 0$, $F^- \le 0$. -/
theorem kineticFluxNeg_nonpos (hχ : IsKineticKernel χ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) {c : ℝ}
    (hc : 0 < c) : kineticFluxNeg χ h u c ≤ 0 :=
  setIntegral_nonpos measurableSet_Iic fun ξ hξ ↦
    mul_nonpos_of_nonpos_of_nonneg hξ (gibbsMaxwellian_nonneg hχ hh u hc ξ)

/-- Non-negativity of the positive half-line momentum flux $M^+(\chi, h, u, c) \ge 0$. -/
theorem kineticMomFluxPos_nonneg (hχ : IsKineticKernel χ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) {c : ℝ}
    (hc : 0 < c) : 0 ≤ kineticMomFluxPos χ h u c :=
  setIntegral_nonneg measurableSet_Ici fun ξ _ ↦
    mul_nonneg (sq_nonneg ξ) (gibbsMaxwellian_nonneg hχ hh u hc ξ)

/-- Non-negativity of the negative half-line momentum flux $M^-(\chi, h, u, c) \ge 0$. -/
theorem kineticMomFluxNeg_nonneg (hχ : IsKineticKernel χ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) {c : ℝ}
    (hc : 0 < c) : 0 ≤ kineticMomFluxNeg χ h u c :=
  setIntegral_nonneg measurableSet_Iic fun ξ _ ↦
    mul_nonneg (sq_nonneg ξ) (gibbsMaxwellian_nonneg hχ hh u hc ξ)

private lemma setIntegral_Ici_comp_neg_eq_Iic (f : ℝ → ℝ) :
    (∫ ξ in Ici (0 : ℝ), f ξ) = ∫ ξ in Iic (0 : ℝ), f (-ξ) := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
    ← integral_comp_neg ((Ici (0 : ℝ)).indicator f)]
  congr 1; funext ξ; by_cases hξ : ξ ≤ (0 : ℝ) <;> simp [indicator, hξ]

/-- Reflection symmetry: $F^+(\chi, h, -u, c) = -F^-(\chi, h, u, c)$. -/
theorem kineticFluxPos_neg_vel (hχ : IsKineticKernel χ) (h u c : ℝ) :
    kineticFluxPos χ h (-u) c = -kineticFluxNeg χ h u c := by
  rw [kineticFluxPos_def, kineticFluxNeg_def, setIntegral_Ici_comp_neg_eq_Iic, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ by rw [gibbsMaxwellian_neg_vel hχ]; ring

/-- Conservation consistency of mass flux splitting: $F^+ + F^- = h u$ for $c > 0$. -/
theorem kineticFluxPos_add_kineticFluxNeg (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ}
    (hc : 0 < c) : kineticFluxPos χ h u c + kineticFluxNeg χ h u c = h * u := by
  rw [kineticFluxPos_def, kineticFluxNeg_def,
    setIntegral_Ici_add_setIntegral_Iic (integrable_mul_gibbsMaxwellian hχ h u hc),
    integral_mul_gibbsMaxwellian hχ h u hc]

/-- Consistency of `kineticTotalMassFlux` on identical left and right states. -/
theorem kineticTotalMassFlux_self (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ} (hc : 0 < c) :
    kineticTotalMassFlux χ h u c h u c = h * u := kineticFluxPos_add_kineticFluxNeg hχ h u hc

/-- Conservation consistency of momentum flux splitting: $M^+ + M^- = h (u^2 + c^2)$. -/
theorem kineticMomFluxPos_add_kineticMomFluxNeg (hχ : IsKineticKernel χ) (h u : ℝ) {c : ℝ}
    (hc : 0 < c) : kineticMomFluxPos χ h u c + kineticMomFluxNeg χ h u c = h * (u ^ 2 + c ^ 2) := by
  rw [kineticMomFluxPos_def, kineticMomFluxNeg_def,
    setIntegral_Ici_add_setIntegral_Iic (integrable_sq_mul_gibbsMaxwellian hχ h u hc),
    integral_sq_mul_gibbsMaxwellian hχ h u hc]

/-! #### Closed-Form Uniform-Kernel Fluxes across Mach Regimes -/

/-- Supersonic right regime ($\sqrt{3}\,c \le u$): $F^+(\chi_{\mathrm{unif}}, h, u, c) = h u$. -/
theorem kineticFluxPos_uniform_supersonic_right (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : Real.sqrt 3 * c ≤ u) : kineticFluxPos uniformKineticKernel h u c = h * u := by
  rw [kineticFluxPos_def, ← integral_indicator measurableSet_Ici]
  have hcongr : (Ici (0 : ℝ)).indicator (fun ξ ↦ ξ * gibbsMaxwellian uniformKineticKernel h u c ξ)
      = fun ξ ↦ ξ * gibbsMaxwellian uniformKineticKernel h u c ξ := by
    funext ξ; by_cases hξ : (0 : ℝ) ≤ ξ
    · rw [indicator_of_mem hξ]
    · have hout : (ξ - u) / c ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) := fun ⟨h1, _⟩ ↦ by
        rw [le_div_iff₀ hc] at h1; linarith
      rw [indicator_of_notMem hξ, gibbsMaxwellian_def,
        uniformKineticKernel_of_notMem_Icc hout, mul_zero, mul_zero]
  rw [hcongr, integral_mul_gibbsMaxwellian isKineticKernel_uniformKineticKernel h u hc]

/-- Supersonic right regime ($\sqrt{3}\,c \le u$): $F^-(\chi_{\mathrm{unif}}, h, u, c) = 0$. -/
theorem kineticFluxNeg_uniform_supersonic_right (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : Real.sqrt 3 * c ≤ u) : kineticFluxNeg uniformKineticKernel h u c = 0 := by
  have hsum := kineticFluxPos_add_kineticFluxNeg isKineticKernel_uniformKineticKernel h u hc
  rw [kineticFluxPos_uniform_supersonic_right h u hc hu] at hsum; linarith

/-- Supersonic left regime ($u \le -\sqrt{3}\,c$): $F^+(\chi_{\mathrm{unif}}, h, u, c) = 0$. -/
theorem kineticFluxPos_uniform_supersonic_left (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : u ≤ -Real.sqrt 3 * c) : kineticFluxPos uniformKineticKernel h u c = 0 := by
  have hneg := kineticFluxPos_neg_vel isKineticKernel_uniformKineticKernel h (-u) c
  rw [neg_neg] at hneg
  rw [hneg, kineticFluxNeg_uniform_supersonic_right h (-u) hc (by linarith), neg_zero]

/-- Supersonic left regime ($u \le -\sqrt{3}\,c$): $F^-(\chi_{\mathrm{unif}}, h, u, c) = h u$. -/
theorem kineticFluxNeg_uniform_supersonic_left (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : u ≤ -Real.sqrt 3 * c) : kineticFluxNeg uniformKineticKernel h u c = h * u := by
  have hsum := kineticFluxPos_add_kineticFluxNeg isKineticKernel_uniformKineticKernel h u hc
  rw [kineticFluxPos_uniform_supersonic_left h u hc hu] at hsum; linarith

/-- Subsonic regime ($|u| \le \sqrt{3}\,c$):
$F^+(\chi_{\mathrm{unif}}, h, u, c) = \frac{h\,(u + \sqrt{3}\,c)^2}{4\sqrt{3}\,c}$. -/
theorem kineticFluxPos_uniform_subsonic (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : |u| ≤ Real.sqrt 3 * c) :
    kineticFluxPos uniformKineticKernel h u c =
      h * (u + Real.sqrt 3 * c) ^ 2 / (4 * Real.sqrt 3 * c) := by
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_le : -Real.sqrt 3 * c ≤ u ∧ u ≤ Real.sqrt 3 * c := by simpa [abs_le] using hu
  have ha_lo : -Real.sqrt 3 ≤ -u / c := by rw [le_div_iff₀ hc]; linarith
  have ha_hi : -u / c ≤ Real.sqrt 3 := by rw [div_le_iff₀ hc]; linarith
  have hcongr : (Ici (-u / c)).indicator (fun w ↦ (u + w * c) * uniformKineticKernel w) =
      (Icc (-u / c) (Real.sqrt 3)).indicator (fun w ↦ (u + w * c) / (2 * Real.sqrt 3)) := by
    funext w; by_cases hw : w ∈ Icc (-u / c) (Real.sqrt 3)
    · rw [indicator_of_mem (hw.1 : w ∈ Ici (-u / c)), indicator_of_mem hw,
        uniformKineticKernel_of_mem_Icc ⟨ha_lo.trans hw.1, hw.2⟩]; ring
    · rw [indicator_of_notMem hw]; by_cases hw1 : -u / c ≤ w
      · rw [indicator_of_mem hw1,
          uniformKineticKernel_of_notMem_Icc (fun ⟨_, h2⟩ ↦ hw ⟨hw1, h2⟩), mul_zero]
      · rw [indicator_of_notMem hw1]
  have hid : (∫ w in (-u / c)..(Real.sqrt 3), w) = (Real.sqrt 3 ^ 2 - (-u / c) ^ 2) / 2 := by
    have hpow := integral_pow (n := 1) (a := -u / c) (b := Real.sqrt 3)
    simp only [pow_one, Nat.reduceAdd] at hpow; rw [hpow]; push_cast; norm_num
  have hint2 : IntervalIntegrable (fun w : ℝ ↦ w * c) volume (-u / c) (Real.sqrt 3) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hc_ne : c ≠ 0 := hc.ne'
  rw [kineticFluxPos_eq_integral_Ici uniformKineticKernel h u hc,
    ← integral_indicator measurableSet_Ici, hcongr,
    integral_indicator_Icc_eq_intervalIntegral ha_hi, intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const hint2, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_mul_const, hid, hsq]
  field_simp; ring_nf; rw [hsq]; ring

/-- Subsonic regime ($|u| \le \sqrt{3}\,c$):
$F^-(\chi_{\mathrm{unif}}, h, u, c) = -\frac{h\,(u - \sqrt{3}\,c)^2}{4\sqrt{3}\,c}$. -/
theorem kineticFluxNeg_uniform_subsonic (h u : ℝ) {c : ℝ} (hc : 0 < c)
    (hu : |u| ≤ Real.sqrt 3 * c) :
    kineticFluxNeg uniformKineticKernel h u c =
      -(h * (u - Real.sqrt 3 * c) ^ 2 / (4 * Real.sqrt 3 * c)) := by
  have hneg := kineticFluxPos_neg_vel isKineticKernel_uniformKineticKernel h u c
  have hpos := kineticFluxPos_uniform_subsonic h (-u) hc (by rwa [abs_neg])
  rw [show (-u + Real.sqrt 3 * c) ^ 2 = (u - Real.sqrt 3 * c) ^ 2 by ring] at hpos; linarith
end KineticFluxSplitting

/-! ### Upwind Interfacial Flux -/

section UpwindInterfacialFlux

/-- Upwind interfacial tracer flux weighted by the interface mass flux $F$:
$\mathrm{if}\; 0 \le F \;\mathrm{then}\; c_L F \;\mathrm{else}\; c_R F$. -/
noncomputable def upwindInterfacialFlux (F cL cR : ℝ) : ℝ := if 0 ≤ F then cL * F else cR * F

theorem upwindInterfacialFlux_def (F cL cR : ℝ) :
    upwindInterfacialFlux F cL cR = if 0 ≤ F then cL * F else cR * F := rfl

@[simp] lemma upwindInterfacialFlux_of_nonneg {F : ℝ} (hF : 0 ≤ F) (cL cR : ℝ) :
    upwindInterfacialFlux F cL cR = cL * F := by
  rw [upwindInterfacialFlux_def]; simp only [hF, ↓reduceIte]

@[simp] lemma upwindInterfacialFlux_of_neg {F : ℝ} (hF : F < 0) (cL cR : ℝ) :
    upwindInterfacialFlux F cL cR = cR * F := by
  rw [upwindInterfacialFlux_def]; simp only [not_le.mpr hF, ↓reduceIte]

@[simp, grind =] lemma upwindInterfacialFlux_self (F c : ℝ) :
    upwindInterfacialFlux F c c = c * F := by rw [upwindInterfacialFlux_def, ite_self]

lemma upwindInterfacialFlux_zero (cL cR : ℝ) : upwindInterfacialFlux 0 cL cR = 0 := by
  rw [upwindInterfacialFlux_of_nonneg le_rfl, mul_zero]

/-- Positive/negative part decomposition: $c_{\mathrm{int}} F = c_L \max(F, 0) + c_R \min(F, 0)$.
-/
theorem upwindInterfacialFlux_eq_max_min (F cL cR : ℝ) :
    upwindInterfacialFlux F cL cR = cL * max F 0 + cR * min F 0 := by
  by_cases hF : 0 ≤ F
  · rw [upwindInterfacialFlux_of_nonneg hF, max_eq_left hF, min_eq_right hF, mul_zero, add_zero]
  · have hlt : F < 0 := not_le.mp hF
    rw [upwindInterfacialFlux_of_neg hlt, max_eq_right hlt.le, min_eq_left hlt.le,
      mul_zero, zero_add]

/-- Antisymmetry under flux negation and state swap. -/
theorem upwindInterfacialFlux_neg_flux (F cL cR : ℝ) :
    upwindInterfacialFlux (-F) cL cR = -upwindInterfacialFlux F cR cL := by
  rcases lt_trichotomy F 0 with hlt | rfl | hgt
  · rw [upwindInterfacialFlux_of_neg hlt,
      upwindInterfacialFlux_of_nonneg (neg_nonneg.mpr hlt.le)]; ring
  · simp
  · rw [upwindInterfacialFlux_of_nonneg hgt.le,
      upwindInterfacialFlux_of_neg (neg_lt_zero.mpr hgt)]; ring

/-- Monotonicity of `upwindInterfacialFlux` in the left state $c_L$. -/
theorem upwindInterfacialFlux_mono_left {cL₁ cL₂ : ℝ} (h : cL₁ ≤ cL₂) (F cR : ℝ) :
    upwindInterfacialFlux F cL₁ cR ≤ upwindInterfacialFlux F cL₂ cR := by
  rw [upwindInterfacialFlux_eq_max_min, upwindInterfacialFlux_eq_max_min]
  have hmax : 0 ≤ max F 0 := le_max_right F 0; gcongr

/-- Antitonicity of `upwindInterfacialFlux` in the right state $c_R$. -/
theorem upwindInterfacialFlux_anti_right {cR₁ cR₂ : ℝ} (h : cR₁ ≤ cR₂) (F cL : ℝ) :
    upwindInterfacialFlux F cL cR₂ ≤ upwindInterfacialFlux F cL cR₁ := by
  rw [upwindInterfacialFlux_eq_max_min, upwindInterfacialFlux_eq_max_min]
  linarith [mul_le_mul_of_nonpos_right h (min_le_right F 0)]

/-- Lower bound in terms of `min` and `max` of the states. -/
theorem upwindInterfacialFlux_ge_min_max (F cL cR : ℝ) :
    min cL cR * max F 0 + max cL cR * min F 0 ≤ upwindInterfacialFlux F cL cR := by
  rw [upwindInterfacialFlux_eq_max_min]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left cL cR) (le_max_right F 0))
    (mul_le_mul_of_nonpos_right (le_max_right cL cR) (min_le_right F 0))

/-- Upper bound in terms of `max` and `min` of the states. -/
theorem upwindInterfacialFlux_le_max_min (F cL cR : ℝ) :
    upwindInterfacialFlux F cL cR ≤ max cL cR * max F 0 + min cL cR * min F 0 := by
  rw [upwindInterfacialFlux_eq_max_min]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left cL cR) (le_max_right F 0))
    (mul_le_mul_of_nonpos_right (min_le_right cL cR) (min_le_right F 0))
end UpwindInterfacialFlux

/-! ### Audusse--Perthame Hydrostatic Reconstruction -/

section HydrostaticReconstruction

/-- Left hydrostatically reconstructed depth $\max(0, h_L + z_L - \max(z_L, z_R))$. -/
noncomputable def hydrostaticDepthLeft (zL zR hL : ℝ) : ℝ := max 0 (hL + zL - max zL zR)

/-- Right hydrostatically reconstructed depth $\max(0, h_R + z_R - \max(z_L, z_R))$. -/
noncomputable def hydrostaticDepthRight (zL zR hR : ℝ) : ℝ := max 0 (hR + zR - max zL zR)

/-- Left interface hydrostatic topographic source $\frac{g}{2}((h_{i+1/2,-})^2 - h_L^2)$. -/
noncomputable def hydrostaticSourceLeft (g zL zR hL : ℝ) : ℝ :=
  (g / 2) * (hydrostaticDepthLeft zL zR hL ^ 2 - hL ^ 2)

/-- Right interface hydrostatic topographic source $\frac{g}{2}(h_R^2 - (h_{i-1/2,+})^2)$. -/
noncomputable def hydrostaticSourceRight (g zL zR hR : ℝ) : ℝ :=
  (g / 2) * (hR ^ 2 - hydrostaticDepthRight zL zR hR ^ 2)

/-- Centered Audusse--Perthame cell source
$S_M = \frac{g}{2}((h_{M+1/2,-})^2 - (h_{M-1/2,+})^2)$. -/
noncomputable def hydrostaticCellSource (g zL zM zR hM : ℝ) : ℝ :=
  (g / 2) * (hydrostaticDepthLeft zM zR hM ^ 2 - hydrostaticDepthRight zL zM hM ^ 2)

theorem hydrostaticDepthLeft_def (zL zR hL : ℝ) :
    hydrostaticDepthLeft zL zR hL = max 0 (hL + zL - max zL zR) := rfl

theorem hydrostaticDepthRight_def (zL zR hR : ℝ) :
    hydrostaticDepthRight zL zR hR = max 0 (hR + zR - max zL zR) := rfl

theorem hydrostaticSourceLeft_def (g zL zR hL : ℝ) :
    hydrostaticSourceLeft g zL zR hL =
      (g / 2) * (hydrostaticDepthLeft zL zR hL ^ 2 - hL ^ 2) := rfl

theorem hydrostaticSourceRight_def (g zL zR hR : ℝ) :
    hydrostaticSourceRight g zL zR hR =
      (g / 2) * (hR ^ 2 - hydrostaticDepthRight zL zR hR ^ 2) := rfl

theorem hydrostaticCellSource_def (g zL zM zR hM : ℝ) :
    hydrostaticCellSource g zL zM zR hM =
      (g / 2) * (hydrostaticDepthLeft zM zR hM ^ 2 - hydrostaticDepthRight zL zM hM ^ 2) := rfl

lemma hydrostaticDepthLeft_nonneg (zL zR hL : ℝ) : 0 ≤ hydrostaticDepthLeft zL zR hL :=
  le_max_left 0 _

lemma hydrostaticDepthRight_nonneg (zL zR hR : ℝ) : 0 ≤ hydrostaticDepthRight zL zR hR :=
  le_max_left 0 _

lemma hydrostaticDepthLeft_le {hL : ℝ} (hh : 0 ≤ hL) (zL zR : ℝ) :
    hydrostaticDepthLeft zL zR hL ≤ hL := max_le hh (by linarith [le_max_left zL zR])

lemma hydrostaticDepthRight_le {hR : ℝ} (hh : 0 ≤ hR) (zL zR : ℝ) :
    hydrostaticDepthRight zL zR hR ≤ hR := max_le hh (by linarith [le_max_right zL zR])

lemma hydrostaticDepthLeft_swap (zL zR h : ℝ) :
    hydrostaticDepthLeft zL zR h = hydrostaticDepthRight zR zL h := by
  rw [hydrostaticDepthLeft_def, hydrostaticDepthRight_def, max_comm zL zR]

@[simp] lemma hydrostaticDepthLeft_eq_of_ge {zL zR hL : ℝ} (hz : zR ≤ zL) (hh : 0 ≤ hL) :
    hydrostaticDepthLeft zL zR hL = hL := by
  rw [hydrostaticDepthLeft_def, max_eq_left hz, add_sub_cancel_right, max_eq_right hh]

@[simp] lemma hydrostaticDepthRight_eq_of_ge {zL zR hR : ℝ} (hz : zL ≤ zR) (hh : 0 ≤ hR) :
    hydrostaticDepthRight zL zR hR = hR := by
  rw [hydrostaticDepthRight_def, max_eq_right hz, add_sub_cancel_right, max_eq_right hh]

/-- Sum of interface topographic sources equals the centered cell source. -/
theorem hydrostaticSourceLeft_add_sourceRight (g zL zM zR hM : ℝ) :
    hydrostaticSourceLeft g zM zR hM + hydrostaticSourceRight g zL zM hM =
      hydrostaticCellSource g zL zM zR hM := by
  rw [hydrostaticSourceLeft_def, hydrostaticSourceRight_def, hydrostaticCellSource_def]; ring

/-- **Well-balanced lake-at-rest depth symmetry**: if $h_L + z_L = h_R + z_R$, then
$h_{i+1/2,-} = h_{i+1/2,+}$. -/
theorem hydrostaticDepth_lake_at_rest {zL zR hL hR : ℝ} (h : hL + zL = hR + zR) :
    hydrostaticDepthLeft zL zR hL = hydrostaticDepthRight zL zR hR := by
  rw [hydrostaticDepthLeft_def, hydrostaticDepthRight_def, h]

/-- **Well-balanced centered cell pressure-source balance** across cell $M$ at constant free
surface ($h_L + z_L = h_M + z_M = h_R + z_R$). -/
theorem hydrostaticPressure_sub_eq_cellSource_lake_at_rest (g : ℝ)
    {zL zM zR hL hM hR : ℝ} (hLM : hL + zL = hM + zM) (hMR : hM + zM = hR + zR) :
    (g / 2) * hydrostaticDepthRight zM zR hR ^ 2 -
        (g / 2) * hydrostaticDepthLeft zL zM hL ^ 2 =
      hydrostaticCellSource g zL zM zR hM := by
  rw [hydrostaticCellSource_def, hydrostaticDepth_lake_at_rest hLM,
    ← hydrostaticDepth_lake_at_rest hMR]; ring

/-- **Discrete consistency on wet cells**: when both reconstructed depths are wet,
`hydrostaticCellSource` equals the midpoint discrete topographic force. -/
theorem hydrostaticCellSource_eq_wet_consistent (g : ℝ) {zL zM zR hM : ℝ}
    (hR : 0 ≤ hM + zM - max zM zR) (hL : 0 ≤ hM + zM - max zL zM) :
    hydrostaticCellSource g zL zM zR hM =
      -g * ((hydrostaticDepthLeft zM zR hM + hydrostaticDepthRight zL zM hM) / 2) *
        (max zM zR - max zL zM) := by
  rw [hydrostaticCellSource_def, hydrostaticDepthLeft_def, hydrostaticDepthRight_def,
    max_eq_right hR, max_eq_right hL]; ring
end HydrostaticReconstruction

/-! ### CFL Positivity and 5-Point Discrete Maximum Principle -/

section PositivityAndDMP

/-- Conservative 1D horizontal finite-volume mass update $h - \sigma\,(F_R - F_L)$. -/
def fvMassUpdate (h σ FL FR : ℝ) : ℝ := h - σ * (FR - FL)

/-- Conservative horizontal--vertical cell mass update
$h - \sigma\,(F_R - F_L) - \Delta t\,(G_{\mathrm{top}} - G_{\mathrm{bot}})$. -/
def fvCellMassUpdate (h σ dt FL FR Gbot Gtop : ℝ) : ℝ :=
  h - σ * (FR - FL) - dt * (Gtop - Gbot)

/-- Conservative passive-tracer mass update $(h c)^{\mathrm{new}}$ using upwind interfacial fluxes
for horizontal $(F_L, F_R)$ and vertical $(G_{\mathrm{bot}}, G_{\mathrm{top}})$ fluxes. -/
noncomputable def fvTracerMassUpdate (h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ) : ℝ :=
  h * cM - σ * (upwindInterfacialFlux FR cM cR - upwindInterfacialFlux FL cL cM) -
    dt * (upwindInterfacialFlux Gtop cM cTop - upwindInterfacialFlux Gbot cBot cM)

/-- Updated passive-tracer concentration $(h c)^{\mathrm{new}} / h^{\mathrm{new}}$ for the
conservative 5-point upwind scheme (meaningful whenever `fvCellMassUpdate > 0`). -/
noncomputable def fvTracerUpdate (h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ) : ℝ :=
  fvTracerMassUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop /
    fvCellMassUpdate h σ dt FL FR Gbot Gtop

theorem fvMassUpdate_def (h σ FL FR : ℝ) : fvMassUpdate h σ FL FR = h - σ * (FR - FL) := rfl

theorem fvCellMassUpdate_def (h σ dt FL FR Gbot Gtop : ℝ) :
    fvCellMassUpdate h σ dt FL FR Gbot Gtop = h - σ * (FR - FL) - dt * (Gtop - Gbot) := rfl

theorem fvTracerMassUpdate_def (h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ) :
    fvTracerMassUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop =
      h * cM - σ * (upwindInterfacialFlux FR cM cR - upwindInterfacialFlux FL cL cM) -
        dt * (upwindInterfacialFlux Gtop cM cTop - upwindInterfacialFlux Gbot cBot cM) := rfl

theorem fvTracerUpdate_def (h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ) :
    fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop =
      fvTracerMassUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop /
        fvCellMassUpdate h σ dt FL FR Gbot Gtop := rfl

@[simp, grind =] lemma fvCellMassUpdate_zero_vertical (h σ dt FL FR : ℝ) :
    fvCellMassUpdate h σ dt FL FR 0 0 = fvMassUpdate h σ FL FR := by
  rw [fvCellMassUpdate_def, fvMassUpdate_def]; ring

private lemma fvCellMassUpdate_eq_sum_weights (h σ dt FL FR Gbot Gtop : ℝ) :
    (h - σ * (max FR 0 - min FL 0) - dt * (max Gtop 0 - min Gbot 0)) +
      (σ * max FL 0) + (-σ * min FR 0) + (dt * max Gbot 0) + (-dt * min Gtop 0) =
    fvCellMassUpdate h σ dt FL FR Gbot Gtop := by
  rw [fvCellMassUpdate_def]
  have h1 : ∀ x : ℝ, max x 0 + min x 0 = x := fun x ↦ by rw [max_add_min, add_zero]
  linarith [congrArg (σ * ·) (h1 FR), congrArg (σ * ·) (h1 FL),
    congrArg (dt * ·) (h1 Gtop), congrArg (dt * ·) (h1 Gbot)]

private lemma fvCellMassUpdate_ge_margin (h σ dt FL FR Gbot Gtop : ℝ)
    (hσ : 0 ≤ σ) (hdt : 0 ≤ dt) :
    h - (σ * (max FR 0 - min FL 0) + dt * (max Gtop 0 - min Gbot 0)) ≤
      fvCellMassUpdate h σ dt FL FR Gbot Gtop := by
  rw [← fvCellMassUpdate_eq_sum_weights]
  linarith [mul_nonneg hσ (le_max_right FL 0), mul_nonneg hdt (le_max_right Gbot 0),
    mul_nonpos_of_nonneg_of_nonpos hσ (min_le_right FR 0),
    mul_nonpos_of_nonneg_of_nonpos hdt (min_le_right Gtop 0)]

/-- Positivity of `fvCellMassUpdate` under the combined outgoing-flux CFL condition. -/
theorem fvCellMassUpdate_nonneg_of_cfl {h σ dt FL FR Gbot Gtop : ℝ} (hσ : 0 ≤ σ) (hdt : 0 ≤ dt)
    (hcfl : σ * (max FR 0 - min FL 0) + dt * (max Gtop 0 - min Gbot 0) ≤ h) :
    0 ≤ fvCellMassUpdate h σ dt FL FR Gbot Gtop := by
  linarith [fvCellMassUpdate_ge_margin h σ dt FL FR Gbot Gtop hσ hdt]

/-- Strict positivity of `fvCellMassUpdate` under the strict combined CFL condition. -/
theorem fvCellMassUpdate_pos_of_cfl {h σ dt FL FR Gbot Gtop : ℝ} (hσ : 0 ≤ σ) (hdt : 0 ≤ dt)
    (hcfl : σ * (max FR 0 - min FL 0) + dt * (max Gtop 0 - min Gbot 0) < h) :
    0 < fvCellMassUpdate h σ dt FL FR Gbot Gtop := by
  linarith [fvCellMassUpdate_ge_margin h σ dt FL FR Gbot Gtop hσ hdt]

/-- Positivity of `fvMassUpdate` under $\sigma\,(\max(F_R, 0) - \min(F_L, 0)) \le h$. -/
theorem fvMassUpdate_nonneg_of_cfl {h σ FL FR : ℝ} (hσ : 0 ≤ σ)
    (hcfl : σ * (max FR 0 - min FL 0) ≤ h) : 0 ≤ fvMassUpdate h σ FL FR := by
  rw [← fvCellMassUpdate_zero_vertical h σ 0 FL FR]
  exact fvCellMassUpdate_nonneg_of_cfl hσ le_rfl (by simpa using hcfl)

/-- Strict positivity of `fvMassUpdate` under $\sigma\,(\max(F_R, 0) - \min(F_L, 0)) < h$. -/
theorem fvMassUpdate_pos_of_cfl {h σ FL FR : ℝ} (hσ : 0 ≤ σ)
    (hcfl : σ * (max FR 0 - min FL 0) < h) : 0 < fvMassUpdate h σ FL FR := by
  rw [← fvCellMassUpdate_zero_vertical h σ 0 FL FR]
  exact fvCellMassUpdate_pos_of_cfl hσ le_rfl (by simpa using hcfl)

/-- Positivity of `fvMassUpdate` for split fluxes $F_L = F^+_L + F^-_M$, $F_R = F^+_M + F^-_R$. -/
theorem fvMassUpdate_split_nonneg_of_cfl {h σ fPosL fNegM fPosM fNegR : ℝ} (hσ : 0 ≤ σ)
    (hL : 0 ≤ fPosL) (hR : fNegR ≤ 0) (hcfl : σ * (fPosM - fNegM) ≤ h) :
    0 ≤ fvMassUpdate h σ (fPosL + fNegM) (fPosM + fNegR) := by
  rw [fvMassUpdate_def]; linarith [mul_nonneg hσ hL, mul_nonpos_of_nonneg_of_nonpos hσ hR]

/-- Strict positivity of `fvMassUpdate` for split fluxes under $\sigma\,(F^+_M - F^-_M) < h$. -/
theorem fvMassUpdate_split_pos_of_cfl {h σ fPosL fNegM fPosM fNegR : ℝ} (hσ : 0 ≤ σ)
    (hL : 0 ≤ fPosL) (hR : fNegR ≤ 0) (hcfl : σ * (fPosM - fNegM) < h) :
    0 < fvMassUpdate h σ (fPosL + fNegM) (fPosM + fNegR) := by
  rw [fvMassUpdate_def]; linarith [mul_nonneg hσ hL, mul_nonpos_of_nonneg_of_nonpos hσ hR]

/-- Non-negativity of the kinetic mass update under $\sigma\,(F^+_M - F^-_M) \le h_M$. -/
theorem fvMassUpdate_kinetic_nonneg {χ : ℝ → ℝ} (hχ : IsKineticKernel χ)
    {hL hM hR uL uM uR cL cM cR σ : ℝ} (hhL : 0 ≤ hL) (hhR : 0 ≤ hR) (hcL : 0 < cL)
    (hcR : 0 < cR) (hσ : 0 ≤ σ)
    (hcfl : σ * (kineticFluxPos χ hM uM cM - kineticFluxNeg χ hM uM cM) ≤ hM) :
    0 ≤ fvMassUpdate hM σ (kineticTotalMassFlux χ hL uL cL hM uM cM)
      (kineticTotalMassFlux χ hM uM cM hR uR cR) :=
  fvMassUpdate_split_nonneg_of_cfl hσ (kineticFluxPos_nonneg hχ hhL uL hcL)
    (kineticFluxNeg_nonpos hχ hhR uR hcR) hcfl

/-- Strict positivity of the kinetic mass update under $\sigma\,(F^+_M - F^-_M) < h_M$. -/
theorem fvMassUpdate_kinetic_pos {χ : ℝ → ℝ} (hχ : IsKineticKernel χ)
    {hL hM hR uL uM uR cL cM cR σ : ℝ} (hhL : 0 ≤ hL) (hhR : 0 ≤ hR) (hcL : 0 < cL)
    (hcR : 0 < cR) (hσ : 0 ≤ σ)
    (hcfl : σ * (kineticFluxPos χ hM uM cM - kineticFluxNeg χ hM uM cM) < hM) :
    0 < fvMassUpdate hM σ (kineticTotalMassFlux χ hL uL cL hM uM cM)
      (kineticTotalMassFlux χ hM uM cM hR uR cR) :=
  fvMassUpdate_split_pos_of_cfl hσ (kineticFluxPos_nonneg hχ hhL uL hcL)
    (kineticFluxNeg_nonpos hχ hhR uR hcR) hcfl

/-- Five-point linear combination decomposition of `fvTracerMassUpdate`. -/
theorem fvTracerMassUpdate_eq_linear_comb (h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ) :
    fvTracerMassUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop =
      (h - σ * (max FR 0 - min FL 0) - dt * (max Gtop 0 - min Gbot 0)) * cM +
        (σ * max FL 0) * cL + (-σ * min FR 0) * cR +
        (dt * max Gbot 0) * cBot + (-dt * min Gtop 0) * cTop := by
  rw [fvTracerMassUpdate_def, upwindInterfacialFlux_eq_max_min FR cM cR,
    upwindInterfacialFlux_eq_max_min FL cL cM, upwindInterfacialFlux_eq_max_min Gtop cM cTop,
    upwindInterfacialFlux_eq_max_min Gbot cBot cM]; ring

/-- **Constant-state preservation** for `fvTracerUpdate` when $h^{\mathrm{new}} \ne 0$. -/
theorem fvTracerUpdate_const {h σ dt FL FR Gbot Gtop : ℝ} (c : ℝ)
    (hhNew : fvCellMassUpdate h σ dt FL FR Gbot Gtop ≠ 0) :
    fvTracerUpdate h σ dt FL FR Gbot Gtop c c c c c = c := by
  rw [fvTracerUpdate_def, fvTracerMassUpdate_def, upwindInterfacialFlux_self,
    upwindInterfacialFlux_self, upwindInterfacialFlux_self, upwindInterfacialFlux_self]
  have hnum : h * c - σ * (c * FR - c * FL) - dt * (c * Gtop - c * Gbot) =
      fvCellMassUpdate h σ dt FL FR Gbot Gtop * c := by rw [fvCellMassUpdate_def]; ring
  rw [hnum, mul_div_cancel_left₀ _ hhNew]

section TracerDMP
variable {h σ dt FL FR Gbot Gtop cM cL cR cBot cTop : ℝ}
variable (hσ : 0 ≤ σ) (hdt : 0 ≤ dt)
variable (hcfl : σ * (max FR 0 - min FL 0) + dt * (max Gtop 0 - min Gbot 0) ≤ h)
include hσ hdt hcfl

private lemma fvCellWeights_nonneg :
    0 ≤ h - σ * (max FR 0 - min FL 0) - dt * (max Gtop 0 - min Gbot 0) ∧
      0 ≤ σ * max FL 0 ∧ 0 ≤ -σ * min FR 0 ∧ 0 ≤ dt * max Gbot 0 ∧ 0 ≤ -dt * min Gtop 0 :=
  ⟨by linarith, mul_nonneg hσ (le_max_right FL 0),
    by linarith [mul_nonpos_of_nonneg_of_nonpos hσ (min_le_right FR 0)],
    mul_nonneg hdt (le_max_right Gbot 0),
    by linarith [mul_nonpos_of_nonneg_of_nonpos hdt (min_le_right Gtop 0)]⟩

/-- Non-negativity of `fvTracerMassUpdate` under CFL (valid even if $h^{\mathrm{new}} = 0$). -/
theorem fvTracerMassUpdate_nonneg_of_cfl
    (hcM : 0 ≤ cM) (hcL : 0 ≤ cL) (hcR : 0 ≤ cR) (hcBot : 0 ≤ cBot) (hcTop : 0 ≤ cTop) :
    0 ≤ fvTracerMassUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fvCellWeights_nonneg hσ hdt hcfl
  rw [fvTracerMassUpdate_eq_linear_comb]; positivity

variable (hhNew : 0 < fvCellMassUpdate h σ dt FL FR Gbot Gtop)
include hhNew

/-- **Convex combination representation of `fvTracerUpdate`** under CFL with
$h^{\mathrm{new}} > 0$. -/
theorem fvTracerUpdate_eq_convex_comb (cM cL cR cBot cTop : ℝ) :
    ∃ wM wL wR wBot wTop : ℝ,
      0 ≤ wM ∧ 0 ≤ wL ∧ 0 ≤ wR ∧ 0 ≤ wBot ∧ 0 ≤ wTop ∧ wM + wL + wR + wBot + wTop = 1 ∧
      fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop =
        wM * cM + wL * cL + wR * cR + wBot * cBot + wTop * cTop := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fvCellWeights_nonneg hσ hdt hcfl
  set hNew := fvCellMassUpdate h σ dt FL FR Gbot Gtop
  have hne : hNew ≠ 0 := hhNew.ne'
  refine ⟨(h - σ * (max FR 0 - min FL 0) - dt * (max Gtop 0 - min Gbot 0)) / hNew,
    (σ * max FL 0) / hNew, (-σ * min FR 0) / hNew, (dt * max Gbot 0) / hNew,
    (-dt * min Gtop 0) / hNew, div_nonneg h1 hhNew.le, div_nonneg h2 hhNew.le,
    div_nonneg h3 hhNew.le, div_nonneg h4 hhNew.le, div_nonneg h5 hhNew.le, ?_, ?_⟩
  · have hsum := fvCellMassUpdate_eq_sum_weights h σ dt FL FR Gbot Gtop; field_simp; linarith
  · rw [fvTracerUpdate_def, fvTracerMassUpdate_eq_linear_comb]; ring

/-- Lower bound for `fvTracerUpdate` from a common lower bound $m$ on all five stencil values. -/
theorem le_fvTracerUpdate_of_cfl {m : ℝ}
    (hmM : m ≤ cM) (hmL : m ≤ cL) (hmR : m ≤ cR) (hmBot : m ≤ cBot) (hmTop : m ≤ cTop) :
    m ≤ fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop := by
  obtain ⟨wM, wL, wR, wBot, wTop, hwM, hwL, hwR, hwBot, hwTop, hsum, heq⟩ :=
    fvTracerUpdate_eq_convex_comb hσ hdt hcfl hhNew cM cL cR cBot cTop
  rw [heq, show m = wM * m + wL * m + wR * m + wBot * m + wTop * m by
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, hsum, one_mul]]
  gcongr

/-- Upper bound for `fvTracerUpdate` from a common upper bound $M$ on all five stencil values. -/
theorem fvTracerUpdate_le_of_cfl {M : ℝ}
    (hMM : cM ≤ M) (hML : cL ≤ M) (hMR : cR ≤ M) (hMBot : cBot ≤ M) (hMTop : cTop ≤ M) :
    fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop ≤ M := by
  obtain ⟨wM, wL, wR, wBot, wTop, hwM, hwL, hwR, hwBot, hwTop, hsum, heq⟩ :=
    fvTracerUpdate_eq_convex_comb hσ hdt hcfl hhNew cM cL cR cBot cTop
  rw [heq, show M = wM * M + wL * M + wR * M + wBot * M + wTop * M by
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, hsum, one_mul]]
  gcongr

/-- **5-point discrete minimum principle** for `fvTracerUpdate`. -/
theorem min_le_fvTracerUpdate :
    min (min (min cM cL) cR) (min cBot cTop) ≤
      fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop :=
  le_fvTracerUpdate_of_cfl hσ hdt hcfl hhNew
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

/-- **5-point discrete maximum principle** for `fvTracerUpdate`. -/
theorem fvTracerUpdate_le_max :
    fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop ≤
      max (max (max cM cL) cR) (max cBot cTop) :=
  fvTracerUpdate_le_of_cfl hσ hdt hcfl hhNew
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

/-- **Non-negativity of `fvTracerUpdate`** when all five stencil values are non-negative. -/
theorem fvTracerUpdate_nonneg
    (hcM : 0 ≤ cM) (hcL : 0 ≤ cL) (hcR : 0 ≤ cR) (hcBot : 0 ≤ cBot) (hcTop : 0 ≤ cTop) :
    0 ≤ fvTracerUpdate h σ dt FL FR Gbot Gtop cM cL cR cBot cTop :=
  le_fvTracerUpdate_of_cfl hσ hdt hcfl hhNew hcM hcL hcR hcBot hcTop
end TracerDMP
end PositivityAndDMP

end NumericalAnalysis.FiniteVolume
