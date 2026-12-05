module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Porous-Medium Pressure Transformation, Darcy Flux, PQV Bounds, and Weak Solutions

Reusable analytical foundations for the porous medium equation with Fisher–KPP reaction
`u_t = Δ(u^m) + u (1 - u)` (`m > 1`) in `ℝ^N`: pressure/density transformations, Darcy flux
calculus, PQV reaction bounds and Riccati barrier, radial/Euclidean/convection PME operators,
and `N`-dimensional weak solutions on `EuclideanSpace ℝ (Fin N)`.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Pressure and Density Transformations -/

section PressureTransform

/-- Equilibrium pressure `v_* = m / (m - 1)` corresponding to unit density `u = 1`. -/
def pmePressureEquilibrium (m : ℝ) : ℝ := m / (m - 1)

theorem pmePressureEquilibrium_def (m : ℝ) : pmePressureEquilibrium m = m / (m - 1) := rfl

/-- The equilibrium pressure `m / (m - 1)` is positive for `m > 1`. -/
theorem pmePressureEquilibrium_pos {m : ℝ} (hm : 1 < m) : 0 < pmePressureEquilibrium m :=
  div_pos (by linarith) (sub_pos.mpr hm)

/-- The equilibrium pressure `m / (m - 1)` exceeds `1` for `m > 1`. -/
theorem one_lt_pmePressureEquilibrium {m : ℝ} (hm : 1 < m) : 1 < pmePressureEquilibrium m := by
  rw [pmePressureEquilibrium_def, one_lt_div (sub_pos.mpr hm)]; linarith

/-- Porous-medium pressure variable `v = (m / (m - 1)) u^(m - 1)`. -/
def pmePressure (m u : ℝ) : ℝ := (m / (m - 1)) * u ^ (m - 1)

theorem pmePressure_def (m u : ℝ) : pmePressure m u = (m / (m - 1)) * u ^ (m - 1) := rfl

@[simp] theorem pmePressure_zero {m : ℝ} (hm : 1 < m) : pmePressure m 0 = 0 := by
  rw [pmePressure_def, Real.zero_rpow (sub_pos.mpr hm).ne', mul_zero]

@[simp] theorem pmePressure_one (m : ℝ) : pmePressure m 1 = pmePressureEquilibrium m := by
  rw [pmePressure_def, pmePressureEquilibrium_def, Real.one_rpow, mul_one]

/-- Clearing `(m - 1)` from `pmePressure m u` yields `m u^(m - 1)`. -/
theorem mul_pmePressure {m u : ℝ} (hm : 1 < m) : (m - 1) * pmePressure m u = m * u ^ (m - 1) := by
  rw [pmePressure_def]; field_simp [(sub_pos.mpr hm).ne']

/-- The porous-medium pressure is nonnegative for `m > 1` and `u ≥ 0`. -/
theorem pmePressure_nonneg {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) : 0 ≤ pmePressure m u :=
  mul_nonneg (pmePressureEquilibrium_pos hm).le (Real.rpow_nonneg hu _)

/-- The porous-medium pressure is positive for `m > 1` and `u > 0`. -/
theorem pmePressure_pos {m u : ℝ} (hm : 1 < m) (hu : 0 < u) : 0 < pmePressure m u :=
  mul_pos (pmePressureEquilibrium_pos hm) (Real.rpow_pos_of_pos hu _)

/-- For `m > 1` and `u ≥ 0`, the pressure is positive iff the density is positive. -/
theorem pmePressure_pos_iff {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) :
    0 < pmePressure m u ↔ 0 < u :=
  ⟨fun h ↦ hu.lt_or_eq.resolve_right fun h0 ↦ by simp [← h0, pmePressure_zero hm] at h,
    pmePressure_pos hm⟩

/-- For `m > 1`, `pmePressure m` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_pmePressure {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (pmePressure m) (Set.Ici 0) := fun _ hu₁ _ _ hlt ↦
  mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hu₁ hlt (sub_pos.mpr hm)) (pmePressureEquilibrium_pos hm)

/-- Order characterization of `pmePressure m` on `[0, ∞)` for `m > 1`. -/
theorem pmePressure_le_pmePressure {m u₁ u₂ : ℝ} (hm : 1 < m) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    pmePressure m u₁ ≤ pmePressure m u₂ ↔ u₁ ≤ u₂ :=
  (strictMonoOn_pmePressure hm).le_iff_le hu₁ hu₂

/-- Strict order characterization of `pmePressure m` on `[0, ∞)` for `m > 1`. -/
theorem pmePressure_lt_pmePressure {m u₁ u₂ : ℝ} (hm : 1 < m) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    pmePressure m u₁ < pmePressure m u₂ ↔ u₁ < u₂ :=
  (strictMonoOn_pmePressure hm).lt_iff_lt hu₁ hu₂

/-- Inverse porous-medium density `u = (((m - 1) / m) v)^(1 / (m - 1))`. -/
def pmeDensity (m v : ℝ) : ℝ := (((m - 1) / m) * v) ^ (1 / (m - 1))

theorem pmeDensity_def (m v : ℝ) : pmeDensity m v = (((m - 1) / m) * v) ^ (1 / (m - 1)) := rfl

@[simp] theorem pmeDensity_zero {m : ℝ} (hm : 1 < m) : pmeDensity m 0 = 0 := by
  rw [pmeDensity_def, mul_zero, Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hm).ne')]

@[simp] theorem pmeDensity_equilibrium {m : ℝ} (hm : 1 < m) :
    pmeDensity m (pmePressureEquilibrium m) = 1 := by
  rw [pmeDensity_def, pmePressureEquilibrium_def, show ((m - 1) / m) * (m / (m - 1)) = 1 by
    field_simp [(by linarith : m ≠ 0), (sub_pos.mpr hm).ne'], Real.one_rpow]

/-- The recovered porous-medium density is nonnegative for `m > 1` and `v ≥ 0`. -/
theorem pmeDensity_nonneg {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) : 0 ≤ pmeDensity m v :=
  Real.rpow_nonneg (mul_nonneg (div_nonneg (sub_pos.mpr hm).le (by linarith)) hv) _

/-- The recovered porous-medium density is positive for `m > 1` and `v > 0`. -/
theorem pmeDensity_pos {m v : ℝ} (hm : 1 < m) (hv : 0 < v) : 0 < pmeDensity m v :=
  Real.rpow_pos_of_pos (mul_pos (div_pos (sub_pos.mpr hm) (by linarith)) hv) _

/-- For `m > 1` and `v ≥ 0`, the recovered density is positive iff the pressure is positive. -/
theorem pmeDensity_pos_iff {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) : 0 < pmeDensity m v ↔ 0 < v :=
  ⟨fun h ↦ hv.lt_or_eq.resolve_right fun h0 ↦ by simp [← h0, pmeDensity_zero hm] at h,
    pmeDensity_pos hm⟩

/-- Left inverse identity: `pmeDensity m (pmePressure m u) = u` for `m > 1` and `u ≥ 0`. -/
theorem pmeDensity_pmePressure {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) :
    pmeDensity m (pmePressure m u) = u := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [pmeDensity_def, pmePressure_def, ← mul_assoc,
    show ((m - 1) / m) * (m / (m - 1)) = 1 by field_simp [(by linarith : m ≠ 0), hm1],
    one_mul, ← Real.rpow_mul hu, mul_one_div_cancel hm1, Real.rpow_one]

/-- Right inverse identity: `pmePressure m (pmeDensity m v) = v` for `m > 1` and `v ≥ 0`. -/
theorem pmePressure_pmeDensity {m v : ℝ} (hm : 1 < m) (hv : 0 ≤ v) :
    pmePressure m (pmeDensity m v) = v := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [pmePressure_def, pmeDensity_def,
    ← Real.rpow_mul (mul_nonneg (div_nonneg (sub_pos.mpr hm).le (by linarith)) hv),
    one_div_mul_cancel hm1, Real.rpow_one]
  field_simp [(by linarith : m ≠ 0), hm1]

/-- For `m > 1`, `pmeDensity m` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_pmeDensity {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (pmeDensity m) (Set.Ici 0) := fun _ hv₁ _ _ hlt ↦
  have hc : 0 < (m - 1) / m := div_pos (sub_pos.mpr hm) (by linarith)
  Real.rpow_lt_rpow (mul_nonneg hc.le hv₁) (mul_lt_mul_of_pos_left hlt hc)
    (one_div_pos.mpr (sub_pos.mpr hm))

/-- Order characterization of `pmeDensity m` on `[0, ∞)` for `m > 1`. -/
theorem pmeDensity_le_pmeDensity {m v₁ v₂ : ℝ} (hm : 1 < m) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    pmeDensity m v₁ ≤ pmeDensity m v₂ ↔ v₁ ≤ v₂ :=
  (strictMonoOn_pmeDensity hm).le_iff_le hv₁ hv₂

/-- Pressures in `[0, m / (m - 1)]` correspond to densities at most `1`. -/
theorem pmeDensity_le_one_of_le_equilibrium {m v : ℝ} (hm : 1 < m) (hv₀ : 0 ≤ v)
    (hv : v ≤ pmePressureEquilibrium m) : pmeDensity m v ≤ 1 := by
  rw [← pmeDensity_equilibrium hm]
  exact (pmeDensity_le_pmeDensity hm hv₀ (pmePressureEquilibrium_pos hm).le).mpr hv

/-- Normalized pressure reaction `F(ξ) = 1 - (((m - 1) / m) ξ)^(1 / (m - 1))`. -/
def pmeNormalizedReaction (m ξ : ℝ) : ℝ := 1 - pmeDensity m ξ

theorem pmeNormalizedReaction_def (m ξ : ℝ) : pmeNormalizedReaction m ξ = 1 - pmeDensity m ξ := rfl

@[simp] theorem pmeNormalizedReaction_zero {m : ℝ} (hm : 1 < m) :
    pmeNormalizedReaction m 0 = 1 := by rw [pmeNormalizedReaction_def, pmeDensity_zero hm, sub_zero]

@[simp] theorem pmeNormalizedReaction_equilibrium {m : ℝ} (hm : 1 < m) :
    pmeNormalizedReaction m (pmePressureEquilibrium m) = 0 := by
  rw [pmeNormalizedReaction_def, pmeDensity_equilibrium hm, sub_self]

/-- The normalized reaction is nonnegative on `[0, m / (m - 1)]`. -/
theorem pmeNormalizedReaction_nonneg {m ξ : ℝ} (hm : 1 < m) (hξ₀ : 0 ≤ ξ)
    (hξ : ξ ≤ pmePressureEquilibrium m) : 0 ≤ pmeNormalizedReaction m ξ :=
  sub_nonneg.mpr (pmeDensity_le_one_of_le_equilibrium hm hξ₀ hξ)

/-- Fisher–KPP reaction in pressure coordinates `f(v) = (m - 1) v (1 - pmeDensity m v)`. -/
def pmePressureReaction (m v : ℝ) : ℝ := (m - 1) * v * (1 - pmeDensity m v)

theorem pmePressureReaction_def (m v : ℝ) :
    pmePressureReaction m v = (m - 1) * v * (1 - pmeDensity m v) := rfl

/-- Factorization of the pressure reaction through the normalized reaction `F(v)`. -/
theorem pmePressureReaction_eq_mul_normalizedReaction (m v : ℝ) :
    pmePressureReaction m v = (m - 1) * v * pmeNormalizedReaction m v := rfl

@[simp] theorem pmePressureReaction_zero (m : ℝ) : pmePressureReaction m 0 = 0 := by
  rw [pmePressureReaction_def, mul_zero, zero_mul]

@[simp] theorem pmePressureReaction_equilibrium {m : ℝ} (hm : 1 < m) :
    pmePressureReaction m (pmePressureEquilibrium m) = 0 := by
  rw [pmePressureReaction_eq_mul_normalizedReaction, pmeNormalizedReaction_equilibrium hm, mul_zero]

/-- Evaluating the pressure reaction on `pmePressure m u` recovers `m u^(m - 1) (1 - u)`. -/
theorem pmePressureReaction_pmePressure {m u : ℝ} (hm : 1 < m) (hu : 0 ≤ u) :
    pmePressureReaction m (pmePressure m u) = m * u ^ (m - 1) * (1 - u) := by
  rw [pmePressureReaction_def, mul_pmePressure hm, pmeDensity_pmePressure hm hu]

/-- The pressure reaction is nonnegative on `[0, m / (m - 1)]`. -/
theorem pmePressureReaction_nonneg {m v : ℝ} (hm : 1 < m) (hv₀ : 0 ≤ v)
    (hv : v ≤ pmePressureEquilibrium m) : 0 ≤ pmePressureReaction m v :=
  mul_nonneg (mul_nonneg (sub_pos.mpr hm).le hv₀) (pmeNormalizedReaction_nonneg hm hv₀ hv)

end PressureTransform

/-! ### 2. First- and Second-Order Darcy Flux Calculus -/

section DarcyFlux

private lemma rpow_sub_one_eq_mul {a p : ℝ} (ha : 0 < a) : a ^ (p - 1) = a ^ (p - 2) * a := by
  rw [← Real.rpow_add_one ha.ne', show p - 2 + 1 = p - 1 by ring]

/-- Derivative of `u ↦ (m / (m - 1)) u^(m - 1)` for `m > 1` and `u > 0`. -/
theorem hasDerivAt_pmePressure {m u : ℝ} (hm : 1 < m) (hu : 0 < u) :
    HasDerivAt (pmePressure m) (m * u ^ (m - 2)) u := by
  refine ((Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl hu.ne')).const_mul
    (m / (m - 1))).congr_deriv ?_
  rw [show m - 1 - 1 = m - 2 by ring]; field_simp [(sub_pos.mpr hm).ne']

/-- Chain rule for `x ↦ pmePressure m (u x)` on the positivity set of `u`. -/
theorem hasDerivAt_pmePressure_comp {m : ℝ} {u : ℝ → ℝ} {u' r : ℝ} (hm : 1 < m) (hu : 0 < u r)
    (hdu : HasDerivAt u u' r) :
    HasDerivAt (fun x ↦ pmePressure m (u x)) (m * (u r) ^ (m - 2) * u') r :=
  (hasDerivAt_pmePressure hm hu).comp r hdu

/-- **Darcy flux identity (`HasDerivAt` form)**: `(u^m)'(r) = u(r) * (m u(r)^(m - 2) u'(r))`. -/
theorem hasDerivAt_rpow_eq_mul_deriv_pmePressure {m : ℝ} {u : ℝ → ℝ} {u' r : ℝ}
    (hu : 0 < u r) (hdu : HasDerivAt u u' r) :
    HasDerivAt (fun x ↦ (u x) ^ m) (u r * (m * (u r) ^ (m - 2) * u')) r := by
  refine (hdu.rpow_const (p := m) (Or.inl hu.ne')).congr_deriv ?_
  rw [rpow_sub_one_eq_mul hu]; ring

/-- **Darcy flux identity (`deriv` form)**: `(u^m)'(r) = u(r) v'(r)` for `v = pmePressure m ∘ u`. -/
theorem deriv_rpow_eq_mul_deriv_pmePressure {m : ℝ} {u : ℝ → ℝ} {r : ℝ} (hm : 1 < m)
    (hu : 0 < u r) (hdu : DifferentiableAt ℝ u r) :
    deriv (fun x ↦ (u x) ^ m) r = u r * deriv (fun x ↦ pmePressure m (u x)) r := by
  rw [(hasDerivAt_rpow_eq_mul_deriv_pmePressure hu hdu.hasDerivAt).deriv,
    (hasDerivAt_pmePressure_comp hm hu hdu.hasDerivAt).deriv]

/-- Local Darcy flux identity on a neighborhood of `r` where `u` is positive and differentiable. -/
theorem deriv_rpow_eventuallyEq_mul_deriv_pmePressure {m : ℝ} {u : ℝ → ℝ} {r : ℝ} (hm : 1 < m)
    (hu : 0 < u r) (hdu : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ u x) :
    deriv (fun x ↦ (u x) ^ m) =ᶠ[𝓝 r] fun x ↦ u x * deriv (fun y ↦ pmePressure m (u y)) x := by
  filter_upwards [hdu.self_of_nhds.continuousAt.eventually (Ioi_mem_nhds hu), hdu] with x hx hdx
  exact deriv_rpow_eq_mul_deriv_pmePressure hm hx hdx

/-- Second derivative of the flux `u^m` in pressure coordinates: `(u^m)'' = u v'' + u' v'`. -/
theorem hasDerivAt_deriv_rpow_of_pmePressure {m : ℝ} {u : ℝ → ℝ} {u' v'' r : ℝ} (hm : 1 < m)
    (hu : 0 < u r) (hdu : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ u x) (hu' : HasDerivAt u u' r)
    (hv'' : HasDerivAt (deriv (fun y ↦ pmePressure m (u y))) v'' r) :
    HasDerivAt (deriv (fun y ↦ (u y) ^ m))
      (u r * v'' + u' * deriv (fun y ↦ pmePressure m (u y)) r) r :=
  ((hu'.mul hv'').congr_deriv (add_comm _ _)).congr_of_eventuallyEq
    (deriv_rpow_eventuallyEq_mul_deriv_pmePressure hm hu hdu)

/-- Algebraic second-order identity relating `(m - 1) v v'' + (v')²` to `(u^m)'' = u v'' + u' v'`.
-/
theorem pressure_second_deriv_identity {m u u' v'' : ℝ} (hm : 1 < m) (hu : 0 < u) :
    (m - 1) * pmePressure m u * v'' + (m * u ^ (m - 2) * u') ^ 2 =
      m * u ^ (m - 2) * (u * v'' + u' * (m * u ^ (m - 2) * u')) := by
  rw [mul_pmePressure hm, rpow_sub_one_eq_mul hu]; ring

/-- Derivative of `v ↦ (((m - 1) / m) v)^(1 / (m - 1))` for `m > 1` and `v > 0`. -/
theorem hasDerivAt_pmeDensity {m v : ℝ} (hm : 1 < m) (hv : 0 < v) :
    HasDerivAt (pmeDensity m) ((1 / (m - 1)) * (pmeDensity m v / v)) v := by
  have hcv : 0 < ((m - 1) / m) * v := mul_pos (div_pos (sub_pos.mpr hm) (by linarith)) hv
  have hlin : HasDerivAt (fun x ↦ ((m - 1) / m) * x) ((m - 1) / m) v :=
    ((hasDerivAt_id v).const_mul ((m - 1) / m)).congr_deriv (mul_one _)
  refine ((Real.hasDerivAt_rpow_const (p := 1 / (m - 1)) (Or.inl hcv.ne')).comp v hlin).congr_deriv
    ?_
  rw [pmeDensity_def, show (((m - 1) / m) * v) ^ (1 / (m - 1)) =
      (((m - 1) / m) * v) ^ (1 / (m - 1) - 1) * (((m - 1) / m) * v) by
    rw [← Real.rpow_add_one hcv.ne', sub_add_cancel]]
  field_simp [hv.ne']

/-- Derivative of `F(ξ) = 1 - pmeDensity m ξ` for `m > 1` and `ξ > 0`. -/
theorem hasDerivAt_pmeNormalizedReaction {m ξ : ℝ} (hm : 1 < m) (hξ : 0 < ξ) :
    HasDerivAt (pmeNormalizedReaction m) (-(1 / (m - 1)) * (pmeDensity m ξ / ξ)) ξ :=
  ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pmeDensity hm hξ)).congr_deriv (by ring)

/-- Derivative of `f(v) = (m - 1) v (1 - pmeDensity m v)` for `m > 1` and `v > 0`. -/
theorem hasDerivAt_pmePressureReaction {m v : ℝ} (hm : 1 < m) (hv : 0 < v) :
    HasDerivAt (pmePressureReaction m)
      ((m - 1) * pmeNormalizedReaction m v - pmeDensity m v) v := by
  have hlin : HasDerivAt (fun x ↦ (m - 1) * x) (m - 1) v :=
    ((hasDerivAt_id v).const_mul (m - 1)).congr_deriv (mul_one _)
  refine (hlin.mul (hasDerivAt_pmeNormalizedReaction hm hv)).congr_deriv ?_
  field_simp [(sub_pos.mpr hm).ne', hv.ne']; ring

/-- At the equilibrium pressure `v_* = m / (m - 1)`, the pressure reaction has derivative `-1`. -/
theorem hasDerivAt_pmePressureReaction_equilibrium {m : ℝ} (hm : 1 < m) :
    HasDerivAt (pmePressureReaction m) (-1) (pmePressureEquilibrium m) :=
  (hasDerivAt_pmePressureReaction hm (pmePressureEquilibrium_pos hm)).congr_deriv (by
    rw [pmeNormalizedReaction_equilibrium hm, pmeDensity_equilibrium hm]; ring)

/-- Value of `deriv (pmePressureReaction m)` at the equilibrium pressure `m / (m - 1)`. -/
theorem deriv_pmePressureReaction_equilibrium {m : ℝ} (hm : 1 < m) :
    deriv (pmePressureReaction m) (pmePressureEquilibrium m) = -1 :=
  (hasDerivAt_pmePressureReaction_equilibrium hm).deriv

end DarcyFlux

/-! ### 3. PQV Reaction Constant and Riccati Lower Bound -/

section PQVBound

/-- Perthame–Quirós–Vázquez (PQV) reaction constant `k = min 1 (1 / (m - 1))`. -/
def pqvConstant (m : ℝ) : ℝ := min 1 (1 / (m - 1))

theorem pqvConstant_def (m : ℝ) : pqvConstant m = min 1 (1 / (m - 1)) := rfl

/-- The PQV constant is strictly positive for `m > 1`. -/
theorem pqvConstant_pos {m : ℝ} (hm : 1 < m) : 0 < pqvConstant m :=
  lt_min one_pos (one_div_pos.mpr (sub_pos.mpr hm))

/-- The PQV constant is at most `1`. -/
theorem pqvConstant_le_one (m : ℝ) : pqvConstant m ≤ 1 := min_le_left _ _

/-- The PQV constant is at most `1 / (m - 1)`. -/
theorem pqvConstant_le_inv_sub_one (m : ℝ) : pqvConstant m ≤ 1 / (m - 1) := min_le_right _ _

/-- For `1 < m ≤ 2`, the PQV constant equals `1`. -/
theorem pqvConstant_eq_one {m : ℝ} (hm₁ : 1 < m) (hm₂ : m ≤ 2) : pqvConstant m = 1 :=
  min_eq_left <| (le_one_div zero_lt_one (sub_pos.mpr hm₁)).mpr (by linarith)

/-- For `2 ≤ m`, the PQV constant equals `1 / (m - 1)`. -/
theorem pqvConstant_eq_inv_sub_one {m : ℝ} (hm : 2 ≤ m) : pqvConstant m = 1 / (m - 1) :=
  min_eq_right <| (one_div_le (by linarith) zero_lt_one).mpr (by linarith)

/-- Exact formula for `F(ξ) - ξ F'(ξ)` on `(0, ∞)`. -/
theorem pmeNormalizedReaction_sub_mul_deriv {m ξ : ℝ} (hm : 1 < m) (hξ : 0 < ξ) :
    pmeNormalizedReaction m ξ - ξ * deriv (pmeNormalizedReaction m) ξ =
      1 - ((m - 2) / (m - 1)) * pmeDensity m ξ := by
  rw [(hasDerivAt_pmeNormalizedReaction hm hξ).deriv, pmeNormalizedReaction_def]
  field_simp [(sub_pos.mpr hm).ne', hξ.ne']; ring

/-- Sharp PQV reaction lower bound: `pqvConstant m ≤ F(ξ) - ξ F'(ξ)` on `(0, m / (m - 1)]`. -/
theorem pqvConstant_le_pmeNormalizedReaction_sub_mul_deriv {m ξ : ℝ} (hm : 1 < m) (hξ₀ : 0 < ξ)
    (hξ : ξ ≤ pmePressureEquilibrium m) :
    pqvConstant m ≤ pmeNormalizedReaction m ξ - ξ * deriv (pmeNormalizedReaction m) ξ := by
  rw [pmeNormalizedReaction_sub_mul_deriv hm hξ₀]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rcases le_total m 2 with hm2 | hm2
  · have hmul : ((m - 2) / (m - 1)) * pmeDensity m ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm1.le) (pmeDensity_nonneg hm hξ₀.le)
    linarith [pqvConstant_le_one m]
  · have hmul : ((m - 2) / (m - 1)) * pmeDensity m ξ ≤ (m - 2) / (m - 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pmeDensity_le_one_of_le_equilibrium hm hξ₀.le hξ) (div_nonneg (by linarith) hm1.le)
    have hsub : 1 - (m - 2) / (m - 1) = 1 / (m - 1) := by field_simp [hm1.ne']; ring
    linarith [pqvConstant_le_inv_sub_one m]

/-- PQV time-dependent Riccati lower bound
`W(t) = -k exp(-(m - 1) k t) / (1 - exp(-(m - 1) k t))` for `Δv + f(v)`. -/
def pqvLowerBound (m t : ℝ) : ℝ :=
  -(pqvConstant m * Real.exp (-(m - 1) * pqvConstant m * t)) /
    (1 - Real.exp (-(m - 1) * pqvConstant m * t))

theorem pqvLowerBound_def (m t : ℝ) :
    pqvLowerBound m t = -(pqvConstant m * Real.exp (-(m - 1) * pqvConstant m * t)) /
      (1 - Real.exp (-(m - 1) * pqvConstant m * t)) := rfl

/-- The PQV lower bound `W(t)` is strictly negative for `m > 1` and `t > 0`. -/
theorem pqvLowerBound_neg {m t : ℝ} (hm : 1 < m) (ht : 0 < t) : pqvLowerBound m t < 0 := by
  have hk := pqvConstant_pos hm
  have harg : -(m - 1) * pqvConstant m * t < 0 := by
    linarith [mul_pos (mul_pos (sub_pos.mpr hm) hk) ht]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hk (Real.exp_pos _)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr harg))

/-- The PQV lower bound `W(t)` solves `W'(t) = (m - 1) W(t) (W(t) - k)` for `m > 1`, `t > 0`. -/
theorem hasDerivAt_pqvLowerBound {m t : ℝ} (hm : 1 < m) (ht : 0 < t) :
    HasDerivAt (pqvLowerBound m)
      ((m - 1) * pqvLowerBound m t * (pqvLowerBound m t - pqvConstant m)) t := by
  set k := pqvConstant m; set c := -(m - 1) * k
  have hc : c < 0 := by dsimp [c]; linarith [mul_pos (sub_pos.mpr hm) (pqvConstant_pos hm)]
  have hden : 1 - Real.exp (c * t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc ht))).ne'
  have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t :=
    (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one _)).exp
  refine (((hexp.const_mul k).neg).div ((hasDerivAt_const t (1 : ℝ)).sub hexp) hden).congr_deriv ?_
  rw [pqvLowerBound_def]
  change (-(k * (Real.exp (c * t) * c)) * (1 - Real.exp (c * t)) -
        -(k * Real.exp (c * t)) * (0 - Real.exp (c * t) * c)) / (1 - Real.exp (c * t)) ^ 2 =
    (m - 1) * (-(k * Real.exp (c * t)) / (1 - Real.exp (c * t))) *
      (-(k * Real.exp (c * t)) / (1 - Real.exp (c * t)) - k)
  field_simp [hden]; dsimp [c]; ring

/-- Derivative identity for the PQV Riccati lower bound `W(t)`. -/
theorem deriv_pqvLowerBound {m t : ℝ} (hm : 1 < m) (ht : 0 < t) :
    deriv (pqvLowerBound m) t =
      (m - 1) * pqvLowerBound m t * (pqvLowerBound m t - pqvConstant m) :=
  (hasDerivAt_pqvLowerBound hm ht).deriv

/-- The PQV lower bound `W(t)` has strictly positive derivative on `(0, ∞)`. -/
theorem deriv_pqvLowerBound_pos {m t : ℝ} (hm : 1 < m) (ht : 0 < t) :
    0 < deriv (pqvLowerBound m) t := by
  rw [deriv_pqvLowerBound hm ht]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hm) (pqvLowerBound_neg hm ht))
    (by linarith [pqvLowerBound_neg hm ht, pqvConstant_pos hm])

/-- The PQV lower bound `W(t)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_pqvLowerBound {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (pqvLowerBound m) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_pqvLowerBound hm ht).continuousAt.continuousWithinAt)
    fun _ ht ↦ deriv_pqvLowerBound_pos hm (by rwa [interior_Ioi] at ht)

end PQVBound

/-! ### 4. Porous-Medium Differential Operators -/

section Operators

/-- Radial Laplacian `w''(r) + ((N - 1) / r) w'(r)` in dimension `N`. -/
def radialLaplacian (N : ℕ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv w) r + ((N : ℝ) - 1) / r * deriv w r

theorem radialLaplacian_def (N : ℕ) (w : ℝ → ℝ) (r : ℝ) :
    radialLaplacian N w r = deriv (deriv w) r + ((N : ℝ) - 1) / r * deriv w r := rfl

@[simp] theorem radialLaplacian_one (w : ℝ → ℝ) (r : ℝ) :
    radialLaplacian 1 w r = deriv (deriv w) r := by rw [radialLaplacian_def]; norm_num

/-- Away from `0`, the Euclidean Laplacian of `y ↦ w ‖y‖` equals `radialLaplacian N w ‖x‖`. -/
theorem laplacian_comp_norm_eq_radialLaplacian {N : ℕ} {w : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hw : ContDiffAt ℝ 2 w ‖x‖) (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ w ‖y‖) x = radialLaplacian N w ‖x‖ := by
  rw [hw.laplacian_comp_norm hx, radialLaplacian_def, finrank_euclideanSpace_fin]; ring

/-- Radial porous-medium Fisher–KPP operator `u_t - (u^m)_{rr} - ((N - 1) / r) (u^m)_r - u (1 - u)`.
-/
def radialPMEOperator (m : ℝ) (N : ℕ) (u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun s ↦ u r s) t - radialLaplacian N (fun x ↦ (u x t) ^ m) r - u r t * (1 - u r t)

theorem radialPMEOperator_def (m : ℝ) (N : ℕ) (u : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialPMEOperator m N u r t = deriv (fun s ↦ u r s) t -
      radialLaplacian N (fun x ↦ (u x t) ^ m) r - u r t * (1 - u r t) := rfl

/-- Radial porous-medium pressure operator
`v_t - (m - 1) v (v_{rr} + ((N - 1) / r) v_r) - v_r^2 - f(v)`. -/
def radialPressureOperator (m : ℝ) (N : ℕ) (v : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun s ↦ v r s) t - (m - 1) * v r t * radialLaplacian N (fun x ↦ v x t) r -
    (deriv (fun x ↦ v x t) r) ^ 2 - pmePressureReaction m (v r t)

theorem radialPressureOperator_def (m : ℝ) (N : ℕ) (v : ℝ → ℝ → ℝ) (r t : ℝ) :
    radialPressureOperator m N v r t = deriv (fun s ↦ v r s) t -
      (m - 1) * v r t * radialLaplacian N (fun x ↦ v x t) r -
        (deriv (fun x ↦ v x t) r) ^ 2 - pmePressureReaction m (v r t) := rfl

/-- Euclidean porous-medium Fisher–KPP operator `u_t - Δ(u^m) - u (1 - u)` on `ℝ^N`. -/
def cauchyPMEOperator (m : ℝ) (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - Δ (fun y ↦ (u y t) ^ m) x - u x t * (1 - u x t)

theorem cauchyPMEOperator_def (m : ℝ) (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : cauchyPMEOperator m N u x t =
    deriv (fun s ↦ u x s) t - Δ (fun y ↦ (u y t) ^ m) x - u x t * (1 - u x t) := rfl

/-- On radial functions away from `0`, `cauchyPMEOperator` equals `radialPMEOperator`. -/
theorem cauchyPMEOperator_radial_eq {m : ℝ} {N : ℕ} {u : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun r ↦ (u r t) ^ m) ‖x‖) (hx : x ≠ 0) :
    cauchyPMEOperator m N (fun y s ↦ u ‖y‖ s) x t = radialPMEOperator m N u ‖x‖ t := by
  rw [cauchyPMEOperator_def, radialPMEOperator_def, laplacian_comp_norm_eq_radialLaplacian hu hx]

/-- One-dimensional convection traveling-wave pressure operator
`(m - 1) φ φ'' + (φ')^2 + (c + (m - 1) α φ) φ' + f(φ)`. -/
def convectionPMEOperator (m c α : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (m - 1) * φ x * deriv (deriv φ) x + (deriv φ x) ^ 2 +
    (c + (m - 1) * α * φ x) * deriv φ x + pmePressureReaction m (φ x)

theorem convectionPMEOperator_def (m c α : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    convectionPMEOperator m c α φ x = (m - 1) * φ x * deriv (deriv φ) x + (deriv φ x) ^ 2 +
      (c + (m - 1) * α * φ x) * deriv φ x + pmePressureReaction m (φ x) := rfl

/-- Exact algebraic equivalence between radial pressure and density operators on `{u > 0}`. -/
theorem radialPressureOperator_eq_mul_radialPMEOperator {m : ℝ} {N : ℕ} {u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hm : 1 < m) (hu : 0 < u r t) (hdt : DifferentiableAt ℝ (fun s ↦ u r s) t)
    (hdr : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hdd : DifferentiableAt ℝ (deriv (fun y ↦ pmePressure m (u y t))) r) :
    radialPressureOperator m N (fun x s ↦ pmePressure m (u x s)) r t =
      m * (u r t) ^ (m - 2) * radialPMEOperator m N u r t := by
  have hvr := (hasDerivAt_pmePressure_comp (u := fun y ↦ u y t) hm hu
    hdr.self_of_nhds.hasDerivAt).deriv
  have hvt := (hasDerivAt_pmePressure_comp (u := fun s ↦ u r s) hm hu hdt.hasDerivAt).deriv
  have hum1 := deriv_rpow_eq_mul_deriv_pmePressure (u := fun y ↦ u y t) hm hu hdr.self_of_nhds
  have hum2 := (hasDerivAt_deriv_rpow_of_pmePressure (u := fun y ↦ u y t) hm hu hdr
    hdr.self_of_nhds.hasDerivAt hdd.hasDerivAt).deriv
  rw [radialPressureOperator_def, radialPMEOperator_def, radialLaplacian_def, radialLaplacian_def,
    hvt, hum1, hum2, pmePressureReaction_pmePressure hm hu.le]
  have hid := pressure_second_deriv_identity (u' := deriv (fun x ↦ u x t) r)
    (v'' := deriv (deriv (fun x ↦ pmePressure m (u x t))) r) hm hu
  rw [← hvr, mul_pmePressure hm, rpow_sub_one_eq_mul hu] at hid
  rw [mul_pmePressure hm, rpow_sub_one_eq_mul hu]; linear_combination -hid

/-- On `{u(r, t) > 0}`, the radial pressure operator vanishes iff the radial PME operator does. -/
theorem radialPressureOperator_eq_zero_iff {m : ℝ} {N : ℕ} {u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hm : 1 < m) (hu : 0 < u r t) (hdt : DifferentiableAt ℝ (fun s ↦ u r s) t)
    (hdr : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hdd : DifferentiableAt ℝ (deriv (fun y ↦ pmePressure m (u y t))) r) :
    radialPressureOperator m N (fun x s ↦ pmePressure m (u x s)) r t = 0 ↔
      radialPMEOperator m N u r t = 0 := by
  rw [radialPressureOperator_eq_mul_radialPMEOperator hm hu hdt hdr hdd]
  simp [(mul_pos (by linarith : (0 : ℝ) < m) (Real.rpow_pos_of_pos hu (m - 2))).ne']

/-- Exact equivalence between the 1D convection pressure and density traveling-wave operators. -/
theorem convectionPMEOperator_pmePressure_eq {m c α : ℝ} {Φ : ℝ → ℝ} {x : ℝ}
    (hm : 1 < m) (hΦ : 0 < Φ x) (hdΦ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y)
    (hdd : DifferentiableAt ℝ (deriv (fun y ↦ pmePressure m (Φ y))) x) :
    convectionPMEOperator m c α (fun y ↦ pmePressure m (Φ y)) x =
      m * (Φ x) ^ (m - 2) * (deriv (deriv (fun y ↦ (Φ y) ^ m)) x + c * deriv Φ x +
        α * deriv (fun y ↦ (Φ y) ^ m) x + Φ x * (1 - Φ x)) := by
  have hφ' := (hasDerivAt_pmePressure_comp hm hΦ hdΦ.self_of_nhds.hasDerivAt).deriv
  have hΦm1 := deriv_rpow_eq_mul_deriv_pmePressure hm hΦ hdΦ.self_of_nhds
  have hΦm2 := (hasDerivAt_deriv_rpow_of_pmePressure hm hΦ hdΦ hdΦ.self_of_nhds.hasDerivAt
    hdd.hasDerivAt).deriv
  rw [convectionPMEOperator_def, hΦm1, hΦm2, pmePressureReaction_pmePressure hm hΦ.le,
    show (m - 1) * α * pmePressure m (Φ x) = α * ((m - 1) * pmePressure m (Φ x)) by ring,
    mul_pmePressure hm, rpow_sub_one_eq_mul hΦ]
  have hid := pressure_second_deriv_identity (u' := deriv Φ x)
    (v'' := deriv (deriv (fun y ↦ pmePressure m (Φ y))) x) hm hΦ
  rw [mul_pmePressure hm, rpow_sub_one_eq_mul hΦ] at hid
  rw [hφ']; linear_combination hid

/-- On `{Φ(x) > 0}`, the convection pressure ODE vanishes iff the density traveling-wave ODE does.
-/
theorem convectionPMEOperator_pmePressure_eq_zero_iff {m c α : ℝ} {Φ : ℝ → ℝ} {x : ℝ}
    (hm : 1 < m) (hΦ : 0 < Φ x) (hdΦ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y)
    (hdd : DifferentiableAt ℝ (deriv (fun y ↦ pmePressure m (Φ y))) x) :
    convectionPMEOperator m c α (fun y ↦ pmePressure m (Φ y)) x = 0 ↔
      deriv (deriv (fun y ↦ (Φ y) ^ m)) x + c * deriv Φ x +
        α * deriv (fun y ↦ (Φ y) ^ m) x + Φ x * (1 - Φ x) = 0 := by
  rw [convectionPMEOperator_pmePressure_eq hm hΦ hdΦ hdd]
  simp [(mul_pos (by linarith : (0 : ℝ) < m) (Real.rpow_pos_of_pos hΦ (m - 2))).ne']

end Operators

/-! ### 5. Genuine `N`-Dimensional Weak Solutions on `EuclideanSpace ℝ (Fin N)` -/

section WeakSolutions

variable {N : ℕ} {m : ℝ}

/-- Admissible compactly supported jointly `C²` space-time test function on `ℝ^N × ℝ`. -/
def IsWeakTestFunction (η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry η) ∧ HasCompactSupport (Function.uncurry η)

theorem isWeakTestFunction_def (η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsWeakTestFunction η =
      (ContDiff ℝ 2 (Function.uncurry η) ∧ HasCompactSupport (Function.uncurry η)) := rfl

@[simp, grind =] theorem isWeakTestFunction_iff {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsWeakTestFunction η ↔
      ContDiff ℝ 2 (Function.uncurry η) ∧ HasCompactSupport (Function.uncurry η) := Iff.rfl

/-- Nonnegative compactly supported jointly `C²` space-time test function on `ℝ^N × ℝ`. -/
def IsNonnegWeakTestFunction (η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  IsWeakTestFunction η ∧ ∀ x t, 0 ≤ η x t

theorem isNonnegWeakTestFunction_def (η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsNonnegWeakTestFunction η = (IsWeakTestFunction η ∧ ∀ x t, 0 ≤ η x t) := rfl

@[simp, grind =] theorem isNonnegWeakTestFunction_iff {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    IsNonnegWeakTestFunction η ↔ IsWeakTestFunction η ∧ ∀ x t, 0 ≤ η x t := Iff.rfl

private lemma hasCompactSupport_fst_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α × β → ℝ} (hf : HasCompactSupport f) (t : β) :
    HasCompactSupport (fun x ↦ f (x, t)) :=
  (hf.image continuous_fst).of_isClosed_subset isClosed_closure fun x hx ↦
    ⟨(x, t), closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy)
      (image_closure_subset_closure_image (continuous_id.prodMk continuous_const) ⟨x, hx, rfl⟩),
      rfl⟩

private lemma continuous_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (fun p : E × ℝ ↦ deriv (fun s ↦ g p.1 s) p.2) := by
  have heq : (fun p : E × ℝ ↦ deriv (fun s ↦ g p.1 s) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1) := by
    ext ⟨x, t⟩; simpa [Function.comp_def] using
      (((hg.differentiable one_ne_zero (x, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id t))).hasDerivAt).deriv
  rw [heq]; exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrable_slice {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) (t : ℝ) :
    Integrable (fun x ↦ f (x, t)) volume :=
  (hc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_fst_slice hs t)

private lemma integrable_prod_Icc {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) (T : ℝ) :
    Integrable f (volume.prod (volume.restrict (Set.Icc 0 T))) :=
  (hc.integrable_of_hasCompactSupport hs).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

/-- Spatial slices of a weak test function are `C²`. -/
theorem IsWeakTestFunction.contDiff_space {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) (t : ℝ) : ContDiff ℝ 2 (fun x ↦ η x t) :=
  hη.1.comp (contDiff_id.prodMk contDiff_const)

/-- Time slices of a weak test function are `C¹`. -/
theorem IsWeakTestFunction.contDiff_time {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) (x : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 1 (fun t ↦ η x t) :=
  (hη.1.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)

/-- Spatial slices of a weak test function have compact support. -/
theorem IsWeakTestFunction.hasCompactSupport_space {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) (t : ℝ) : HasCompactSupport (fun x ↦ η x t) :=
  hasCompactSupport_fst_slice hη.2 t

/-- Sum of two weak test functions is a weak test function. -/
theorem IsWeakTestFunction.add {η₁ η₂ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (h₁ : IsWeakTestFunction η₁) (h₂ : IsWeakTestFunction η₂) :
    IsWeakTestFunction (fun x t ↦ η₁ x t + η₂ x t) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Scalar multiple of a weak test function is a weak test function. -/
theorem IsWeakTestFunction.smul {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (c : ℝ) (hη : IsWeakTestFunction η) : IsWeakTestFunction (fun x t ↦ c * η x t) :=
  ⟨contDiff_const.mul hη.1, hη.2.mul_left⟩

private lemma IsWeakTestFunction.continuous_deriv_time {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ η p.1 s) p.2) :=
  continuous_deriv_snd (hη.1.of_le (by norm_num))

private lemma IsWeakTestFunction.hasCompactSupport_deriv_time {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) :
    HasCompactSupport (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ η p.1 s) p.2) := by
  refine hη.2.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
  rintro ⟨x, t⟩ hne; by_contra hnot
  have hslice : (fun s ↦ η x s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hnot)] with s hs
      using image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) hs
  exact hne (by simpa only [deriv_const] using Filter.EventuallyEq.deriv_eq hslice)

private lemma IsWeakTestFunction.continuous_laplacian_space {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ η y p.2) p.1) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ :=
    (ContinuousLinearMap.id ℝ _).prod 0
  have heq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ η y p.2) p.1) =
      fun p ↦ ∑ i : Fin N, iteratedFDeriv ℝ 2 (Function.uncurry η) p ![L (b i), L (b i)] := by
    ext ⟨x, t⟩
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ η y t) b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) × ℝ := fun z ↦ z + (0, t)
    have hcomp : (fun y ↦ η y t) = ((Function.uncurry η) ∘ g) ∘ L := by ext y; simp [L, g]
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right L
      (hη.1.comp (contDiff_id.add contDiff_const) : ContDiff ℝ 2 ((Function.uncurry η) ∘ g))
      x le_rfl
    have h2 : iteratedFDeriv ℝ 2 ((Function.uncurry η) ∘ g) (L x) =
        iteratedFDeriv ℝ 2 (Function.uncurry η) (L x + (0, t)) :=
      iteratedFDeriv_comp_add_right 2 (0, t) (L x)
    dsimp only; rw [hcomp, h1, h2, show L x + (0, t) = (x, t) by simp [L],
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext j; fin_cases j <;> rfl
  rw [heq]
  have hterm (i : Fin N) : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedFDeriv ℝ 2 (Function.uncurry η) p ![L (b i), L (b i)]) :=
    continuous_eval.comp ((hη.1.continuous_iteratedFDeriv (m := 2) le_rfl).prodMk continuous_const)
  fun_prop

private lemma IsWeakTestFunction.hasCompactSupport_laplacian_space
    {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hη : IsWeakTestFunction η) :
    HasCompactSupport (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ η y p.2) p.1) :=
  hη.2.of_isClosed_subset isClosed_closure (closure_minimal (fun ⟨x, t⟩ hne ↦
    closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy) (image_closure_subset_closure_image
      (continuous_id.prodMk continuous_const)
      ⟨x, TauCeti.tsupport_laplacian_subset (fun y ↦ η y t) (subset_tsupport _ hne), rfl⟩))
    isClosed_closure)

/-- Space-time weak PME integrand `u η_t + u^m Δ η + u (1 - u) η`. -/
def pmeWeakIntegrand (m : ℝ) (u η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  u x t * deriv (fun s ↦ η x s) t + (u x t) ^ m * Δ (fun y ↦ η y t) x + u x t * (1 - u x t) * η x t

theorem pmeWeakIntegrand_def (m : ℝ) (u η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : pmeWeakIntegrand m u η x t =
    u x t * deriv (fun s ↦ η x s) t + (u x t) ^ m * Δ (fun y ↦ η y t) x +
      u x t * (1 - u x t) * η x t := rfl

/-- Genuine `N`-dimensional weak solution of `u_t = Δ(u^m) + u (1 - u)` on `ℝ^N` with initial
datum `u₀`. -/
def IsWeakSolutionPME (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ T > 0, ∀ η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, IsWeakTestFunction η →
    ∫ x, u x T * η x T = (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t

theorem isWeakSolutionPME_def (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsWeakSolutionPME m u u₀ = (∀ T > 0, ∀ η, IsWeakTestFunction η →
      ∫ x, u x T * η x T =
        (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t) := rfl

@[simp, grind =] theorem isWeakSolutionPME_iff {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsWeakSolutionPME m u u₀ ↔ ∀ T > 0, ∀ η, IsWeakTestFunction η →
      ∫ x, u x T * η x T =
        (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t := Iff.rfl

/-- Genuine `N`-dimensional weak subsolution of `u_t ≤ Δ(u^m) + u (1 - u)` against nonnegative
compactly supported `C²` test functions. -/
def IsWeakSubsolutionPME (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ T > 0, ∀ η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, IsNonnegWeakTestFunction η →
    ∫ x, u x T * η x T ≤ (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t

theorem isWeakSubsolutionPME_def (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsWeakSubsolutionPME m u u₀ = (∀ T > 0, ∀ η, IsNonnegWeakTestFunction η →
      ∫ x, u x T * η x T ≤
        (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t) := rfl

@[simp, grind =] theorem isWeakSubsolutionPME_iff {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsWeakSubsolutionPME m u u₀ ↔ ∀ T > 0, ∀ η, IsNonnegWeakTestFunction η →
      ∫ x, u x T * η x T ≤
        (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t := Iff.rfl

/-- Genuine `N`-dimensional weak supersolution of `u_t ≥ Δ(u^m) + u (1 - u)` against nonnegative
compactly supported `C²` test functions. -/
def IsWeakSupersolutionPME (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ T > 0, ∀ η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, IsNonnegWeakTestFunction η →
    (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t ≤ ∫ x, u x T * η x T

theorem isWeakSupersolutionPME_def (m : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsWeakSupersolutionPME m u u₀ = (∀ T > 0, ∀ η, IsNonnegWeakTestFunction η →
      (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t ≤
        ∫ x, u x T * η x T) := rfl

@[simp, grind =] theorem isWeakSupersolutionPME_iff {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsWeakSupersolutionPME m u u₀ ↔ ∀ T > 0, ∀ η, IsNonnegWeakTestFunction η →
      (∫ x, u₀ x * η x 0) + ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t ≤
        ∫ x, u x T * η x T := Iff.rfl

/-- Every weak solution is a weak subsolution. -/
theorem IsWeakSolutionPME.isWeakSubsolutionPME {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsWeakSolutionPME m u u₀) :
    IsWeakSubsolutionPME m u u₀ := fun T hT η hη ↦ (h T hT η hη.1).le

/-- Every weak solution is a weak supersolution. -/
theorem IsWeakSolutionPME.isWeakSupersolutionPME {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsWeakSolutionPME m u u₀) :
    IsWeakSupersolutionPME m u u₀ := fun T hT η hη ↦ (h T hT η hη.1).ge

private def bumpTestFunction (N : ℕ) {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
  fun x t ↦ (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N))) x *
    (⟨S, S + 1, hS, lt_add_one S⟩ : ContDiffBump (0 : ℝ)) t

private lemma isNonnegWeakTestFunction_bumpTestFunction (N : ℕ) {R S : ℝ}
    (hR : 0 < R) (hS : 0 < S) : IsNonnegWeakTestFunction (bumpTestFunction N hR hS) := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨R, R + 1, hR, lt_add_one R⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨S, S + 1, hS, lt_add_one S⟩
  refine ⟨⟨((φ.contDiff (n := 2)).comp contDiff_fst).mul ((χ.contDiff (n := 2)).comp contDiff_snd),
    (φ.hasCompactSupport.prod χ.hasCompactSupport).of_isClosed_subset isClosed_closure
      (closure_minimal (fun ⟨x, t⟩ hne ↦
        ⟨subset_tsupport _ fun h0 ↦ hne (by simp [bumpTestFunction, φ, h0]),
          subset_tsupport _ fun h0 ↦ hne (by simp [bumpTestFunction, χ, h0])⟩)
        (isClosed_closure.prod isClosed_closure))⟩, fun _ _ ↦ mul_nonneg φ.nonneg χ.nonneg⟩

private lemma integral_bumpTestFunction_Icc_pos (N : ℕ) :
    ∃ η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, IsNonnegWeakTestFunction η ∧
      0 < ∫ t in Set.Icc (0 : ℝ) 1, ∫ x : EuclideanSpace ℝ (Fin N), η x t := by
  have h1 : (0 : ℝ) < 1 := one_pos; have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨bumpTestFunction N h1 h2, isNonnegWeakTestFunction_bumpTestFunction N h1 h2, ?_⟩
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 1 + 1, h1, lt_add_one 1⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 2 + 1, h2, lt_add_one 2⟩
  have hcongr : ∫ t in Set.Icc (0 : ℝ) 1, ∫ x, bumpTestFunction N h1 h2 x t =
      ∫ _ in Set.Icc (0 : ℝ) 1, ∫ x : EuclideanSpace ℝ (Fin N), φ x :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      have hχ1 : χ t = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
      change ∫ x : EuclideanSpace ℝ (Fin N), φ x * χ t = ∫ x, φ x; simp [hχ1]
  rw [hcongr, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul,
    integral_pos_iff_support_of_nonneg (fun _ ↦ φ.nonneg)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 h1) (measure_mono fun x hx ↦ by
    simp [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)])

private lemma weakTestFunction_decomposition {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hη : IsWeakTestFunction η) :
    ∃ η₁ η₂ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      IsNonnegWeakTestFunction η₁ ∧ IsNonnegWeakTestFunction η₂ ∧
        ∀ x t, η x t = η₁ x t - η₂ x t := by
  obtain ⟨R₀, hR₀⟩ :=
    (hη.2.image continuous_fst).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  obtain ⟨S₀, hS₀⟩ := (hη.2.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS : 0 < max S₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C, hC⟩ := hη.1.continuous.norm.bddAbove_range_of_hasCompactSupport hη.2.norm
  set M := max C 0; have hM : 0 ≤ M := le_max_right _ _
  let ψ := bumpTestFunction N hR hS
  have hψ := isNonnegWeakTestFunction_bumpTestFunction N hR hS
  refine ⟨fun x t ↦ η x t + M * ψ x t, fun x t ↦ M * ψ x t,
    ⟨⟨hη.1.add (contDiff_const.mul hψ.1.1), hη.2.add hψ.1.2.mul_left⟩, fun x t ↦ ?_⟩,
    ⟨hψ.1.smul M, fun x t ↦ mul_nonneg hM (hψ.2 x t)⟩, fun _ _ ↦ by ring⟩
  dsimp only
  by_cases hmem : (x, t) ∈ tsupport (Function.uncurry η)
  · have hψ1 : ψ x t = 1 := by
      dsimp [ψ, bumpTestFunction]
      rw [ContDiffBump.one_of_mem_closedBall _
          (Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ ⟨(x, t), hmem, rfl⟩)),
        ContDiffBump.one_of_mem_closedBall _
          (Metric.closedBall_subset_closedBall (le_max_left S₀ 1) (hS₀ ⟨(x, t), hmem, rfl⟩)),
        mul_one]
    have hbd : |η x t| ≤ M :=
      (show ‖Function.uncurry η (x, t)‖ ≤ C from hC ⟨(x, t), rfl⟩).trans (le_max_left _ _)
    rw [hψ1, mul_one]; linarith [(abs_le.mp hbd).1]
  · have hz : η x t = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) hmem
    rw [hz, zero_add]; exact mul_nonneg hM (hψ.2 x t)

private lemma integrable_pmeWeakIntegrand (hm : 0 ≤ m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hη : IsWeakTestFunction η) :
    Continuous (Function.uncurry (pmeWeakIntegrand m u η)) ∧
      HasCompactSupport (Function.uncurry (pmeWeakIntegrand m u η)) :=
  ⟨((hu.mul hη.continuous_deriv_time).add
    ((hu.rpow_const fun _ ↦ Or.inr hm).mul hη.continuous_laplacian_space)).add
    ((hu.mul ((continuous_const (y := (1 : ℝ))).sub hu)).mul hη.1.continuous),
    (hη.hasCompactSupport_deriv_time.mul_left.add
      hη.hasCompactSupport_laplacian_space.mul_left).add hη.2.mul_left⟩

/-- For continuous `u` and `u₀` with `m ≥ 0`, a function is a weak solution of the porous-medium
Fisher–KPP equation if and only if it is both a weak subsolution and a weak supersolution. -/
theorem isWeakSolutionPME_iff_sub_and_super (hm : 0 ≤ m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : Continuous (Function.uncurry u)) (hu₀ : Continuous u₀) :
    IsWeakSolutionPME m u u₀ ↔ IsWeakSubsolutionPME m u u₀ ∧ IsWeakSupersolutionPME m u u₀ := by
  refine ⟨fun h ↦ ⟨h.isWeakSubsolutionPME, h.isWeakSupersolutionPME⟩, fun ⟨hsub, hsup⟩ T hT η hη ↦
    ?_⟩
  obtain ⟨η₁, η₂, hη₁, hη₂, hdecomp⟩ := weakTestFunction_decomposition hη
  have heq₁ := le_antisymm (hsub T hT η₁ hη₁) (hsup T hT η₁ hη₁)
  have heq₂ := le_antisymm (hsub T hT η₂ hη₂) (hsup T hT η₂ hη₂)
  have hfn : η = fun x t ↦ η₁ x t - η₂ x t := funext fun x ↦ funext fun t ↦ hdecomp x t
  have hslice (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : Continuous g) (s : ℝ) :
      ∫ x, g x * η x s = (∫ x, g x * η₁ x s) - ∫ x, g x * η₂ x s := by
    simp_rw [hfn, mul_sub]
    exact integral_sub ((hg.mul (hη₁.1.contDiff_space s).continuous).integrable_of_hasCompactSupport
      (hη₁.1.hasCompactSupport_space s).mul_left)
      ((hg.mul (hη₂.1.contDiff_space s).continuous).integrable_of_hasCompactSupport
        (hη₂.1.hasCompactSupport_space s).mul_left)
  obtain ⟨hc1, hs1⟩ := integrable_pmeWeakIntegrand hm hu hη₁.1
  obtain ⟨hc2, hs2⟩ := integrable_pmeWeakIntegrand hm hu hη₂.1
  have hRt : ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η x t =
      (∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η₁ x t) -
        ∫ t in Set.Icc 0 T, ∫ x, pmeWeakIntegrand m u η₂ x t := by
    have hI₁ : IntegrableOn (fun t ↦ ∫ x, pmeWeakIntegrand m u η₁ x t) (Set.Icc 0 T) volume :=
      (integrable_prod_Icc hc1 hs1 T).integral_prod_right
    have hI₂ : IntegrableOn (fun t ↦ ∫ x, pmeWeakIntegrand m u η₂ x t) (Set.Icc 0 T) volume :=
      (integrable_prod_Icc hc2 hs2 T).integral_prod_right
    rw [← integral_sub hI₁ hI₂]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    have hi₁ : Integrable (fun x ↦ pmeWeakIntegrand m u η₁ x t) volume := integrable_slice hc1 hs1 t
    have hi₂ : Integrable (fun x ↦ pmeWeakIntegrand m u η₂ x t) volume := integrable_slice hc2 hs2 t
    rw [← integral_sub hi₁ hi₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [pmeWeakIntegrand]
    rw [show deriv (fun s ↦ η x s) t = deriv (fun s ↦ η₁ x s) t - deriv (fun s ↦ η₂ x s) t from by
        rw [hfn]; exact deriv_sub ((hη₁.1.contDiff_time x).differentiable one_ne_zero t)
          ((hη₂.1.contDiff_time x).differentiable one_ne_zero t),
      show Δ (fun y ↦ η y t) x = Δ (fun y ↦ η₁ y t) x - Δ (fun y ↦ η₂ y t) x from by
        rw [hfn]; exact (hη₁.1.contDiff_space t).contDiffAt.laplacian_sub
          (hη₂.1.contDiff_space t).contDiffAt, hdecomp x t]; ring
  have hL := hslice (fun x ↦ u x T) (hu.comp (continuous_id.prodMk continuous_const)) T
  have hR0 := hslice u₀ hu₀ 0; linarith

private lemma weakRHS_const (m c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {η : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hη : IsWeakTestFunction η) :
    (∫ x : EuclideanSpace ℝ (Fin N), c * η x 0) +
        ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin N),
          pmeWeakIntegrand m (fun _ _ ↦ c) η x t =
      (∫ x : EuclideanSpace ℝ (Fin N), c * η x T) +
        c * (1 - c) * ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin N), η x t := by
  have hint_dt : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ η p.2 s) p.1)
      ((volume.restrict (Set.Icc 0 T)).prod volume) :=
    (integrable_prod_Icc hη.continuous_deriv_time hη.hasCompactSupport_deriv_time T).swap
  have hftc : ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin N), deriv (fun s ↦ η x s) t =
      (∫ x, η x T) - ∫ x, η x 0 := by
    rw [integral_integral_swap hint_dt]
    have h1 (x) : ∫ t in Set.Icc 0 T, deriv (fun s ↦ η x s) t = η x T - η x 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
      exact intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ (hη.contDiff_time x).differentiable one_ne_zero t)
        (((hη.contDiff_time x).continuous_deriv le_rfl).intervalIntegrable 0 T)
    simp_rw [h1]
    exact integral_sub (integrable_slice hη.1.continuous hη.2 T)
      (integrable_slice hη.1.continuous hη.2 0)
  have hinner (t : ℝ) : ∫ x : EuclideanSpace ℝ (Fin N), pmeWeakIntegrand m (fun _ _ ↦ c) η x t =
      c * (∫ x, deriv (fun s ↦ η x s) t) + c * (1 - c) * ∫ x, η x t := by
    have hi1 : Integrable (fun x ↦ c * deriv (fun s ↦ η x s) t) volume :=
      (integrable_slice hη.continuous_deriv_time hη.hasCompactSupport_deriv_time t).const_mul c
    have hi2 : Integrable (fun x ↦ c ^ m * Δ (fun y ↦ η y t) x) volume :=
      (integrable_slice hη.continuous_laplacian_space
        hη.hasCompactSupport_laplacian_space t).const_mul (c ^ m)
    have hi3 : Integrable (fun x ↦ c * (1 - c) * η x t) volume :=
      (integrable_slice hη.1.continuous hη.2 t).const_mul _
    have hi12 : Integrable (fun x ↦ c * deriv (fun s ↦ η x s) t + c ^ m * Δ (fun y ↦ η y t) x)
        volume := hi1.add hi2
    dsimp only [pmeWeakIntegrand]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (μ := volume)
        (hη.contDiff_space t) (hη.hasCompactSupport_space t), mul_zero, add_zero]
  simp_rw [hinner]
  have hi_dt : IntegrableOn (fun t ↦ c * ∫ x, deriv (fun s ↦ η x s) t) (Set.Icc 0 T) volume :=
    hint_dt.integral_prod_left.const_mul c
  have hi_η : IntegrableOn (fun t ↦ c * (1 - c) * ∫ x, η x t) (Set.Icc 0 T) volume :=
    (integrable_prod_Icc hη.1.continuous hη.2 T).integral_prod_right.const_mul _
  rw [integral_add hi_dt hi_η, integral_const_mul, integral_const_mul, hftc,
    integral_const_mul, integral_const_mul]; ring

/-- The identically zero function is a weak solution for every `m ≠ 0` and dimension `N`. -/
theorem isWeakSolutionPME_zero (hm : m ≠ 0) :
    IsWeakSolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 0) (fun _ ↦ 0) :=
  fun _ _ _ _ ↦ by simp [pmeWeakIntegrand, Real.zero_rpow hm]

/-- The constant equilibrium `u ≡ 1` is a weak solution in every dimension `N`. -/
theorem isWeakSolutionPME_one (m : ℝ) :
    IsWeakSolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 1) (fun _ ↦ 1) :=
  fun _ hT η hη ↦ by rw [weakRHS_const m 1 hT.le hη]; simp

/-- The constant function `u ≡ 2` is a weak supersolution in every dimension `N`. -/
theorem isWeakSupersolutionPME_const_two (m : ℝ) :
    IsWeakSupersolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 2) (fun _ ↦ 2) := by
  intro T hT η hη; rw [weakRHS_const m 2 hT.le hη.1]
  have hnn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin N), η x t :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ integral_nonneg fun x ↦ hη.2 x _
  linarith

/-- The constant function `u ≡ 2` is not a weak subsolution in any dimension `N`. -/
theorem not_isWeakSubsolutionPME_const_two (m : ℝ) :
    ¬ IsWeakSubsolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 2) (fun _ ↦ 2) := by
  intro hsub; obtain ⟨η, hη, hpos⟩ := integral_bumpTestFunction_Icc_pos N
  have h := hsub 1 one_pos η hη; rw [weakRHS_const m 2 zero_le_one hη.1] at h; linarith

/-- The constant function `u ≡ 2` is not a weak solution in any dimension `N`. -/
theorem not_isWeakSolutionPME_const_two (m : ℝ) :
    ¬ IsWeakSolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 2) (fun _ ↦ 2) :=
  fun h ↦ not_isWeakSubsolutionPME_const_two m h.isWeakSubsolutionPME

/-- The constant function `u ≡ 1/2` is a weak subsolution in every dimension `N`. -/
theorem isWeakSubsolutionPME_const_half (m : ℝ) :
    IsWeakSubsolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 1 / 2) (fun _ ↦ 1 / 2) := by
  intro T hT η hη; rw [weakRHS_const m (1 / 2) hT.le hη.1]
  have hnn : 0 ≤ ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin N), η x t :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ integral_nonneg fun x ↦ hη.2 x _
  linarith

/-- The constant function `u ≡ 1/2` is not a weak supersolution in any dimension `N`. -/
theorem not_isWeakSupersolutionPME_const_half (m : ℝ) :
    ¬ IsWeakSupersolutionPME m (fun (_ : EuclideanSpace ℝ (Fin N)) _ ↦ 1 / 2) (fun _ ↦ 1 / 2) := by
  intro hsup; obtain ⟨η, hη, hpos⟩ := integral_bumpTestFunction_Icc_pos N
  have h := hsup 1 one_pos η hη; rw [weakRHS_const m (1 / 2) zero_le_one hη.1] at h; linarith

/-- One-dimensional classical-to-weak integration-by-parts identity on `[a, b] × [0, T]`: a
classical solution of `u_t = (u^m)_{xx} + u (1 - u)` with `u` jointly `C¹`, `u^m` and `η` jointly
`C²`, and `η`, `η_x` vanishing at `a` and `b`, satisfies the 1D weak PME identity. -/
theorem weakIntegral_oneDim_eq_of_classical {m a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {u η : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hflux : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (u p.1 p.2) ^ m))
    (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hη_bdry : ∀ t ∈ Set.Icc 0 T,
      η a t = 0 ∧ η b t = 0 ∧ deriv (fun y ↦ η y t) a = 0 ∧ deriv (fun y ↦ η y t) b = 0)
    (hpde : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      deriv (fun s ↦ u x s) t =
        deriv (deriv (fun y ↦ (u y t) ^ m)) x + u x t * (1 - u x t)) :
    ∫ x in a..b, u x T * η x T = (∫ x in a..b, u x 0 * η x 0) +
      ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (u x t * deriv (fun s ↦ η x s) t + (u x t) ^ m * deriv (deriv (fun y ↦ η y t)) x +
          u x t * (1 - u x t) * η x t) := by
  have hc2 {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g)) (t : ℝ) :
      ContDiff ℝ 2 (fun y ↦ g y t) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hc1 {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (x : ℝ) :
      ContDiff ℝ 1 (fun s ↦ g x s) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by norm_num)
  have hspatial (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∫ x in a..b, deriv (deriv (fun y ↦ (u y t) ^ m)) x * η x t =
        ∫ x in a..b, (u x t) ^ m * deriv (deriv (fun y ↦ η y t)) x := by
    obtain ⟨hηa, hηb, hη'a, hη'b⟩ := hη_bdry t ht
    have hfx := hc2 (g := fun y s ↦ (u y s) ^ m) hflux t; have hηx := hc2 hη t
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun y ↦ η y t) (v := deriv (fun y ↦ (u y t) ^ m))
      (fun x _ ↦ (hηx.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ ↦ ((hfx.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)
      ((hηx.continuous_deriv (by norm_num)).intervalIntegrable a b)
      (((hfx.deriv' (n := 1)).continuous_deriv le_rfl).intervalIntegrable a b)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun y ↦ (u y t) ^ m) (v := deriv (fun y ↦ η y t))
      (fun x _ ↦ (hfx.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ ↦ ((hηx.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)
      ((hfx.continuous_deriv (by norm_num)).intervalIntegrable a b)
      (((hηx.deriv' (n := 1)).continuous_deriv le_rfl).intervalIntegrable a b)
    rw [hηb, hηa, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
    rw [hη'b, hη'a, mul_zero, mul_zero, sub_self, zero_sub] at hibp2
    rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hibp1,
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hibp2]
  have hinner (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∫ x in a..b, (deriv (fun s ↦ u x s) t * η x t + u x t * deriv (fun s ↦ η x s) t) =
        ∫ x in a..b, (u x t * deriv (fun s ↦ η x s) t +
          (u x t) ^ m * deriv (deriv (fun y ↦ η y t)) x + u x t * (1 - u x t) * η x t) := by
    have hfx := hc2 (g := fun y s ↦ (u y s) ^ m) hflux t; have hηx := hc2 hη t
    have hux : Continuous (fun x ↦ u x t) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    have hi1 : IntervalIntegrable (fun x ↦ deriv (fun s ↦ u x s) t * η x t) volume a b :=
      (((continuous_deriv_snd hu).comp (continuous_id.prodMk continuous_const)).mul
        hηx.continuous).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x ↦ u x t * deriv (fun s ↦ η x s) t) volume a b :=
      (hux.mul ((continuous_deriv_snd hη1).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable a b
    have hi3 : IntervalIntegrable
        (fun x ↦ deriv (deriv (fun y ↦ (u y t) ^ m)) x * η x t) volume a b :=
      (((hfx.deriv' (n := 1)).continuous_deriv le_rfl).mul hηx.continuous).intervalIntegrable a b
    have hi4 : IntervalIntegrable
        (fun x ↦ (u x t) ^ m * deriv (deriv (fun y ↦ η y t)) x) volume a b :=
      (hfx.continuous.mul ((hηx.deriv' (n := 1)).continuous_deriv le_rfl)).intervalIntegrable a b
    have hi5 : IntervalIntegrable (fun x ↦ u x t * (1 - u x t) * η x t) volume a b :=
      ((hux.mul ((continuous_const (y := (1 : ℝ))).sub hux)).mul hηx.continuous).intervalIntegrable
        a b
    have h1 : ∫ x in a..b, deriv (fun s ↦ u x s) t * η x t = ∫ x in a..b,
        (deriv (deriv (fun y ↦ (u y t) ^ m)) x * η x t + u x t * (1 - u x t) * η x t) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [hpde x ((Set.uIcc_of_le hab) ▸ hx) t ht, add_mul]
    rw [intervalIntegral.integral_add hi1 hi2, h1, intervalIntegral.integral_add hi3 hi5,
      hspatial t ht, intervalIntegral.integral_add (hi2.add hi4) hi5,
      intervalIntegral.integral_add hi2 hi4]; ring
  have hcdt : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ u p.1 s) p.2 * η p.1 p.2 + u p.1 p.2 * deriv (fun s ↦ η p.1 s) p.2) :=
    ((continuous_deriv_snd hu).mul hη.continuous).add (hu.continuous.mul (continuous_deriv_snd hη1))
  have hswap : ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (deriv (fun s ↦ u x s) t * η x t + u x t * deriv (fun s ↦ η x s) t) =
      ∫ x in a..b, ∫ t in (0 : ℝ)..T,
        (deriv (fun s ↦ u x s) t * η x t + u x t * deriv (fun s ↦ η x s) t) := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hT]
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦
          deriv (fun s ↦ u p.1 s) p.2 * η p.1 p.2 + u p.1 p.2 * deriv (fun s ↦ η p.1 s) p.2)
        (Set.Ioc a b ×ˢ Set.Ioc 0 T) (volume.prod volume) :=
      (hcdt.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    exact integral_integral_swap h1.swap
  have hcomb : ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (u x t * deriv (fun s ↦ η x s) t + (u x t) ^ m * deriv (deriv (fun y ↦ η y t)) x +
          u x t * (1 - u x t) * η x t) =
      (∫ x in a..b, u x T * η x T) - ∫ x in a..b, u x 0 * η x 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ (hinner t ((Set.uIcc_of_le hT) ▸ ht)).symm,
      hswap, intervalIntegral.integral_congr fun x _ ↦
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ u x s * η x s)
          (fun t _ ↦ ((hc1 hu x).differentiable one_ne_zero t).hasDerivAt.mul
            ((hc1 hη1 x).differentiable one_ne_zero t).hasDerivAt)
          ((hcdt.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T)]
    exact intervalIntegral.integral_sub
      (((hu.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (hc2 hη T).continuous).intervalIntegrable a b)
      (((hu.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (hc2 hη 0).continuous).intervalIntegrable a b)
  linarith

end WeakSolutions

end PorousMedium
