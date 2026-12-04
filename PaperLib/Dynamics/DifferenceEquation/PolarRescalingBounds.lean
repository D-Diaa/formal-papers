module

public import PaperLib.Dynamics.DifferenceEquation.PolarLiftEstimates
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Polar Rescaling Constants and Angular-Radial Bounds for Cubic Normal Forms

This module defines the annulus radii, Lipschitz and error constants, smallness threshold
`sqrtEps0`, and rescaled polar coordinate maps `nfZ₀`, `nfH`, `nfZ`, `nfRad`, `nfAng` used in
the graph-transform proof of the supercritical Neimark–Sacker invariant circle, together with
unfolding identities, norm bounds, `2π`-periodicity, angular Lipschitz estimates, and azimuthal
radial variation estimates under standard Lean axioms.

## Main declarations

- `Dynamics.rLo`, `Dynamics.rHi`, `Dynamics.cIn`, `Dynamics.cOut`, `Dynamics.constCH`,
  `Dynamics.constCHLip`, `Dynamics.constCTheta`, `Dynamics.constCRho`, `Dynamics.lipSlope`,
  `Dynamics.constCRTheta`, `Dynamics.constCR0`, `Dynamics.constCRadErr`,
  `Dynamics.constCR0Lip`, `Dynamics.constCPLip`, `Dynamics.sqrtEps0` and their `*_def`
  unfolding theorems: quantitative annulus bounds, Lipschitz slopes, error constants, and
  smallness threshold for the rescaled normal form.
- `Dynamics.rLo_pos`, `Dynamics.rLo_le_rHi`, `Dynamics.cIn_pos`, `Dynamics.cIn_lt_cOut`,
  `Dynamics.cOut_pos`, `Dynamics.constCH_nonneg`, `Dynamics.constCHLip_nonneg`,
  `Dynamics.constCRho_nonneg`, `Dynamics.lipSlope_pos`, `Dynamics.constCR0_nonneg`,
  `Dynamics.sqrtEps0_pos`, `Dynamics.sqrtEps0_spec`, `Dynamics.rStar_bounds`: positivity,
  ordering, annulus inclusion, and threshold-inequality specifications.
- `Dynamics.nfZ₀`, `Dynamics.nfH`, `Dynamics.nfZ`, `Dynamics.nfRad`, `Dynamics.nfAng`, their
  `*_def` unfolding theorems, and `Dynamics.nfZ₀_zero`, `Dynamics.nfH_zero`, `Dynamics.nfZ_zero`,
  `Dynamics.nfRad_zero`, `Dynamics.nfAng_zero`: rescaled polar factors and coordinate lift maps.
- `Dynamics.nfZ₀_sub_one_norm`, `Dynamics.nfZ₀_diff_norm`, `Dynamics.nfH_norm`,
  `Dynamics.nfH_diff_norm`, `Dynamics.nfG_polar`, `Dynamics.nfRad_per`, `Dynamics.nfAng_per`,
  `Dynamics.nfZ_mem_ball`, `Dynamics.nfAng_lip`, `Dynamics.nfRad_lip_theta`: remainder bounds,
  polar identity, `2π`-equivariance, quarter-ball containment, and Lipschitz estimates.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

/-- Lower asymptotic radius `√(α_max⁻¹)` of the invariant circle in scaled coordinates. -/
noncomputable def rLo (α_max : ℝ) : ℝ := Real.sqrt α_max⁻¹

/-- Unfolding identity for `rLo`. -/
theorem rLo_def (α_max : ℝ) : rLo α_max = Real.sqrt α_max⁻¹ := by rfl

/-- Upper asymptotic radius `√(α_min⁻¹)` of the invariant circle in scaled coordinates. -/
noncomputable def rHi (α_min : ℝ) : ℝ := Real.sqrt α_min⁻¹

/-- Unfolding identity for `rHi`. -/
theorem rHi_def (α_min : ℝ) : rHi α_min = Real.sqrt α_min⁻¹ := by rfl

/-- Inner annulus coefficient `(7 / 8) * rLo α_max`. -/
noncomputable def cIn (α_max : ℝ) : ℝ := (7 / 8 : ℝ) * rLo α_max

/-- Unfolding identity for `cIn`. -/
theorem cIn_def (α_max : ℝ) : cIn α_max = (7 / 8 : ℝ) * rLo α_max := by rfl

/-- Outer annulus coefficient `(9 / 8) * rHi α_min`. -/
noncomputable def cOut (α_min : ℝ) : ℝ := (9 / 8 : ℝ) * rHi α_min

/-- Unfolding identity for `cOut`. -/
theorem cOut_def (α_min : ℝ) : cOut α_min = (9 / 8 : ℝ) * rHi α_min := by rfl

/-- Uniform remainder bound constant for `nfH` on the scaled annulus. -/
noncomputable def constCH (M α_min : ℝ) : ℝ := M * cOut α_min * (1 + cOut α_min ^ 2)

/-- Unfolding identity for `constCH`. -/
theorem constCH_def (M α_min : ℝ) :
    constCH M α_min = M * cOut α_min * (1 + cOut α_min ^ 2) := by rfl

/-- Lipschitz constant for `nfH` on the scaled annulus. -/
noncomputable def constCHLip (M α_min α_max : ℝ) : ℝ :=
  M * cOut α_min * (1 + cOut α_min ^ 2) / cIn α_max +
    M * cOut α_min ^ 2 * (1 + cOut α_min ^ 2) / cIn α_max ^ 2

/-- Unfolding identity for `constCHLip`. -/
theorem constCHLip_def (M α_min α_max : ℝ) :
    constCHLip M α_min α_max =
      M * cOut α_min * (1 + cOut α_min ^ 2) / cIn α_max +
        M * cOut α_min ^ 2 * (1 + cOut α_min ^ 2) / cIn α_max ^ 2 := by rfl

/-- Angular-deviation Lipschitz constant with respect to `θ` in `nfAng_lip`. -/
noncomputable def constCTheta (M α_min α_max : ℝ) : ℝ :=
  (4 / 3 : ℝ) * constCHLip M α_min α_max * cOut α_min

/-- Unfolding identity for `constCTheta`. -/
theorem constCTheta_def (M α_min α_max : ℝ) :
    constCTheta M α_min α_max = (4 / 3 : ℝ) * constCHLip M α_min α_max * cOut α_min := by rfl

/-- Angular-deviation Lipschitz constant with respect to `ρ` in `nfAng_lip`. -/
noncomputable def constCRho (M α_min α_max D₁ : ℝ) : ℝ :=
  (4 / 3 : ℝ) * (2 * D₁ * cOut α_min + constCHLip M α_min α_max)

/-- Unfolding identity for `constCRho`. -/
theorem constCRho_def (M α_min α_max D₁ : ℝ) :
    constCRho M α_min α_max D₁ =
      (4 / 3 : ℝ) * (2 * D₁ * cOut α_min + constCHLip M α_min α_max) := by rfl

/-- Parameter-independent graph Lipschitz slope `1 / (4 * (constCRho + 1))`. -/
noncomputable def lipSlope (M α_min α_max D₁ : ℝ) : ℝ :=
  1 / (4 * (constCRho M α_min α_max D₁ + 1))

/-- Unfolding identity for `lipSlope`. -/
theorem lipSlope_def (M α_min α_max D₁ : ℝ) :
    lipSlope M α_min α_max D₁ = 1 / (4 * (constCRho M α_min α_max D₁ + 1)) := by rfl

/-- Azimuthal Lipschitz constant for the radial map `nfRad`. -/
noncomputable def constCRTheta (M α_min α_max : ℝ) : ℝ :=
  2 * cOut α_min ^ 2 * constCHLip M α_min α_max

/-- Unfolding identity for `constCRTheta`. -/
theorem constCRTheta_def (M α_min α_max : ℝ) :
    constCRTheta M α_min α_max = 2 * cOut α_min ^ 2 * constCHLip M α_min α_max := by rfl

/-- Cubic radial approximation error constant for the unperturbed map. -/
noncomputable def constCR0 (α_min D₁ : ℝ) : ℝ :=
  10 * D₁ ^ 2 * cOut α_min ^ 5 + D₁ * cOut α_min ^ 3

/-- Unfolding identity for `constCR0`. -/
theorem constCR0_def (α_min D₁ : ℝ) :
    constCR0 α_min D₁ = 10 * D₁ ^ 2 * cOut α_min ^ 5 + D₁ * cOut α_min ^ 3 := by rfl

/-- Total cubic radial approximation error constant on the annulus. -/
noncomputable def constCRadErr (M α_min D₁ : ℝ) : ℝ :=
  constCR0 α_min D₁ + 2 * cOut α_min * constCH M α_min

/-- Unfolding identity for `constCRadErr`. -/
theorem constCRadErr_def (M α_min D₁ : ℝ) :
    constCRadErr M α_min D₁ = constCR0 α_min D₁ + 2 * cOut α_min * constCH M α_min := by rfl

/-- Radial Lipschitz discrepancy constant for the unperturbed map relative to the cubic model. -/
noncomputable def constCR0Lip (α_min D₁ : ℝ) : ℝ :=
  22 * D₁ ^ 2 * cOut α_min ^ 4 + 3 * D₁ * cOut α_min ^ 2

/-- Unfolding identity for `constCR0Lip`. -/
theorem constCR0Lip_def (α_min D₁ : ℝ) :
    constCR0Lip α_min D₁ = 22 * D₁ ^ 2 * cOut α_min ^ 4 + 3 * D₁ * cOut α_min ^ 2 := by rfl

/-- Radial Lipschitz constant for the remainder perturbation term. -/
noncomputable def constCPLip (M α_min α_max D₁ : ℝ) : ℝ :=
  2 * constCH M α_min +
    6 * cOut α_min * (constCHLip M α_min α_max + 4 * constCH M α_min * D₁ * cOut α_min)

/-- Unfolding identity for `constCPLip`. -/
theorem constCPLip_def (M α_min α_max D₁ : ℝ) :
    constCPLip M α_min α_max D₁ =
      2 * constCH M α_min +
        6 * cOut α_min *
          (constCHLip M α_min α_max + 4 * constCH M α_min * D₁ * cOut α_min) := by rfl

/-- Threshold on `√ε` ensuring all normal-form polar bounds hold simultaneously. -/
noncomputable def sqrtEps0 (R₀ M α_min α_max D₁ : ℝ) : ℝ :=
  min (1 / 2) <| min (R₀ / cOut α_min) <|
  min ((1 / 8) / (D₁ * cOut α_min ^ 2 + 1)) <| min ((1 / 8) / (constCH M α_min + 1)) <|
  min ((1 / 4) / (constCTheta M α_min α_max + 1)) <|
  min ((lipSlope M α_min α_max D₁ / 2) / (constCRTheta M α_min α_max + 1)) <|
  min ((rLo α_max / 16) / (constCRadErr M α_min D₁ + 1)) <|
  min ((1 / 8) / (constCR0Lip α_min D₁ + 1)) ((1 / 8) / (constCPLip M α_min α_max D₁ + 1))

/-- Unfolding identity for `sqrtEps0`. -/
theorem sqrtEps0_def (R₀ M α_min α_max D₁ : ℝ) :
    sqrtEps0 R₀ M α_min α_max D₁ =
      (min (1 / 2) <| min (R₀ / cOut α_min) <|
      min ((1 / 8) / (D₁ * cOut α_min ^ 2 + 1)) <| min ((1 / 8) / (constCH M α_min + 1)) <|
      min ((1 / 4) / (constCTheta M α_min α_max + 1)) <|
      min ((lipSlope M α_min α_max D₁ / 2) / (constCRTheta M α_min α_max + 1)) <|
      min ((rLo α_max / 16) / (constCRadErr M α_min D₁ + 1)) <|
      min ((1 / 8) / (constCR0Lip α_min D₁ + 1))
        ((1 / 8) / (constCPLip M α_min α_max D₁ + 1))) := by rfl

/-- Positivity of `rLo α_max` for `0 < α_max`. -/
theorem rLo_pos {α_max : ℝ} (hα : 0 < α_max) : 0 < rLo α_max := by
  rw [rLo_def]; exact Real.sqrt_pos.mpr (inv_pos.mpr hα)

/-- Monotonicity `rLo α_max ≤ rHi α_min` when `0 < α_min ≤ α_max`. -/
theorem rLo_le_rHi {α_min α_max : ℝ} (hα_min : 0 < α_min) (hα_le : α_min ≤ α_max) :
    rLo α_max ≤ rHi α_min := by
  rw [rLo_def, rHi_def]; exact Real.sqrt_le_sqrt (inv_anti₀ hα_min hα_le)

/-- Positivity of `cIn α_max` for `0 < α_max`. -/
theorem cIn_pos {α_max : ℝ} (hα : 0 < α_max) : 0 < cIn α_max := by
  rw [cIn_def]; exact mul_pos (by norm_num) (rLo_pos hα)

/-- Positivity of `cOut α_min` for `0 < α_min`. -/
theorem cOut_pos {α_min : ℝ} (hα : 0 < α_min) : 0 < cOut α_min := by
  rw [cOut_def, rHi_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (inv_pos.mpr hα))

/-- Strict inner-outer annulus ordering `cIn α_max < cOut α_min`. -/
theorem cIn_lt_cOut {α_min α_max : ℝ} (hα_min : 0 < α_min) (hα_le : α_min ≤ α_max) :
    cIn α_max < cOut α_min := by
  have h1 := rLo_pos (lt_of_lt_of_le hα_min hα_le)
  have h2 := rLo_le_rHi hα_min hα_le
  rw [cIn_def, cOut_def]; nlinarith

/-- Nonnegativity of `constCH M α_min`. -/
theorem constCH_nonneg {M α_min : ℝ} (hM : 0 ≤ M) (hα : 0 < α_min) :
    0 ≤ constCH M α_min := by
  rw [constCH_def]; have := (cOut_pos hα).le; positivity

/-- Nonnegativity of `constCHLip M α_min α_max`. -/
theorem constCHLip_nonneg {M α_min α_max : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α_min) (hα_max : 0 < α_max) :
    0 ≤ constCHLip M α_min α_max := by
  rw [constCHLip_def]; have := (cOut_pos hα).le; have := (cIn_pos hα_max).le; positivity

/-- Nonnegativity of `constCRho M α_min α_max D₁`. -/
theorem constCRho_nonneg {M α_min α_max D₁ : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α_min) (hα_max : 0 < α_max) (hD₁ : 0 ≤ D₁) :
    0 ≤ constCRho M α_min α_max D₁ := by
  rw [constCRho_def]; have := constCHLip_nonneg hM hα hα_max; have := (cOut_pos hα).le; positivity

/-- Positivity of the Lipschitz slope `lipSlope M α_min α_max D₁`. -/
theorem lipSlope_pos {M α_min α_max D₁ : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α_min) (hα_max : 0 < α_max) (hD₁ : 0 ≤ D₁) :
    0 < lipSlope M α_min α_max D₁ := by
  rw [lipSlope_def]; have := constCRho_nonneg hM hα hα_max hD₁; positivity

/-- Nonnegativity of `constCR0 α_min D₁`. -/
theorem constCR0_nonneg {α_min D₁ : ℝ} (hα : 0 < α_min) (hD₁ : 0 ≤ D₁) :
    0 ≤ constCR0 α_min D₁ := by
  rw [constCR0_def]; have := (cOut_pos hα).le; positivity

/-- Positivity of the threshold `sqrtEps0 R₀ M α_min α_max D₁`. -/
theorem sqrtEps0_pos {R₀ M α_min α_max D₁ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁) :
    0 < sqrtEps0 R₀ M α_min α_max D₁ := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hD₁_nn : 0 ≤ D₁ := (lt_of_lt_of_le hα_max hD₁).le
  have hcOut := cOut_pos hα; have hrLo := rLo_pos hα_max
  have hCH := constCH_nonneg hM hα; have hCHL := constCHLip_nonneg hM hα hα_max
  have hL := lipSlope_pos hM hα hα_max hD₁_nn
  rw [sqrtEps0_def, constCTheta_def, constCRTheta_def, constCRadErr_def, constCR0_def,
    constCR0Lip_def, constCPLip_def]
  refine lt_min (by norm_num) <| lt_min (by positivity) <| lt_min (by positivity) <|
    lt_min (by positivity) <| lt_min (by positivity) <| lt_min (by positivity) <|
    lt_min (by positivity) <| lt_min (by positivity) (by positivity)

private lemma mul_inv_add_one_lt {A s s₀ : ℝ} (hA : 0 ≤ A) (hs : s < s₀)
    {c : ℝ} (hc : 0 < c) (hle : s₀ ≤ c / (A + 1)) : A * s < c := by
  have h2 : s * (A + 1) < c := (lt_div_iff₀ (by linarith)).mp (hs.trans_le hle)
  nlinarith

/-- All smallness inequalities implied by `0 < ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2`. -/
theorem sqrtEps0_spec {R₀ M α_min α_max D₁ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) :
    let σ := Real.sqrt ε
    σ < 1 / 2 ∧ ε < 1 / 4 ∧ ε ≤ σ ∧ σ * cOut α_min ≤ R₀ ∧
    ε * D₁ * cOut α_min ^ 2 < 1 / 8 ∧
    constCH M α_min * (ε * σ) ≤ 1 / 8 ∧
    constCTheta M α_min α_max * σ ≤ 1 / 4 ∧
    constCRTheta M α_min α_max * σ ≤ lipSlope M α_min α_max D₁ / 2 ∧
    constCRadErr M α_min D₁ * σ ≤ rLo α_max / 16 ∧
    constCR0Lip α_min D₁ * ε ≤ 1 / 8 ∧
    constCPLip M α_min α_max D₁ * σ ≤ 1 / 8 := by
  intro σ
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hD₁_nn : 0 ≤ D₁ := (lt_of_lt_of_le hα_max hD₁).le
  have hcOut := cOut_pos hα; have hcOut_nn := hcOut.le
  have hCH := constCH_nonneg hM hα; have hCHL := constCHLip_nonneg hM hα hα_max
  have hL := lipSlope_pos hM hα hα_max hD₁_nn
  have hs₀_pos := sqrtEps0_pos hR₀ hM hα hα_le hD₁
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hε
  have hσ_sq : σ ^ 2 = ε := Real.sq_sqrt hε.le
  have hσ_lt : σ < sqrtEps0 R₀ M α_min α_max D₁ :=
    (Real.sqrt_lt_sqrt hε.le hε_lt).trans_eq (Real.sqrt_sq hs₀_pos.le)
  have hle := le_of_eq (sqrtEps0_def R₀ M α_min α_max D₁)
  simp only [le_min_iff] at hle
  rcases hle with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hσ_half : σ < 1 / 2 := hσ_lt.trans_le hb1
  have hε_q : ε < 1 / 4 := by nlinarith [hσ_pos, hσ_sq]
  have hεσ : ε ≤ σ := by rw [← hσ_sq, sq]; nlinarith [hσ_pos]
  have hD₁_sq : 0 ≤ D₁ * cOut α_min ^ 2 := by positivity
  have hCR0L : 0 ≤ constCR0Lip α_min D₁ := by rw [constCR0Lip_def]; positivity
  refine ⟨hσ_half, hε_q, hεσ,
    (mul_le_mul_of_nonneg_right (hσ_lt.le.trans hb2) hcOut_nn).trans_eq
      (div_mul_cancel₀ R₀ hcOut.ne'),
    by have := mul_inv_add_one_lt hD₁_sq hσ_lt (by norm_num) hb3
       linarith [mul_le_mul_of_nonneg_right hεσ hD₁_sq],
    by have := (mul_inv_add_one_lt hCH hσ_lt (by norm_num) hb4).le; nlinarith,
    (mul_inv_add_one_lt (by rw [constCTheta_def]; positivity) hσ_lt (by norm_num) hb5).le,
    (mul_inv_add_one_lt (by rw [constCRTheta_def]; positivity) hσ_lt (half_pos hL) hb6).le,
    (mul_inv_add_one_lt (by rw [constCRadErr_def, constCR0_def]; positivity) hσ_lt
      (div_pos (rLo_pos hα_max) (by norm_num)) hb7).le,
    (mul_le_mul_of_nonneg_left hεσ hCR0L).trans
      (mul_inv_add_one_lt hCR0L hσ_lt (by norm_num) hb8).le,
    (mul_inv_add_one_lt (by rw [constCPLip_def]; positivity) hσ_lt (by norm_num) hb9).le⟩

/-- Unperturbed cubic radial-angular factor `1 + ε * q * ρ ^ 2`. -/
noncomputable def nfZ₀ (q : ℂ) (ε ρ : ℝ) : ℂ := 1 + (ε : ℂ) * q * ((ρ ^ 2 : ℝ) : ℂ)

/-- Unfolding identity for `nfZ₀`. -/
theorem nfZ₀_def (q : ℂ) (ε ρ : ℝ) :
    nfZ₀ q ε ρ = 1 + (ε : ℂ) * q * ((ρ ^ 2 : ℝ) : ℂ) := by rfl

/-- Evaluation of `nfZ₀` at `ρ = 0`. -/
@[simp] theorem nfZ₀_zero (q : ℂ) (ε : ℝ) : nfZ₀ q ε 0 = 1 := by simp [nfZ₀_def]

/-- Rescaled remainder quotient `E (σ * u) / (lam * σ * u)` away from `0`. -/
noncomputable def nfH (lam : ℂ) (E : ℂ → ℂ) (σ : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else E ((σ : ℂ) * u) / (lam * (σ : ℂ) * u)

/-- Unfolding identity for `nfH`. -/
theorem nfH_def (lam : ℂ) (E : ℂ → ℂ) (σ : ℝ) (u : ℂ) :
    nfH lam E σ u = if u = 0 then 0 else E ((σ : ℂ) * u) / (lam * (σ : ℂ) * u) := by rfl

/-- Evaluation of `nfH` at `u = 0`. -/
@[simp] theorem nfH_zero (lam : ℂ) (E : ℂ → ℂ) (σ : ℝ) :
    nfH lam E σ 0 = 0 := by simp [nfH_def]

/-- Total rescaled multiplicative factor `nfZ₀ q ε ‖u‖ + nfH lam E σ u`. -/
noncomputable def nfZ (q lam : ℂ) (E : ℂ → ℂ) (ε σ : ℝ) (u : ℂ) : ℂ :=
  nfZ₀ q ε ‖u‖ + nfH lam E σ u

/-- Unfolding identity for `nfZ`. -/
theorem nfZ_def (q lam : ℂ) (E : ℂ → ℂ) (ε σ : ℝ) (u : ℂ) :
    nfZ q lam E ε σ u = nfZ₀ q ε ‖u‖ + nfH lam E σ u := by rfl

/-- Evaluation of `nfZ` at `u = 0`. -/
@[simp] theorem nfZ_zero (q lam : ℂ) (E : ℂ → ℂ) (ε σ : ℝ) :
    nfZ q lam E ε σ 0 = 1 := by simp [nfZ_def]

/-- Polar radial update map `(1 + ε) * ρ * ‖nfZ q lam E ε σ (ρ * rotUnit θ)‖`. -/
noncomputable def nfRad (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) : ℝ :=
  (1 + ε) * ρ * ‖nfZ q lam E ε σ ((ρ : ℂ) * rotUnit θ)‖

/-- Unfolding identity for `nfRad`. -/
theorem nfRad_def (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) :
    nfRad q lam E ε σ θ ρ =
      (1 + ε) * ρ * ‖nfZ q lam E ε σ ((ρ : ℂ) * rotUnit θ)‖ := by rfl

/-- Evaluation of `nfRad` at `ρ = 0`. -/
@[simp] theorem nfRad_zero (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ : ℝ) :
    nfRad q lam E ε σ θ 0 = 0 := by simp [nfRad_def]

/-- Polar angular lift `θ + arg lam + (log (nfZ q lam E ε σ (ρ * rotUnit θ))).im`. -/
noncomputable def nfAng (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) : ℝ :=
  θ + Complex.arg lam + (Complex.log (nfZ q lam E ε σ ((ρ : ℂ) * rotUnit θ))).im

/-- Unfolding identity for `nfAng`. -/
theorem nfAng_def (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) :
    nfAng q lam E ε σ θ ρ =
      θ + Complex.arg lam + (Complex.log (nfZ q lam E ε σ ((ρ : ℂ) * rotUnit θ))).im := by rfl

/-- Evaluation of `nfAng` at `ρ = 0`. -/
@[simp] theorem nfAng_zero (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ : ℝ) :
    nfAng q lam E ε σ θ 0 = θ + Complex.arg lam := by simp [nfAng_def]

/-- Distance of `nfZ₀ q ε ρ` from `1` on `[0, c_out]`. -/
theorem nfZ₀_sub_one_norm {q : ℂ} {ε ρ D₁ c_out : ℝ}
    (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ c_out) (hq : ‖q‖ ≤ D₁) :
    ‖nfZ₀ q ε ρ - 1‖ ≤ ε * D₁ * c_out ^ 2 := by
  have hD₁ : 0 ≤ D₁ := (norm_nonneg q).trans hq
  have heq : nfZ₀ q ε ρ - 1 = (ε : ℂ) * q * ((ρ ^ 2 : ℝ) : ℂ) := by rw [nfZ₀_def]; ring
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hε, Real.norm_of_nonneg (sq_nonneg ρ)]
  gcongr

/-- Lipschitz difference bound for `nfZ₀ q ε` on `[0, c_out]`. -/
theorem nfZ₀_diff_norm {q : ℂ} {ε ρ₁ ρ₂ D₁ c_out : ℝ}
    (hε : 0 ≤ ε) (hρ₁ : 0 ≤ ρ₁) (hρ₁_le : ρ₁ ≤ c_out)
    (hρ₂ : 0 ≤ ρ₂) (hρ₂_le : ρ₂ ≤ c_out) (hq : ‖q‖ ≤ D₁) :
    ‖nfZ₀ q ε ρ₁ - nfZ₀ q ε ρ₂‖ ≤ 2 * D₁ * c_out * ε * |ρ₁ - ρ₂| := by
  have hD₁ : 0 ≤ D₁ := (norm_nonneg q).trans hq
  have heq : nfZ₀ q ε ρ₁ - nfZ₀ q ε ρ₂ =
      (ε : ℂ) * q * (((ρ₁ + ρ₂ : ℝ) : ℂ) * ((ρ₁ - ρ₂ : ℝ) : ℂ)) := by
    rw [nfZ₀_def, nfZ₀_def]; push_cast; ring
  rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hε,
    Real.norm_of_nonneg (add_nonneg hρ₁ hρ₂), Real.norm_eq_abs]
  calc ε * ‖q‖ * ((ρ₁ + ρ₂) * |ρ₁ - ρ₂|)
      ≤ ε * D₁ * ((2 * c_out) * |ρ₁ - ρ₂|) := by gcongr; linarith
    _ = 2 * D₁ * c_out * ε * |ρ₁ - ρ₂| := by ring

/-- Uniform norm estimate for `nfH lam E σ u` on the annulus `c_in ≤ ‖u‖ ≤ c_out`. -/
theorem nfH_norm {lam : ℂ} {E : ℂ → ℂ} {R₀ M ε σ c_in c_out : ℝ} {u : ℂ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hσ : σ = Real.sqrt ε) (hσR : σ * c_out ≤ R₀)
    (hlam : ‖lam‖ = 1 + ε) (hc_in : 0 < c_in)
    (hu_lo : c_in ≤ ‖u‖) (hu_hi : ‖u‖ ≤ c_out)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) :
    ‖nfH lam E σ u‖ ≤ M * c_out * (1 + c_out ^ 2) * (ε * σ) := by
  have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
  have hσ_sq : σ ^ 2 = ε := by rw [hσ]; exact Real.sq_sqrt hε.le
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hc_in hu_lo
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  have hw_norm : ‖(σ : ℂ) * u‖ = σ * ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
  have hw_mem : (σ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) R₀ := by
    rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
    exact (mul_le_mul_of_nonneg_left hu_hi hσ_pos.le).trans hσR
  have hE_u : ‖E ((σ : ℂ) * u)‖ ≤ M * (ε ^ 2 * ‖u‖ ^ 2 * (1 + c_out ^ 2)) := by
    have h1 := hE ((σ : ℂ) * u) hw_mem; rw [hw_norm] at h1
    have h2 : ε * (σ * ‖u‖) ^ 2 + (σ * ‖u‖) ^ 4 = ε ^ 2 * ‖u‖ ^ 2 * (1 + ‖u‖ ^ 2) := by
      have hσ4 : σ ^ 4 = ε ^ 2 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
      linear_combination (ε * ‖u‖ ^ 2) * hσ_sq + ‖u‖ ^ 4 * hσ4
    rw [h2] at h1; exact h1.trans (by gcongr)
  have hden_ge : σ * ‖u‖ ≤ ‖lam * (σ : ℂ) * u‖ := by
    rw [norm_mul, norm_mul, hlam, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    nlinarith [hε.le, mul_pos hσ_pos hu_pos]
  rw [nfH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_ne), norm_div]
  calc ‖E ((σ : ℂ) * u)‖ / ‖lam * (σ : ℂ) * u‖
      ≤ (M * (ε ^ 2 * ‖u‖ ^ 2 * (1 + c_out ^ 2))) / (σ * ‖u‖) :=
        div_le_div₀ (by positivity) hE_u (mul_pos hσ_pos hu_pos) hden_ge
    _ = M * ‖u‖ * (1 + c_out ^ 2) * (ε * σ) := by
        field_simp [hσ_pos.ne', hu_pos.ne']; rw [← hσ_sq]
    _ ≤ M * c_out * (1 + c_out ^ 2) * (ε * σ) := by
        have := hu_pos.le.trans hu_hi; gcongr

/-- Lipschitz difference estimate for `nfH lam E σ` on the annulus `c_in ≤ ‖u‖ ≤ c_out`. -/
theorem nfH_diff_norm {lam : ℂ} {E : ℂ → ℂ} {R₀ M ε σ c_in c_out : ℝ}
    {u₁ u₂ : ℂ} (hM : 0 ≤ M) (hε : 0 < ε) (hσ : σ = Real.sqrt ε) (hσR : σ * c_out ≤ R₀)
    (hlam : ‖lam‖ = 1 + ε) (hc_in : 0 < c_in)
    (hu₁_lo : c_in ≤ ‖u₁‖) (hu₁_hi : ‖u₁‖ ≤ c_out)
    (hu₂_lo : c_in ≤ ‖u₂‖) (hu₂_hi : ‖u₂‖ ≤ c_out)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖) :
    ‖nfH lam E σ u₁ - nfH lam E σ u₂‖ ≤
      (M * c_out * (1 + c_out ^ 2) / c_in +
        M * c_out ^ 2 * (1 + c_out ^ 2) / c_in ^ 2) * (ε * σ) * ‖u₁ - u₂‖ := by
  have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
  have hσ_sq : σ ^ 2 = ε := by rw [hσ]; exact Real.sq_sqrt hε.le
  have hσ4 : σ ^ 4 = ε ^ 2 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam]; linarith)
  have hu₁_pos : 0 < ‖u₁‖ := lt_of_lt_of_le hc_in hu₁_lo
  have hu₂_pos : 0 < ‖u₂‖ := lt_of_lt_of_le hc_in hu₂_lo
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp hu₁_pos.ne'
  have hu₂_ne : u₂ ≠ 0 := norm_ne_zero_iff.mp hu₂_pos.ne'
  have hc_out_nn : 0 ≤ c_out := le_trans hu₁_pos.le hu₁_hi
  have hr_mem : σ * c_out ∈ Set.Icc (0 : ℝ) R₀ := ⟨mul_nonneg hσ_pos.le hc_out_nn, hσR⟩
  have hw_mem : ∀ u : ℂ, ‖u‖ ≤ c_out →
      (σ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) (σ * c_out) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ_pos.le]
    exact mul_le_mul_of_nonneg_left hu hσ_pos.le
  have hsplit : nfH lam E σ u₁ - nfH lam E σ u₂ =
      (E ((σ : ℂ) * u₁) - E ((σ : ℂ) * u₂)) / (lam * (σ : ℂ) * u₁) +
        E ((σ : ℂ) * u₂) * (u₂ - u₁) / (lam * (σ : ℂ) * u₁ * u₂) := by
    rw [nfH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu₁_ne),
      nfH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu₂_ne)]
    field_simp [hlam_ne, hσ_ne, hu₁_ne, hu₂_ne]; ring
  have hterm1 :
      ‖(E ((σ : ℂ) * u₁) - E ((σ : ℂ) * u₂)) / (lam * (σ : ℂ) * u₁)‖ ≤
        (M * c_out * (1 + c_out ^ 2) / c_in) * (ε * σ) * ‖u₁ - u₂‖ := by
    have hnum1 := hELip (σ * c_out) hr_mem ((σ : ℂ) * u₁) (hw_mem u₁ hu₁_hi)
      ((σ : ℂ) * u₂) (hw_mem u₂ hu₂_hi)
    have hw_diff : ‖(σ : ℂ) * u₁ - (σ : ℂ) * u₂‖ = σ * ‖u₁ - u₂‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    rw [hw_diff] at hnum1
    have hnum2 : M * (ε * (σ * c_out) + (σ * c_out) ^ 3) * (σ * ‖u₁ - u₂‖) =
        M * ε ^ 2 * c_out * (1 + c_out ^ 2) * ‖u₁ - u₂‖ := by
      linear_combination (M * ε * c_out * ‖u₁ - u₂‖) * hσ_sq + (M * c_out ^ 3 * ‖u₁ - u₂‖) * hσ4
    have hden_ge : σ * c_in ≤ ‖lam * (σ : ℂ) * u₁‖ := by
      rw [norm_mul, norm_mul, hlam, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
      nlinarith [hε.le, mul_pos hσ_pos hc_in, mul_le_mul_of_nonneg_left hu₁_lo hσ_pos.le]
    rw [norm_div]
    calc ‖E ((σ : ℂ) * u₁) - E ((σ : ℂ) * u₂)‖ / ‖lam * (σ : ℂ) * u₁‖
        ≤ (M * ε ^ 2 * c_out * (1 + c_out ^ 2) * ‖u₁ - u₂‖) / (σ * c_in) :=
          div_le_div₀ (by positivity) (hnum1.trans_eq hnum2) (mul_pos hσ_pos hc_in) hden_ge
      _ = (M * c_out * (1 + c_out ^ 2) / c_in) * (ε * σ) * ‖u₁ - u₂‖ := by
          field_simp [hσ_pos.ne', hc_in.ne']; rw [← hσ_sq]; ring
  have hterm2 :
      ‖E ((σ : ℂ) * u₂) * (u₂ - u₁) / (lam * (σ : ℂ) * u₁ * u₂)‖ ≤
        (M * c_out ^ 2 * (1 + c_out ^ 2) / c_in ^ 2) * (ε * σ) * ‖u₁ - u₂‖ := by
    have hE₂ : ‖E ((σ : ℂ) * u₂)‖ ≤ M * ε ^ 2 * c_out ^ 2 * (1 + c_out ^ 2) := by
      have h1 := hE ((σ : ℂ) * u₂) (Metric.closedBall_subset_closedBall hσR (hw_mem u₂ hu₂_hi))
      have hnorm2 : ‖(σ : ℂ) * u₂‖ ≤ σ * c_out :=
        mem_closedBall_zero_iff.mp (hw_mem u₂ hu₂_hi)
      have h2 : ε * ‖(σ : ℂ) * u₂‖ ^ 2 + ‖(σ : ℂ) * u₂‖ ^ 4 ≤
          ε * (σ * c_out) ^ 2 + (σ * c_out) ^ 4 := by gcongr
      have h3 : ε * (σ * c_out) ^ 2 + (σ * c_out) ^ 4 = ε ^ 2 * c_out ^ 2 * (1 + c_out ^ 2) := by
        linear_combination (ε * c_out ^ 2) * hσ_sq + c_out ^ 4 * hσ4
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans_eq h3) hM).trans_eq (by ring))
    have hden_ge : σ * c_in ^ 2 ≤ ‖lam * (σ : ℂ) * u₁ * u₂‖ := by
      rw [norm_mul, norm_mul, norm_mul, hlam, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
      have h12 : c_in ^ 2 ≤ ‖u₁‖ * ‖u₂‖ := by rw [sq]; gcongr
      nlinarith [hε.le, mul_pos hσ_pos (pow_pos hc_in 2), mul_le_mul_of_nonneg_left h12 hσ_pos.le]
    rw [norm_div, norm_mul, norm_sub_rev u₂ u₁]
    calc ‖E ((σ : ℂ) * u₂)‖ * ‖u₁ - u₂‖ / ‖lam * (σ : ℂ) * u₁ * u₂‖
        ≤ (M * ε ^ 2 * c_out ^ 2 * (1 + c_out ^ 2) * ‖u₁ - u₂‖) / (σ * c_in ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hE₂ (norm_nonneg _))
            (mul_pos hσ_pos (pow_pos hc_in 2)) hden_ge
      _ = (M * c_out ^ 2 * (1 + c_out ^ 2) / c_in ^ 2) * (ε * σ) * ‖u₁ - u₂‖ := by
          field_simp [hσ_pos.ne', hc_in.ne']; rw [← hσ_sq]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Exact polar representation of the rescaled cubic normal-form map via `nfRad` and `nfAng`. -/
theorem nfG_polar {lam d₁ : ℂ} {E : ℂ → ℂ} {ε σ θ ρ : ℝ}
    (hε : 0 < ε) (hσ : σ = Real.sqrt ε) (hlam : ‖lam‖ = 1 + ε) (hρ : 0 < ρ) :
    (σ⁻¹ : ℂ) * (lam * ((σ : ℂ) * ((ρ : ℂ) * rotUnit θ)) +
      d₁ * ((‖(σ : ℂ) * ((ρ : ℂ) * rotUnit θ)‖ ^ 2 : ℝ) : ℂ) *
        ((σ : ℂ) * ((ρ : ℂ) * rotUnit θ)) +
      E ((σ : ℂ) * ((ρ : ℂ) * rotUnit θ))) =
      (nfRad (lam⁻¹ * d₁) lam E ε σ θ ρ : ℂ) *
        rotUnit (nfAng (lam⁻¹ * d₁) lam E ε σ θ ρ) := by
  set u : ℂ := (ρ : ℂ) * rotUnit θ
  set Z_u : ℂ := nfZ (lam⁻¹ * d₁) lam E ε σ u
  have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
  have hσ_sq : σ ^ 2 = ε := by rw [hσ]; exact Real.sq_sqrt hε.le
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam]; linarith)
  have hu_norm : ‖u‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact hρ.ne')
  have hZ_eq :
      lam * u * Z_u =
        (σ⁻¹ : ℂ) * (lam * ((σ : ℂ) * u) +
          d₁ * ((‖(σ : ℂ) * u‖ ^ 2 : ℝ) : ℂ) * ((σ : ℂ) * u) + E ((σ : ℂ) * u)) := by
    have hnorm_su : ((‖(σ : ℂ) * u‖ ^ 2 : ℝ) : ℂ) = ((σ : ℂ) ^ 2) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, mul_pow]; push_cast; ring
    have hε_eq : (ε : ℂ) = (σ : ℂ) ^ 2 := by rw [← hσ_sq]; push_cast; ring
    simp only [Z_u, nfZ_def, nfZ₀_def, nfH_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_ne),
      hnorm_su, hε_eq]
    field_simp [hlam_ne, hσ_ne, hu_ne]
  have hlam_polar : ((1 + ε : ℝ) : ℂ) * rotUnit (Complex.arg lam) = lam := by
    have h := Complex.norm_mul_exp_arg_mul_I lam; rw [hlam] at h; rw [rotUnit_def]; exact h
  have hZ_polar : (‖Z_u‖ : ℂ) * rotUnit ((Complex.log Z_u).im) = Z_u := by
    rw [Complex.log_im, rotUnit_def]; exact Complex.norm_mul_exp_arg_mul_I Z_u
  have hrot_add :
      rotUnit (nfAng (lam⁻¹ * d₁) lam E ε σ θ ρ) =
        rotUnit θ * rotUnit (Complex.arg lam) * rotUnit ((Complex.log Z_u).im) := by
    simp only [nfAng_def, Z_u, u, rotUnit_def]; push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
  rw [← hZ_eq]
  change lam * u * Z_u =
    (nfRad (lam⁻¹ * d₁) lam E ε σ θ ρ : ℂ) * rotUnit (nfAng (lam⁻¹ * d₁) lam E ε σ θ ρ)
  rw [hrot_add, nfRad_def]
  calc lam * ((ρ : ℂ) * rotUnit θ) * nfZ (lam⁻¹ * d₁) lam E ε σ ((ρ : ℂ) * rotUnit θ)
      = (((1 + ε : ℝ) : ℂ) * rotUnit (Complex.arg lam)) * ((ρ : ℂ) * rotUnit θ) *
          ((‖Z_u‖ : ℂ) * rotUnit ((Complex.log Z_u).im)) := by rw [hlam_polar, hZ_polar]
    _ = (((1 + ε) * ρ * ‖nfZ (lam⁻¹ * d₁) lam E ε σ ((ρ : ℂ) * rotUnit θ)‖ : ℝ) : ℂ) *
          (rotUnit θ * rotUnit (Complex.arg lam) * rotUnit ((Complex.log Z_u).im)) := by
          push_cast; ring

/-- `2π`-periodicity of `nfRad` in the angular coordinate `θ`. -/
theorem nfRad_per (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) :
    nfRad q lam E ε σ (θ + 2 * Real.pi) ρ = nfRad q lam E ε σ θ ρ := by
  simp only [nfRad_def, nfZ_def, nfH_def, rotUnit_add_two_pi]

/-- `2π`-equivariance of `nfAng` in the angular coordinate `θ`. -/
theorem nfAng_per (q lam : ℂ) (E : ℂ → ℂ) (ε σ θ ρ : ℝ) :
    nfAng q lam E ε σ (θ + 2 * Real.pi) ρ = nfAng q lam E ε σ θ ρ + 2 * Real.pi := by
  simp only [nfAng_def, nfZ_def, nfH_def, rotUnit_add_two_pi]; ring

/-- Bounds on `α = -q.re`, the equilibrium radius `r_star = √(α⁻¹)`, and the annulus
`[r_star - δ₀, r_star + δ₀] ⊆ [cIn α_max, cOut α_min]`. -/
theorem rStar_bounds {α_min α_max : ℝ} {q : ℂ}
    (hα : 0 < α_min) (hq_lo : -α_max ≤ q.re) (hq_hi : q.re ≤ -α_min) :
    let α := -q.re
    let r_star := Real.sqrt α⁻¹
    let δ₀ := r_star / 8
    α_min ≤ α ∧ α ≤ α_max ∧ 0 < α ∧
    rLo α_max ≤ r_star ∧ r_star ≤ rHi α_min ∧
    0 < r_star ∧ 0 < δ₀ ∧ α * r_star ^ 2 = 1 ∧
    cIn α_max ≤ r_star - δ₀ ∧ r_star + δ₀ ≤ cOut α_min ∧
    Set.Icc (r_star - δ₀) (r_star + δ₀) ⊆ Set.Icc (cIn α_max) (cOut α_min) := by
  intro α r_star δ₀
  have hα_min : α_min ≤ α := by dsimp [α]; linarith
  have hα_max : α ≤ α_max := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le hα hα_min
  have hlo : rLo α_max ≤ r_star := by
    rw [rLo_def]; exact Real.sqrt_le_sqrt (inv_anti₀ hα_pos hα_max)
  have hhi : r_star ≤ rHi α_min := by rw [rHi_def]; exact Real.sqrt_le_sqrt (inv_anti₀ hα hα_min)
  have hr_pos : 0 < r_star := Real.sqrt_pos.mpr (inv_pos.mpr hα_pos)
  have hsq : α * r_star ^ 2 = 1 := by
    rw [show r_star ^ 2 = α⁻¹ from Real.sq_sqrt (inv_pos.mpr hα_pos).le, mul_inv_cancel₀ hα_pos.ne']
  have hc_in : cIn α_max ≤ r_star - δ₀ := by rw [cIn_def]; dsimp [δ₀]; linarith
  have hc_out : r_star + δ₀ ≤ cOut α_min := by rw [cOut_def]; dsimp [δ₀]; linarith
  exact ⟨hα_min, hα_max, hα_pos, hlo, hhi, hr_pos, by dsimp [δ₀]; linarith, hsq, hc_in,
    hc_out, fun _ hρ ↦ ⟨hc_in.trans hρ.1, hρ.2.trans hc_out⟩⟩

/-- Quarter-ball containment `nfZ q lam E ε σ u ∈ Metric.ball 1 (1 / 4)` on the annulus. -/
theorem nfZ_mem_ball {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ ρ θ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq : ‖q‖ ≤ D₁)
    (hρ_lo : cIn α_max ≤ ρ) (hρ_hi : ρ ≤ cOut α_min)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) :
    let u := (ρ : ℂ) * rotUnit θ
    nfZ₀ q ε ρ ∈ Metric.ball (1 : ℂ) (1 / 8) ∧
    nfH lam E σ u ∈ Metric.closedBall (0 : ℂ) (1 / 8) ∧
    nfZ q lam E ε σ u ∈ Metric.ball (1 : ℂ) (1 / 4) := by
  intro u
  have hcIn := cIn_pos (lt_of_lt_of_le hα hα_le)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hcIn hρ_lo
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, _, _, hσR, hεD, hCH, _⟩
  have hu_norm : ‖u‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ_pos]
  have hz0 : nfZ₀ q ε ρ ∈ Metric.ball (1 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (nfZ₀_sub_one_norm hε.le hρ_pos.le hρ_hi hq).trans_lt hεD
  have hh : nfH lam E σ u ∈ Metric.closedBall (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (nfH_norm hM hε hσ hσR hlam hcIn (hu_norm ▸ hρ_lo) (hu_norm ▸ hρ_hi) hE).trans ?_
    rw [constCH_def] at hCH; exact hCH
  have hz : nfZ q lam E ε σ u ∈ Metric.ball (1 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz0 ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rw [nfZ_def, hu_norm, show nfZ₀ q ε ρ + nfH lam E σ u - 1 =
      (nfZ₀ q ε ρ - 1) + nfH lam E σ u by ring]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨hz0, hh, hz⟩

/-- Joint angular-deviation Lipschitz estimate for `nfAng` on `[cIn α_max, cOut α_min]`. -/
theorem nfAng_lip {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε) (hq : ‖q‖ ≤ D₁)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖)
    {θ₁ θ₂ ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Icc (cIn α_max) (cOut α_min))
    (hρ₂ : ρ₂ ∈ Set.Icc (cIn α_max) (cOut α_min)) :
    |(nfAng q lam E ε σ θ₁ ρ₁ - θ₁) - (nfAng q lam E ε σ θ₂ ρ₂ - θ₂)| ≤
      constCTheta M α_min α_max * (ε * σ) * |θ₁ - θ₂| +
        constCRho M α_min α_max D₁ * ε * |ρ₁ - ρ₂| := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hcIn := cIn_pos hα_max
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hcIn hρ₁.1
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hcIn hρ₂.1
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨hσ_half, _, _, hσR, _⟩
  set u₁ := (ρ₁ : ℂ) * rotUnit θ₁; set u₂ := (ρ₂ : ℂ) * rotUnit θ₂
  have hu₁ : ‖u₁‖ = ρ₁ := by rw [norm_mul_rotUnit, abs_of_pos hρ₁_pos]
  have hu₂ : ‖u₂‖ = ρ₂ := by rw [norm_mul_rotUnit, abs_of_pos hρ₂_pos]
  have hz₁ := (nfZ_mem_ball (θ := θ₁) hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hρ₁.1 hρ₁.2 hE).2.2
  have hz₂ := (nfZ_mem_ball (θ := θ₂) hR₀ hM hα hα_le hD₁ hε hε_lt hσ hlam hq hρ₂.1 hρ₂.2 hE).2.2
  have him_eq : (nfAng q lam E ε σ θ₁ ρ₁ - θ₁) - (nfAng q lam E ε σ θ₂ ρ₂ - θ₂) =
      (Complex.log (nfZ q lam E ε σ u₁) - Complex.log (nfZ q lam E ε σ u₂)).im := by
    simp only [nfAng_def, u₁, u₂, Complex.sub_im]; ring
  have hlog : |(Complex.log (nfZ q lam E ε σ u₁) - Complex.log (nfZ q lam E ε σ u₂)).im| ≤
      (4 / 3 : ℝ) * ‖nfZ q lam E ε σ u₁ - nfZ q lam E ε σ u₂‖ :=
    (Complex.abs_im_le_norm _).trans (log_lipschitz_on_quarter_ball hz₁ hz₂)
  have hz0_diff : ‖nfZ₀ q ε ‖u₁‖ - nfZ₀ q ε ‖u₂‖‖ ≤ 2 * D₁ * cOut α_min * ε * |ρ₁ - ρ₂| := by
    rw [hu₁, hu₂]; exact nfZ₀_diff_norm hε.le hρ₁_pos.le hρ₁.2 hρ₂_pos.le hρ₂.2 hq
  have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
  have hCHLip := constCHLip_nonneg hM hα hα_max
  have hh_diff : ‖nfH lam E σ u₁ - nfH lam E σ u₂‖ ≤
      constCHLip M α_min α_max * (ε * σ) * (|ρ₁ - ρ₂| + cOut α_min * |θ₁ - θ₂|) := by
    have h1 := nfH_diff_norm hM hε hσ hσR hlam hcIn
      (hu₁ ▸ hρ₁.1) (hu₁ ▸ hρ₁.2) (hu₂ ▸ hρ₂.1) (hu₂ ▸ hρ₂.2) hE hELip
    have h2 : ‖u₁ - u₂‖ ≤ |ρ₁ - ρ₂| + cOut α_min * |θ₁ - θ₂| :=
      (norm_mul_rotUnit_sub_le (θ₁ := θ₁) (θ₂ := θ₂) hρ₁_pos.le (ρ₂ := ρ₂)).trans
        (by gcongr; exact hρ₁.2)
    rw [← constCHLip_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hh_diff2 : ‖nfH lam E σ u₁ - nfH lam E σ u₂‖ ≤
      constCHLip M α_min α_max * (ε * σ) * cOut α_min * |θ₁ - θ₂| +
        constCHLip M α_min α_max * ε * |ρ₁ - ρ₂| := by
    have : constCHLip M α_min α_max * (ε * σ) * |ρ₁ - ρ₂| ≤
        constCHLip M α_min α_max * (ε * 1) * |ρ₁ - ρ₂| := by gcongr; linarith
    linarith
  have hz_diff : ‖nfZ q lam E ε σ u₁ - nfZ q lam E ε σ u₂‖ ≤
      constCHLip M α_min α_max * cOut α_min * (ε * σ) * |θ₁ - θ₂| +
        (2 * D₁ * cOut α_min + constCHLip M α_min α_max) * ε * |ρ₁ - ρ₂| := by
    rw [show nfZ q lam E ε σ u₁ - nfZ q lam E ε σ u₂ =
      (nfZ₀ q ε ‖u₁‖ - nfZ₀ q ε ‖u₂‖) + (nfH lam E σ u₁ - nfH lam E σ u₂) by
        simp only [nfZ_def]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  rw [him_eq]
  refine hlog.trans ((mul_le_mul_of_nonneg_left hz_diff (by positivity)).trans_eq ?_)
  rw [constCTheta_def, constCRho_def]; ring

/-- Azimuthal Lipschitz estimate for `nfRad` in `θ` on `[cIn α_max, cOut α_min]`. -/
theorem nfRad_lip_theta {R₀ M α_min α_max D₁ : ℝ} {q lam : ℂ} {E : ℂ → ℂ} {ε σ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hD₁ : α_max ≤ D₁)
    (hε : 0 < ε) (hε_lt : ε < (sqrtEps0 R₀ M α_min α_max D₁) ^ 2) (hσ : σ = Real.sqrt ε)
    (hlam : ‖lam‖ = 1 + ε)
    (hE : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4))
    (hELip : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
        ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖)
    {θ₁ θ₂ ρ : ℝ} (hρ : ρ ∈ Set.Icc (cIn α_max) (cOut α_min)) :
    |nfRad q lam E ε σ θ₁ ρ - nfRad q lam E ε σ θ₂ ρ| ≤
      constCRTheta M α_min α_max * (ε * σ) * |θ₁ - θ₂| := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_le
  have hcIn := cIn_pos hα_max
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hcIn hρ.1
  have hcOut_nn : 0 ≤ cOut α_min := (cOut_pos hα).le
  have hspec := sqrtEps0_spec hR₀ hM hα hα_le hD₁ hε hε_lt
  rw [← hσ] at hspec
  rcases hspec with ⟨_, hε_q, _, hσR, _⟩
  set u₁ := (ρ : ℂ) * rotUnit θ₁; set u₂ := (ρ : ℂ) * rotUnit θ₂
  have hu₁ : ‖u₁‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ_pos]
  have hu₂ : ‖u₂‖ = ρ := by rw [norm_mul_rotUnit, abs_of_pos hρ_pos]
  have hz_diff : ‖nfZ q lam E ε σ u₁ - nfZ q lam E ε σ u₂‖ ≤
      constCHLip M α_min α_max * (ε * σ) * (cOut α_min * |θ₁ - θ₂|) := by
    rw [show nfZ q lam E ε σ u₁ - nfZ q lam E ε σ u₂ = nfH lam E σ u₁ - nfH lam E σ u₂ by
      simp only [nfZ_def, hu₁, hu₂]; ring]
    have h1 := nfH_diff_norm hM hε hσ hσR hlam hcIn
      (hu₁ ▸ hρ.1) (hu₁ ▸ hρ.2) (hu₂ ▸ hρ.1) (hu₂ ▸ hρ.2) hE hELip
    rw [← constCHLip_def] at h1
    have h2 : ‖u₁ - u₂‖ ≤ cOut α_min * |θ₁ - θ₂| := by
      have hu := norm_mul_rotUnit_sub_le (θ₁ := θ₁) (θ₂ := θ₂) hρ_pos.le (ρ₂ := ρ)
      rw [sub_self, abs_zero, zero_add] at hu; exact hu.trans (by gcongr; exact hρ.2)
    have hCHLip := constCHLip_nonneg hM hα hα_max
    have hσ_pos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hε
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hdiff : nfRad q lam E ε σ θ₁ ρ - nfRad q lam E ε σ θ₂ ρ =
      (1 + ε) * ρ * (‖nfZ q lam E ε σ u₁‖ - ‖nfZ q lam E ε σ u₂‖) := by
    simp only [nfRad_def, u₁, u₂]; ring
  rw [hdiff, abs_mul, abs_of_pos (mul_pos (by linarith) hρ_pos)]
  refine (mul_le_mul (by nlinarith [hρ.2] : (1 + ε) * ρ ≤ 2 * cOut α_min)
    (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left hz_diff (by positivity)).trans_eq ?_
  rw [constCRTheta_def]; ring

end Dynamics
