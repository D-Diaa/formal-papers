module

public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Whole-Line 1D Schrödinger Picone Comparison and Ground-State Spectral Theory

This module develops whole-line spectral comparison theory for one-dimensional Schrödinger
operators `L u = -u'' + Q(r) u` on `ℝ` via Wronskian conservation, Picone's quadratic-form
identity, and single-node threshold comparison:

1. **Whole-line Schrödinger solutions (`ODE.IsRealSchrodingerPair`) and spectral basics**:
   first-order pair predicate `ODE.IsRealSchrodingerPair Q lam u u'` with `_def` and `_iff`,
   continuity, linear closure (`zero`, `const_mul`, `neg`, `add`, `sub`), reflection
   symmetry for even potentials (`reflect`), Sturm–Liouville reduction
   (`isSturmLiouvilleSolOn_univ`), global Cauchy uniqueness, Lagrange–Green Wronskian
   differentiation and orthogonality, and simplicity of decaying eigenvalues.
2. **Whole-line Picone quadratic-form identity and ground-state lower bound**:
   pointwise and finite-interval Picone identities, boundary flux decay from bounded logarithmic
   derivative, and whole-line exclusion of eigenvalues `< lam₀` or `= lam₀` under strict potential
   domination.
3. **Single-node threshold comparison, nodelessness, and simple gap spectrum**:
   L'Hôpital boundary flux limits at a simple node, nodelessness and strict sign definiteness
   strictly below a single-node threshold, at-most-one simple gap eigenvalue, and automatic
   evenness for even potentials.
4. **Nontrivial Pöschl–Teller witnesses and sharpness**:
   flat Pöschl–Teller potential `Q₀(r) = 2 - 4 / cosh(√2 r)²` with nodeless ground state
   `w₀(r) = (cosh(√2 r))⁻¹` (`lam₀ = 0`) and single-node threshold `w_T(r) = tanh(√2 r)`
   (`E_T = 2`), raised even potential `Q(r) = Q₀(r) + (1 + r²)⁻¹`, critical-energy sharpness
   witness at `Q = Q₀`, and a non-solution witness.

## Main declarations

* `ODE.IsRealSchrodingerPair`, `ODE.isRealSchrodingerPair_def`, `ODE.isRealSchrodingerPair_iff`,
  `ODE.isRealSchrodingerPair_zero`, `ODE.IsRealSchrodingerPair.const_mul`,
  `ODE.IsRealSchrodingerPair.neg`,
  `ODE.IsRealSchrodingerPair.add`, `ODE.IsRealSchrodingerPair.sub`,
  `ODE.IsRealSchrodingerPair.reflect`,
  `ODE.IsRealSchrodingerPair.isSturmLiouvilleSolOn_univ`,
  `ODE.IsRealSchrodingerPair.eq_zero_of_eq_zero_of_deriv_eq_zero`,
  `ODE.IsRealSchrodingerPair.eq_of_eq_of_deriv_eq`.
* `ODE.hasDerivAt_wronskian_of_isRealSchrodingerPair`,
  `ODE.sub_mul_integral_eq_zero_of_isRealSchrodingerPair`,
  `ODE.integral_mul_eq_zero_of_isRealSchrodingerPair_ne`,
  `ODE.wronskian_eq_of_isRealSchrodingerPair`,
  `ODE.wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atTop`,
  `ODE.wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atBot`,
  `ODE.exists_const_mul_of_isRealSchrodingerPair_tendsto_zero`.
* `ODE.hasDerivAt_piconeFlux_of_isRealSchrodingerPair`,
  `ODE.intervalIntegral_picone_of_isRealSchrodingerPair`,
  `ODE.tendsto_piconeFlux_zero_of_bounded_logDeriv`, `ODE.eq_zero_of_lt_groundState`,
  `ODE.eq_zero_of_eq_groundState_of_exists_lt`.
* `ODE.tendsto_piconeFlux_zero_nhdsWithin_Ioi`, `ODE.tendsto_piconeFlux_zero_nhdsWithin_Iio`,
  `ODE.ne_zero_of_lt_threshold`, `ODE.pos_or_neg_of_lt_threshold`,
  `ODE.eq_and_exists_const_mul_of_lt_threshold`, `ODE.even_of_even_potential_of_lt_threshold`.
* `ODE.poschlTellerPotential`, `ODE.poschlTellerGroundState`, `ODE.poschlTellerGroundStateDeriv`,
  `ODE.poschlTellerThreshold`, `ODE.poschlTellerThresholdDeriv`,
  `ODE.poschlTellerRaisedPotential`, `ODE.isRealSchrodingerPair_poschlTellerGroundState`,
  `ODE.isRealSchrodingerPair_poschlTellerThreshold`, `ODE.poschlTellerRaised_no_eigenvalue_le_zero`,
  `ODE.poschlTellerRaised_at_most_one_simple_even_eigenvalue`,
  `ODE.poschlTeller_sharpness_groundState_witness`,
  `ODE.not_isRealSchrodingerPair_poschlTeller_const_one`.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace ODE

/-! ### 1. Whole-Line Schrödinger Solutions, Cauchy Uniqueness, and Wronskian Theory -/

section SchrodingerDefs

/-- A pair `(u, u')` solves the whole-line 1D Schrödinger eigenvalue equation
`-u''(r) + Q(r) u(r) = lam * u(r)` on `ℝ` if for every `r : ℝ`, `u` has derivative `u' r` at `r`
and `u'` has derivative `(Q r - lam) * u r` at `r`. -/
def IsRealSchrodingerPair (Q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) : Prop :=
  ∀ r, HasDerivAt u (u' r) r ∧ HasDerivAt u' ((Q r - lam) * u r) r

/-- Definitional unfolding of `ODE.IsRealSchrodingerPair`. -/
theorem isRealSchrodingerPair_def (Q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) :
    IsRealSchrodingerPair Q lam u u' =
      (∀ r, HasDerivAt u (u' r) r ∧ HasDerivAt u' ((Q r - lam) * u r) r) := by rfl

/-- Pointwise derivative characterization of `ODE.IsRealSchrodingerPair`. -/
theorem isRealSchrodingerPair_iff {Q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} :
    IsRealSchrodingerPair Q lam u u' ↔
      ∀ r, HasDerivAt u (u' r) r ∧ HasDerivAt u' ((Q r - lam) * u r) r := by rfl

variable {Q : ℝ → ℝ} {lam : ℝ} {u u' v v' : ℝ → ℝ}

/-- First-order derivative equation `u'(r)` from `ODE.IsRealSchrodingerPair`. -/
theorem IsRealSchrodingerPair.hasDerivAt_left (h : IsRealSchrodingerPair Q lam u u') (r : ℝ) :
    HasDerivAt u (u' r) r := (h r).1

/-- Second-order derivative equation `(u')'(r) = (Q r - lam) * u r` from
`ODE.IsRealSchrodingerPair`. -/
theorem IsRealSchrodingerPair.hasDerivAt_right (h : IsRealSchrodingerPair Q lam u u') (r : ℝ) :
    HasDerivAt u' ((Q r - lam) * u r) r := (h r).2

/-- Global continuity of `u` for any whole-line Schrödinger solution `(u, u')`. -/
theorem IsRealSchrodingerPair.continuous_left (h : IsRealSchrodingerPair Q lam u u')
    : Continuous u :=
  continuous_iff_continuousAt.2 fun r ↦ (h.hasDerivAt_left r).continuousAt

/-- Global continuity of `u'` for any whole-line Schrödinger solution `(u, u')`. -/
theorem IsRealSchrodingerPair.continuous_right (h : IsRealSchrodingerPair Q lam u u')
    : Continuous u' :=
  continuous_iff_continuousAt.2 fun r ↦ (h.hasDerivAt_right r).continuousAt

/-- The zero pair `(0, 0)` solves every whole-line Schrödinger equation. -/
theorem isRealSchrodingerPair_zero (Q : ℝ → ℝ) (lam : ℝ) :
    IsRealSchrodingerPair Q lam (fun _ ↦ 0) (fun _ ↦ 0) := fun r ↦
  ⟨hasDerivAt_const r (0 : ℝ), by simpa only [mul_zero] using hasDerivAt_const r (0 : ℝ)⟩

/-- Scalar multiplication of a whole-line Schrödinger solution `(u, u')` by `c : ℝ`. -/
theorem IsRealSchrodingerPair.const_mul (h : IsRealSchrodingerPair Q lam u u') (c : ℝ) :
    IsRealSchrodingerPair Q lam (fun r ↦ c * u r) (fun r ↦ c * u' r) := fun r ↦
  ⟨(h.hasDerivAt_left r).const_mul c, ((h.hasDerivAt_right r).const_mul c).congr_deriv (by ring)⟩

/-- Negation of a whole-line Schrödinger solution `(u, u')`. -/
theorem IsRealSchrodingerPair.neg (h : IsRealSchrodingerPair Q lam u u') :
    IsRealSchrodingerPair Q lam (fun r ↦ -u r) (fun r ↦ -u' r) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Pointwise sum of two whole-line Schrödinger solutions for `(Q, lam)`. -/
theorem IsRealSchrodingerPair.add (hu : IsRealSchrodingerPair Q lam u u')
    (hv : IsRealSchrodingerPair Q lam v v') :
    IsRealSchrodingerPair Q lam (fun r ↦ u r + v r) (fun r ↦ u' r + v' r) := fun r ↦
  ⟨(hu.hasDerivAt_left r).add (hv.hasDerivAt_left r),
    ((hu.hasDerivAt_right r).add (hv.hasDerivAt_right r)).congr_deriv (by ring)⟩

/-- Pointwise difference of two whole-line Schrödinger solutions for `(Q, lam)`. -/
theorem IsRealSchrodingerPair.sub (hu : IsRealSchrodingerPair Q lam u u')
    (hv : IsRealSchrodingerPair Q lam v v') :
    IsRealSchrodingerPair Q lam (fun r ↦ u r - v r) (fun r ↦ u' r - v' r) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Spatial reflection of a whole-line Schrödinger solution `(u, u')` when `Q` is even:
`r ↦ (u (-r), -u' (-r))` solves the same equation. -/
theorem IsRealSchrodingerPair.reflect (h : IsRealSchrodingerPair Q lam u u') (hQ : ∀ r, Q (-r) =
    Q r) :
    IsRealSchrodingerPair Q lam (fun r ↦ u (-r)) (fun r ↦ -u' (-r)) := fun r ↦ by
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) r := (hasDerivAt_id r).neg
  refine ⟨by simpa only [Function.comp_def, mul_neg_one] using (h.hasDerivAt_left (-r)).comp r hneg,
    ?_⟩
  have hd : HasDerivAt (fun x ↦ -u' (-x)) (-((Q (-r) - lam) * u (-r) * -1)) r := by
    simpa only [Pi.neg_def, Function.comp_def] using ((h.hasDerivAt_right (-r)).comp r hneg).neg
  exact hd.congr_deriv (by rw [hQ r]; ring)

/-- Bridge from `ODE.IsRealSchrodingerPair Q lam u u'` to the Sturm–Liouville quasi-derivative
predicate
`ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun r ↦ lam - Q r) u u' Set.univ`. -/
theorem IsRealSchrodingerPair.isSturmLiouvilleSolOn_univ (h : IsRealSchrodingerPair Q lam u u') :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun r ↦ lam - Q r) u u' Set.univ := by
  rw [isSturmLiouvilleSolOn_iff]
  intro r _
  exact ⟨zero_lt_one, by simpa only [div_one] using (h.hasDerivAt_left r).hasDerivWithinAt,
    ((h.hasDerivAt_right r).hasDerivWithinAt).congr_deriv (by ring)⟩

/-- **Global Cauchy uniqueness for the zero whole-line Schrödinger trajectory.** If `Q` is
continuous on `ℝ` and `(u, u')` solves `-u'' + Q u = lam * u` with `u r₀ = 0` and `u' r₀ = 0` at
some `r₀ : ℝ`, then `u r = 0` and `u' r = 0` for all `r : ℝ`. -/
theorem IsRealSchrodingerPair.eq_zero_of_eq_zero_of_deriv_eq_zero
    (hQ : Continuous Q) (hu : IsRealSchrodingerPair Q lam u u')
    {r₀ : ℝ} (hu₀ : u r₀ = 0) (hu'₀ : u' r₀ = 0) (r : ℝ) :
    u r = 0 ∧ u' r = 0 :=
  eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (continuous_const.sub hQ).continuousOn
    (hu.isSturmLiouvilleSolOn_univ.mono (subset_univ _))
    ⟨min_le_left r₀ r, le_max_left r₀ r⟩ hu₀ hu'₀ r ⟨min_le_right r₀ r, le_max_right r₀ r⟩

/-- **Global Cauchy uniqueness for whole-line Schrödinger solutions.** Two solutions `(u, u')` and
`(v, v')` for continuous `Q` agreeing in value and derivative at `r₀ : ℝ` agree everywhere on
`ℝ`. -/
theorem IsRealSchrodingerPair.eq_of_eq_of_deriv_eq (hQ : Continuous Q)
    (hu : IsRealSchrodingerPair Q lam u u') (hv : IsRealSchrodingerPair Q lam v v')
    {r₀ : ℝ} (h₀ : u r₀ = v r₀) (h'₀ : u' r₀ = v' r₀) (r : ℝ) :
    u r = v r ∧ u' r = v' r := by
  obtain ⟨hd, hd'⟩ := (hu.sub hv).eq_zero_of_eq_zero_of_deriv_eq_zero hQ
    (sub_eq_zero.2 h₀) (sub_eq_zero.2 h'₀) r
  exact ⟨sub_eq_zero.1 hd, sub_eq_zero.1 hd'⟩

end SchrodingerDefs

section LagrangeWronskian

variable {Q : ℝ → ℝ} {lam lam₁ lam₂ : ℝ} {u₁ u₁' u₂ u₂' : ℝ → ℝ}

/-- **Lagrange–Green Wronskian derivative identity.** For solutions `(u₁, u₁')` at energy `lam₁`
and `(u₂, u₂')` at energy `lam₂` for the same potential `Q`, the Wronskian
`r ↦ u₁ r * u₂' r - u₁' r * u₂ r` has derivative `(lam₁ - lam₂) * (u₁ r * u₂ r)` everywhere. -/
theorem hasDerivAt_wronskian_of_isRealSchrodingerPair
    (hu₁ : IsRealSchrodingerPair Q lam₁ u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam₂ u₂ u₂') (r : ℝ)
      :
    HasDerivAt (fun x ↦ u₁ x * u₂' x - u₁' x * u₂ x) ((lam₁ - lam₂) * (u₁ r * u₂ r)) r :=
  (((hu₁.hasDerivAt_left r).mul (hu₂.hasDerivAt_right r)).sub
    ((hu₁.hasDerivAt_right r).mul (hu₂.hasDerivAt_left r))).congr_deriv (by ring)

/-- **Whole-line Lagrange–Green spectral identity.** If two Schrödinger solutions for `Q` at
energies `lam₁` and `lam₂` have integrable product `u₁ * u₂` and Wronskian tending to `0` at both
`±∞`, then `(lam₁ - lam₂) * ∫ r, u₁ r * u₂ r = 0`. -/
theorem sub_mul_integral_eq_zero_of_isRealSchrodingerPair
    (hu₁ : IsRealSchrodingerPair Q lam₁ u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam₂ u₂ u₂')
    (hint : Integrable (fun r ↦ u₁ r * u₂ r))
    (hbot : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atTop (𝓝 0)) :
    (lam₁ - lam₂) * ∫ r, u₁ r * u₂ r = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto
    (fun r ↦ hasDerivAt_wronskian_of_isRealSchrodingerPair hu₁ hu₂ r)
    (hint.const_mul (lam₁ - lam₂)) hbot htop
  rwa [MeasureTheory.integral_const_mul, sub_self] at h

/-- **Automatic `L²` orthogonality of decaying eigenfunctions at distinct energies.** If
`lam₁ ≠ lam₂`, `u₁ * u₂` is integrable on `ℝ`, and the Wronskian `u₁ u₂' - u₁' u₂` vanishes at
`±∞`, then `∫ r, u₁ r * u₂ r = 0`. -/
theorem integral_mul_eq_zero_of_isRealSchrodingerPair_ne
    (hu₁ : IsRealSchrodingerPair Q lam₁ u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam₂ u₂ u₂')
    (hne : lam₁ ≠ lam₂) (hint : Integrable (fun r ↦ u₁ r * u₂ r))
    (hbot : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atTop (𝓝 0)) :
    ∫ r, u₁ r * u₂ r = 0 :=
  (mul_eq_zero.1 (sub_mul_integral_eq_zero_of_isRealSchrodingerPair hu₁ hu₂ hint hbot
      htop)).resolve_left
    (sub_ne_zero.2 hne)

/-- Constancy of the Wronskian `u₁ u₂' - u₁' u₂` for two whole-line Schrödinger solutions at the
same energy `lam`. -/
theorem wronskian_eq_of_isRealSchrodingerPair
    (hu₁ : IsRealSchrodingerPair Q lam u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam u₂ u₂')
    (r r₀ : ℝ) :
    u₁ r * u₂' r - u₁' r * u₂ r = u₁ r₀ * u₂' r₀ - u₁' r₀ * u₂ r₀ := by
  have hd : ∀ x, HasDerivAt (fun t ↦ u₁ t * u₂' t - u₁' t * u₂ t) 0 x := fun x ↦ by
    simpa only [sub_self, zero_mul] using
      hasDerivAt_wronskian_of_isRealSchrodingerPair hu₁ hu₂ x
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) r r₀

/-- If two equal-energy Schrödinger solutions have Wronskian tending to `0` at `+∞`, their
Wronskian vanishes identically on `ℝ`. -/
theorem wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atTop
    (hu₁ : IsRealSchrodingerPair Q lam u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam u₂ u₂')
    (htop : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atTop (𝓝 0)) (r : ℝ) :
    u₁ r * u₂' r - u₁' r * u₂ r = 0 :=
  tendsto_nhds_unique tendsto_const_nhds <|
    (funext fun x ↦ wronskian_eq_of_isRealSchrodingerPair hu₁ hu₂ x r) ▸ htop

/-- If two equal-energy Schrödinger solutions have Wronskian tending to `0` at `-∞`, their
Wronskian vanishes identically on `ℝ`. -/
theorem wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atBot
    (hu₁ : IsRealSchrodingerPair Q lam u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam u₂ u₂')
    (hbot : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atBot (𝓝 0)) (r : ℝ) :
    u₁ r * u₂' r - u₁' r * u₂ r = 0 :=
  tendsto_nhds_unique tendsto_const_nhds <|
    (funext fun x ↦ wronskian_eq_of_isRealSchrodingerPair hu₁ hu₂ x r) ▸ hbot

/-- **Simplicity of decaying whole-line eigenvalues.** Suppose `Q` is continuous, `(u₁, u₁')` and
`(u₂, u₂')` solve `-u'' + Q u = lam * u` on `ℝ`, their Wronskian vanishes at `+∞` or `-∞`, and
`(u₁, u₁')` is nontrivial (`∃ r₀, u₁ r₀ ≠ 0 ∨ u₁' r₀ ≠ 0`). Then `(u₂, u₂')` is a constant real
multiple of `(u₁, u₁')` on all of `ℝ`. -/
theorem exists_const_mul_of_isRealSchrodingerPair_tendsto_zero (hQ : Continuous Q)
    (hu₁ : IsRealSchrodingerPair Q lam u₁ u₁') (hu₂ : IsRealSchrodingerPair Q lam u₂ u₂')
    (hW : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atTop (𝓝 0) ∨
      Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atBot (𝓝 0))
    (hne : ∃ r₀, u₁ r₀ ≠ 0 ∨ u₁' r₀ ≠ 0) :
    ∃ c : ℝ, ∀ r, u₂ r = c * u₁ r ∧ u₂' r = c * u₁' r := by
  have hWzero := hW.elim (wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atTop hu₁ hu₂)
    (wronskian_eq_zero_of_isRealSchrodingerPair_tendsto_atBot hu₁ hu₂)
  obtain ⟨r₀, hu₁0 | hu₁'0⟩ := hne
  · refine ⟨u₂ r₀ / u₁ r₀, fun r ↦
      hu₂.eq_of_eq_of_deriv_eq hQ (hu₁.const_mul _) (div_mul_cancel₀ _ hu₁0).symm ?_ r⟩
    have hw := sub_eq_zero.1 (hWzero r₀); field_simp [hu₁0]; linarith
  · refine ⟨u₂' r₀ / u₁' r₀, fun r ↦
      hu₂.eq_of_eq_of_deriv_eq hQ (hu₁.const_mul _) ?_ (div_mul_cancel₀ _ hu₁'0).symm r⟩
    have hw := sub_eq_zero.1 (hWzero r₀); field_simp [hu₁'0]; linarith

end LagrangeWronskian

/-! ### 2. Whole-Line Picone Quadratic-Form Identity and Ground-State Lower Bound -/

section PiconeGroundState

variable {Q₀ Q : ℝ → ℝ} {lam₀ lam : ℝ} {w w' u u' : ℝ → ℝ}

/-- **Pointwise Picone derivative identity for 1D Schrödinger operators.** If `(w, w')` solves
`-w'' + Q₀ w = lam₀ * w` with `w r ≠ 0` and `(u, u')` solves `-u'' + Q u = lam * u`, then the
Picone boundary flux `r ↦ u r * u' r - (w' r / w r) * u r ^ 2` has derivative
`(u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (lam₀ - lam) * u r ^ 2` at `r`. -/
theorem hasDerivAt_piconeFlux_of_isRealSchrodingerPair
    (hw : IsRealSchrodingerPair Q₀ lam₀ w w') (hu : IsRealSchrodingerPair Q lam u u')
    {r : ℝ} (hwr : w r ≠ 0) :
    HasDerivAt (fun x ↦ u x * u' x - (w' x / w x) * u x ^ 2)
      ((u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (lam₀ - lam) * u r ^ 2) r := by
  have h1 := (hu.hasDerivAt_left r).mul (hu.hasDerivAt_right r)
  have hlog := (hw.hasDerivAt_right r).div (hw.hasDerivAt_left r) hwr
  have hu2 : HasDerivAt (fun x ↦ u x ^ 2) (2 * u r * u' r) r := by
    simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hu.hasDerivAt_left r).pow 2
  refine (h1.sub (hlog.mul hu2)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp [hwr]; ring

/-- **Finite-interval integral Picone identity.** On any `[a, b]` (`a ≤ b`) where `w` is
nonvanishing and `Q₀, Q` are continuous, the integral of the Picone quadratic-form density equals
the difference of the Picone boundary flux between `b` and `a`. -/
theorem intervalIntegral_picone_of_isRealSchrodingerPair
    (hQ₀ : Continuous Q₀) (hQ : Continuous Q)
    (hw : IsRealSchrodingerPair Q₀ lam₀ w w') (hu : IsRealSchrodingerPair Q lam u u')
    {a b : ℝ} (hab : a ≤ b) (hw_ne : ∀ r ∈ Icc a b, w r ≠ 0) :
    (∫ r in a..b,
        ((u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (lam₀ - lam) * u r ^ 2)) =
      (u b * u' b - (w' b / w b) * u b ^ 2) - (u a * u' a - (w' a / w a) * u a ^ 2) := by
  have hlog_cont : ContinuousOn (fun r ↦ w' r / w r) (Icc a b) :=
    hw.continuous_right.continuousOn.div hw.continuous_left.continuousOn hw_ne
  have hdens_cont : ContinuousOn
      (fun r ↦ (u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 +
        (lam₀ - lam) * u r ^ 2) (Icc a b) :=
    (((hu.continuous_right.continuousOn.sub
      (hlog_cont.mul hu.continuous_left.continuousOn)).pow 2).add
      ((hQ.sub hQ₀).continuousOn.mul (hu.continuous_left.continuousOn.pow 2))).add
      (continuousOn_const.mul (hu.continuous_left.continuousOn.pow 2))
  exact integral_eq_sub_of_hasDerivAt (f := fun x ↦ u x * u' x - (w' x / w x) * u x ^ 2)
    (fun r hr ↦ hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu (hw_ne r (uIcc_of_le hab ▸
        hr)))
    (hdens_cont.intervalIntegrable_of_Icc hab)

/-- Helper proving that the Picone boundary flux `u u' - (w' / w) u ^ 2` vanishes along a filter
`l` whenever `u → 0`, `u' → 0`, and `|w' / w|` is eventually bounded along `l`. -/
theorem tendsto_piconeFlux_zero_of_bounded_logDeriv {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 0)) (hu' : Tendsto u' l (𝓝 0))
    (hlog : ∃ M : ℝ, ∀ᶠ r in l, |w' r / w r| ≤ M) :
    Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hlog
  have h1 : Tendsto (fun r ↦ u r * u' r) l (𝓝 0) := by
    simpa only [mul_zero] using hu.mul hu'
  have h2 : Tendsto (fun r ↦ (w' r / w r) * u r ^ 2) l (𝓝 0) := by
    have hsq : Tendsto (fun r ↦ max M 0 * u r ^ 2) l (𝓝 0) := by
      have hu2 : Tendsto (fun r ↦ u r ^ 2) l (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using hu.pow 2
      simpa only [mul_zero] using tendsto_const_nhds.mul hu2
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [hM] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u r))]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_max_left M 0)) (sq_nonneg (u r))
  simpa only [sub_zero] using h1.sub h2

private lemma picone_density_nonneg {r : ℝ} (hQ_le : Q₀ r ≤ Q r) (hlam : lam ≤ lam₀) :
    0 ≤ (u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (lam₀ - lam) * u r ^ 2 :=
  add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hQ_le) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.2 hlam) (sq_nonneg _))

private lemma picone_density_eq_zero_of_tendsto_zero
    (hQ_le : ∀ r, Q₀ r ≤ Q r) (hw : IsRealSchrodingerPair Q₀ lam₀ w w') (hw_ne : ∀ r, w r ≠ 0)
    (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam ≤ lam₀)
    (hbot : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atTop (𝓝 0)) (r : ℝ) :
    (u' r - (w' r / w r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (lam₀ - lam) * u r ^ 2 = 0 := by
  set F : ℝ → ℝ := fun x ↦ u x * u' x - (w' x / w x) * u x ^ 2
  have hF_mono : Monotone F := monotone_of_hasDerivAt_nonneg
    (fun x ↦ hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu (hw_ne x))
    (fun x ↦ picone_density_nonneg (hQ_le x) hlam)
  have hF_zero : (fun x ↦ u x * u' x - (w' x / w x) * u x ^ 2) = fun _ ↦ 0 :=
    funext fun x ↦ le_antisymm
      (ge_of_tendsto htop (eventually_atTop.2 ⟨x, fun _ hs ↦ hF_mono hs⟩))
      (le_of_tendsto hbot (eventually_atBot.2 ⟨x, fun _ hs ↦ hF_mono hs⟩))
  exact (hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu (hw_ne r)).unique
    (hF_zero.symm ▸ hasDerivAt_const r (0 : ℝ))

/-- **Whole-line strict ground-state lower bound.** Suppose `Q₀ ≤ Q`, `(w, w')` is a strictly
positive ground state of `-w'' + Q₀ w = lam₀ * w`, and `(u, u')` solves `-u'' + Q u = lam * u`
with Picone boundary flux tending to `0` at `±∞`. If `lam < lam₀`, then `u` vanishes identically
on `ℝ`. -/
theorem eq_zero_of_lt_groundState (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ lam₀ w w') (hw_pos : ∀ r, 0 < w r)
    (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < lam₀)
    (hbot : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atTop (𝓝 0)) (r : ℝ) :
    u r = 0 := by
  have hzero := picone_density_eq_zero_of_tendsto_zero hQ_le hw (fun x ↦ (hw_pos x).ne')
    hu hlam.le hbot htop r
  have h1 : 0 ≤ (u' r - (w' r / w r) * u r) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Q r - Q₀ r) * u r ^ 2 := mul_nonneg (sub_nonneg.2 (hQ_le r)) (sq_nonneg _)
  have h3_nn : 0 ≤ (lam₀ - lam) * u r ^ 2 := mul_nonneg (sub_pos.2 hlam).le (sq_nonneg _)
  exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith : (lam₀ - lam) * u r ^ 2 = 0)).resolve_left
    (sub_pos.2 hlam).ne')

/-- **Whole-line ground-state strict-potential exclusion.** Suppose `Q` is continuous, `Q₀ ≤ Q`
with `Q₀ r₀ < Q r₀` at some `r₀ : ℝ`, `(w, w')` is a strictly positive ground state of
`-w'' + Q₀ w = lam₀ * w`, and `(u, u')` solves `-u'' + Q u = lam₀ * u` with Picone boundary flux
tending to `0` at `±∞`. Then `u` vanishes identically on `ℝ`. -/
theorem eq_zero_of_eq_groundState_of_exists_lt (hQ : Continuous Q)
    (hQ_le : ∀ r, Q₀ r ≤ Q r) (hQ_lt : ∃ r₀, Q₀ r₀ < Q r₀)
    (hw : IsRealSchrodingerPair Q₀ lam₀ w w') (hw_pos : ∀ r, 0 < w r)
    (hu : IsRealSchrodingerPair Q lam₀ u u')
    (hbot : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * u' r - (w' r / w r) * u r ^ 2) atTop (𝓝 0)) (r : ℝ) :
    u r = 0 := by
  obtain ⟨r₀, hr₀⟩ := hQ_lt
  have hz := picone_density_eq_zero_of_tendsto_zero hQ_le hw (fun x ↦ (hw_pos x).ne')
    hu le_rfl hbot htop r₀
  have h1 : 0 ≤ (u' r₀ - (w' r₀ / w r₀) * u r₀) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Q r₀ - Q₀ r₀) * u r₀ ^ 2 := mul_nonneg (sub_pos.2 hr₀).le (sq_nonneg _)
  have hur₀ : u r₀ = 0 := sq_eq_zero_iff.1
    ((mul_eq_zero.1 (by linarith : (Q r₀ - Q₀ r₀) * u r₀ ^ 2 = 0)).resolve_left
      (sub_pos.2 hr₀).ne')
  have hu'r₀ : u' r₀ = 0 := by rw [hur₀] at hz; exact sq_eq_zero_iff.1 (by linarith : u' r₀ ^ 2 = 0)
  exact (hu.eq_zero_of_eq_zero_of_deriv_eq_zero hQ hur₀ hu'r₀ r).1

end PiconeGroundState

/-! ### 3. Single-Node Threshold Comparison, Nodelessness, and Simple Gap Spectrum -/

section ThresholdComparison

variable {Q₀ Q : ℝ → ℝ} {E_T lam : ℝ} {w_T w_T' u u' : ℝ → ℝ}

private lemma tendsto_piconeFlux_zero_nhdsWithin {s : Set ℝ} (hs0 : (0 : ℝ) ∉ s)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_ne : ∀ r ∈ s, w_T r ≠ 0) (hu : IsRealSchrodingerPair Q lam u u') (hu0 : u 0 = 0) :
    Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) (𝓝[s] 0) (𝓝 0) := by
  have hu_lim : Tendsto u (𝓝[s] 0) (𝓝 0) := by
    simpa only [hu0] using (hu.continuous_left.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu'_lim := (hu.continuous_right.tendsto 0).mono_left (nhdsWithin_le_nhds (s := s))
  have hw'_lim := (hw.continuous_right.tendsto 0).mono_left (nhdsWithin_le_nhds (s := s))
  have h1 : Tendsto (fun r ↦ u r * u' r) (𝓝[s] 0) (𝓝 0) := by
    simpa only [zero_mul] using hu_lim.mul hu'_lim
  have hsu := (hasDerivWithinAt_iff_tendsto_slope' hs0).1 (hu.hasDerivAt_left 0).hasDerivWithinAt
  have hsw := (hasDerivWithinAt_iff_tendsto_slope' hs0).1 (hw.hasDerivAt_left 0).hasDerivWithinAt
  have hfac : Tendsto (fun r ↦ w_T' r * u r * slope u 0 r * (slope w_T 0 r)⁻¹) (𝓝[s] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hw'_lim.mul hu_lim).mul hsu).mul (hsw.inv₀ hw'0)
  have hcongr : (fun r ↦ w_T' r * u r * slope u 0 r * (slope w_T 0 r)⁻¹) =ᶠ[𝓝[s] 0]
      fun r ↦ (w_T' r / w_T r) * u r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_ne : r ≠ 0 := fun h ↦ hs0 (h ▸ hr)
    have hwr : w_T r ≠ 0 := hw_ne r hr
    simp only [slope_def_field, hu0, hw0, sub_zero]; field_simp [hr_ne, hwr]
  simpa only [sub_zero] using h1.sub (hfac.congr' hcongr)

/-- **Right L'Hôpital boundary limit at a simple node `r = 0`.** If `w_T 0 = 0`, `w_T' 0 ≠ 0`,
`w_T` is nonvanishing on `(0, ∞)`, and `u 0 = 0`, then the Picone boundary flux
`r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2` tends to `0` as `r → 0⁺`. -/
theorem tendsto_piconeFlux_zero_nhdsWithin_Ioi
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hu : IsRealSchrodingerPair Q lam u u') (hu0 : u 0 = 0) :
    Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) (𝓝[Ioi 0] 0) (𝓝 0) :=
  tendsto_piconeFlux_zero_nhdsWithin (by simp) hw hw0 hw'0 hw_pos hu hu0

/-- **Left L'Hôpital boundary limit at a simple node `r = 0`.** Symmetric counterpart of
`ODE.tendsto_piconeFlux_zero_nhdsWithin_Ioi` on `Iio 0`. -/
theorem tendsto_piconeFlux_zero_nhdsWithin_Iio
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_neg : ∀ r < 0, w_T r ≠ 0) (hu : IsRealSchrodingerPair Q lam u u') (hu0 : u 0 = 0) :
    Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) (𝓝[Iio 0] 0) (𝓝 0) :=
  tendsto_piconeFlux_zero_nhdsWithin (by simp) hw hw0 hw'0 hw_neg hu hu0

private lemma eq_zero_of_piconeFlux_eq_zero_nhds (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hu : IsRealSchrodingerPair Q lam u u')
      (hlam : lam < E_T)
    {r : ℝ} (hwr : w_T r ≠ 0)
    (hF : (fun x ↦ u x * u' x - (w_T' x / w_T x) * u x ^ 2) =ᶠ[𝓝 r] fun _ ↦ 0) : u r = 0 := by
  have hd := (hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu hwr).unique
    ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hF)
  have h1 : 0 ≤ (u' r - (w_T' r / w_T r) * u r) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Q r - Q₀ r) * u r ^ 2 := mul_nonneg (sub_nonneg.2 (hQ_le r)) (sq_nonneg _)
  have h3_nn : 0 ≤ (E_T - lam) * u r ^ 2 := mul_nonneg (sub_pos.2 hlam).le (sq_nonneg _)
  exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith : (E_T - lam) * u r ^ 2 = 0)).resolve_left
    (sub_pos.2 hlam).ne')

private lemma eq_zero_on_Ioi_of_zero_at_nonneg (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < E_T)
    (htop : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atTop (𝓝 0))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hur₀ : u r₀ = 0) : ∀ r > r₀, u r = 0 := by
  set F : ℝ → ℝ := fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2
  have hF_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt F
      ((u' r - (w_T' r / w_T r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (E_T - lam) * u r ^ 2)
      (Ioi 0) r := fun r hr ↦
    (hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu (hw_pos r hr)).hasDerivWithinAt
  have hF_mono : MonotoneOn F (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun r hr ↦ (hF_deriv r hr).continuousWithinAt) (by simpa only [interior_Ioi] using hF_deriv)
    (by rw [interior_Ioi]; exact fun r _ ↦ picone_density_nonneg (hQ_le r) hlam.le)
  have hF_nonpos : ∀ r > 0, F r ≤ 0 := fun r hr ↦
    ge_of_tendsto htop <| eventually_atTop.2 ⟨r, fun s hs ↦ hF_mono hr (hr.trans_le hs) hs⟩
  have hF_zero : ∀ r > r₀, F r = 0 := fun r hr ↦ le_antisymm (hF_nonpos r (hr₀.trans_lt hr)) <| by
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · have hneBot : (𝓝[Ioo (0 : ℝ) r] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioo hr.ne]; exact left_mem_Icc.2 hr.le
      exact le_of_tendsto ((tendsto_piconeFlux_zero_nhdsWithin_Ioi hw hw0 hw'0 hw_pos hu hur₀)
        |>.mono_left (nhdsWithin_mono 0 Ioo_subset_Ioi_self)) <|
        eventually_nhdsWithin_of_forall fun _ hs ↦ hF_mono hs.1 hr hs.2.le
    · rw [← (by simp [F, hur₀] : F r₀ = 0)]; exact hF_mono hr₀_pos (hr₀_pos.trans hr) hr.le
  exact fun r hr ↦ eq_zero_of_piconeFlux_eq_zero_nhds hQ_le hw hu hlam
    (hw_pos r (hr₀.trans_lt hr)) (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hF_zero)

private lemma eq_zero_on_Iio_of_zero_at_nonpos (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_neg : ∀ r < 0, w_T r ≠ 0) (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < E_T)
    (hbot : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atBot (𝓝 0))
    {r₀ : ℝ} (hr₀ : r₀ ≤ 0) (hur₀ : u r₀ = 0) : ∀ r < r₀, u r = 0 := by
  set F : ℝ → ℝ := fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2
  have hF_deriv : ∀ r ∈ Iio (0 : ℝ), HasDerivWithinAt F
      ((u' r - (w_T' r / w_T r) * u r) ^ 2 + (Q r - Q₀ r) * u r ^ 2 + (E_T - lam) * u r ^ 2)
      (Iio 0) r := fun r hr ↦
    (hasDerivAt_piconeFlux_of_isRealSchrodingerPair hw hu (hw_neg r hr)).hasDerivWithinAt
  have hF_mono : MonotoneOn F (Iio 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0)
    (fun r hr ↦ (hF_deriv r hr).continuousWithinAt) (by simpa only [interior_Iio] using hF_deriv)
    (by rw [interior_Iio]; exact fun r _ ↦ picone_density_nonneg (hQ_le r) hlam.le)
  have hF_nonneg : ∀ r < 0, 0 ≤ F r := fun r hr ↦
    le_of_tendsto hbot <| eventually_atBot.2 ⟨r, fun s hs ↦ hF_mono (hs.trans_lt hr) hr hs⟩
  have hF_zero : ∀ r < r₀, F r = 0 := fun r hr ↦ le_antisymm (by
    rcases hr₀.eq_or_lt with rfl | hr₀_neg
    · have hneBot : (𝓝[Ioo r (0 : ℝ)] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioo hr.ne]; exact right_mem_Icc.2 hr.le
      exact ge_of_tendsto ((tendsto_piconeFlux_zero_nhdsWithin_Iio hw hw0 hw'0 hw_neg hu hur₀)
        |>.mono_left (nhdsWithin_mono 0 Ioo_subset_Iio_self)) <|
        eventually_nhdsWithin_of_forall fun _ hs ↦ hF_mono hr hs.2 hs.1.le
    · rw [← (by simp [F, hur₀] : F r₀ = 0)]; exact hF_mono (hr.trans hr₀_neg) hr₀_neg hr.le)
    (hF_nonneg r (hr.trans_le hr₀))
  exact fun r hr ↦ eq_zero_of_piconeFlux_eq_zero_nhds hQ_le hw hu hlam
    (hw_neg r (hr.trans_le hr₀)) (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hr) hF_zero)

/-- **Nodelessness theorem strictly below a single-node threshold.** Suppose `Q` is continuous
with `Q₀ ≤ Q`, `(w_T, w_T')` is a single-node threshold state at energy `E_T` (`w_T 0 = 0`,
`w_T' 0 ≠ 0`, `w_T r ≠ 0` for `r ≠ 0`), and `(u, u')` is a nontrivial solution of
`-u'' + Q u = lam * u` with `lam < E_T` whose threshold Picone flux tends to `0` at `±∞`. Then
`u` never vanishes on `ℝ`. -/
theorem ne_zero_of_lt_threshold (hQ : Continuous Q) (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hw_neg : ∀ r < 0, w_T r ≠ 0)
    (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < E_T) (hne : ∃ r, u r ≠ 0)
    (hbot : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atTop (𝓝 0))
    (r₀ : ℝ) : u r₀ ≠ 0 := by
  intro hur₀; obtain ⟨r₁, hr₁⟩ := hne
  rcases le_total 0 r₀ with hr₀_nonneg | hr₀_nonpos
  · have hzero := eq_zero_on_Ioi_of_zero_at_nonneg hQ_le hw hw0 hw'0 hw_pos hu hlam htop
      hr₀_nonneg hur₀
    have hu'1 : u' (r₀ + 1) = 0 := (hu.hasDerivAt_left (r₀ + 1)).unique
      ((hasDerivAt_const (r₀ + 1) (0 : ℝ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (lt_add_one r₀)) hzero))
    exact hr₁ (hu.eq_zero_of_eq_zero_of_deriv_eq_zero hQ (hzero (r₀ + 1) (lt_add_one r₀)) hu'1 r₁).1
  · have hzero := eq_zero_on_Iio_of_zero_at_nonpos hQ_le hw hw0 hw'0 hw_neg hu hlam hbot
      hr₀_nonpos hur₀
    have hu'1 : u' (r₀ - 1) = 0 := (hu.hasDerivAt_left (r₀ - 1)).unique
      ((hasDerivAt_const (r₀ - 1) (0 : ℝ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Iio.mem_nhds (sub_one_lt r₀)) hzero))
    exact hr₁ (hu.eq_zero_of_eq_zero_of_deriv_eq_zero hQ (hzero (r₀ - 1) (sub_one_lt r₀)) hu'1 r₁).1

/-- **Strict sign definiteness below a single-node threshold.** Under the hypotheses of
`ODE.ne_zero_of_lt_threshold`, `u` is either strictly positive everywhere or strictly negative
everywhere on `ℝ`. -/
theorem pos_or_neg_of_lt_threshold (hQ : Continuous Q) (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hw_neg : ∀ r < 0, w_T r ≠ 0)
    (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < E_T) (hne : ∃ r, u r ≠ 0)
    (hbot : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * u' r - (w_T' r / w_T r) * u r ^ 2) atTop (𝓝 0)) :
    (∀ r, 0 < u r) ∨ (∀ r, u r < 0) := by
  have hnz := ne_zero_of_lt_threshold hQ hQ_le hw hw0 hw'0 hw_pos hw_neg hu hlam hne hbot htop
  rcases lt_or_gt_of_ne (hnz 0) with h0neg | h0pos
  · right; intro r; by_contra hge; push Not at hge
    have hpos : 0 < u r := lt_of_le_of_ne hge (hnz r).symm
    obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ r)
      hu.continuous_left.continuousOn ⟨h0neg.le, hpos.le⟩
    exact hnz c hc
  · left; intro r; by_contra hle0; push Not at hle0
    have hneg : u r < 0 := lt_of_le_of_ne hle0 (hnz r)
    obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ r) (mem_univ 0)
      hu.continuous_left.continuousOn ⟨hneg.le, h0pos.le⟩
    exact hnz c hc

private lemma bounded_logDeriv_tails
    (hlog : ∃ M : ℝ, ∀ r, 1 ≤ |r| → |w_T' r / w_T r| ≤ M) :
    (∃ M : ℝ, ∀ᶠ r in atBot, |w_T' r / w_T r| ≤ M) ∧
      (∃ M : ℝ, ∀ᶠ r in atTop, |w_T' r / w_T r| ≤ M) := by
  obtain ⟨M, hM⟩ := hlog
  refine ⟨⟨M, eventually_atBot.2 ⟨-1, fun r hr ↦ hM r (by
    rw [abs_of_nonpos (hr.trans (by norm_num : (-1 : ℝ) ≤ 0))]; linarith)⟩⟩,
    ⟨M, eventually_atTop.2 ⟨1, fun r hr ↦ hM r (by
      rwa [abs_of_nonneg (zero_le_one.trans hr)])⟩⟩⟩

/-- **At-most-one simple gap eigenvalue theorem.** Suppose `Q` is continuous with `Q₀ ≤ Q`,
`(w_T, w_T')` is a single-node threshold state at energy `E_T` with `|w_T' r / w_T r|` bounded for
`|r| ≥ 1`, and `(u₁, u₁')`, `(u₂, u₂')` are two nontrivial decaying solutions of
`-u'' + Q u = lam_i u` with `lam₁, lam₂ < E_T` and `Integrable (fun r ↦ u₁ r * u₂ r)`. Then
`lam₁ = lam₂` and there exists `c ≠ 0` such that `u₂ r = c * u₁ r` for all `r : ℝ`. -/
theorem eq_and_exists_const_mul_of_lt_threshold
    {lam₁ lam₂ : ℝ} {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hQ : Continuous Q) (hQ_le : ∀ r, Q₀ r ≤ Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hw_neg : ∀ r < 0, w_T r ≠ 0)
    (hlog : ∃ M : ℝ, ∀ r, 1 ≤ |r| → |w_T' r / w_T r| ≤ M)
    (hu₁ : IsRealSchrodingerPair Q lam₁ u₁ u₁') (hlam₁ : lam₁ < E_T) (hne₁ : ∃ r, u₁ r ≠ 0)
    (hu₁_bot : Tendsto u₁ atBot (𝓝 0)) (hu₁'_bot : Tendsto u₁' atBot (𝓝 0))
    (hu₁_top : Tendsto u₁ atTop (𝓝 0)) (hu₁'_top : Tendsto u₁' atTop (𝓝 0))
    (hu₂ : IsRealSchrodingerPair Q lam₂ u₂ u₂') (hlam₂ : lam₂ < E_T) (hne₂ : ∃ r, u₂ r ≠ 0)
    (hu₂_bot : Tendsto u₂ atBot (𝓝 0)) (hu₂'_bot : Tendsto u₂' atBot (𝓝 0))
    (hu₂_top : Tendsto u₂ atTop (𝓝 0)) (hu₂'_top : Tendsto u₂' atTop (𝓝 0))
    (hint : Integrable (fun r ↦ u₁ r * u₂ r)) :
    lam₁ = lam₂ ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ r, u₂ r = c * u₁ r := by
  obtain ⟨hlog_bot, hlog_top⟩ := bounded_logDeriv_tails hlog
  have hsign₁ := pos_or_neg_of_lt_threshold hQ hQ_le hw hw0 hw'0 hw_pos hw_neg hu₁ hlam₁ hne₁
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu₁_bot hu₁'_bot hlog_bot)
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu₁_top hu₁'_top hlog_top)
  have hsign₂ := pos_or_neg_of_lt_threshold hQ hQ_le hw hw0 hw'0 hw_pos hw_neg hu₂ hlam₂ hne₂
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu₂_bot hu₂'_bot hlog_bot)
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu₂_top hu₂'_top hlog_top)
  have hW_bot : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atBot (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hu₁_bot.mul hu₂'_bot).sub (hu₁'_bot.mul hu₂_bot)
  have hW_top : Tendsto (fun r ↦ u₁ r * u₂' r - u₁' r * u₂ r) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hu₁_top.mul hu₂'_top).sub (hu₁'_top.mul hu₂_top)
  have hint_ne : ∫ r, u₁ r * u₂ r ≠ 0 := by
    have hcont := hu₁.continuous_left.mul hu₂.continuous_left
    have hneg_case : ∀ (h : ∀ r, u₁ r * u₂ r < 0), ∫ r, u₁ r * u₂ r ≠ 0 := fun h ↦ by
      have hpos : 0 < ∫ r, -(u₁ r * u₂ r) := integral_pos_of_integrable_nonneg_ne_zero hcont.neg
        hint.neg (fun r ↦ neg_nonneg.2 (h r).le) (neg_ne_zero.2 (h 0).ne)
      rw [MeasureTheory.integral_neg] at hpos; linarith
    rcases hsign₁ with h1p | h1n <;> rcases hsign₂ with h2p | h2n
    · exact (integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun r ↦ (mul_pos (h1p r) (h2p r)).le) (mul_pos (h1p 0) (h2p 0)).ne').ne'
    · exact hneg_case fun r ↦ mul_neg_of_pos_of_neg (h1p r) (h2n r)
    · exact hneg_case fun r ↦ mul_neg_of_neg_of_pos (h1n r) (h2p r)
    · exact (integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun r ↦ (mul_pos_of_neg_of_neg (h1n r) (h2n r)).le)
        (mul_pos_of_neg_of_neg (h1n 0) (h2n 0)).ne').ne'
  have hlam_eq : lam₁ = lam₂ := by
    by_contra hne_lam
    exact hint_ne (integral_mul_eq_zero_of_isRealSchrodingerPair_ne hu₁ hu₂ hne_lam hint hW_bot
        hW_top)
  subst hlam_eq
  obtain ⟨r₁, hr₁⟩ := hne₁
  obtain ⟨c, hc⟩ := exists_const_mul_of_isRealSchrodingerPair_tendsto_zero hQ hu₁ hu₂
    (Or.inl hW_top) ⟨r₁, Or.inl hr₁⟩
  have hc_ne : c ≠ 0 := by
    intro hc0; obtain ⟨r₂, hr₂⟩ := hne₂
    have h := (hc r₂).1; rw [hc0, zero_mul] at h; exact hr₂ h
  exact ⟨rfl, c, hc_ne, fun r ↦ (hc r).1⟩

/-- **Automatic evenness for even potentials below a single-node threshold.** If `Q` is continuous
and even, `Q₀ ≤ Q`, `(w_T, w_T')` is a single-node threshold state at `E_T` with bounded logarithmic
derivative on `|r| ≥ 1`, and `(u, u')` is a nontrivial decaying solution at `lam < E_T`, then
`u (-r) = u r` for all `r : ℝ`. -/
theorem even_of_even_potential_of_lt_threshold
    (hQ : Continuous Q) (hQ_le : ∀ r, Q₀ r ≤ Q r) (hQ_even : ∀ r, Q (-r) = Q r)
    (hw : IsRealSchrodingerPair Q₀ E_T w_T w_T') (hw0 : w_T 0 = 0) (hw'0 : w_T' 0 ≠ 0)
    (hw_pos : ∀ r > 0, w_T r ≠ 0) (hw_neg : ∀ r < 0, w_T r ≠ 0)
    (hlog : ∃ M : ℝ, ∀ r, 1 ≤ |r| → |w_T' r / w_T r| ≤ M)
    (hu : IsRealSchrodingerPair Q lam u u') (hlam : lam < E_T) (hne : ∃ r, u r ≠ 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu'_bot : Tendsto u' atBot (𝓝 0))
    (hu_top : Tendsto u atTop (𝓝 0)) (hu'_top : Tendsto u' atTop (𝓝 0)) (r : ℝ) :
    u (-r) = u r := by
  obtain ⟨hlog_bot, hlog_top⟩ := bounded_logDeriv_tails hlog
  have hu0_ne : u 0 ≠ 0 := ne_zero_of_lt_threshold hQ hQ_le hw hw0 hw'0 hw_pos hw_neg hu hlam hne
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu_bot hu'_bot hlog_bot)
    (tendsto_piconeFlux_zero_of_bounded_logDeriv hu_top hu'_top hlog_top) 0
  have hu_ref_top : Tendsto (fun x ↦ u (-x)) atTop (𝓝 0) := hu_bot.comp tendsto_neg_atTop_atBot
  have hu'_ref_top : Tendsto (fun x ↦ -u' (-x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using (hu'_bot.comp tendsto_neg_atTop_atBot).neg
  have hW_top : Tendsto (fun x ↦ u x * (-u' (-x)) - u' x * u (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hu_top.mul hu'_ref_top).sub (hu'_top.mul hu_ref_top)
  obtain ⟨c, hc⟩ :=
    exists_const_mul_of_isRealSchrodingerPair_tendsto_zero hQ hu (hu.reflect hQ_even)
    (Or.inl hW_top) ⟨0, Or.inl hu0_ne⟩
  have hc1 : c = 1 := by
    have h0 := (hc 0).1; rw [neg_zero] at h0; exact mul_right_cancel₀ hu0_ne (by linarith)
  simpa only [hc1, one_mul] using (hc r).1

end ThresholdComparison

/-! ### 4. Nontrivial Pöschl–Teller Witnesses and Sharpness -/

section PoschlTellerWitnesses

/-- Flat Pöschl–Teller reference potential `Q₀(r) = 2 - 4 / cosh(√2 r)²` with nodeless ground
state at `lam₀ = 0` and single-node threshold state at `E_T = 2`. -/
noncomputable def poschlTellerPotential (r : ℝ) : ℝ := 2 - 4 / Real.cosh (√2 * r) ^ 2

theorem poschlTellerPotential_def :
    poschlTellerPotential = fun r ↦ 2 - 4 / Real.cosh (√2 * r) ^ 2 := by rfl

@[simp, grind =] theorem poschlTellerPotential_apply (r : ℝ) :
    poschlTellerPotential r = 2 - 4 / Real.cosh (√2 * r) ^ 2 := by rfl

/-- Nodeless Pöschl–Teller ground state `w₀(r) = (cosh(√2 r))⁻¹` at energy `lam₀ = 0`. -/
noncomputable def poschlTellerGroundState (r : ℝ) : ℝ := (Real.cosh (√2 * r))⁻¹

theorem poschlTellerGroundState_def :
    poschlTellerGroundState = fun r ↦ (Real.cosh (√2 * r))⁻¹ := by rfl

@[simp, grind =] theorem poschlTellerGroundState_apply (r : ℝ) :
    poschlTellerGroundState r = (Real.cosh (√2 * r))⁻¹ := by rfl

/-- First derivative `w₀'(r) = -√2 * sinh(√2 r) / cosh(√2 r)²` of the Pöschl–Teller ground state. -/
noncomputable def poschlTellerGroundStateDeriv (r : ℝ) : ℝ :=
  -(√2 * Real.sinh (√2 * r) / Real.cosh (√2 * r) ^ 2)

theorem poschlTellerGroundStateDeriv_def :
    poschlTellerGroundStateDeriv =
      fun r ↦ -(√2 * Real.sinh (√2 * r) / Real.cosh (√2 * r) ^ 2) := by rfl

@[simp, grind =] theorem poschlTellerGroundStateDeriv_apply (r : ℝ) :
    poschlTellerGroundStateDeriv r = -(√2 * Real.sinh (√2 * r) / Real.cosh (√2 * r) ^ 2) := by rfl

/-- Single-node Pöschl–Teller threshold state `w_T(r) = tanh(√2 r)` at energy `E_T = 2`. -/
noncomputable def poschlTellerThreshold (r : ℝ) : ℝ := Real.tanh (√2 * r)

theorem poschlTellerThreshold_def :
    poschlTellerThreshold = fun r ↦ Real.tanh (√2 * r) := by rfl

@[simp, grind =] theorem poschlTellerThreshold_apply (r : ℝ) :
    poschlTellerThreshold r = Real.tanh (√2 * r) := by rfl

/-- First derivative `w_T'(r) = √2 / cosh(√2 r)²` of the Pöschl–Teller threshold state. -/
noncomputable def poschlTellerThresholdDeriv (r : ℝ) : ℝ := √2 / Real.cosh (√2 * r) ^ 2

theorem poschlTellerThresholdDeriv_def :
    poschlTellerThresholdDeriv = fun r ↦ √2 / Real.cosh (√2 * r) ^ 2 := by rfl

@[simp, grind =] theorem poschlTellerThresholdDeriv_apply (r : ℝ) :
    poschlTellerThresholdDeriv r = √2 / Real.cosh (√2 * r) ^ 2 := by rfl

/-- Strictly raised even Pöschl–Teller potential `Q(r) = Q₀(r) + (1 + r²)⁻¹`. -/
noncomputable def poschlTellerRaisedPotential (r : ℝ) : ℝ :=
  poschlTellerPotential r + (1 + r ^ 2)⁻¹

theorem poschlTellerRaisedPotential_def :
    poschlTellerRaisedPotential = fun r ↦ poschlTellerPotential r + (1 + r ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem poschlTellerRaisedPotential_apply (r : ℝ) :
    poschlTellerRaisedPotential r = poschlTellerPotential r + (1 + r ^ 2)⁻¹ := by rfl

/-- Continuity of `ODE.poschlTellerPotential`. -/
theorem continuous_poschlTellerPotential : Continuous poschlTellerPotential := by
  rw [poschlTellerPotential_def]
  exact continuous_const.sub (continuous_const.div
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
    (fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'))

/-- Continuity of `ODE.poschlTellerRaisedPotential`. -/
theorem continuous_poschlTellerRaisedPotential : Continuous poschlTellerRaisedPotential := by
  rw [poschlTellerRaisedPotential_def]
  exact continuous_poschlTellerPotential.add
    (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun r ↦ by
      nlinarith [sq_nonneg r])

private lemma hasDerivAt_cosh_sqrt_two (r : ℝ) :
    HasDerivAt (fun x ↦ Real.cosh (√2 * x)) (√2 * Real.sinh (√2 * r)) r :=
  by simpa only [Function.comp_def, mul_comm (Real.sinh _)] using
    (Real.hasDerivAt_cosh (√2 * r)).comp r
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul √2)

private lemma hasDerivAt_sinh_sqrt_two (r : ℝ) :
    HasDerivAt (fun x ↦ Real.sinh (√2 * x)) (√2 * Real.cosh (√2 * r)) r :=
  by simpa only [Function.comp_def, mul_comm (Real.cosh _)] using
    (Real.hasDerivAt_sinh (√2 * r)).comp r
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul √2)

private lemma hasDerivAt_cosh_sq_sqrt_two (r : ℝ) :
    HasDerivAt (fun x ↦ Real.cosh (√2 * x) ^ 2)
      (2 * Real.cosh (√2 * r) * (√2 * Real.sinh (√2 * r))) r := by
  simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
    (hasDerivAt_cosh_sqrt_two r).pow 2

/-- The Pöschl–Teller ground state `w₀(r) = (cosh(√2 r))⁻¹` solves the Schrödinger equation for
`poschlTellerPotential` at energy `lam₀ = 0`, is strictly positive, decays with its derivative at
`±∞`, and has bounded logarithmic derivative `|w₀' / w₀| ≤ √2`. -/
theorem isRealSchrodingerPair_poschlTellerGroundState :
    IsRealSchrodingerPair poschlTellerPotential 0 poschlTellerGroundState
    poschlTellerGroundStateDeriv ∧
      (∀ r, 0 < poschlTellerGroundState r) ∧
      Tendsto poschlTellerGroundState atTop (𝓝 0) ∧
      Tendsto poschlTellerGroundState atBot (𝓝 0) ∧
      Tendsto poschlTellerGroundStateDeriv atTop (𝓝 0) ∧
      Tendsto poschlTellerGroundStateDeriv atBot (𝓝 0) ∧
      (∀ r, |poschlTellerGroundStateDeriv r / poschlTellerGroundState r| ≤ √2) := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsol : IsRealSchrodingerPair poschlTellerPotential 0
      poschlTellerGroundState poschlTellerGroundStateDeriv := fun r ↦ by
    have hch : Real.cosh (√2 * r) ≠ 0 := (Real.cosh_pos _).ne'
    have htrig := Real.cosh_sq_sub_sinh_sq (√2 * r)
    refine ⟨?_, ?_⟩
    · rw [poschlTellerGroundState_def, poschlTellerGroundStateDeriv_apply]
      exact ((hasDerivAt_cosh_sqrt_two r).inv hch).congr_deriv (by field_simp [hch])
    · rw [poschlTellerGroundStateDeriv_def, poschlTellerPotential_apply,
        poschlTellerGroundState_apply]
      refine (((hasDerivAt_sinh_sqrt_two r).const_mul √2).div (hasDerivAt_cosh_sq_sqrt_two r)
        (pow_ne_zero 2 hch)).neg.congr_deriv ?_
      have hsinh_sq : Real.sinh (√2 * r) ^ 2 = Real.cosh (√2 * r) ^ 2 - 1 := by linarith
      field_simp [hch]; nlinarith [hsq2, hsinh_sq]
  have hcosh_top : Tendsto (fun r ↦ Real.cosh (√2 * r)) atTop atTop := by
    have hlin := Tendsto.const_mul_atTop (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) tendsto_id
    refine tendsto_atTop_mono (fun r ↦ ?_) ((Real.tendsto_exp_atTop.comp hlin).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
    simp only [Function.comp_apply, id_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(√2 * r))]
  have hw_top : Tendsto poschlTellerGroundState atTop (𝓝 0) :=
    poschlTellerGroundState_def ▸ tendsto_inv_atTop_zero.comp hcosh_top
  have hw_bot : Tendsto poschlTellerGroundState atBot (𝓝 0) :=
    poschlTellerGroundState_def ▸ tendsto_inv_atTop_zero.comp
      ((hcosh_top.comp tendsto_neg_atBot_atTop).congr fun r ↦ by
        simp only [Function.comp_apply, mul_neg, Real.cosh_neg])
  have habs_tanh : ∀ x : ℝ, |Real.sinh x / Real.cosh x| ≤ 1 := fun x ↦ by
    rw [abs_div, abs_of_pos (Real.cosh_pos x), div_le_one (Real.cosh_pos x)]
    have h2 : |Real.sinh x| ^ 2 ≤ Real.cosh x ^ 2 := by
      rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x]
    nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x]
  have hlog : ∀ r, |poschlTellerGroundStateDeriv r / poschlTellerGroundState r| ≤ √2 := fun r ↦ by
    have hch := (Real.cosh_pos (√2 * r)).ne'
    rw [poschlTellerGroundStateDeriv_apply, poschlTellerGroundState_apply]
    have heq : -(√2 * Real.sinh (√2 * r) / Real.cosh (√2 * r) ^ 2) / (Real.cosh (√2 * r))⁻¹ =
        -(√2 * (Real.sinh (√2 * r) / Real.cosh (√2 * r))) := by field_simp [hch]
    rw [heq, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [habs_tanh (√2 * r), Real.sqrt_nonneg 2]
  have hw'_bound : ∀ r, ‖poschlTellerGroundStateDeriv r‖ ≤ √2 * poschlTellerGroundState r := by
    intro r
    have hpos : 0 < poschlTellerGroundState r := inv_pos.2 (Real.cosh_pos _)
    rw [Real.norm_eq_abs, ← div_le_iff₀ hpos, ← abs_of_pos hpos, ← abs_div]
    exact hlog r
  exact ⟨hsol, fun _ ↦ inv_pos.2 (Real.cosh_pos _), hw_top, hw_bot,
    squeeze_zero_norm hw'_bound (by simpa only [mul_zero] using tendsto_const_nhds.mul hw_top),
    squeeze_zero_norm hw'_bound (by simpa only [mul_zero] using tendsto_const_nhds.mul hw_bot),
    hlog⟩

/-- The Pöschl–Teller threshold state `w_T(r) = tanh(√2 r)` solves the Schrödinger equation for
`poschlTellerPotential` at energy `E_T = 2`, has a single simple node at `r = 0`, and has bounded
logarithmic derivative on `|r| ≥ 1`. -/
theorem isRealSchrodingerPair_poschlTellerThreshold :
    IsRealSchrodingerPair poschlTellerPotential 2 poschlTellerThreshold poschlTellerThresholdDeriv ∧
      poschlTellerThreshold 0 = 0 ∧
      poschlTellerThresholdDeriv 0 ≠ 0 ∧
      (∀ r > 0, poschlTellerThreshold r ≠ 0) ∧
      (∀ r < 0, poschlTellerThreshold r ≠ 0) ∧
      ∃ M : ℝ, ∀ r, 1 ≤ |r| → |poschlTellerThresholdDeriv r / poschlTellerThreshold r| ≤ M := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsol : IsRealSchrodingerPair poschlTellerPotential 2
      poschlTellerThreshold poschlTellerThresholdDeriv := fun r ↦ by
    have hch : Real.cosh (√2 * r) ≠ 0 := (Real.cosh_pos _).ne'
    have htrig := Real.cosh_sq_sub_sinh_sq (√2 * r)
    refine ⟨?_, ?_⟩
    · rw [poschlTellerThreshold_def, poschlTellerThresholdDeriv_apply]
      have hfun : (fun x ↦ Real.tanh (√2 * x)) = fun x ↦ Real.sinh (√2 * x) / Real.cosh (√2 * x) :=
        funext fun x ↦ Real.tanh_eq_sinh_div_cosh (√2 * x)
      rw [hfun]
      refine ((hasDerivAt_sinh_sqrt_two r).div (hasDerivAt_cosh_sqrt_two r) hch).congr_deriv ?_
      field_simp [hch]; nlinarith [htrig]
    · rw [poschlTellerThresholdDeriv_def, poschlTellerPotential_apply, poschlTellerThreshold_apply,
        Real.tanh_eq_sinh_div_cosh]
      refine ((hasDerivAt_const r √2).div (hasDerivAt_cosh_sq_sqrt_two r)
        (pow_ne_zero 2 hch)).congr_deriv ?_
      field_simp [hch]; rw [hsq2]; ring
  have hpos : ∀ r > 0, poschlTellerThreshold r ≠ 0 := fun r hr ↦ by
    rw [poschlTellerThreshold_apply, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (by norm_num)) hr)).ne'
      (Real.cosh_pos _).ne'
  have hneg : ∀ r < 0, poschlTellerThreshold r ≠ 0 := fun r hr ↦ by
    rw [poschlTellerThreshold_apply, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero
      (Real.sinh_neg_iff.2 (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num)) hr)).ne
      (Real.cosh_pos _).ne'
  have hlog : ∃ M : ℝ, ∀ r, 1 ≤ |r| →
      |poschlTellerThresholdDeriv r / poschlTellerThreshold r| ≤ M := by
    refine ⟨√2 / Real.sinh √2, fun r hr ↦ ?_⟩
    have hsq2_pos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have hch_pos := Real.cosh_pos (√2 * r)
    have hsh_ge : Real.sinh √2 ≤ |Real.sinh (√2 * r)| := by
      have habs : √2 ≤ |√2 * r| := by rw [abs_mul, abs_of_pos hsq2_pos]; nlinarith
      have hsh_abs : |Real.sinh (√2 * r)| = Real.sinh |√2 * r| := by
        rcases le_total 0 (√2 * r) with hge | hle
        · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sinh_nonneg_iff.2 hge)]
        · rw [abs_of_nonpos hle, abs_of_nonpos (Real.sinh_nonpos_iff.2 hle), Real.sinh_neg]
      rw [hsh_abs]; exact Real.sinh_strictMono.monotone habs
    have hsh_pos : 0 < Real.sinh √2 := Real.sinh_pos_iff.2 hsq2_pos
    have hsh_r_ne : Real.sinh (√2 * r) ≠ 0 := abs_pos.1 (hsh_pos.trans_le hsh_ge)
    rw [poschlTellerThresholdDeriv_apply, poschlTellerThreshold_apply, Real.tanh_eq_sinh_div_cosh]
    have heq : (√2 / Real.cosh (√2 * r) ^ 2) / (Real.sinh (√2 * r) / Real.cosh (√2 * r)) =
        √2 / (Real.sinh (√2 * r) * Real.cosh (√2 * r)) := by field_simp [hch_pos.ne', hsh_r_ne]
    rw [heq, abs_div, abs_of_pos hsq2_pos, abs_mul, abs_of_pos hch_pos]
    exact div_le_div_of_nonneg_left hsq2_pos.le hsh_pos <|
      (by linarith : Real.sinh √2 ≤ |Real.sinh (√2 * r)| * 1).trans
        (mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (abs_nonneg _))
  exact ⟨hsol, by simp [poschlTellerThreshold_apply], by simp [poschlTellerThresholdDeriv_apply],
    hpos, hneg, hlog⟩

private lemma poschlTellerPotential_le_raised (r : ℝ) :
    poschlTellerPotential r ≤ poschlTellerRaisedPotential r := by
  rw [poschlTellerRaisedPotential_apply]
  linarith [inv_pos.2 (by positivity : (0 : ℝ) < 1 + r ^ 2)]

/-- **Non-vacuity witness for strict ground-state exclusion:** the raised potential
`Q(r) = poschlTellerPotential r + (1 + r²)⁻¹` has no nontrivial decaying eigenfunctions at any
energy `lam ≤ 0`. -/
theorem poschlTellerRaised_no_eigenvalue_le_zero {lam : ℝ} {u u' : ℝ → ℝ}
    (hu : IsRealSchrodingerPair poschlTellerRaisedPotential lam u u') (hlam : lam ≤ 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu'_bot : Tendsto u' atBot (𝓝 0))
    (hu_top : Tendsto u atTop (𝓝 0)) (hu'_top : Tendsto u' atTop (𝓝 0)) (r : ℝ) :
    u r = 0 := by
  obtain ⟨hw, hw_pos, _, _, _, _, hlog⟩ := isRealSchrodingerPair_poschlTellerGroundState
  have hF_bot := tendsto_piconeFlux_zero_of_bounded_logDeriv hu_bot hu'_bot
    ⟨√2, Eventually.of_forall hlog⟩
  have hF_top := tendsto_piconeFlux_zero_of_bounded_logDeriv hu_top hu'_top
    ⟨√2, Eventually.of_forall hlog⟩
  rcases hlam.lt_or_eq with hlt | rfl
  · exact eq_zero_of_lt_groundState poschlTellerPotential_le_raised hw hw_pos hu hlt hF_bot hF_top r
  · refine eq_zero_of_eq_groundState_of_exists_lt continuous_poschlTellerRaisedPotential
      poschlTellerPotential_le_raised ⟨0, ?_⟩ hw hw_pos hu hF_bot hF_top r
    rw [poschlTellerRaisedPotential_apply]; norm_num

/-- **Non-vacuity witness for at-most-one simple even gap eigenvalue:** for the raised even
Pöschl–Teller potential `poschlTellerRaisedPotential`, any two nontrivial decaying `L²`-paired
eigenfunctions at energies `lam₁, lam₂ < 2` have `lam₁ = lam₂`, are proportional, and are even. -/
theorem poschlTellerRaised_at_most_one_simple_even_eigenvalue
    {lam₁ lam₂ : ℝ} {u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hu₁ : IsRealSchrodingerPair poschlTellerRaisedPotential lam₁ u₁ u₁')
    (hlam₁ : lam₁ < 2) (hne₁ : ∃ r, u₁ r ≠ 0)
    (hu₁_bot : Tendsto u₁ atBot (𝓝 0)) (hu₁'_bot : Tendsto u₁' atBot (𝓝 0))
    (hu₁_top : Tendsto u₁ atTop (𝓝 0)) (hu₁'_top : Tendsto u₁' atTop (𝓝 0))
    (hu₂ : IsRealSchrodingerPair poschlTellerRaisedPotential lam₂ u₂ u₂')
    (hlam₂ : lam₂ < 2) (hne₂ : ∃ r, u₂ r ≠ 0)
    (hu₂_bot : Tendsto u₂ atBot (𝓝 0)) (hu₂'_bot : Tendsto u₂' atBot (𝓝 0))
    (hu₂_top : Tendsto u₂ atTop (𝓝 0)) (hu₂'_top : Tendsto u₂' atTop (𝓝 0))
    (hint : Integrable (fun r ↦ u₁ r * u₂ r)) :
    lam₁ = lam₂ ∧ (∃ c : ℝ, c ≠ 0 ∧ ∀ r, u₂ r = c * u₁ r) ∧ (∀ r, u₁ (-r) = u₁ r) := by
  obtain ⟨hw, hw0, hw'0, hw_pos, hw_neg, hlog⟩ := isRealSchrodingerPair_poschlTellerThreshold
  have hQ_even : ∀ x, poschlTellerRaisedPotential (-x) = poschlTellerRaisedPotential x := fun x ↦ by
    simp only [poschlTellerRaisedPotential_apply, poschlTellerPotential_apply, mul_neg,
      Real.cosh_neg, neg_sq]
  obtain ⟨hlam_eq, hc⟩ := eq_and_exists_const_mul_of_lt_threshold
    continuous_poschlTellerRaisedPotential poschlTellerPotential_le_raised
    hw hw0 hw'0 hw_pos hw_neg hlog hu₁ hlam₁ hne₁ hu₁_bot hu₁'_bot hu₁_top hu₁'_top
    hu₂ hlam₂ hne₂ hu₂_bot hu₂'_bot hu₂_top hu₂'_top hint
  exact ⟨hlam_eq, hc, even_of_even_potential_of_lt_threshold
    continuous_poschlTellerRaisedPotential poschlTellerPotential_le_raised hQ_even
    hw hw0 hw'0 hw_pos hw_neg hlog hu₁ hlam₁ hne₁ hu₁_bot hu₁'_bot hu₁_top hu₁'_top⟩

/-- **Sharpness witness for the critical-energy comparison theorem:** when `Q = Q₀` is the flat
Pöschl–Teller potential (without a point where `Q₀ < Q`), the critical energy `lam = 0` admits the
nontrivial decaying eigenfunction `poschlTellerGroundState`. -/
theorem poschlTeller_sharpness_groundState_witness :
    IsRealSchrodingerPair poschlTellerPotential 0 poschlTellerGroundState
    poschlTellerGroundStateDeriv ∧
      poschlTellerGroundState 0 ≠ 0 ∧
      Tendsto poschlTellerGroundState atTop (𝓝 0) ∧
      Tendsto poschlTellerGroundState atBot (𝓝 0) ∧
      Tendsto poschlTellerGroundStateDeriv atTop (𝓝 0) ∧
      Tendsto poschlTellerGroundStateDeriv atBot (𝓝 0) := by
  obtain ⟨hsol, hpos, ht, hb, ht', hb', _⟩ := isRealSchrodingerPair_poschlTellerGroundState
  exact ⟨hsol, (hpos 0).ne', ht, hb, ht', hb'⟩

/-- **Negative witness for `ODE.IsRealSchrodingerPair`:** the constant profile `(1, 0)` does not
solve
the Pöschl–Teller Schrödinger equation at energy `0`. -/
theorem not_isRealSchrodingerPair_poschlTeller_const_one :
    ¬ IsRealSchrodingerPair poschlTellerPotential 0 (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h
  have hd := (h.hasDerivAt_right 0).unique (hasDerivAt_const 0 (0 : ℝ))
  simp only [poschlTellerPotential_apply, mul_zero, Real.cosh_zero, one_pow, div_one, sub_zero,
    mul_one] at hd
  norm_num at hd

end PoschlTellerWitnesses

end ODE
