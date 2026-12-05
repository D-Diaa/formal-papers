/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.BarlesSouganidis1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Explicit Finite-Difference Grid for the 1D Filtration Equation

Under standard Lean axioms, discrete finite-difference infrastructure for the 1D filtration
equation
`u_t = (Ψ(u))_{xx}` and its integrated viscous Burgers-type potential `v_t - Ψ'(v_x) v_{xx} = 0`:

- Smooth monotone clamping `smoothClamp` and globally Lipschitz `C²` modified flux `modΨ`.
- Coupled 3-point finite-difference schemes `vGrid` (`schemeGN`) and `uGrid` (`schemeStepU`)
  satisfying global CFL monotonicity, nonnegativity, `L^∞` preservation, compact support
  propagation, discrete `L¹` contraction, discrete `BV` and `L¹`-in-time Lipschitz bounds,
  discrete second-moment bounds, and uniform equicontinuity of `v^N`.

## Main declarations

- `PorousMedium.smoothClamp`, `PorousMedium.deriv_modPsi_global_bound`: smooth clamping on
  `[0, M]`.
- `PorousMedium.schemeDx`, `PorousMedium.schemeDt`, `PorousMedium.schemeGN`,
  `PorousMedium.schemeStepU`, `PorousMedium.vGrid`, `PorousMedium.uGrid`: coupled scheme
  definitions and step identities.
- `PorousMedium.uGrid_zero_bounds`, `PorousMedium.uGrid_prop_ind`,
  `PorousMedium.uGrid_tv_and_time_bounds`, `PorousMedium.discrete_second_moment_bound`,
  `PorousMedium.vGrid_bounds_and_equicont`: uniform a priori estimates on `uGrid` and `vGrid`.
- Positive and negative witnesses `PorousMedium.schemeStepU_const_witness` and
  `PorousMedium.not_schemeStepU_mono_of_cfl_violated`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Smooth Clamping and Modified Nonlinearity -/

section SmoothClamp

/-- Smoothly clamped transition equal to `r` on `[-1/2, M + 1/2]` and taking values in
`[-1, M + 1]`. -/
def smoothClamp (M r : ℝ) : ℝ :=
  let fLo := fun z : ℝ ↦ -1 + Real.smoothTransition (2 * z + 2) * (z + 1)
  let fHi := fun y : ℝ ↦ (M + 1) - Real.smoothTransition (2 * (M + 1 - y)) * (M + 1 - y)
  fHi (fLo r)

theorem smoothClamp_def (M r : ℝ) :
    smoothClamp M r = (M + 1) -
      Real.smoothTransition (2 * (M + 1 - (-1 + Real.smoothTransition (2 * r + 2) * (r + 1)))) *
        (M + 1 - (-1 + Real.smoothTransition (2 * r + 2) * (r + 1))) := rfl

lemma contDiff_smoothClamp (M : ℝ) : ContDiff ℝ ∞ (smoothClamp M) := by
  unfold smoothClamp
  have h1 : ContDiff ℝ ∞ (fun z : ℝ ↦ -1 + Real.smoothTransition (2 * z + 2) * (z + 1)) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).mul (contDiff_id.add contDiff_const))
  have h2 : ContDiff ℝ ∞
      (fun y : ℝ ↦ (M + 1) - Real.smoothTransition (2 * (M + 1 - y)) * (M + 1 - y)) :=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul (contDiff_const.sub contDiff_id))
  exact h2.comp h1

lemma monotone_smoothClamp (M : ℝ) : Monotone (smoothClamp M) := by
  let fLo : ℝ → ℝ := fun z ↦ -1 + Real.smoothTransition (2 * z + 2) * (z + 1)
  let fHi : ℝ → ℝ := fun y ↦ (M + 1) - Real.smoothTransition (2 * (M + 1 - y)) * (M + 1 - y)
  have hfLo : Monotone fLo := by
    intro a b hab
    rcases le_or_gt a (-1) with ha | ha
    · have h0 : fLo a = -1 := by
        dsimp only [fLo]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
      rcases le_or_gt b (-1) with hb | hb
      · have h0b : fLo b = -1 := by
          dsimp only [fLo]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
        linarith
      · have hnn : 0 ≤ Real.smoothTransition (2 * b + 2) * (b + 1) :=
          mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
        dsimp only [fLo]; linarith
    · have ha1 : 0 ≤ a + 1 := by linarith
      have hm := mul_le_mul (Real.smoothTransition.monotone (by linarith : 2 * a + 2 ≤ 2 * b + 2))
        (by linarith : a + 1 ≤ b + 1) ha1 (Real.smoothTransition.nonneg _)
      dsimp only [fLo]; linarith
  have hfHi : Monotone fHi := by
    intro a b hab
    rcases le_or_gt (M + 1) b with hb | hb
    · have h0b : fHi b = M + 1 := by
        dsimp only [fHi]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
      rcases le_or_gt (M + 1) a with ha | ha
      · have h0a : fHi a = M + 1 := by
          dsimp only [fHi]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
        linarith
      · have hnn : 0 ≤ Real.smoothTransition (2 * (M + 1 - a)) * (M + 1 - a) :=
          mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
        dsimp only [fHi]; linarith
    · have hmb : 0 ≤ M + 1 - b := by linarith
      have hm := mul_le_mul (Real.smoothTransition.monotone
        (by linarith : 2 * (M + 1 - b) ≤ 2 * (M + 1 - a))) (by linarith : M + 1 - b ≤ M + 1 - a)
        hmb (Real.smoothTransition.nonneg _)
      dsimp only [fHi]; linarith
  exact hfHi.comp hfLo

lemma smoothClamp_eq_self {M r : ℝ} (hr1 : -1 / 2 ≤ r) (hr2 : r ≤ M + 1 / 2) :
    smoothClamp M r = r := by
  unfold smoothClamp
  have h1 : Real.smoothTransition (2 * r + 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (2 * (M + 1 - r)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [h1, one_mul, show -1 + (r + 1) = r by ring, h2]
  ring

theorem deriv_modPsi_global_bound {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hΨ_mono : Monotone Ψ) {M : ℝ} (hM : 0 ≤ M) :
    let modΨ := fun r ↦ Ψ (smoothClamp M r)
    ContDiff ℝ 2 modΨ ∧ Monotone modΨ ∧
    (∀ r ∈ Set.Icc 0 M, modΨ r = Ψ r ∧ deriv modΨ r = deriv Ψ r) ∧
    ∃ L : ℝ, 1 ≤ L ∧ (∀ r : ℝ, 0 ≤ deriv modΨ r ∧ deriv modΨ r ≤ L) ∧
      (∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a)) := by
  intro modΨ
  have hcd : ContDiff ℝ 2 modΨ := hΨ_cd.comp ((contDiff_smoothClamp M).of_le (by simp))
  have hmono : Monotone modΨ := hΨ_mono.comp (monotone_smoothClamp M)
  have heq_Icc : ∀ r ∈ Set.Icc 0 M, modΨ r = Ψ r ∧ deriv modΨ r = deriv Ψ r := fun r hr ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [modΨ]
      rw [smoothClamp_eq_self (by linarith [hr.1]) (by linarith [hr.2])]
    · have hnhds : modΨ =ᶠ[𝓝 r] Ψ := by
        filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : (-1 / 2 : ℝ) < r)
          (by linarith [hr.2] : r < M + 1 / 2)] with z hz
        dsimp only [modΨ]
        rw [smoothClamp_eq_self hz.1.le hz.2.le]
      exact hnhds.deriv_eq
  have hd_cont : Continuous (deriv modΨ) := (hcd.deriv' (n := 1)).continuous
  have hd_nonneg : ∀ r : ℝ, 0 ≤ deriv modΨ r := fun r ↦ by
    have hd := (hcd.differentiable (by norm_num) r).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    refine ge_of_tendsto (hslope.mono_left (nhdsWithin_mono r (s := Set.Ioi r)
      (fun _ hy ↦ ne_of_gt hy))) (eventually_nhdsWithin_of_forall fun s (hs : r < s) ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hs.le)) (sub_nonneg.mpr hs.le)
  have hsupp_lo : ∀ r < -1, smoothClamp M r = -1 := fun r hr ↦ by
    unfold smoothClamp
    dsimp only
    have h1 : Real.smoothTransition (2 * r + 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h1, zero_mul, add_zero, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hsupp_hi : ∀ r : ℝ, M + 1 < r → modΨ r = Ψ (M + 1) := fun r hr ↦ by
    have hle : M + 1 ≤ -1 + Real.smoothTransition (2 * r + 2) * (r + 1) := by
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]; linarith
    have hc : smoothClamp M r = M + 1 := by
      unfold smoothClamp
      dsimp only
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
    simp [modΨ, hc]
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := M + 2)).exists_bound_of_continuousOn
    hd_cont.continuousOn
  set L := max L₀ 1
  have hL : 1 ≤ L := le_max_right L₀ 1
  have hd_le : ∀ r : ℝ, deriv modΨ r ≤ L := fun r ↦ by
    by_cases hr : r ∈ Set.Icc (-2 : ℝ) (M + 2)
    · have hbd : |deriv modΨ r| ≤ L₀ := by simpa [Real.norm_eq_abs] using hL₀ r hr
      exact (le_abs_self _).trans (hbd.trans (le_max_left _ _))
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr
      · have hnhds : modΨ =ᶠ[𝓝 r] fun _ ↦ Ψ (-1) :=
          Filter.eventually_of_mem (Iio_mem_nhds (by linarith : r < -1)) fun z hz ↦ by
            simp [modΨ, hsupp_lo z hz]
        rw [hnhds.deriv_eq, deriv_const]; linarith
      · have hnhds : modΨ =ᶠ[𝓝 r] fun _ ↦ Ψ (M + 1) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : M + 1 < r)) fun z hz ↦
            hsupp_hi z hz
        rw [hnhds.deriv_eq, deriv_const]; linarith
  refine ⟨hcd, hmono, heq_Icc, L, hL, fun r ↦ ⟨hd_nonneg r, hd_le r⟩, fun a b hab ↦ ?_⟩
  refine ⟨sub_nonneg.mpr (hmono hab), ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hcd.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt)
    (fun r _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg r)]; exact hd_le r)
    (Set.mem_univ a) (Set.mem_univ b)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmono hab)),
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  exact hmvt

end SmoothClamp

/-! ### 2. Coupled Explicit Finite-Difference Scheme and Discrete Estimates -/

section FiniteDifferenceScheme

/-- Spatial grid spacing `Δx_N = (N + 1)⁻¹`. -/
def schemeDx (N : ℕ) : ℝ := ((N : ℝ) + 1)⁻¹

/-- Explicit parabolic time step `Δt_N = Δx_N² / (2L)`. -/
def schemeDt (L : ℝ) (N : ℕ) : ℝ := (schemeDx N) ^ 2 / (2 * L)

/-- Discrete 3-point conservation-form operator for `v_t - Ψ'(v_x) v_{xx} = 0`. -/
def schemeGN (modΨ : ℝ → ℝ) (dx a b c : ℝ) : ℝ :=
  -((modΨ ((c - b) / dx) - modΨ ((b - a) / dx)) / dx)

/-- Discrete 3-point update for the cell density `uGrid`. -/
def schemeStepU (modΨ : ℝ → ℝ) (lam a b c : ℝ) : ℝ :=
  b + lam * (modΨ c - 2 * modΨ b + modΨ a)

/-- Potential grid values `v^N_{n,x}` produced by `TauCeti.PDE.fdGrid1D`. -/
def vGrid (modΨ : ℝ → ℝ) (dt dx : ℝ) (v₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  TauCeti.PDE.fdGrid1D dt dx (schemeGN modΨ dx) v₀ n x

/-- Cell-averaged discrete density `u^N_{n,k}` associated to `vGrid`. -/
def uGrid (modΨ : ℝ → ℝ) (dt dx : ℝ) (v₀ : ℝ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  (vGrid modΨ dt dx v₀ n (((k : ℝ) + 1) * dx) - vGrid modΨ dt dx v₀ n ((k : ℝ) * dx)) / dx

@[simp] theorem schemeDx_def (N : ℕ) : schemeDx N = ((N : ℝ) + 1)⁻¹ := rfl

@[simp] theorem schemeDt_def (L : ℝ) (N : ℕ) : schemeDt L N = (schemeDx N) ^ 2 / (2 * L) := rfl

@[simp] theorem schemeGN_def (modΨ : ℝ → ℝ) (dx a b c : ℝ) :
    schemeGN modΨ dx a b c = -((modΨ ((c - b) / dx) - modΨ ((b - a) / dx)) / dx) := rfl

@[simp] theorem schemeStepU_def (modΨ : ℝ → ℝ) (lam a b c : ℝ) :
    schemeStepU modΨ lam a b c = b + lam * (modΨ c - 2 * modΨ b + modΨ a) := rfl

@[simp] theorem vGrid_def (modΨ : ℝ → ℝ) (dt dx : ℝ) (v₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    vGrid modΨ dt dx v₀ n x = TauCeti.PDE.fdGrid1D dt dx (schemeGN modΨ dx) v₀ n x := rfl

@[simp] theorem uGrid_def (modΨ : ℝ → ℝ) (dt dx : ℝ) (v₀ : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    uGrid modΨ dt dx v₀ n k =
      (vGrid modΨ dt dx v₀ n (((k : ℝ) + 1) * dx) - vGrid modΨ dt dx v₀ n ((k : ℝ) * dx)) / dx :=
  rfl

lemma schemeDx_pos (N : ℕ) : 0 < schemeDx N := by dsimp only [schemeDx]; positivity

lemma schemeDx_le_one (N : ℕ) : schemeDx N ≤ 1 := by
  dsimp only [schemeDx]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])

lemma tendsto_schemeDx : Tendsto schemeDx atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma schemeDt_pos {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 < schemeDt L N := by
  dsimp only [schemeDt]; have := schemeDx_pos N; positivity

lemma schemeDt_div_dx_sq (L : ℝ) (N : ℕ) :
    schemeDt L N / (schemeDx N) ^ 2 = (2 * L)⁻¹ := by
  dsimp only [schemeDt]
  have hdx : (schemeDx N) ^ 2 ≠ 0 := pow_ne_zero 2 (schemeDx_pos N).ne'
  rw [div_div, mul_comm (2 * L), ← div_div, div_self hdx, one_div]

lemma tendsto_schemeDt (L : ℝ) : Tendsto (schemeDt L) atTop (𝓝 0) := by
  unfold schemeDt
  simpa using (tendsto_schemeDx.pow 2).div_const (2 * L)

lemma schemeGN_shift (modΨ : ℝ → ℝ) (dx a b c d : ℝ) :
    schemeGN modΨ dx (a + d) (b + d) (c + d) = schemeGN modΨ dx a b c := by
  simp [schemeGN]

lemma fdStep1D_schemeGN_mono {modΨ : ℝ → ℝ} {L dt dx : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 2 * L * dt ≤ dx ^ 2)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    TauCeti.PDE.fdStep1D dt (schemeGN modΨ dx) a b c ≤
      TauCeti.PDE.fdStep1D dt (schemeGN modΨ dx) a' b' c' := by
  have hstep : ∀ x y z : ℝ, TauCeti.PDE.fdStep1D dt (schemeGN modΨ dx) x y z =
      y + (dt / dx) * (modΨ ((z - y) / dx) - modΨ ((y - x) / dx)) := fun x y z ↦ by
    simp only [TauCeti.PDE.fdStep1D_apply, schemeGN]; ring
  rw [hstep, hstep]
  have hmono : Monotone modΨ := fun x y hxy ↦ sub_nonneg.mp (hmod x y hxy).1
  have h1 : modΨ ((b - a') / dx) ≤ modΨ ((b - a) / dx) :=
    hmono (div_le_div_of_nonneg_right (by linarith) hdx.le)
  have h2 : modΨ ((c - b') / dx) ≤ modΨ ((c' - b') / dx) :=
    hmono (div_le_div_of_nonneg_right (by linarith) hdx.le)
  have h3 := (hmod ((c - b') / dx) ((c - b) / dx)
    (div_le_div_of_nonneg_right (by linarith) hdx.le)).2
  have h4 := (hmod ((b - a') / dx) ((b' - a') / dx)
    (div_le_div_of_nonneg_right (by linarith) hdx.le)).2
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hdiff_b : (dt / dx) * ((modΨ ((c - b) / dx) - modΨ ((c - b') / dx)) +
      (modΨ ((b' - a') / dx) - modΨ ((b - a') / dx))) ≤ b' - b := by
    have hsum : (modΨ ((c - b) / dx) - modΨ ((c - b') / dx)) +
        (modΨ ((b' - a') / dx) - modΨ ((b - a') / dx)) ≤ 2 * L * ((b' - b) / dx) := by
      calc (modΨ ((c - b) / dx) - modΨ ((c - b') / dx)) +
            (modΨ ((b' - a') / dx) - modΨ ((b - a') / dx))
          ≤ L * ((c - b) / dx - (c - b') / dx) + L * ((b' - a') / dx - (b - a') / dx) :=
            add_le_add h3 h4
        _ = 2 * L * ((b' - b) / dx) := by ring
    calc (dt / dx) * ((modΨ ((c - b) / dx) - modΨ ((c - b') / dx)) +
          (modΨ ((b' - a') / dx) - modΨ ((b - a') / dx)))
        ≤ (dt / dx) * (2 * L * ((b' - b) / dx)) := mul_le_mul_of_nonneg_left hsum hlam
      _ = (2 * L * dt / dx ^ 2) * (b' - b) := by ring
      _ ≤ 1 * (b' - b) := mul_le_mul_of_nonneg_right
          ((div_le_one (sq_pos_of_pos hdx)).mpr hcfl) (sub_nonneg.mpr hb)
      _ = b' - b := one_mul _
  have hmid : b + (dt / dx) * (modΨ ((c - b) / dx) - modΨ ((b - a') / dx)) ≤
      b' + (dt / dx) * (modΨ ((c - b') / dx) - modΨ ((b' - a') / dx)) := by linarith
  have hleft : b + (dt / dx) * (modΨ ((c - b) / dx) - modΨ ((b - a) / dx)) ≤
      b + (dt / dx) * (modΨ ((c - b) / dx) - modΨ ((b - a') / dx)) := by gcongr
  have hright : b' + (dt / dx) * (modΨ ((c - b') / dx) - modΨ ((b' - a') / dx)) ≤
      b' + (dt / dx) * (modΨ ((c' - b') / dx) - modΨ ((b' - a') / dx)) := by gcongr
  linarith

lemma schemeStepU_mono {modΨ : ℝ → ℝ} {L lam : ℝ}
    (hlam : 0 ≤ lam) (hcfl : 2 * L * lam ≤ 1)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    schemeStepU modΨ lam a b c ≤ schemeStepU modΨ lam a' b' c' := by
  have hmono : Monotone modΨ := fun x y hxy ↦ sub_nonneg.mp (hmod x y hxy).1
  have ha' : modΨ a ≤ modΨ a' := hmono ha
  have hc' : modΨ c ≤ modΨ c' := hmono hc
  have hb' := (hmod b b' hb).2
  have hdiff : 2 * lam * (modΨ b' - modΨ b) ≤ b' - b := by
    calc 2 * lam * (modΨ b' - modΨ b) ≤ 2 * lam * (L * (b' - b)) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (2 * L * lam) * (b' - b) := by ring
      _ ≤ 1 * (b' - b) := mul_le_mul_of_nonneg_right hcfl (sub_nonneg.mpr hb)
      _ = b' - b := one_mul _
  simp only [schemeStepU]
  have h1 : lam * (modΨ c - 2 * modΨ b + modΨ a) ≤ lam * (modΨ c' - 2 * modΨ b + modΨ a') := by
    gcongr
  linarith

lemma vGrid_floor (modΨ : ℝ → ℝ) {dt dx : ℝ} (hdx : 0 < dx) (v₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    vGrid modΨ dt dx v₀ n x = vGrid modΨ dt dx v₀ n ((⌊x / dx⌋ : ℝ) * dx) := by
  induction n generalizing x with
  | zero =>
      simp only [vGrid, TauCeti.PDE.fdGrid1D_zero, mul_div_cancel_right₀ _ hdx.ne',
        Int.floor_intCast]
  | succ n ih =>
      simp only [vGrid, TauCeti.PDE.fdGrid1D_succ] at ih ⊢
      have hm : (x - dx) / dx = x / dx - 1 := by field_simp [hdx.ne']
      have hp : (x + dx) / dx = x / dx + 1 := by field_simp [hdx.ne']
      have hfm : ⌊(x - dx) / dx⌋ = ⌊x / dx⌋ - 1 := by rw [hm, Int.floor_sub_one]
      have hfp : ⌊(x + dx) / dx⌋ = ⌊x / dx⌋ + 1 := by rw [hp, Int.floor_add_one]
      have hfm2 : ⌊((⌊x / dx⌋ : ℝ) * dx - dx) / dx⌋ = ⌊x / dx⌋ - 1 := by
        rw [show ((⌊x / dx⌋ : ℝ) * dx - dx) / dx = (⌊x / dx⌋ : ℝ) - 1 by field_simp [hdx.ne'],
          Int.floor_sub_one, Int.floor_intCast]
      have hfp2 : ⌊((⌊x / dx⌋ : ℝ) * dx + dx) / dx⌋ = ⌊x / dx⌋ + 1 := by
        rw [show ((⌊x / dx⌋ : ℝ) * dx + dx) / dx = (⌊x / dx⌋ : ℝ) + 1 by field_simp [hdx.ne'],
          Int.floor_add_one, Int.floor_intCast]
      have hf0 : ⌊((⌊x / dx⌋ : ℝ) * dx) / dx⌋ = ⌊x / dx⌋ := by
        rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
      congr 1
      · rw [ih (x - dx), ih ((⌊x / dx⌋ : ℝ) * dx - dx), hfm, hfm2]
      · rw [ih x, ih ((⌊x / dx⌋ : ℝ) * dx), hf0]
      · rw [ih (x + dx), ih ((⌊x / dx⌋ : ℝ) * dx + dx), hfp, hfp2]

lemma vGrid_succ_int (modΨ : ℝ → ℝ) (dt dx : ℝ) (v₀ : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    vGrid modΨ dt dx v₀ (n + 1) ((k : ℝ) * dx) =
      vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) +
        (dt / dx) * (modΨ (uGrid modΨ dt dx v₀ n k) - modΨ (uGrid modΨ dt dx v₀ n (k - 1))) := by
  simp only [vGrid, uGrid, TauCeti.PDE.fdGrid1D_succ, TauCeti.PDE.fdStep1D_apply, schemeGN]
  have hm : (k : ℝ) * dx - dx = (((k - 1 : ℤ) : ℝ)) * dx := by push_cast; ring
  have hm1 : (((k - 1 : ℤ) : ℝ) + 1) * dx = (k : ℝ) * dx := by push_cast; ring
  have hp : (k : ℝ) * dx + dx = ((k : ℝ) + 1) * dx := by ring
  rw [hm, hp, hm1]
  ring

lemma uGrid_succ (modΨ : ℝ → ℝ) {dt dx : ℝ} (hdx : 0 < dx) (v₀ : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    uGrid modΨ dt dx v₀ (n + 1) k =
      schemeStepU modΨ (dt / dx ^ 2)
        (uGrid modΨ dt dx v₀ n (k - 1))
        (uGrid modΨ dt dx v₀ n k)
        (uGrid modΨ dt dx v₀ n (k + 1)) := by
  have hk1 : (((k + 1 : ℤ) : ℝ) * dx) = ((k : ℝ) + 1) * dx := by push_cast; ring
  have hstep1 := vGrid_succ_int modΨ dt dx v₀ n (k + 1)
  have hstep0 := vGrid_succ_int modΨ dt dx v₀ n k
  rw [hk1, show (k + 1 - 1 : ℤ) = k by ring] at hstep1
  dsimp only [uGrid, schemeStepU]
  rw [hstep1, hstep0]
  simp only [uGrid]
  have hka : (((k + 1 : ℤ) : ℝ) * dx) = ((k : ℝ) + 1) * dx := by push_cast; ring
  have hkb : (((k + 1 : ℤ) : ℝ) + 1) * dx = ((k : ℝ) + 2) * dx := by push_cast; ring
  have hkc : (((k - 1 : ℤ) : ℝ) + 1) * dx = (k : ℝ) * dx := by push_cast; ring
  rw [hka, hkb, hkc]
  field_simp [hdx.ne']
  ring

lemma integral_Iic_sub_Iic {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Set.Iic b, f y) - ∫ y in Set.Iic a, f y = ∫ y in a..b, f y := by
  have huni : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
    ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hy; by_cases h : y ≤ a <;> [exact Or.inl h; exact Or.inr ⟨not_le.mp h, hy⟩]
    · rintro (h | h)
      · exact h.trans hab
      · exact h.2
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_left.mpr fun y h1 h2 ↦
    not_lt_of_ge h1 h2.1
  rw [huni, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le hab]
  ring

lemma uGrid_zero_bounds (modΨ : ℝ → ℝ) (dt : ℝ) {dx M R₀ : ℝ} (hdx : 0 < dx)
    {u₀ : ℝ → ℝ} (hu₀_int : Integrable u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_le : ∀ x, u₀ x ≤ M) (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let K₀ : ℕ := ⌈R₀ / dx⌉₊ + 1
    (∀ k : ℤ, 0 ≤ uGrid modΨ dt dx v₀ 0 k ∧ uGrid modΨ dt dx v₀ 0 k ≤ M) ∧
    (∀ k : ℤ, (K₀ : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 0 k = 0) ∧
    (∀ k : ℤ, k ≤ -(K₀ : ℤ) → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = 0) ∧
    (∀ k : ℤ, (K₀ : ℤ) ≤ k → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = ∫ y, u₀ y) := by
  intro v₀ K₀
  have hugrid : ∀ k : ℤ, uGrid modΨ dt dx v₀ 0 k =
      dx⁻¹ * ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y := fun k ↦ by
    have hk_le : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx := by linarith
    have hk_fl1 : ⌊(((k : ℝ) + 1) * dx) / dx⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ hdx.ne', ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have hk_fl0 : ⌊((k : ℝ) * dx) / dx⌋ = k := by
      rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
    simp only [uGrid, vGrid, TauCeti.PDE.fdGrid1D_zero, hk_fl1, hk_fl0, Int.cast_add, Int.cast_one]
    rw [div_eq_inv_mul, integral_Iic_sub_Iic hu₀_int hk_le]
  have hK0_sub1 : R₀ ≤ (⌈R₀ / dx⌉₊ : ℝ) * dx := by
    calc R₀ = (R₀ / dx) * dx := by field_simp [hdx.ne']
      _ ≤ (⌈R₀ / dx⌉₊ : ℝ) * dx := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hdx.le
  have hK0_ge : R₀ ≤ (K₀ : ℝ) * dx := by
    have h2 : (⌈R₀ / dx⌉₊ : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast Nat.le_succ _
    exact hK0_sub1.trans (mul_le_mul_of_nonneg_right h2 hdx.le)
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hugrid k]
    have hk_le : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx := by linarith
    have hnn : 0 ≤ ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y :=
      intervalIntegral.integral_nonneg hk_le fun y _ ↦ hu₀_nn y
    have hle : ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y ≤ M * dx := by
      calc ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y
          ≤ ∫ _ in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), M :=
            intervalIntegral.integral_mono_on hk_le hu₀_int.intervalIntegrable
              intervalIntegrable_const fun y _ ↦ hu₀_le y
        _ = M * dx := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    refine ⟨mul_nonneg (inv_nonneg.mpr hdx.le) hnn, ?_⟩
    calc dx⁻¹ * ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y
        ≤ dx⁻¹ * (M * dx) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hdx.le)
      _ = M := by field_simp [hdx.ne']
  · rw [hugrid k, intervalIntegral.integral_of_le (by linarith)]
    have hzero : ∫ y in Set.Ioc ((k : ℝ) * dx) (((k : ℝ) + 1) * dx), u₀ y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hu₀_supp y ?_
      rcases le_or_gt 0 k with hk0 | hk0
      · have hk_ge : (K₀ : ℤ) ≤ k := by rwa [abs_of_nonneg hk0] at hk
        have hy_ge : (K₀ : ℝ) * dx ≤ y := by
          calc (K₀ : ℝ) * dx ≤ (k : ℝ) * dx :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge) hdx.le
            _ ≤ y := hy.1.le
        exact hK0_ge.trans (hy_ge.trans (le_abs_self y))
      · have hk_neg : (K₀ : ℤ) ≤ -k := by rwa [abs_of_neg hk0] at hk
        have hk_le : k + 1 ≤ -(⌈R₀ / dx⌉₊ : ℤ) := by
          have hK0' : (K₀ : ℤ) = (⌈R₀ / dx⌉₊ : ℤ) + 1 := by simp [K₀]
          omega
        have hy_le : y ≤ -(⌈R₀ / dx⌉₊ : ℝ) * dx := by
          calc y ≤ ((k : ℝ) + 1) * dx := hy.2
            _ ≤ -(⌈R₀ / dx⌉₊ : ℝ) * dx := mul_le_mul_of_nonneg_right
                (by exact_mod_cast hk_le) hdx.le
        exact hK0_sub1.trans ((by linarith : (⌈R₀ / dx⌉₊ : ℝ) * dx ≤ -y).trans (neg_le_abs y))
    rw [hzero, mul_zero]
  · have hfl : ⌊((k : ℝ) * dx) / dx⌋ = k := by
      rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
    simp only [vGrid, TauCeti.PDE.fdGrid1D_zero, hfl, v₀]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hu₀_supp y ?_
    have hy_le : y ≤ -(K₀ : ℝ) * dx := hy.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) hdx.le)
    exact hK0_ge.trans ((by linarith : (K₀ : ℝ) * dx ≤ -y).trans (neg_le_abs y))
  · have hfl : ⌊((k : ℝ) * dx) / dx⌋ = k := by
      rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
    simp only [vGrid, TauCeti.PDE.fdGrid1D_zero, hfl, v₀]
    rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Iic ((k : ℝ) * dx)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_gt : (K₀ : ℝ) * dx ≤ y := by
        have hk' : (K₀ : ℝ) * dx ≤ (k : ℝ) * dx :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdx.le
        linarith [not_le.mp (show ¬ y ≤ (k : ℝ) * dx from hy)]
      exact (hu₀_supp y (hK0_ge.trans (hy_gt.trans (le_abs_self y)))).symm

lemma uGrid_prop_ind (modΨ : ℝ → ℝ) (hmod0 : modΨ 0 = 0)
    {L M dt dx : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 2 * L * dt ≤ dx ^ 2)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {v₀ : ℝ → ℝ} {M_tot : ℝ} {K₀ : ℕ}
    (hu0_bd : ∀ k : ℤ, 0 ≤ uGrid modΨ dt dx v₀ 0 k ∧ uGrid modΨ dt dx v₀ 0 k ≤ M)
    (hu0_supp : ∀ k : ℤ, (K₀ : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 0 k = 0)
    (hv0_lo : ∀ k : ℤ, k ≤ -(K₀ : ℤ) → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = 0)
    (hv0_hi : ∀ k : ℤ, (K₀ : ℤ) ≤ k → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = M_tot) (n : ℕ) :
    (∀ k : ℤ, 0 ≤ uGrid modΨ dt dx v₀ n k ∧ uGrid modΨ dt dx v₀ n k ≤ M) ∧
    (∀ k : ℤ, ((K₀ + n : ℕ) : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ n k = 0) ∧
    (∀ k : ℤ, k ≤ -((K₀ + n : ℕ) : ℤ) → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = 0) ∧
    (∀ k : ℤ, ((K₀ + n : ℕ) : ℤ) ≤ k → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = M_tot) := by
  have hlam : 0 ≤ dt / dx ^ 2 := div_nonneg hdt (sq_nonneg dx)
  have hcfl' : 2 * L * (dt / dx ^ 2) ≤ 1 := by
    rw [← div_le_one (sq_pos_of_pos hdx)] at hcfl
    simpa [mul_div_assoc] using hcfl
  have hstep0 : schemeStepU modΨ (dt / dx ^ 2) 0 0 0 = 0 := by simp [schemeStepU, hmod0]
  have hstepM : schemeStepU modΨ (dt / dx ^ 2) M M M = M := by simp only [schemeStepU]; ring
  induction n with
  | zero => exact ⟨hu0_bd, by simpa using hu0_supp, by simpa using hv0_lo, by simpa using hv0_hi⟩
  | succ n ih =>
      rcases ih with ⟨ih_bd, ih_supp, ih_lo, ih_hi⟩
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [uGrid_succ modΨ hdx v₀ n k]
        exact ⟨hstep0 ▸ schemeStepU_mono hlam hcfl' hmod
            (ih_bd (k - 1)).1 (ih_bd k).1 (ih_bd (k + 1)).1,
          (schemeStepU_mono hlam hcfl' hmod
            (ih_bd (k - 1)).2 (ih_bd k).2 (ih_bd (k + 1)).2).trans_eq hstepM⟩
      · rw [uGrid_succ modΨ hdx v₀ n k]
        have hkn : ((K₀ + n : ℕ) : ℤ) ≤ |k - 1| ∧ ((K₀ + n : ℕ) : ℤ) ≤ |k| ∧
            ((K₀ + n : ℕ) : ℤ) ≤ |k + 1| := by
          push_cast at hk ⊢
          rcases le_or_gt 0 k with hk0 | hk0
          · have h1 : (K₀ : ℤ) + n + 1 ≤ k := by rwa [abs_of_nonneg hk0] at hk
            refine ⟨?_, ?_, ?_⟩ <;> [rw [abs_of_nonneg (by omega)];
              rw [abs_of_nonneg hk0]; rw [abs_of_nonneg (by omega)]] <;> omega
          · have h1 : (K₀ : ℤ) + n + 1 ≤ -k := by rwa [abs_of_neg hk0] at hk
            refine ⟨?_, ?_, ?_⟩ <;> [rw [abs_of_neg (by omega)];
              rw [abs_of_neg hk0]; rw [abs_of_nonpos (by omega)]] <;> omega
        rw [ih_supp _ hkn.1, ih_supp _ hkn.2.1, ih_supp _ hkn.2.2, hstep0]
      · rw [vGrid_succ_int modΨ dt dx v₀ n k]
        have hk0 : k ≤ -((K₀ + n : ℕ) : ℤ) := by push_cast at hk ⊢; omega
        have hk1 : ((K₀ + n : ℕ) : ℤ) ≤ |k| := by
          push_cast at hk ⊢; rw [abs_of_nonpos (by omega)]; omega
        have hk2 : ((K₀ + n : ℕ) : ℤ) ≤ |k - 1| := by
          push_cast at hk ⊢; rw [abs_of_nonpos (by omega)]; omega
        rw [ih_lo k hk0, ih_supp k hk1, ih_supp (k - 1) hk2, sub_self, mul_zero, add_zero]
      · rw [vGrid_succ_int modΨ dt dx v₀ n k]
        have hk0 : ((K₀ + n : ℕ) : ℤ) ≤ k := by push_cast at hk ⊢; omega
        have hk1 : ((K₀ + n : ℕ) : ℤ) ≤ |k| := by
          push_cast at hk ⊢; rw [abs_of_nonneg (by omega)]; omega
        have hk2 : ((K₀ + n : ℕ) : ℤ) ≤ |k - 1| := by
          push_cast at hk ⊢; rw [abs_of_nonneg (by omega)]; omega
        rw [ih_hi k hk0, ih_supp k hk1, ih_supp (k - 1) hk2, sub_self, mul_zero, add_zero]

private lemma sum_Ico_sub_eq (F : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) = F b - F a := by
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.Ico a (a + m), (F (k + 1) - F k) = F (a + m) - F a := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have hs : Finset.Ico a (a + (m + 1 : ℕ)) = Finset.Ico a (a + (m : ℤ)) ∪ {a + (m : ℤ)} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [hs, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, ih, Nat.cast_add, Nat.cast_one]
        ring_nf
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  rw [show b = a + m by omega]; exact hsum m

private lemma sum_Icc_sub_eq_zero {F : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b + 1)
    (ha : F a = 0) (hb : F (b + 1) = 0) :
    ∑ k ∈ Finset.Icc a b, (F (k + 1) - F k) = 0 := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) from by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  rw [sum_Ico_sub_eq F hab, ha, hb, sub_zero]

lemma sum_Ico_uGrid_eq (modΨ : ℝ → ℝ) {dt dx : ℝ} (hdx : 0 < dx) (v₀ : ℝ → ℝ)
    (n : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    dx * ∑ j ∈ Finset.Ico k₁ k₂, uGrid modΨ dt dx v₀ n j =
      vGrid modΨ dt dx v₀ n ((k₂ : ℝ) * dx) - vGrid modΨ dt dx v₀ n ((k₁ : ℝ) * dx) := by
  have hterm : ∀ j : ℤ, dx * uGrid modΨ dt dx v₀ n j =
      vGrid modΨ dt dx v₀ n (((j + 1 : ℤ) : ℝ) * dx) -
        vGrid modΨ dt dx v₀ n ((j : ℝ) * dx) := fun j ↦ by
    simp only [uGrid, Int.cast_add, Int.cast_one]; field_simp [hdx.ne']
  rw [Finset.mul_sum]
  simp_rw [hterm]
  exact sum_Ico_sub_eq (fun j ↦ vGrid modΨ dt dx v₀ n ((j : ℝ) * dx)) hk

lemma abs_sum_stepU_diff_le {modΨ : ℝ → ℝ}
    {L lam : ℝ} (hlam : 0 ≤ lam) (hcfl : 2 * L * lam ≤ 1)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (f g : ℤ → ℝ) {B : ℕ} (hf_supp : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0)
    (hg_supp : ∀ k : ℤ, (B : ℤ) ≤ |k| → g k = 0) :
    ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
      |schemeStepU modΨ lam (f (k - 1)) (f k) (f (k + 1)) -
        schemeStepU modΨ lam (g (k - 1)) (g k) (g (k + 1))| ≤
      ∑ k ∈ Finset.Icc (-(B : ℤ)) B, |f k - g k| := by
  have hsum_step : ∀ (h : ℤ → ℝ), (∀ k : ℤ, (B : ℤ) ≤ |k| → h k = 0) →
      ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
        schemeStepU modΨ lam (h (k - 1)) (h k) (h (k + 1)) =
        ∑ k ∈ Finset.Icc (-(B : ℤ)) B, h k := fun h hh_supp ↦ by
    set F : ℤ → ℝ := fun k ↦ modΨ (h k) - modΨ (h (k - 1))
    have hsplit : ∀ k : ℤ, modΨ (h (k + 1)) - 2 * modΨ (h k) + modΨ (h (k - 1)) =
        F (k + 1) - F k := fun k ↦ by simp only [F, add_sub_cancel_right]; ring
    have htele : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
        (modΨ (h (k + 1)) - 2 * modΨ (h k) + modΨ (h (k - 1))) = 0 := by
      simp_rw [hsplit]
      refine sum_Icc_sub_eq_zero (by omega) ?_ ?_
      · dsimp only [F]
        rw [hh_supp _ (by rw [abs_of_neg (by omega)]; omega),
          hh_supp _ (by rw [abs_of_neg (by omega)]; omega), sub_self]
      · dsimp only [F]
        rw [hh_supp _ (by rw [abs_of_nonneg (by omega)]; omega),
          hh_supp _ (by rw [abs_of_nonneg (by omega)]; omega), sub_self]
    simp only [schemeStepU, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, htele, mul_zero, add_zero]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
        fun k _ hknot ↦ ?_).symm
    simp only [Finset.mem_Icc, not_and_or, not_le] at hknot
    refine hh_supp k ?_
    rcases hknot with h1 | h2
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hpos_part : ∀ (u v : ℤ → ℝ),
      (∀ k : ℤ, (B : ℤ) ≤ |k| → u k = 0) → (∀ k : ℤ, (B : ℤ) ≤ |k| → v k = 0) →
      ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
        max (schemeStepU modΨ lam (u (k - 1)) (u k) (u (k + 1)) -
          schemeStepU modΨ lam (v (k - 1)) (v k) (v (k + 1))) 0 ≤
        ∑ k ∈ Finset.Icc (-(B : ℤ)) B, max (u k - v k) 0 := fun u v hu_s hv_s ↦ by
    let uv : ℤ → ℝ := fun k ↦ max (u k) (v k)
    have huv_s : ∀ k : ℤ, (B : ℤ) ≤ |k| → uv k = 0 := fun k hk ↦ by
      simp [uv, hu_s k hk, hv_s k hk]
    have hle : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
        max (schemeStepU modΨ lam (u (k - 1)) (u k) (u (k + 1)) -
          schemeStepU modΨ lam (v (k - 1)) (v k) (v (k + 1))) 0 ≤
        ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
          (schemeStepU modΨ lam (uv (k - 1)) (uv k) (uv (k + 1)) -
            schemeStepU modΨ lam (v (k - 1)) (v k) (v (k + 1))) := by
      refine Finset.sum_le_sum fun k _ ↦ max_le ?_ ?_
      · have h1 := schemeStepU_mono hlam hcfl hmod
          (le_max_left (u (k - 1)) (v (k - 1))) (le_max_left (u k) (v k))
          (le_max_left (u (k + 1)) (v (k + 1)))
        linarith
      · have h2 := schemeStepU_mono hlam hcfl hmod
          (le_max_right (u (k - 1)) (v (k - 1))) (le_max_right (u k) (v k))
          (le_max_right (u (k + 1)) (v (k + 1)))
        linarith
    rw [Finset.sum_sub_distrib, hsum_step uv huv_s, hsum_step v hv_s, ← Finset.sum_sub_distrib]
      at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [uv]
    rcases le_total (u k) (v k) with h | h
    · simp [h]
    · simp [h]
  have h1 := hpos_part f g hf_supp hg_supp
  have h2 := hpos_part g f hg_supp hf_supp
  have habs_eq : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  simp_rw [habs_eq, Finset.sum_add_distrib]
  exact add_le_add h1 h2

theorem discrete_second_moment_bound (modΨ : ℝ → ℝ) (hmod0 : modΨ 0 = 0)
    {L M dt dx : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {v₀ : ℝ → ℝ} {M_tot : ℝ} {K₀ : ℕ}
    (hu_bd : ∀ n (k : ℤ), 0 ≤ uGrid modΨ dt dx v₀ n k ∧ uGrid modΨ dt dx v₀ n k ≤ M)
    (hu_supp : ∀ n (k : ℤ), ((K₀ + n : ℕ) : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ n k = 0)
    (hv_lo : ∀ n (k : ℤ), k ≤ -((K₀ + n : ℕ) : ℤ) → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = 0)
    (hv_hi : ∀ n (k : ℤ), ((K₀ + n : ℕ) : ℤ) ≤ k → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = M_tot)
    (n : ℕ) :
    dx * ∑ k ∈ Finset.Icc (-((K₀ + n : ℕ) : ℤ)) (K₀ + n : ℕ),
      ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k ≤
      dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k +
        2 * ((n : ℝ) * dt) * L * M_tot := by
  have hmass : ∀ m : ℕ, dx * ∑ k ∈ Finset.Icc (-((K₀ + m : ℕ) : ℤ)) (K₀ + m : ℕ),
      uGrid modΨ dt dx v₀ m k = M_tot := fun m ↦ by
    have hIcc : Finset.Icc (-((K₀ + m : ℕ) : ℤ)) (K₀ + m : ℕ) =
        Finset.Ico (-((K₀ + m : ℕ) : ℤ)) ((K₀ + m : ℕ) + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, sum_Ico_uGrid_eq modΨ hdx v₀ m (by omega), hv_lo m _ le_rfl,
      hv_hi m _ (by omega), sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
      set B : ℕ := K₀ + n
      have hsucc : ∑ k ∈ Finset.Icc (-((K₀ + (n + 1) : ℕ) : ℤ)) (K₀ + (n + 1) : ℕ),
          ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ (n + 1) k =
          ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
            ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k +
          dt * ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ), (k : ℝ) ^ 2 *
            (modΨ (uGrid modΨ dt dx v₀ n (k + 1)) - 2 * modΨ (uGrid modΨ dt dx v₀ n k) +
              modΨ (uGrid modΨ dt dx v₀ n (k - 1))) := by
        rw [show Finset.Icc (-((K₀ + (n + 1) : ℕ) : ℤ)) (K₀ + (n + 1) : ℕ) =
            Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ) by simp [B, Nat.add_assoc]]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [uGrid_succ modΨ hdx v₀ n k, schemeStepU]
        field_simp [hdx.ne']
      have hfold : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
          ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k =
          ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
          fun k _ hknot ↦ ?_).symm
        simp only [Finset.mem_Icc, not_and_or, not_le] at hknot
        have hk0 : uGrid modΨ dt dx v₀ n k = 0 := hu_supp n k (by
          rcases hknot with h1 | h2
          · rw [abs_of_neg (by omega)]; push_cast [B] at h1 ⊢; omega
          · rw [abs_of_nonneg (by omega)]; push_cast [B] at h2 ⊢; omega)
        rw [hk0, mul_zero]
      have htele2 : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ), (k : ℝ) ^ 2 *
          (modΨ (uGrid modΨ dt dx v₀ n (k + 1)) - 2 * modΨ (uGrid modΨ dt dx v₀ n k) +
            modΨ (uGrid modΨ dt dx v₀ n (k - 1))) =
          2 * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, modΨ (uGrid modΨ dt dx v₀ n k) := by
        let u := fun k : ℤ ↦ modΨ (uGrid modΨ dt dx v₀ n k)
        change ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ),
            (k : ℝ) ^ 2 * (u (k + 1) - 2 * u k + u (k - 1)) =
          2 * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k
        have hu0 : ∀ k : ℤ, (B : ℤ) ≤ |k| → u k = 0 := fun k hk ↦ by
          dsimp only [u]; rw [hu_supp n k hk, hmod0]
        let G : ℤ → ℝ := fun k ↦ ((k - 1 : ℤ) : ℝ) ^ 2 * (u k - u (k - 1))
        let H : ℤ → ℝ := fun k ↦ (2 * ((k - 1 : ℤ) : ℝ) + 1) * u (k - 1)
        have hsplit : ∀ k : ℤ, (k : ℝ) ^ 2 * (u (k + 1) - 2 * u k + u (k - 1)) =
            (G (k + 1) - G k) - ((H (k + 1) - H k) - 2 * u k) := fun k ↦ by
          dsimp only [G, H]; simp only [add_sub_cancel_right]; push_cast; ring
        have htG : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ), (G (k + 1) - G k) = 0 := by
          refine sum_Icc_sub_eq_zero (by omega) ?_ ?_
          · dsimp only [G]
            rw [hu0 _ (by rw [abs_of_neg (by omega)]; omega),
              hu0 _ (by rw [abs_of_neg (by omega)]; omega), sub_self, mul_zero]
          · dsimp only [G]
            rw [hu0 _ (by rw [abs_of_nonneg (by omega)]; omega),
              hu0 _ (by rw [abs_of_nonneg (by omega)]; omega), sub_self, mul_zero]
        have htH : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ), (H (k + 1) - H k) = 0 := by
          refine sum_Icc_sub_eq_zero (by omega) ?_ ?_
          · dsimp only [H]
            rw [hu0 _ (by rw [abs_of_neg (by omega)]; omega), mul_zero]
          · dsimp only [H]
            rw [hu0 _ (by rw [abs_of_nonneg (by omega)]; omega), mul_zero]
        have hsub_u : ∑ k ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) (B + 1 : ℕ), u k =
            ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k := by
          refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
            fun k _ hknot ↦ ?_).symm
          simp only [Finset.mem_Icc, not_and_or, not_le] at hknot
          refine hu0 k ?_
          rcases hknot with h1 | h2
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, htG, zero_sub, Finset.sum_sub_distrib, htH, zero_sub,
          ← Finset.mul_sum, hsub_u]
        ring
      have hpsi_le : dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, modΨ (uGrid modΨ dt dx v₀ n k) ≤
          L * M_tot := by
        have h1 : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, modΨ (uGrid modΨ dt dx v₀ n k) ≤
            ∑ k ∈ Finset.Icc (-(B : ℤ)) B, L * uGrid modΨ dt dx v₀ n k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hbd := (hmod 0 (uGrid modΨ dt dx v₀ n k) (hu_bd n k).1).2
          rwa [hmod0, sub_zero, sub_zero] at hbd
        calc dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, modΨ (uGrid modΨ dt dx v₀ n k)
            ≤ dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, L * uGrid modΨ dt dx v₀ n k :=
              mul_le_mul_of_nonneg_left h1 hdx.le
          _ = L * (dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ n k) := by
              rw [← Finset.mul_sum]; ring
          _ = L * M_tot := by rw [hmass n]
      calc dx * ∑ k ∈ Finset.Icc (-((K₀ + (n + 1) : ℕ) : ℤ)) (K₀ + (n + 1) : ℕ),
            ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ (n + 1) k
          = dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k +
              2 * dt * (dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
                modΨ (uGrid modΨ dt dx v₀ n k)) := by
            rw [hsucc, hfold, htele2, mul_add]; ring
        _ ≤ (dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀,
              ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k + 2 * ((n : ℝ) * dt) * L * M_tot) +
              2 * dt * (L * M_tot) := by gcongr
        _ = dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k +
              2 * (((n + 1 : ℕ) : ℝ) * dt) * L * M_tot := by push_cast; ring

private def schemeIter (modΨ : ℝ → ℝ) (lam : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, k => f k
  | n + 1, f, k => schemeStepU modΨ lam (schemeIter modΨ lam n f (k - 1))
      (schemeIter modΨ lam n f k) (schemeIter modΨ lam n f (k + 1))

private lemma uGrid_eq_schemeIter (modΨ : ℝ → ℝ) {dt dx : ℝ} (hdx : 0 < dx) (v₀ : ℝ → ℝ)
    (n : ℕ) (k : ℤ) :
    uGrid modΨ dt dx v₀ n k = schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 0) k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      rw [uGrid_succ modΨ hdx v₀ n k]
      dsimp only [schemeIter]
      rw [ih (k - 1), ih k, ih (k + 1)]

private lemma schemeIter_shift (modΨ : ℝ → ℝ) (lam : ℝ) (n : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    schemeIter modΨ lam n (fun j ↦ f (j + 1)) k = schemeIter modΨ lam n f (k + 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [schemeIter, ih, show k - 1 + 1 = k + 1 - 1 by ring]

private lemma schemeIter_supp {modΨ : ℝ → ℝ} (hmod0 : modΨ 0 = 0) (lam : ℝ) (n : ℕ)
    {f : ℤ → ℝ} {B : ℕ} (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) :
    ∀ k : ℤ, ((B + n : ℕ) : ℤ) ≤ |k| → schemeIter modΨ lam n f k = 0 := by
  induction n with
  | zero => simpa [schemeIter] using hf
  | succ n ih =>
      intro k hk
      have hk' : ∀ j : ℤ, |k| - 1 ≤ |j| → ((B + n : ℕ) : ℤ) ≤ |j| := fun j hj ↦ by
        push_cast at hk ⊢; omega
      have h1 : |k| - 1 ≤ |k - 1| := by
        have := abs_add_le (k - 1) 1; norm_num at this; linarith
      have h2 : |k| - 1 ≤ |k| := by omega
      have h3 : |k| - 1 ≤ |k + 1| := by
        have := abs_add_le (k + 1) (-1); norm_num at this; linarith
      simp [schemeIter, schemeStepU, ih _ (hk' _ h1), ih _ (hk' _ h2), ih _ (hk' _ h3), hmod0]

private lemma schemeIter_l1_contraction {modΨ : ℝ → ℝ} (hmod0 : modΨ 0 = 0)
    {L lam : ℝ} (hlam : 0 ≤ lam) (hcfl : 2 * L * lam ≤ 1)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {f g : ℤ → ℝ} {B : ℕ} (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0)
    (hg : ∀ k : ℤ, (B : ℤ) ≤ |k| → g k = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-((B + n : ℕ) : ℤ)) (B + n : ℕ),
      |schemeIter modΨ lam n f k - schemeIter modΨ lam n g k| ≤
      ∑ k ∈ Finset.Icc (-(B : ℤ)) B, |f k - g k| := by
  induction n with
  | zero => simp [schemeIter]
  | succ n ih =>
      have hstep := abs_sum_stepU_diff_le hlam hcfl hmod
        (schemeIter modΨ lam n f) (schemeIter modΨ lam n g)
        (schemeIter_supp hmod0 lam n hf) (schemeIter_supp hmod0 lam n hg)
      simpa [Nat.add_assoc, schemeIter] using hstep.trans ih

private lemma unif_c2_linear_error {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {D : ℝ}
    (hD : ∀ x : ℝ, |deriv (deriv f) x| ≤ D) (x h : ℝ) :
    |f (x + h) - f x - deriv f x * h| ≤ D * h ^ 2 := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  let g : ℝ → ℝ := fun s ↦ f (x + s * h) - f x - s * h * deriv f x
  have hg_der : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((deriv f (x + s * h) - deriv f x) * h) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (x + τ * h)) (deriv f (x + s * h) * h) s :=
      (hf.differentiable (by norm_num) _).hasDerivAt.comp s
        (by simpa using ((hasDerivAt_id' s).mul_const h).const_add x)
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * h * deriv f x) (h * deriv f x) s := by
      simpa [mul_assoc] using (hasDerivAt_id' s).mul_const (h * deriv f x)
    exact ((h1.sub_const (f x)).sub h2).congr_deriv (by ring)
  have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv f (x + s * h) - deriv f x) * h‖ ≤ D * h ^ 2 := fun s hs ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hf1.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hD y)
      (Set.mem_univ x) (Set.mem_univ (x + s * h))
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs.1] at hmvt
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv f (x + s * h) - deriv f x| * |h|
        ≤ (D * (s * |h|)) * |h| := mul_le_mul_of_nonneg_right hmvt (abs_nonneg h)
      _ = D * s * h ^ 2 := by rw [← sq_abs h]; ring
      _ ≤ D * 1 * h ^ 2 := by
          have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
          gcongr; exact hs.2
      _ = D * h ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_der s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g, Real.norm_eq_abs, mul_comm] using hmvt

private lemma compact_deriv_bounds_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {R₀ : ℝ}
    (hf_supp : ∀ x, R₀ ≤ |x| → f x = 0) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x, |deriv f x| ≤ C₁) ∧ (∀ x, |deriv (deriv f) x| ≤ C₂) := by
  have hc1 : Continuous (deriv f) := (hf.deriv' (n := 1)).continuous
  have hc2 : Continuous (deriv (deriv f)) := ((hf.deriv' (n := 1)).deriv' (n := 0)).continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := -R₀ - 1) (b := R₀ + 1)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -R₀ - 1) (b := R₀ + 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hzero_outside : ∀ x ∉ Set.Icc (-R₀ - 1) (R₀ + 1), f =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      exact hf_supp y (by linarith [Set.mem_Iio.mp hy, neg_le_abs y])
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hf_supp y (by linarith [Set.mem_Ioi.mp hy, le_abs_self y])
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ Set.Icc (-R₀ - 1) (R₀ + 1)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC₁ x hx) (le_max_left _ _)
    · rw [(hzero_outside x hx).deriv_eq]; simp
  · by_cases hx : x ∈ Set.Icc (-R₀ - 1) (R₀ + 1)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC₂ x hx) (le_max_left _ _)
    · have h1 : deriv f =ᶠ[𝓝 x] 0 := by
        have hmem : (Set.Icc (-R₀ - 1) (R₀ + 1))ᶜ ∈ 𝓝 x :=
          isClosed_Icc.isOpen_compl.mem_nhds hx
        filter_upwards [hmem] with y hy
        exact (hzero_outside y hy).deriv_eq.trans (by simp)
      rw [h1.deriv_eq]; simp

lemma integrable_of_bounded_supp {f : ℝ → ℝ} (hf : Continuous f) {R₀ : ℝ}
    (hf_supp : ∀ x, R₀ ≤ |x| → f x = 0) : Integrable f := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₀) (b := R₀))
      fun x hx ↦ ?_)
  by_contra h
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  exact hx (hf_supp x (by rcases h with h | h <;> linarith [neg_le_abs x, le_abs_self x]))

theorem uGrid_tv_and_time_bounds {modΨ u₀ : ℝ → ℝ} (hmod0 : modΨ 0 = 0)
    (hmod_cd : ContDiff ℝ 2 modΨ) {L M R₀ : ℝ} (hL : 0 ≤ L) (hR₀ : 0 < R₀)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) :
    ∃ C_TV C_t : ℝ, 0 ≤ C_TV ∧ 0 ≤ C_t ∧
      ∀ {dt dx : ℝ}, 0 < dx → dx ≤ 1 → 0 ≤ dt → 2 * L * dt ≤ dx ^ 2 →
        ∀ (n : ℕ),
        let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
        let K₀ : ℕ := ⌈R₀ / dx⌉₊ + 1
        (∑ k ∈ Finset.Icc (-((K₀ + 1 + n : ℕ) : ℤ)) (K₀ + 1 + n : ℕ),
          |uGrid modΨ dt dx v₀ n (k + 1) - uGrid modΨ dt dx v₀ n k| ≤ C_TV) ∧
        (dx * ∑ k ∈ Finset.Icc (-((K₀ + 1 + n : ℕ) : ℤ)) (K₀ + 1 + n : ℕ),
          |uGrid modΨ dt dx v₀ (n + 1) k - uGrid modΨ dt dx v₀ n k| ≤ C_t * dt) := by
  obtain ⟨C₁, C₂, hC₁0, _, hC₁, hC₂⟩ :=
    compact_deriv_bounds_c2 (hu₀_cd.of_le (by simp)) hu₀_supp
  obtain ⟨_, Cg, _, _, _, hCg⟩ := compact_deriv_bounds_c2
    (hmod_cd.comp (hu₀_cd.of_le (by simp))) (R₀ := R₀)
    (fun x hx ↦ by simp [hu₀_supp x hx, hmod0])
  refine ⟨C₁ * (2 * R₀ + 7), (4 * L * C₂ + 2 * Cg) * (2 * R₀ + 7),
    mul_nonneg hC₁0 (by linarith), mul_nonneg (by positivity) (by linarith),
    fun {dt dx} hdx hdx1 hdt hcfl n ↦ ?_⟩
  intro v₀ K₀
  have hu₀_c2 : ContDiff ℝ 2 u₀ := hu₀_cd.of_le (by simp)
  have hu₀_int : Integrable u₀ := integrable_of_bounded_supp hu₀_c2.continuous hu₀_supp
  have hlen : ((2 * (K₀ + 1) + 1 : ℕ) : ℝ) * dx ≤ 2 * R₀ + 7 := by
    have hceil : (⌈R₀ / dx⌉₊ : ℝ) < R₀ / dx + 1 := Nat.ceil_lt_add_one (div_nonneg hR₀.le hdx.le)
    have hK : (K₀ : ℝ) < R₀ / dx + 2 := by dsimp [K₀]; push_cast; linarith
    calc ((2 * (K₀ + 1) + 1 : ℕ) : ℝ) * dx
        = (2 * (K₀ : ℝ) + 3) * dx := by push_cast; ring
      _ ≤ (2 * (R₀ / dx + 2) + 3) * dx := by gcongr
      _ = 2 * R₀ + 7 * dx := by field_simp [hdx.ne']; ring
      _ ≤ 2 * R₀ + 7 := by linarith
  have hcard : (Finset.Icc (-((K₀ + 1 : ℕ) : ℤ)) (K₀ + 1 : ℕ)).card = 2 * (K₀ + 1) + 1 := by
    rw [Int.card_Icc]; omega
  have hu0_formula : ∀ k : ℤ, uGrid modΨ dt dx v₀ 0 k =
      dx⁻¹ * ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y := fun k ↦ by
    have hfl1 : ⌊(((k : ℝ) + 1) * dx) / dx⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ hdx.ne', ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have hfl0 : ⌊((k : ℝ) * dx) / dx⌋ = k := by
      rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
    simp only [uGrid, vGrid, TauCeti.PDE.fdGrid1D_zero, hfl1, hfl0, Int.cast_add, Int.cast_one, v₀]
    rw [div_eq_inv_mul, integral_Iic_sub_Iic hu₀_int (by linarith)]
  have hu0_supp : ∀ k : ℤ, (K₀ : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 0 k = 0 :=
    (uGrid_zero_bounds modΨ dt hdx hu₀_int hu₀_nn hu₀_le hu₀_supp).2.1
  have hu0_supp1 : ∀ k : ℤ, ((K₀ + 1 : ℕ) : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 0 k = 0 :=
    fun k hk ↦ hu0_supp k (by omega)
  have hu0_shift_supp : ∀ k : ℤ, ((K₀ + 1 : ℕ) : ℤ) ≤ |k| →
      uGrid modΨ dt dx v₀ 0 (k + 1) = 0 := fun k hk ↦ by
    refine hu0_supp (k + 1) ?_
    rcases le_or_gt 0 k with h | h
    · rw [abs_of_nonneg h] at hk; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg h] at hk; rw [abs_of_nonpos (by omega)]; push_cast at hk; omega
  have hu1_supp : ∀ k : ℤ, ((K₀ + 1 : ℕ) : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 1 k = 0 := by
    intro k hk; rw [uGrid_succ modΨ hdx v₀ 0 k, schemeStepU_def]
    have hkm : (K₀ : ℤ) ≤ |k - 1| := by
      rcases le_or_gt 0 k with h | h
      · rw [abs_of_nonneg h] at hk; rw [abs_of_nonneg (by omega)]; push_cast at hk; omega
      · rw [abs_of_neg h] at hk; rw [abs_of_neg (by omega)]; push_cast at hk; omega
    have hkp : (K₀ : ℤ) ≤ |k + 1| := by
      rcases le_or_gt 0 k with h | h
      · rw [abs_of_nonneg h] at hk; rw [abs_of_nonneg (by omega)]; push_cast at hk; omega
      · rw [abs_of_neg h] at hk; rw [abs_of_nonpos (by omega)]; push_cast at hk; omega
    rw [hu0_supp _ hkm, hu0_supp1 k hk, hu0_supp _ hkp, hmod0]; ring
  have hlam : 0 ≤ dt / dx ^ 2 := div_nonneg hdt (sq_nonneg dx)
  have hcfl' : 2 * L * (dt / dx ^ 2) ≤ 1 := by
    rw [← div_le_one (sq_pos_of_pos hdx)] at hcfl; simpa [mul_div_assoc] using hcfl
  refine ⟨?_, ?_⟩
  · have hstep := schemeIter_l1_contraction hmod0 hlam hcfl' hmod hu0_shift_supp hu0_supp1 n
    have hrew : ∀ k : ℤ, uGrid modΨ dt dx v₀ n (k + 1) - uGrid modΨ dt dx v₀ n k =
        schemeIter modΨ (dt / dx ^ 2) n (fun j ↦ uGrid modΨ dt dx v₀ 0 (j + 1)) k -
          schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 0) k := fun k ↦ by
      rw [uGrid_eq_schemeIter modΨ hdx, uGrid_eq_schemeIter modΨ hdx, schemeIter_shift]
    simp_rw [hrew]
    refine hstep.trans ?_
    have hcell : ∀ k : ℤ, |uGrid modΨ dt dx v₀ 0 (k + 1) - uGrid modΨ dt dx v₀ 0 k| ≤
        C₁ * dx := fun k ↦ by
      rw [hu0_formula (k + 1), hu0_formula k]
      have hshift_int : ∫ y in (((k + 1 : ℤ) : ℝ) * dx)..((((k + 1 : ℤ) : ℝ) + 1) * dx), u₀ y =
          ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ (y + dx) := by
        rw [intervalIntegral.integral_comp_add_right u₀ dx]
        congr 1 <;> push_cast <;> ring
      have hu0_shift_int : IntervalIntegrable (fun y ↦ u₀ (y + dx)) volume
          ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
        (hu₀_c2.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      rw [hshift_int, ← mul_sub, ← intervalIntegral.integral_sub
          hu0_shift_int hu₀_int.intervalIntegrable,
        abs_mul, abs_of_pos (inv_pos.mpr hdx)]
      have hint_le : |∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), (u₀ (y + dx) - u₀ y)| ≤
          ∫ _ in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), C₁ * dx := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith)
            (hu0_shift_int.sub hu₀_int.intervalIntegrable).abs
            intervalIntegrable_const fun y _ ↦ ?_)
        have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ ↦ (hu₀_c2.differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt)
          (fun z _ ↦ by simpa [Real.norm_eq_abs] using hC₁ z)
          (Set.mem_univ y) (Set.mem_univ (y + dx))
        simpa [Real.norm_eq_abs, abs_of_pos hdx] using hmvt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      calc dx⁻¹ * |∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), (u₀ (y + dx) - u₀ y)|
          ≤ dx⁻¹ * ((((k : ℝ) + 1) * dx - (k : ℝ) * dx) * (C₁ * dx)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdx.le)
        _ = C₁ * dx := by field_simp [hdx.ne']; ring
    calc ∑ k ∈ Finset.Icc (-((K₀ + 1 : ℕ) : ℤ)) (K₀ + 1 : ℕ),
          |uGrid modΨ dt dx v₀ 0 (k + 1) - uGrid modΨ dt dx v₀ 0 k|
        ≤ ∑ _ ∈ Finset.Icc (-((K₀ + 1 : ℕ) : ℤ)) (K₀ + 1 : ℕ), C₁ * dx :=
          Finset.sum_le_sum fun k _ ↦ hcell k
      _ = C₁ * (((2 * (K₀ + 1) + 1 : ℕ) : ℝ) * dx) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ C₁ * (2 * R₀ + 7) := by gcongr
  · have hstep := schemeIter_l1_contraction hmod0 hlam hcfl' hmod hu1_supp hu0_supp1 n
    have hrew : ∀ k : ℤ, uGrid modΨ dt dx v₀ (n + 1) k - uGrid modΨ dt dx v₀ n k =
        schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 1) k -
          schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 0) k := fun k ↦ by
      have hsucc : ∀ m k, uGrid modΨ dt dx v₀ (m + 1) k =
          schemeIter modΨ (dt / dx ^ 2) m (uGrid modΨ dt dx v₀ 1) k := fun m ↦ by
        induction m with
        | zero => intro k; rfl
        | succ m ih =>
            intro k
            rw [uGrid_succ modΨ hdx v₀ (m + 1) k, ih (k - 1), ih k, ih (k + 1)]
            rfl
      rw [hsucc n k, uGrid_eq_schemeIter modΨ hdx]
    simp_rw [hrew]
    have hmid_err : ∀ k : ℤ, |uGrid modΨ dt dx v₀ 0 k - u₀ (((k : ℝ) + 1 / 2) * dx)| ≤
        C₂ * dx ^ 2 := fun k ↦ by
      set xk := ((k : ℝ) + 1 / 2) * dx
      have hshift : ∫ y in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ y =
          ∫ s in (-dx / 2)..(dx / 2), u₀ (xk + s) := by
        rw [intervalIntegral.integral_comp_add_left u₀ xk]
        congr 1 <;> dsimp only [xk] <;> ring
      have hu0_xk_int : IntervalIntegrable (fun s ↦ u₀ (xk + s)) volume (-dx / 2) (dx / 2) :=
        (hu₀_c2.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
      have hlin_int : IntervalIntegrable (fun s : ℝ ↦ u₀ xk + deriv u₀ xk * s) volume
          (-dx / 2) (dx / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hlin : ∫ s in (-dx / 2)..(dx / 2), (u₀ xk + deriv u₀ xk * s) = u₀ xk * dx := by
        have hid : ∫ s in (-dx / 2)..(dx / 2), s = (dx / 2) ^ 2 / 2 - (-dx / 2) ^ 2 / 2 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
            (f' := fun s : ℝ ↦ s)
            (fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
            (continuous_id.intervalIntegrable _ _)
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hid]
        ring
      have herr_int : uGrid modΨ dt dx v₀ 0 k - u₀ xk =
          dx⁻¹ * ∫ s in (-dx / 2)..(dx / 2), (u₀ (xk + s) - (u₀ xk + deriv u₀ xk * s)) := by
        rw [hu0_formula k, hshift]
        have h1 : dx⁻¹ * (u₀ xk * dx) = u₀ xk := by field_simp [hdx.ne']
        conv_rhs => rw [intervalIntegral.integral_sub hu0_xk_int hlin_int, hlin, mul_sub, h1]
      rw [herr_int, abs_mul, abs_of_pos (inv_pos.mpr hdx)]
      have hle : |∫ s in (-dx / 2)..(dx / 2), (u₀ (xk + s) - (u₀ xk + deriv u₀ xk * s))| ≤
          ∫ _ in (-dx / 2)..(dx / 2), C₂ * dx ^ 2 := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith)
            (hu0_xk_int.sub hlin_int).abs intervalIntegrable_const fun s hs ↦ ?_)
        have hs' : s ^ 2 ≤ dx ^ 2 := by
          have habs : |s| ≤ dx := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hsq : |s| ^ 2 ≤ dx ^ 2 := pow_le_pow_left₀ (abs_nonneg s) habs 2
          rwa [sq_abs] at hsq
        calc |u₀ (xk + s) - (u₀ xk + deriv u₀ xk * s)|
            = |u₀ (xk + s) - u₀ xk - deriv u₀ xk * s| := by ring_nf
          _ ≤ C₂ * s ^ 2 := unif_c2_linear_error hu₀_c2 hC₂ xk s
          _ ≤ C₂ * dx ^ 2 := by gcongr
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      calc dx⁻¹ * |∫ s in (-dx / 2)..(dx / 2), (u₀ (xk + s) - (u₀ xk + deriv u₀ xk * s))|
          ≤ dx⁻¹ * ((dx / 2 - -dx / 2) * (C₂ * dx ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hdx.le)
        _ = C₂ * dx ^ 2 := by field_simp [hdx.ne']; ring
    have hmod_lip : ∀ a b : ℝ, |modΨ a - modΨ b| ≤ L * |a - b| := fun a b ↦ by
      rcases le_total a b with hab | hab
      · rw [abs_sub_comm (modΨ a), abs_sub_comm a b,
          abs_of_nonneg (hmod a b hab).1, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact (hmod a b hab).2
      · rw [abs_of_nonneg (hmod b a hab).1, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact (hmod b a hab).2
    have hg_cd : ContDiff ℝ 2 (fun y ↦ modΨ (u₀ y)) := hmod_cd.comp hu₀_c2
    have hu1_cell : ∀ k : ℤ,
        |uGrid modΨ dt dx v₀ 1 k - uGrid modΨ dt dx v₀ 0 k| ≤
          (4 * L * C₂ + 2 * Cg) * dt := fun k ↦ by
      rw [uGrid_succ modΨ hdx v₀ 0 k, schemeStepU]
      set xk := ((k : ℝ) + 1 / 2) * dx
      have hxp : (((k + 1 : ℤ) : ℝ) + 1 / 2) * dx = xk + dx := by push_cast [xk]; ring
      have hxm : (((k - 1 : ℤ) : ℝ) + 1 / 2) * dx = xk + (-dx) := by push_cast [xk]; ring
      have he1 : |modΨ (uGrid modΨ dt dx v₀ 0 (k + 1)) - modΨ (u₀ (xk + dx))| ≤
          L * C₂ * dx ^ 2 := by
        rw [← hxp]
        exact (hmod_lip _ _).trans (mul_le_mul_of_nonneg_left (hmid_err (k + 1)) hL |>.trans_eq
          (by ring))
      have he0 : |modΨ (uGrid modΨ dt dx v₀ 0 k) - modΨ (u₀ xk)| ≤ L * C₂ * dx ^ 2 :=
        (hmod_lip _ _).trans (mul_le_mul_of_nonneg_left (hmid_err k) hL |>.trans_eq (by ring))
      have he_1 : |modΨ (uGrid modΨ dt dx v₀ 0 (k - 1)) - modΨ (u₀ (xk + (-dx)))| ≤
          L * C₂ * dx ^ 2 := by
        rw [← hxm]
        exact (hmod_lip _ _).trans (mul_le_mul_of_nonneg_left (hmid_err (k - 1)) hL |>.trans_eq
          (by ring))
      have hg_p := unif_c2_linear_error hg_cd hCg xk dx
      have hg_m := unif_c2_linear_error hg_cd hCg xk (-dx)
      have hdiff_g : |modΨ (u₀ (xk + dx)) - 2 * modΨ (u₀ xk) + modΨ (u₀ (xk + (-dx)))| ≤
          2 * Cg * dx ^ 2 := by
        have hsum : modΨ (u₀ (xk + dx)) - 2 * modΨ (u₀ xk) + modΨ (u₀ (xk + (-dx))) =
            (modΨ (u₀ (xk + dx)) - modΨ (u₀ xk) - deriv (fun y ↦ modΨ (u₀ y)) xk * dx) +
            (modΨ (u₀ (xk + (-dx))) - modΨ (u₀ xk) -
              deriv (fun y ↦ modΨ (u₀ y)) xk * (-dx)) := by ring
        rw [hsum]
        exact (abs_add_le _ _).trans ((add_le_add hg_p hg_m).trans_eq (by ring))
      have htot : |modΨ (uGrid modΨ dt dx v₀ 0 (k + 1)) - 2 * modΨ (uGrid modΨ dt dx v₀ 0 k) +
            modΨ (uGrid modΨ dt dx v₀ 0 (k - 1))| ≤ (4 * L * C₂ + 2 * Cg) * dx ^ 2 := by
        set a := modΨ (uGrid modΨ dt dx v₀ 0 (k + 1)) - modΨ (u₀ (xk + dx))
        set b := -2 * (modΨ (uGrid modΨ dt dx v₀ 0 k) - modΨ (u₀ xk))
        set c := modΨ (uGrid modΨ dt dx v₀ 0 (k - 1)) - modΨ (u₀ (xk + (-dx)))
        set d := modΨ (u₀ (xk + dx)) - 2 * modΨ (u₀ xk) + modΨ (u₀ (xk + (-dx)))
        have hsplit : modΨ (uGrid modΨ dt dx v₀ 0 (k + 1)) - 2 * modΨ (uGrid modΨ dt dx v₀ 0 k) +
            modΨ (uGrid modΨ dt dx v₀ 0 (k - 1)) = a + b + c + d := by dsimp [a, b, c, d]; ring
        have h2 : |b| ≤ 2 * (L * C₂ * dx ^ 2) := by
          dsimp only [b]; rw [abs_mul, abs_neg, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left he0 two_pos.le
        have htri : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
          (abs_add_le _ d).trans (add_le_add ((abs_add_le _ c).trans
            (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
        rw [hsplit]
        linarith [htri, he1, h2, he_1, hdiff_g]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hlam]
      calc (dt / dx ^ 2) * |modΨ (uGrid modΨ dt dx v₀ 0 (k + 1)) -
              2 * modΨ (uGrid modΨ dt dx v₀ 0 k) + modΨ (uGrid modΨ dt dx v₀ 0 (k - 1))|
          ≤ (dt / dx ^ 2) * ((4 * L * C₂ + 2 * Cg) * dx ^ 2) :=
            mul_le_mul_of_nonneg_left htot hlam
        _ = (4 * L * C₂ + 2 * Cg) * dt := by field_simp [hdx.ne']
    calc dx * ∑ k ∈ Finset.Icc (-((K₀ + 1 + n : ℕ) : ℤ)) (K₀ + 1 + n : ℕ),
          |schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 1) k -
            schemeIter modΨ (dt / dx ^ 2) n (uGrid modΨ dt dx v₀ 0) k|
        ≤ dx * ∑ k ∈ Finset.Icc (-((K₀ + 1 : ℕ) : ℤ)) (K₀ + 1 : ℕ),
            |uGrid modΨ dt dx v₀ 1 k - uGrid modΨ dt dx v₀ 0 k| :=
          mul_le_mul_of_nonneg_left hstep hdx.le
      _ ≤ dx * ∑ _ ∈ Finset.Icc (-((K₀ + 1 : ℕ) : ℤ)) (K₀ + 1 : ℕ),
            ((4 * L * C₂ + 2 * Cg) * dt) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hu1_cell k) hdx.le
      _ = (4 * L * C₂ + 2 * Cg) * (((2 * (K₀ + 1) + 1 : ℕ) : ℝ) * dx) * dt := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ (4 * L * C₂ + 2 * Cg) * (2 * R₀ + 7) * dt := by gcongr

theorem vGrid_bounds_and_equicont (modΨ : ℝ → ℝ) (hmod0 : modΨ 0 = 0)
    {L M dt dx C_t : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt) (hcfl : 2 * L * dt ≤ dx ^ 2)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    {v₀ : ℝ → ℝ} {M_tot : ℝ} {K₀ : ℕ}
    (hu0_bd : ∀ k : ℤ, 0 ≤ uGrid modΨ dt dx v₀ 0 k ∧ uGrid modΨ dt dx v₀ 0 k ≤ M)
    (hu0_supp : ∀ k : ℤ, (K₀ : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ 0 k = 0)
    (hv0_lo : ∀ k : ℤ, k ≤ -(K₀ : ℤ) → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = 0)
    (hv0_hi : ∀ k : ℤ, (K₀ : ℤ) ≤ k → vGrid modΨ dt dx v₀ 0 ((k : ℝ) * dx) = M_tot)
    (htdiff : ∀ n : ℕ, dx * ∑ k ∈ Finset.Icc (-((K₀ + 1 + n : ℕ) : ℤ)) (K₀ + 1 + n : ℕ),
      |uGrid modΨ dt dx v₀ (n + 1) k - uGrid modΨ dt dx v₀ n k| ≤ C_t * dt)
    (hCt : 0 ≤ C_t) :
    (∀ n x, 0 ≤ vGrid modΨ dt dx v₀ n x ∧ vGrid modΨ dt dx v₀ n x ≤ M_tot) ∧
    (∀ n {x y : ℝ}, x ≤ y →
      0 ≤ vGrid modΨ dt dx v₀ n y - vGrid modΨ dt dx v₀ n x ∧
        vGrid modΨ dt dx v₀ n y - vGrid modΨ dt dx v₀ n x ≤ M * (y - x + dx)) ∧
    (∀ n₁ n₂ x, |vGrid modΨ dt dx v₀ n₁ x - vGrid modΨ dt dx v₀ n₂ x| ≤
      C_t * |(n₁ : ℝ) - n₂| * dt) := by
  have hind := uGrid_prop_ind modΨ hmod0 hdx hdt hcfl hmod hu0_bd hu0_supp hv0_lo hv0_hi
  refine ⟨fun n x ↦ ?_, fun n x y hxy ↦ ?_, fun n₁ n₂ x ↦ ?_⟩
  · rw [vGrid_floor modΨ hdx]
    set k := ⌊x / dx⌋
    set B : ℤ := ((K₀ + n : ℕ) : ℤ) + |k|
    have hk0 : 0 ≤ |k| := abs_nonneg k
    have hk_lo : -|k| ≤ k := neg_abs_le k
    have hk_hi : k ≤ |k| := le_abs_self k
    have hlo : vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) - 0 =
        dx * ∑ j ∈ Finset.Ico (-B) k, uGrid modΨ dt dx v₀ n j := by
      rw [← (hind n).2.2.1 (-B) (by dsimp [B]; omega),
        sum_Ico_uGrid_eq modΨ hdx v₀ n (by dsimp [B]; omega)]
    have hhi : M_tot - vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) =
        dx * ∑ j ∈ Finset.Ico k B, uGrid modΨ dt dx v₀ n j := by
      rw [← (hind n).2.2.2 B (by dsimp [B]; omega),
        sum_Ico_uGrid_eq modΨ hdx v₀ n (by dsimp [B]; omega)]
    have hnn1 : 0 ≤ dx * ∑ j ∈ Finset.Ico (-B) k, uGrid modΨ dt dx v₀ n j :=
      mul_nonneg hdx.le (Finset.sum_nonneg fun j _ ↦ ((hind n).1 j).1)
    have hnn2 : 0 ≤ dx * ∑ j ∈ Finset.Ico k B, uGrid modΨ dt dx v₀ n j :=
      mul_nonneg hdx.le (Finset.sum_nonneg fun j _ ↦ ((hind n).1 j).1)
    exact ⟨by linarith, by linarith⟩
  · rw [vGrid_floor modΨ hdx v₀ n x, vGrid_floor modΨ hdx v₀ n y]
    set k₁ := ⌊x / dx⌋
    set k₂ := ⌊y / dx⌋
    have hk : k₁ ≤ k₂ := Int.floor_mono (div_le_div_of_nonneg_right hxy hdx.le)
    rw [← sum_Ico_uGrid_eq modΨ hdx v₀ n hk]
    refine ⟨mul_nonneg hdx.le (Finset.sum_nonneg fun j _ ↦ ((hind n).1 j).1), ?_⟩
    have hsum_le : ∑ j ∈ Finset.Ico k₁ k₂, uGrid modΨ dt dx v₀ n j ≤
        ∑ _ ∈ Finset.Ico k₁ k₂, M := Finset.sum_le_sum fun j _ ↦ ((hind n).1 j).2
    have hcard : ((Finset.Ico k₁ k₂).card : ℝ) = (k₂ : ℝ) - k₁ := by
      rw [Int.card_Ico]
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hk)
    have hM0 : 0 ≤ M := ((hind n).1 0).1.trans ((hind n).1 0).2
    have hdx_len : ((k₂ : ℝ) - k₁) * dx ≤ y - x + dx := by
      have hk2 : (k₂ : ℝ) * dx ≤ y := (le_div_iff₀ hdx).mp (Int.floor_le (y / dx))
      have hk1 : x < ((k₁ : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
      linarith
    calc dx * ∑ j ∈ Finset.Ico k₁ k₂, uGrid modΨ dt dx v₀ n j
        ≤ dx * ∑ _ ∈ Finset.Ico k₁ k₂, M := mul_le_mul_of_nonneg_left hsum_le hdx.le
      _ = M * (((k₂ : ℝ) - k₁) * dx) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ M * (y - x + dx) := mul_le_mul_of_nonneg_left hdx_len hM0
  · have hstep : ∀ m : ℕ, |vGrid modΨ dt dx v₀ (m + 1) x - vGrid modΨ dt dx v₀ m x| ≤
        C_t * dt := fun m ↦ by
      rw [vGrid_floor modΨ hdx v₀ (m + 1) x, vGrid_floor modΨ hdx v₀ m x]
      set k := ⌊x / dx⌋
      set A : ℤ := -((K₀ + 1 + m : ℕ) : ℤ)
      set B : ℤ := ((K₀ + 1 + m : ℕ) : ℤ)
      rcases lt_or_ge k A with hkA | hkA
      · have h0a : vGrid modΨ dt dx v₀ (m + 1) ((k : ℝ) * dx) = 0 :=
          (hind (m + 1)).2.2.1 k (by push_cast [A] at hkA ⊢; omega)
        have h0b : vGrid modΨ dt dx v₀ m ((k : ℝ) * dx) = 0 :=
          (hind m).2.2.1 k (by push_cast [A] at hkA ⊢; omega)
        rw [h0a, h0b, sub_self, abs_zero]; exact mul_nonneg hCt hdt
      · rcases lt_or_ge B k with hkB | hkB
        · have h1a : vGrid modΨ dt dx v₀ (m + 1) ((k : ℝ) * dx) = M_tot :=
            (hind (m + 1)).2.2.2 k (by push_cast [B] at hkB ⊢; omega)
          have h1b : vGrid modΨ dt dx v₀ m ((k : ℝ) * dx) = M_tot :=
            (hind m).2.2.2 k (by push_cast [B] at hkB ⊢; omega)
          rw [h1a, h1b, sub_self, abs_zero]; exact mul_nonneg hCt hdt
        · have hA1 : vGrid modΨ dt dx v₀ (m + 1) ((A : ℝ) * dx) = 0 :=
            (hind (m + 1)).2.2.1 A (by push_cast [A]; omega)
          have hA0 : vGrid modΨ dt dx v₀ m ((A : ℝ) * dx) = 0 :=
            (hind m).2.2.1 A (by push_cast [A]; omega)
          have hdiff_eq : vGrid modΨ dt dx v₀ (m + 1) ((k : ℝ) * dx) -
                vGrid modΨ dt dx v₀ m ((k : ℝ) * dx) =
              dx * ∑ j ∈ Finset.Ico A k,
                (uGrid modΨ dt dx v₀ (m + 1) j - uGrid modΨ dt dx v₀ m j) := by
            have he1 := sum_Ico_uGrid_eq modΨ (dt := dt) hdx v₀ (m + 1) hkA
            have he0 := sum_Ico_uGrid_eq modΨ (dt := dt) hdx v₀ m hkA
            rw [hA1, sub_zero] at he1; rw [hA0, sub_zero] at he0
            rw [← he1, ← he0, Finset.sum_sub_distrib, mul_sub]
          rw [hdiff_eq, abs_mul, abs_of_pos hdx]
          have hsub_fin : Finset.Ico A k ⊆ Finset.Icc A B := fun j hj ↦ by
            simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
          calc dx * |∑ j ∈ Finset.Ico A k,
                  (uGrid modΨ dt dx v₀ (m + 1) j - uGrid modΨ dt dx v₀ m j)|
              ≤ dx * ∑ j ∈ Finset.Ico A k,
                  |uGrid modΨ dt dx v₀ (m + 1) j - uGrid modΨ dt dx v₀ m j| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hdx.le
            _ ≤ dx * ∑ j ∈ Finset.Icc A B,
                  |uGrid modΨ dt dx v₀ (m + 1) j - uGrid modΨ dt dx v₀ m j| :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
                  (fun _ _ _ ↦ abs_nonneg _)) hdx.le
            _ ≤ C_t * dt := htdiff m
    have hdiff_nat : ∀ a b : ℕ, a ≤ b →
        |vGrid modΨ dt dx v₀ b x - vGrid modΨ dt dx v₀ a x| ≤
          C_t * ((b : ℝ) - a) * dt := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
          have htri : |vGrid modΨ dt dx v₀ (a + (d + 1)) x - vGrid modΨ dt dx v₀ a x| ≤
              |vGrid modΨ dt dx v₀ (a + d + 1) x - vGrid modΨ dt dx v₀ (a + d) x| +
              |vGrid modΨ dt dx v₀ (a + d) x - vGrid modΨ dt dx v₀ a x| := by
            rw [← Nat.add_assoc]; exact abs_sub_le _ _ _
          have ih' := ih (Nat.le_add_right a d)
          have hs' := hstep (a + d)
          push_cast at htri ih' ⊢
          nlinarith
    rcases le_total n₁ n₂ with h | h
    · have hn : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h
      rw [abs_sub_comm (n₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hn), abs_sub_comm]
      exact hdiff_nat n₁ n₂ h
    · have hn : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr hn)]
      exact hdiff_nat n₂ n₁ h

/-- Positive witness for `schemeStepU`: constant states are fixed points of `schemeStepU`. -/
theorem schemeStepU_const_witness (modΨ : ℝ → ℝ) (lam c : ℝ) :
    schemeStepU modΨ lam c c c = c := by
  simp only [schemeStepU]; ring

/-- Negative witness showing the CFL condition `2 * L * lam ≤ 1` cannot be dropped for
`schemeStepU_mono`: for `modΨ r = r`, `lam = 1`, `2 * 1 * 1 > 1`, monotonicity fails. -/
theorem not_schemeStepU_mono_of_cfl_violated :
    ¬ (∀ a b c a' b' c' : ℝ, a ≤ a' → b ≤ b' → c ≤ c' →
      schemeStepU id 1 a b c ≤ schemeStepU id 1 a' b' c') := by
  intro h
  have := h 0 0 0 0 1 0 le_rfl zero_le_one le_rfl
  norm_num [schemeStepU] at this

end FiniteDifferenceScheme

end PorousMedium
