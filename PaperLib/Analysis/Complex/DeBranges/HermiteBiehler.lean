module

public import PaperLib.Analysis.Complex.DeBranges.ExponentialType
public import PaperLib.Analysis.Complex.DeBranges.Hardy

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Hermite--Biehler Functions and De Branges Phase Functions

This module develops Hermite--Biehler entire functions and their associated phase functions:

1. **Hermite--Biehler Functions (`PaperLib.Complex.IsHermiteBiehler`, `PaperLib.Complex.deBrangesA`,
   `PaperLib.Complex.deBrangesB`)**:
   entire functions satisfying `‖E (star z)‖ < ‖E z‖` on `openUpperHalfPlane`, their real entire
   decompositions `E = A - i B`, reality on `ℝ`, unimodular rotation invariance, reality of zeros of
   `A` and `B`, positivity of `Im (B / A)` on `openUpperHalfPlane`, and the Schwarz--Pick growth
   bound `‖B z / A z‖ ≤ C (1 + ‖z‖²) / z.im`.
2. **De Branges Phase Functions (`PaperLib.Complex.IsDeBrangesPhase`)**:
   existence of `C¹` real phase functions `φ` with `(E x * exp (i φ x)).im = 0` whenever
   `∀ x : ℝ, E x ≠ 0`, exact positive derivative formula
   `deriv φ x = ((A x * deriv B x - deriv A x * B x) / ‖E x‖²).re > 0`, and consecutive-zero
   spacing `φ t - φ s = π` between consecutive real zeros of `A`.

## Main declarations

* `PaperLib.Complex.IsHermiteBiehler`, `PaperLib.Complex.deBrangesA`, `PaperLib.Complex.deBrangesB`,
  `PaperLib.Complex.IsHermiteBiehler.mul_cexp_I_mul`,
  `PaperLib.Complex.IsHermiteBiehler.im_eq_zero_of_deBrangesA_eq_zero`,
  `PaperLib.Complex.IsHermiteBiehler.im_deBrangesB_div_deBrangesA_pos`,
  `PaperLib.Complex.IsHermiteBiehler.norm_deBrangesB_div_deBrangesA_le`: Hermite--Biehler theory and
  Schwarz--Pick bound.
* `PaperLib.Complex.IsDeBrangesPhase`, `PaperLib.Complex.exists_isDeBrangesPhase`,
  `PaperLib.Complex.IsDeBrangesPhase.deriv_eq`, `PaperLib.Complex.IsDeBrangesPhase.deriv_pos`,
  `PaperLib.Complex.IsDeBrangesPhase.sub_eq_pi_of_consecutive_zeros`: phase function existence,
  strict monotonicity, and consecutive-zero spacing.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

open Complex

namespace PaperLib.Complex

/-! ### Hermite--Biehler functions and Pick ratio bounds -/

section HermiteBiehler

/-- A *Hermite--Biehler function* is an entire function `E : ℂ → ℂ` satisfying
`‖E (starRingEnd ℂ z)‖ < ‖E z‖` for all `z` in the open upper half-plane. -/
def IsHermiteBiehler (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖E (starRingEnd ℂ z)‖ < ‖E z‖

/-- Definitional unfolding of `PaperLib.Complex.IsHermiteBiehler`. -/
theorem isHermiteBiehler_def (E : ℂ → ℂ) :
    IsHermiteBiehler E ↔
      Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖E (starRingEnd ℂ z)‖ < ‖E z‖ := Iff.rfl

/-- Every Hermite--Biehler function is entire. -/
theorem IsHermiteBiehler.differentiable {E : ℂ → ℂ} (hE : IsHermiteBiehler E) :
    Differentiable ℂ E := hE.1

/-- The Hermite--Biehler inequality `‖E (star z)‖ < ‖E z‖` for `0 < z.im`. -/
theorem IsHermiteBiehler.norm_conj_lt {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : 0 < z.im) : ‖E (starRingEnd ℂ z)‖ < ‖E z‖ := hE.2 z hz

/-- On `openUpperHalfPlane`, `‖conjMirror E z‖ < ‖E z‖`. -/
theorem IsHermiteBiehler.norm_conjMirror_lt {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z ∈ openUpperHalfPlane) : ‖conjMirror E z‖ < ‖E z‖ := by
  simpa only [conjMirror_apply, RingHomIsometric.norm_map] using
    hE.2 z (mem_openUpperHalfPlane_iff.mp hz)

/-- Every Hermite--Biehler function has no zeros in `openUpperHalfPlane`. -/
theorem IsHermiteBiehler.ne_zero_of_mem_openUpperHalfPlane {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z ∈ openUpperHalfPlane) : E z ≠ 0 := fun h0 ↦
  (norm_nonneg _).not_gt (by simpa [h0] using hE.2 z (mem_openUpperHalfPlane_iff.mp hz))

/-- If a Hermite--Biehler function has no real zeros, it has no zeros in `{z | 0 ≤ z.im}`. -/
theorem IsHermiteBiehler.ne_zero_of_im_nonneg {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) : E z ≠ 0 := by
  rcases hz.eq_or_lt with h0 | hpos
  · rw [show z = (z.re : ℂ) from Complex.ext rfl h0.symm]; exact hE0 z.re
  · exact hE.ne_zero_of_mem_openUpperHalfPlane (mem_openUpperHalfPlane_iff.mpr hpos)

/-- On `{z | 0 ≤ z.im}`, `‖conjMirror E z / E z‖ ≤ 1` for any Hermite--Biehler function without
real zeros. -/
theorem IsHermiteBiehler.norm_conjMirror_div_le_one {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) : ‖conjMirror E z / E z‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (hE.ne_zero_of_im_nonneg hE0 hz))]
  rcases hz.eq_or_lt with h0 | hpos
  · simp only [conjMirror_apply, Complex.conj_eq_iff_im.mpr h0.symm,
      RingHomIsometric.norm_map, le_refl]
  · exact (hE.norm_conjMirror_lt (mem_openUpperHalfPlane_iff.mpr hpos)).le

/-- Unimodular rotation invariance: multiplying a Hermite--Biehler function by `exp (I * α)` for
`α : ℝ` preserves `IsHermiteBiehler`. -/
theorem IsHermiteBiehler.mul_cexp_I_mul {E : ℂ → ℂ} (hE : IsHermiteBiehler E) (α : ℝ) :
    IsHermiteBiehler (fun z : ℂ ↦ Complex.exp (I * (α : ℂ)) * E z) := by
  refine ⟨differentiable_const _ |>.mul hE.1, fun z hz ↦ ?_⟩
  have h1 : ‖Complex.exp (I * (α : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa only [norm_mul, h1, one_mul] using hE.2 z hz

/-- The real entire cosine-like part `deBrangesA E z = (E z + conjMirror E z) / 2`. -/
def deBrangesA (E : ℂ → ℂ) (z : ℂ) : ℂ := (E z + conjMirror E z) / 2

/-- The real entire sine-like part `deBrangesB E z = I * (E z - conjMirror E z) / 2`. -/
def deBrangesB (E : ℂ → ℂ) (z : ℂ) : ℂ := I * (E z - conjMirror E z) / 2

/-- Definitional unfolding of `PaperLib.Complex.deBrangesA`. -/
theorem deBrangesA_def (E : ℂ → ℂ) : deBrangesA E = fun z ↦ (E z + conjMirror E z) / 2 := by
  ext z; rw [deBrangesA]

/-- Pointwise evaluation formula for `PaperLib.Complex.deBrangesA`. -/
@[simp, grind =]
theorem deBrangesA_apply (E : ℂ → ℂ) (z : ℂ) : deBrangesA E z = (E z + conjMirror E z) / 2 := by
  rw [deBrangesA]

/-- Definitional unfolding of `PaperLib.Complex.deBrangesB`. -/
theorem deBrangesB_def (E : ℂ → ℂ) :
    deBrangesB E = fun z ↦ I * (E z - conjMirror E z) / 2 := by ext z; rw [deBrangesB]

/-- Pointwise evaluation formula for `PaperLib.Complex.deBrangesB`. -/
@[simp, grind =]
theorem deBrangesB_apply (E : ℂ → ℂ) (z : ℂ) :
    deBrangesB E z = I * (E z - conjMirror E z) / 2 := by rw [deBrangesB]

/-- Reconstruction identity `deBrangesA E z - I * deBrangesB E z = E z`. -/
theorem deBrangesA_sub_I_mul_deBrangesB (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA E z - I * deBrangesB E z = E z := by
  simp only [deBrangesA_apply, deBrangesB_apply]; ring_nf; rw [I_sq]; ring

/-- Conjugate-mirror reconstruction identity
`deBrangesA E z + I * deBrangesB E z = conjMirror E z`. -/
theorem deBrangesA_add_I_mul_deBrangesB (E : ℂ → ℂ) (z : ℂ) :
    deBrangesA E z + I * deBrangesB E z = conjMirror E z := by
  simp only [deBrangesA_apply, deBrangesB_apply]; ring_nf; rw [I_sq]; ring

/-- Entireness of `deBrangesA E` for entire `E`. -/
theorem differentiable_deBrangesA {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Differentiable ℂ (deBrangesA E) := by
  rw [deBrangesA_def]; exact (hE.add (differentiable_conjMirror hE)).div_const 2

/-- Entireness of `deBrangesB E` for entire `E`. -/
theorem differentiable_deBrangesB {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Differentiable ℂ (deBrangesB E) := by
  rw [deBrangesB_def]; exact ((hE.sub (differentiable_conjMirror hE)).const_mul I).div_const 2

/-- `deBrangesA E` is self-conjugate-mirror. -/
@[simp]
theorem conjMirror_deBrangesA (E : ℂ → ℂ) : conjMirror (deBrangesA E) = deBrangesA E := by
  ext z; simp only [conjMirror_apply, deBrangesA_apply, map_div₀, map_add, map_ofNat,
    starRingEnd_self_apply]
  rw [add_comm]

/-- `deBrangesB E` is self-conjugate-mirror. -/
@[simp]
theorem conjMirror_deBrangesB (E : ℂ → ℂ) : conjMirror (deBrangesB E) = deBrangesB E := by
  ext z; simp only [conjMirror_apply, deBrangesB_apply, map_div₀, map_mul, Complex.conj_I, map_sub,
    map_ofNat, starRingEnd_self_apply]
  ring

/-- `deBrangesA E` takes real values on `ℝ`. -/
theorem deBrangesA_ofReal_im (E : ℂ → ℂ) (x : ℝ) : (deBrangesA E (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa only [conjMirror_apply, Complex.conj_ofReal] using
    congrFun (conjMirror_deBrangesA E) (x : ℂ)

/-- `deBrangesB E` takes real values on `ℝ`. -/
theorem deBrangesB_ofReal_im (E : ℂ → ℂ) (x : ℝ) : (deBrangesB E (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa only [conjMirror_apply, Complex.conj_ofReal] using
    congrFun (conjMirror_deBrangesB E) (x : ℂ)

/-- `deriv (deBrangesA E)` takes real values on `ℝ`. -/
@[simp]
theorem deriv_deBrangesA_ofReal_im (E : ℂ → ℂ) (x : ℝ) :
    (deriv (deBrangesA E) (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h := iteratedDeriv_conjMirror (deBrangesA E) 1 (x : ℂ)
  rw [conjMirror_deBrangesA, iteratedDeriv_one, Complex.conj_ofReal] at h; exact h.symm

/-- `deriv (deBrangesB E)` takes real values on `ℝ`. -/
@[simp]
theorem deriv_deBrangesB_ofReal_im (E : ℂ → ℂ) (x : ℝ) :
    (deriv (deBrangesB E) (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h := iteratedDeriv_conjMirror (deBrangesB E) 1 (x : ℂ)
  rw [conjMirror_deBrangesB, iteratedDeriv_one, Complex.conj_ofReal] at h; exact h.symm

/-- A Hermite--Biehler function's real part `deBrangesA E` never vanishes off `ℝ`. -/
theorem IsHermiteBiehler.deBrangesA_ne_zero_of_im_ne_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z.im ≠ 0) : deBrangesA E z ≠ 0 := by
  have h_pos : ∀ w : ℂ, 0 < w.im → deBrangesA E w ≠ 0 := fun w hw h0 ↦ by
    have hlt := hE.norm_conjMirror_lt (mem_openUpperHalfPlane_iff.mpr hw)
    rw [deBrangesA_apply, div_eq_zero_iff, or_iff_left two_ne_zero, add_eq_zero_iff_eq_neg] at h0
    linarith [show ‖E w‖ = ‖conjMirror E w‖ by rw [h0, norm_neg] ]
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · intro h0
    have hconj0 : deBrangesA E (starRingEnd ℂ z) = 0 := by
      have h1 := congrFun (conjMirror_deBrangesA E) (starRingEnd ℂ z)
      simpa only [conjMirror_apply, starRingEnd_self_apply, h0, map_zero] using h1.symm
    exact h_pos (starRingEnd ℂ z) (by simpa using hneg) hconj0
  · exact h_pos z hpos

/-- All zeros of `deBrangesA E` are real when `E` is Hermite--Biehler. -/
theorem IsHermiteBiehler.im_eq_zero_of_deBrangesA_eq_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : deBrangesA E z = 0) : z.im = 0 :=
  by_contra fun hne ↦ hE.deBrangesA_ne_zero_of_im_ne_zero hne hz

/-- A Hermite--Biehler function's `deBrangesA E` is not identically zero. -/
theorem IsHermiteBiehler.deBrangesA_ne_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E) :
    deBrangesA E ≠ 0 := fun h0 ↦
  hE.deBrangesA_ne_zero_of_im_ne_zero (z := I) (by simp) (congrFun h0 I)

/-- A Hermite--Biehler function's `deBrangesB E` never vanishes off `ℝ`. -/
theorem IsHermiteBiehler.deBrangesB_ne_zero_of_im_ne_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z.im ≠ 0) : deBrangesB E z ≠ 0 := by
  have h_pos : ∀ w : ℂ, 0 < w.im → deBrangesB E w ≠ 0 := fun w hw h0 ↦ by
    have hlt := hE.norm_conjMirror_lt (mem_openUpperHalfPlane_iff.mpr hw)
    rw [deBrangesB_apply, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero,
      or_iff_right I_ne_zero, sub_eq_zero] at h0
    linarith [show ‖E w‖ = ‖conjMirror E w‖ by rw [h0] ]
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · intro h0
    have hconj0 : deBrangesB E (starRingEnd ℂ z) = 0 := by
      have h1 := congrFun (conjMirror_deBrangesB E) (starRingEnd ℂ z)
      simpa only [conjMirror_apply, starRingEnd_self_apply, h0, map_zero] using h1.symm
    exact h_pos (starRingEnd ℂ z) (by simpa using hneg) hconj0
  · exact h_pos z hpos

/-- On `openUpperHalfPlane`, `deBrangesB E z / deBrangesA E z` has strictly positive imaginary
part. -/
theorem IsHermiteBiehler.im_deBrangesB_div_deBrangesA_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z ∈ openUpperHalfPlane) :
    0 < (deBrangesB E z / deBrangesA E z).im := by
  have hz0 : 0 < z.im := mem_openUpperHalfPlane_iff.mp hz
  have hA : deBrangesA E z ≠ 0 := hE.deBrangesA_ne_zero_of_im_ne_zero hz0.ne'
  set w : ℂ := deBrangesB E z / deBrangesA E z
  have hE_eq : E z = deBrangesA E z * (1 - I * w) := by
    rw [mul_sub, mul_one, mul_left_comm, show deBrangesA E z * w = deBrangesB E z from
      mul_div_cancel₀ _ hA, deBrangesA_sub_I_mul_deBrangesB]
  have hEs_eq : conjMirror E z = deBrangesA E z * (1 + I * w) := by
    rw [mul_add, mul_one, mul_left_comm, show deBrangesA E z * w = deBrangesB E z from
      mul_div_cancel₀ _ hA, deBrangesA_add_I_mul_deBrangesB]
  have hlt := hE.norm_conjMirror_lt hz
  rw [hE_eq, hEs_eq, norm_mul, norm_mul, mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hA)] at hlt
  have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at hsq
  nlinarith

/-- **Schwarz--Pick bound on the upper half-plane**: any holomorphic Pick function `F` on
`openUpperHalfPlane` with `(F z).im ≥ 0` and `(F I).im > 0` satisfies
`‖F z‖ ≤ 2 * ‖F I‖ * (1 + ‖z‖ ^ 2) / z.im`. -/
theorem pick_norm_le_of_im_pos {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F openUpperHalfPlane)
    (him : ∀ z ∈ openUpperHalfPlane, 0 ≤ (F z).im) (hI : 0 < (F I).im)
    {z : ℂ} (hz : z ∈ openUpperHalfPlane) :
    ‖F z‖ ≤ 2 * ‖F I‖ * (1 + ‖z‖ ^ 2) / z.im := by
  let c_inv : ℂ → ℂ := fun u ↦ I * (1 + u) / (1 - u)
  let h : ℂ → ℂ := fun u ↦ (F (c_inv u) - F I) / (F (c_inv u) - starRingEnd ℂ (F I))
  have hc_maps : MapsTo c_inv (ball (0 : ℂ) 1) openUpperHalfPlane := fun u hu ↦ by
    simpa [mem_openUpperHalfPlane_iff] using TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hu
  have hden_ne : ∀ u ∈ ball (0 : ℂ) 1, F (c_inv u) - starRingEnd ℂ (F I) ≠ 0 := fun u hu h0 ↦ by
    have him0 := congrArg Complex.im h0
    simp only [sub_im, Complex.conj_im, zero_im] at him0; linarith [him _ (hc_maps hu)]
  have hdiff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun u hu ↦ by
    have hc_d := (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      (ne_of_mem_of_not_mem hu (by simp))).differentiableAt
    have hFc := (hF _ (hc_maps hu)).differentiableAt.comp u hc_d
    exact ((hFc.sub_const _).div (hFc.sub_const _) (hden_ne u hu)).differentiableWithinAt
  have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall 0 1) := fun u hu ↦ by
    rw [mem_closedBall_zero_iff, show h u = (F (c_inv u) - F I) /
        (F (c_inv u) - starRingEnd ℂ (F I)) from rfl, norm_div,
      div_le_one (norm_pos_iff.mpr (hden_ne u hu))]
    have hsq : ‖F (c_inv u) - F I‖ ^ 2 ≤ ‖F (c_inv u) - starRingEnd ℂ (F I)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, Complex.conj_re, Complex.conj_im]; nlinarith [him _ (hc_maps hu)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  let w : ℂ := (z - I) / (z + I)
  have hz0 : 0 < z.im := mem_openUpperHalfPlane_iff.mp hz
  have hzI := TauCeti.add_I_ne_zero_of_im_nonneg hz0.le
  have hw_ball : w ∈ ball (0 : ℂ) 1 :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (by simpa using hz0)
  have hcw : c_inv w = z := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hzI
  have hschwarz := Complex.norm_le_norm_of_mapsTo_ball hdiff hmaps (by simp [h, c_inv])
    (mem_ball_zero_iff.mp hw_ball)
  rw [show h w = (F z - F I) / (F z - starRingEnd ℂ (F I)) by simp [h, hcw]] at hschwarz
  have hden_z : F z - starRingEnd ℂ (F I) ≠ 0 := by simpa [hcw] using hden_ne w hw_ball
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hden_z)] at hschwarz
  have hFz_le : (1 - ‖w‖) * ‖F z‖ ≤ 2 * ‖F I‖ := by
    have h1 := norm_sub_norm_le (F z) (F I)
    have h2 : ‖F z - starRingEnd ℂ (F I)‖ ≤ ‖F z‖ + ‖F I‖ :=
      (norm_sub_le _ _).trans_eq (by rw [RingHomIsometric.norm_map])
    have h3 : ‖F z‖ - ‖F I‖ ≤ ‖w‖ * (‖F z‖ + ‖F I‖) :=
      h1.trans (hschwarz.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg w)))
    have h4 : ‖w‖ * ‖F I‖ ≤ ‖F I‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hw_ball).le
    linarith
  have h1_w : 2 * z.im / ‖z + I‖ ^ 2 ≤ 1 - ‖w‖ := by
    have hw_sq : 1 - ‖w‖ ^ 2 = 4 * z.im / ‖z + I‖ ^ 2 := by
      dsimp [w]; rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzI))]
      congr 1; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, add_im, sub_re, sub_im, I_re, I_im, add_zero, sub_zero]; ring
    have hwn := mem_ball_zero_iff.mp hw_ball
    have h1w : (0 : ℝ) < 1 + ‖w‖ := by positivity
    rw [show 1 - ‖w‖ = (1 - ‖w‖ ^ 2) / (1 + ‖w‖) by field_simp [h1w.ne']; ring,
      hw_sq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * z.im * ‖z + I‖ ^ 2 * (1 + ‖w‖) ≤ 2 * z.im * ‖z + I‖ ^ 2 * 2 := by
      gcongr; linarith
    linarith
  have hzI_sq : ‖z + I‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_add_le z I : ‖z + I‖ ≤ ‖z‖ + 1) 2
    nlinarith [sq_nonneg (‖z‖ - 1)]
  calc ‖F z‖ ≤ 2 * ‖F I‖ / (1 - ‖w‖) :=
        (le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp hw_ball))).mpr (by linarith)
    _ ≤ 2 * ‖F I‖ / (2 * z.im / ‖z + I‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h1_w
    _ = ‖F I‖ * ‖z + I‖ ^ 2 / z.im := by field_simp [hz0.ne', hzI]
    _ ≤ ‖F I‖ * (2 * (1 + ‖z‖ ^ 2)) / z.im := by gcongr
    _ = 2 * ‖F I‖ * (1 + ‖z‖ ^ 2) / z.im := by ring

/-- **Schwarz--Pick bound for the de Branges ratio `deBrangesB E / deBrangesA E`**:
there exists `C > 0` such that `‖deBrangesB E z / deBrangesA E z‖ ≤ C * (1 + ‖z‖ ^ 2) / z.im`
for all `z ∈ openUpperHalfPlane`. -/
theorem IsHermiteBiehler.norm_deBrangesB_div_deBrangesA_le {E : ℂ → ℂ} (hE : IsHermiteBiehler E) :
    ∃ C > 0, ∀ z ∈ openUpperHalfPlane,
      ‖deBrangesB E z / deBrangesA E z‖ ≤ C * (1 + ‖z‖ ^ 2) / z.im := by
  let F : ℂ → ℂ := fun z ↦ deBrangesB E z / deBrangesA E z
  have hF_an : AnalyticOnNhd ℂ F openUpperHalfPlane := fun z hz ↦
    ((differentiable_deBrangesB hE.1).analyticAt z).div
      ((differentiable_deBrangesA hE.1).analyticAt z)
      (hE.deBrangesA_ne_zero_of_im_ne_zero (mem_openUpperHalfPlane_iff.mp hz).ne')
  refine ⟨2 * ‖F I‖ + 1, by positivity, fun z hz ↦ ?_⟩
  have hle := pick_norm_le_of_im_pos hF_an
    (fun w hw ↦ (hE.im_deBrangesB_div_deBrangesA_pos hw).le)
    (hE.im_deBrangesB_div_deBrangesA_pos (by simp)) hz
  have hz_pos : 0 < z.im := mem_openUpperHalfPlane_iff.mp hz
  refine hle.trans (div_le_div_of_nonneg_right ?_ hz_pos.le)
  nlinarith [show 0 ≤ 1 + ‖z‖ ^ 2 by positivity]

end HermiteBiehler

/-! ### Phase functions, positive derivative formula, and consecutive-zero spacing -/

section PhaseFunction

/-- A *de Branges phase function* for `E : ℂ → ℂ` is a `C¹` real function `φ : ℝ → ℝ` such that
`(E x * Complex.exp (I * φ x)).im = 0` for all `x : ℝ`. -/
def IsDeBrangesPhase (E : ℂ → ℂ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ ∀ x : ℝ, (E (x : ℂ) * Complex.exp (I * (φ x : ℂ))).im = 0

/-- Definitional unfolding of `PaperLib.Complex.IsDeBrangesPhase`. -/
theorem isDeBrangesPhase_def (E : ℂ → ℂ) (φ : ℝ → ℝ) :
    IsDeBrangesPhase E φ ↔
      ContDiff ℝ 1 φ ∧ ∀ x : ℝ, (E (x : ℂ) * Complex.exp (I * (φ x : ℂ))).im = 0 :=
  Iff.rfl

/-- **Existence of a `C¹` de Branges phase function** for any Hermite--Biehler function without
real zeros. -/
theorem exists_isDeBrangesPhase {E : ℂ → ℂ} (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E x ≠ 0) :
    ∃ φ : ℝ → ℝ, IsDeBrangesPhase E φ := by
  have hre_cd : ContDiff ℝ ⊤ (fun z : ℂ ↦ (z.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have hE_re_cd : ContDiff ℝ ⊤ (fun z : ℂ ↦ E (z.re : ℂ)) :=
    (hE.1.contDiff.restrict_scalars ℝ).comp hre_cd
  have hg_cd : ContDiff ℝ ⊤ (fun z : ℂ ↦ Complex.normSq (E (z.re : ℂ))) := by
    have hre1 : ContDiff ℝ ⊤ (fun z : ℂ ↦ (E (z.re : ℂ)).re) := Complex.reCLM.contDiff.comp hE_re_cd
    have him1 : ContDiff ℝ ⊤ (fun z : ℂ ↦ (E (z.re : ℂ)).im) := Complex.imCLM.contDiff.comp hE_re_cd
    have hfun : (fun z : ℂ ↦ Complex.normSq (E (z.re : ℂ))) =
        fun z : ℂ ↦ (E (z.re : ℂ)).re * (E (z.re : ℂ)).re + (E (z.re : ℂ)).im * (E (z.re : ℂ)).im :=
      funext fun z ↦ by simp [Complex.normSq_apply]
    rw [hfun]
    exact (hre1.mul hre1).add (him1.mul him1)
  have hnorm_cd : ContDiff ℝ ⊤ (fun z : ℂ ↦ ‖E (z.re : ℂ)‖) := by
    have hfun : (fun z : ℂ ↦ ‖E (z.re : ℂ)‖) =
        fun z : ℂ ↦ Real.sqrt (Complex.normSq (E (z.re : ℂ))) :=
      funext fun z ↦ by simp [Complex.norm_def]
    rw [hfun]
    exact hg_cd.sqrt fun z ↦ (Complex.normSq_pos.mpr (hE0 z.re)).ne'
  let h : ℂ → ℂ := fun z ↦ starRingEnd ℂ (E (z.re : ℂ)) / (‖E (z.re : ℂ)‖ : ℂ)
  have hh_cd : ContDiff ℝ ⊤ h := by
    have hinv : ContDiff ℝ ⊤ (fun z : ℂ ↦ (‖E (z.re : ℂ)‖)⁻¹) :=
      hnorm_cd.inv fun z ↦ norm_ne_zero_iff.mpr (hE0 z.re)
    have hfun : h = fun z : ℂ ↦ starRingEnd ℂ (E (z.re : ℂ)) * ((‖E (z.re : ℂ)‖⁻¹ : ℝ) : ℂ) :=
      funext fun z ↦ by simp [h, div_eq_mul_inv]
    rw [hfun]
    exact (Complex.conjCLE.contDiff.comp hE_re_cd).mul (Complex.ofRealCLM.contDiff.comp hinv)
  have hh_norm : ∀ z : ℂ, ‖h z‖ = 1 := fun z ↦ by
    dsimp [h]; rw [norm_div, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hE0 z.re))]
  obtain ⟨ψ, hψ_cd, hψ_eq⟩ := TauCeti.exists_contDiff_eq_exp_ofReal_mul_I hh_cd hh_norm
  refine ⟨fun x : ℝ ↦ ψ (x : ℂ), (hψ_cd.comp Complex.ofRealCLM.contDiff).of_le (by simp),
    fun x ↦ ?_⟩
  have hx : Complex.exp (I * (ψ (x : ℂ) : ℂ)) = h (x : ℂ) := by rw [mul_comm, ← hψ_eq (x : ℂ)]
  have hval : E (x : ℂ) * h (x : ℂ) = (‖E (x : ℂ)‖ : ℂ) := by
    dsimp [h]
    rw [mul_div_assoc', Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hE0 x)))]
  rw [hx, hval, Complex.ofReal_im]

/-- **Exact derivative formula for a de Branges phase function**:
`deriv φ x = ((deBrangesA E x * deriv (deBrangesB E) x -
  deriv (deBrangesA E) x * deBrangesB E x) / ‖E x‖ ^ 2).re`.
-/
theorem IsDeBrangesPhase.deriv_eq {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hE0 : ∀ x : ℝ, E x ≠ 0)
    {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    deriv φ x =
      ((deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
          deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)) / ‖E (x : ℂ)‖ ^ 2).re := by
  let U : ℝ → ℂ := fun t ↦ E (t : ℂ) * Complex.exp (I * (φ t : ℂ))
  set d : ℝ := _root_.deriv φ x
  have hU_im : ∀ t : ℝ, (U t).im = 0 := hφ.2
  have hφ_d : HasDerivAt φ d x := ((hφ.1.differentiable (by simp)).differentiableAt).hasDerivAt
  have hE_d := (hE.differentiableAt.hasDerivAt (x := (x : ℂ))).comp_ofReal
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (φ t : ℂ)))
      (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ))) x := by
    have hd := (Complex.hasDerivAt_exp (I * (φ x : ℂ))).scomp x
      (HasDerivAt.const_smul I hφ_d.ofReal_comp)
    simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_comm (Complex.exp _)] using hd
  have hU_d : HasDerivAt U (deriv E (x : ℂ) * Complex.exp (I * (φ x : ℂ)) +
      E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ)))) x := hE_d.mul hexp_d
  have hU_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hU_d).ofReal_comp
  change HasDerivAt (fun t : ℝ ↦ ((U t).re : ℂ)) _ x at hU_re
  have hU_eq : U = fun t : ℝ ↦ ((U t).re : ℂ) := funext fun t ↦ Complex.ext rfl (hU_im t)
  have hd_eq : deriv E (x : ℂ) * Complex.exp (I * (φ x : ℂ)) +
      E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ))) =
      ((Complex.reCLM (deriv E (x : ℂ) * Complex.exp (I * (φ x : ℂ)) +
        E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ)))) : ℝ) : ℂ) := by
    have hd := hU_d.deriv
    rw [hU_eq] at hd
    exact hd.symm.trans hU_re.deriv
  have hdiv : (deriv E (x : ℂ) / E (x : ℂ) + I * (d : ℂ)) =
      ((Complex.reCLM (deriv E (x : ℂ) * Complex.exp (I * (φ x : ℂ)) +
        E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ)))) : ℝ) : ℂ) / U x := by
    have he1 : Complex.exp (I * (φ x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    dsimp [U]; field_simp [hE0 x, he1]
    rw [show E (x : ℂ) * I * (d : ℂ) * Complex.exp (I * (φ x : ℂ)) =
        E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ))) by ring,
      ← Complex.add_re, ← Complex.reCLM_apply, ← hd_eq]
    ring
  have hrhs_im : (((Complex.reCLM (deriv E (x : ℂ) * Complex.exp (I * (φ x : ℂ)) +
      E (x : ℂ) * (Complex.exp (I * (φ x : ℂ)) * (I * (d : ℂ)))) : ℝ) : ℂ) / U x).im = 0 := by
    rw [show U x = ((U x).re : ℂ) from Complex.ext rfl (hU_im x), ← Complex.ofReal_div,
      Complex.ofReal_im]
  have him0 : (deriv E (x : ℂ) / E (x : ℂ)).im + d = 0 := by
    have h1 := congrArg Complex.im hdiv
    rw [hrhs_im, Complex.add_im, Complex.mul_im] at h1
    simpa only [Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero, zero_add] using h1
  have hφ_neg : d = -(deriv E (x : ℂ) / E (x : ℂ)).im := by linarith
  have hderivE : deriv E (x : ℂ) = deriv (deBrangesA E) (x : ℂ) -
      I * deriv (deBrangesB E) (x : ℂ) := by
    have hdA := (differentiable_deBrangesA hE).differentiableAt (x := (x : ℂ))
    have hdB := (differentiable_deBrangesB hE).differentiableAt (x := (x : ℂ))
    conv_lhs =>
      rw [show E = fun z ↦ deBrangesA E z - I * deBrangesB E z from
        funext fun z ↦ (deBrangesA_sub_I_mul_deBrangesB E z).symm]
    rw [deriv_fun_sub hdA (hdB.const_mul I), deriv_const_mul I hdB]
  set a : ℝ := (deBrangesA E (x : ℂ)).re; set b : ℝ := (deBrangesB E (x : ℂ)).re
  set a' : ℝ := (deriv (deBrangesA E) (x : ℂ)).re; set b' : ℝ := (deriv (deBrangesB E) (x : ℂ)).re
  have ha : deBrangesA E (x : ℂ) = (a : ℂ) := Complex.ext rfl (deBrangesA_ofReal_im E x)
  have hb : deBrangesB E (x : ℂ) = (b : ℂ) := Complex.ext rfl (deBrangesB_ofReal_im E x)
  have ha' : deriv (deBrangesA E) (x : ℂ) = (a' : ℂ) :=
    Complex.ext rfl (deriv_deBrangesA_ofReal_im E x)
  have hb' : deriv (deBrangesB E) (x : ℂ) = (b' : ℂ) :=
    Complex.ext rfl (deriv_deBrangesB_ofReal_im E x)
  have hnorm_sq : ‖E (x : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← deBrangesA_sub_I_mul_deBrangesB E (x : ℂ), ha, hb,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  change d = _
  rw [hφ_neg, ← Complex.ofReal_pow, hnorm_sq,
    ← deBrangesA_sub_I_mul_deBrangesB E (x : ℂ), hderivE, ha, hb, ha', hb']
  simp only [Complex.div_im, Complex.div_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, one_mul, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
  have hden : a ^ 2 + b ^ 2 ≠ 0 := by
    rw [← hnorm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hE0 x))
  field_simp [hden]; ring

private lemma exists_mem_Ioo_re_mul_cexp_pos (c : ℂ) (hc : c ≠ 0) :
    ∃ φ₀ : ℝ, 0 < φ₀ ∧ φ₀ < 2 * Real.pi ∧ 0 < (c * Complex.exp (I * (φ₀ : ℂ))).re := by
  by_cases him_neg : c.im < 0
  · refine ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos], ?_⟩
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simpa using neg_pos.mpr him_neg
  · push Not at him_neg
    rcases him_neg.eq_or_lt with him0 | him_pos
    · by_cases hre_neg : c.re < 0
      · refine ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos], ?_⟩
        rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi, Real.sin_pi]; simpa using neg_pos.mpr hre_neg
      · push Not at hre_neg
        have hre_pos := lt_of_le_of_ne hre_neg fun h0 ↦ hc (Complex.ext h0.symm him0.symm)
        refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
        rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, ← him0, zero_mul]
        exact mul_pos hre_pos
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    · refine ⟨3 * Real.pi / 2, by positivity, by linarith [Real.pi_pos], ?_⟩
      rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        Real.sin_add_pi, Real.sin_pi_div_two]
      simpa using him_pos

/-- **Strict positivity of the phase derivative**: for any Hermite--Biehler function without real
zeros and any phase function `φ`, `0 < deriv φ x` for all `x : ℝ`. -/
theorem IsDeBrangesPhase.deriv_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    0 < deriv φ x := by
  let Θ : ℂ → ℂ := fun z ↦ conjMirror E z / E z
  set d : ℝ := _root_.deriv φ x
  have hΘ_an : AnalyticOnNhd ℂ Θ {z : ℂ | 0 ≤ z.im} := fun z hz ↦
    ((differentiable_conjMirror hE.1).analyticAt z).div (hE.1.analyticAt z)
      (hE.ne_zero_of_im_nonneg hE0 hz)
  have hΘ_unit : ∀ t : ℝ, Θ (t : ℂ) = Complex.exp (2 * I * (φ t : ℂ)) := fun t ↦ by
    have hU_c : starRingEnd ℂ (E (t : ℂ)) * Complex.exp (-I * (φ t : ℂ)) =
        E (t : ℂ) * Complex.exp (I * (φ t : ℂ)) := by
      simpa only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal] using
        Complex.conj_eq_iff_im.mpr (hφ.2 t)
    change conjMirror E (t : ℂ) / E (t : ℂ) = Complex.exp (2 * I * (φ t : ℂ))
    rw [conjMirror_apply, Complex.conj_ofReal, div_eq_iff (hE0 t)]
    calc starRingEnd ℂ (E (t : ℂ)) = starRingEnd ℂ (E (t : ℂ)) *
          (Complex.exp (-I * (φ t : ℂ)) * Complex.exp (I * (φ t : ℂ))) := by
          rw [← Complex.exp_add]; simp
      _ = (E (t : ℂ) * Complex.exp (I * (φ t : ℂ))) * Complex.exp (I * (φ t : ℂ)) := by
          rw [← mul_assoc, hU_c]
      _ = Complex.exp (2 * I * (φ t : ℂ)) * E (t : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, show I * (φ t : ℂ) + I * (φ t : ℂ) =
            2 * I * (φ t : ℂ) by ring, mul_comm]
  have hΘ_deriv : deriv Θ (x : ℂ) = 2 * I * (d : ℂ) * Θ (x : ℂ) := by
    have hφ_d : HasDerivAt φ d x := ((hφ.1.differentiable (by simp)).differentiableAt).hasDerivAt
    have hΘ_r := (hΘ_an (x : ℂ) (by simp)).differentiableAt.hasDerivAt.comp_ofReal
    have hexp_r : HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * I * (φ t : ℂ)))
        (2 * I * (d : ℂ) * Complex.exp (2 * I * (φ x : ℂ))) x := by
      have hd := (Complex.hasDerivAt_exp (2 * I * (φ x : ℂ))).scomp x
        (HasDerivAt.const_smul (2 * I) hφ_d.ofReal_comp)
      simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul] using hd
    rw [show (fun t : ℝ ↦ Θ (t : ℂ)) = fun t : ℝ ↦ Complex.exp (2 * I * (φ t : ℂ)) from
      funext hΘ_unit] at hΘ_r
    rw [← hΘ_r.deriv, hexp_r.deriv, hΘ_unit x]
  let g : ℂ → ℂ := fun w ↦ Θ ((x : ℂ) + w) / Θ (x : ℂ)
  have hg_an : AnalyticAt ℂ g 0 :=
    ((hΘ_an ((x : ℂ) + 0) (by simp)).comp
      ((analyticAt_const (𝕜 := ℂ)).add analyticAt_id)).div analyticAt_const
      (by rw [hΘ_unit x]; exact Complex.exp_ne_zero _)
  have hg0 : g 0 = 1 := by
    simp [g, show Θ (x : ℂ) ≠ 0 by rw [hΘ_unit x]; exact Complex.exp_ne_zero _]
  have hg_lt : ∀ w : ℂ, 0 < w.im → ‖g w‖ < 1 := fun w hw ↦ by
    dsimp [g]
    rw [norm_div, hΘ_unit x, Complex.norm_exp, show (2 * I * (φ x : ℂ)).re = 0 by simp,
      Real.exp_zero, div_one]
    have hxw : (x : ℂ) + w ∈ openUpperHalfPlane := by simpa [mem_openUpperHalfPlane_iff] using hw
    rw [show Θ ((x : ℂ) + w) = conjMirror E ((x : ℂ) + w) / E ((x : ℂ) + w) from rfl,
      norm_div, div_lt_one (norm_pos_iff.mpr (hE.ne_zero_of_mem_openUpperHalfPlane hxw))]
    exact hE.norm_conjMirror_lt hxw
  have hg_deriv : deriv g 0 = 2 * I * (d : ℂ) := by
    have hΘ_at : HasDerivAt Θ (deriv Θ ((x : ℂ) + 0)) ((x : ℂ) + 0) :=
      (hΘ_an ((x : ℂ) + 0) (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ ↦ Θ ((x : ℂ) + w)) (deriv Θ (x : ℂ)) 0 := by
      simpa only [add_zero, mul_one, Function.comp_def] using
        hΘ_at.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add (x : ℂ))
    have hne : Θ (x : ℂ) ≠ 0 := by rw [hΘ_unit x]; exact Complex.exp_ne_zero _
    rw [(h1.div_const (Θ (x : ℂ))).deriv, hΘ_deriv, mul_div_cancel_right₀ _ hne]
  have hnonneg : 0 ≤ d := by
    have htend : Tendsto (fun r : ℝ ↦ ((g ((r : ℂ) * I) - 1) / (r : ℂ)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (-2 * d)) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp hg_an.differentiableAt.hasDerivAt
      have hmap : Tendsto (fun r : ℝ ↦ (r : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using
            ((Complex.continuous_ofReal.tendsto 0).mul_const I).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') I_ne_zero)
      have hcomp := (hslope.comp hmap).mul_const I
      simp only [Function.comp_def, slope_def_field, hg0, sub_zero] at hcomp
      have h2I : (2 * I * (d : ℂ) * I).re = -2 * d := by
        rw [show 2 * I * (d : ℂ) * I = ((-2 * d : ℝ) : ℂ) by
          push_cast; rw [mul_assoc 2 I (d : ℂ), mul_assoc 2 (I * (d : ℂ)) I,
            mul_comm (I * (d : ℂ)) I, ← mul_assoc I I, I_mul_I]; ring, Complex.ofReal_re]
      refine (Complex.continuous_re.continuousAt.tendsto.comp hcomp).congr'
        (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_) |>.trans_eq
        (by rw [hg_deriv, h2I])
      simp only [Function.comp_apply]; congr 1
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne', I_ne_zero]
    have hle0 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ((g ((r : ℂ) * I) - 1) / (r : ℂ)).re ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hlt1 := (Complex.re_le_norm _).trans_lt (hg_lt ((r : ℂ) * I) (by simp [hr]))
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith [le_of_tendsto htend hle0]
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hg_deriv0 : deriv g 0 = 0 := by rw [hg_deriv, ← h0]; simp
  have hg_nconst : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w - 1 = 0 := by
    intro hev
    obtain ⟨r, hr_pos, hr_ne⟩ := Metric.eventually_nhds_iff.mp
      (hE.1.continuous.continuousAt.eventually_ne (hE0 x))
    let U : Set ℂ := openUpperHalfPlane ∪ ball (x : ℂ) r
    have hconv_uhp : Convex ℝ openUpperHalfPlane := fun z hz w hw a b ha hb hab ↦ by
      rw [mem_openUpperHalfPlane_iff] at hz hw ⊢
      rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab; simp [hab, hw]
      · nlinarith
    have hU_conn : IsPreconnected U :=
      hconv_uhp.isPreconnected.union'
        ⟨(x : ℂ) + (r / 2 : ℝ) * I, by simp [mem_openUpperHalfPlane_iff, hr_pos], by
          simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
            abs_of_pos (half_pos hr_pos)]
          exact half_lt_self hr_pos⟩
        (convex_ball _ _).isPreconnected
    have hΘ_anU : AnalyticOnNhd ℂ Θ U := fun z hz ↦
      ((differentiable_conjMirror hE.1).analyticAt z).div (hE.1.analyticAt z)
        (hz.elim (fun h ↦ hE.ne_zero_of_mem_openUpperHalfPlane h)
          (fun h ↦ hr_ne (by simpa [Metric.mem_ball] using h)))
    have hΘ_ev : Θ =ᶠ[𝓝 (x : ℂ)] fun _ ↦ Θ (x : ℂ) := by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (x : ℂ) δ, Metric.ball_mem_nhds _ hδ,
        fun z hz ↦ ?_⟩
      have h1 := hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hz : z - (x : ℂ) ∈ ball 0 δ)
      dsimp [g] at h1
      rwa [add_sub_cancel, sub_eq_zero,
        div_eq_one_iff_eq (by rw [hΘ_unit x]; exact Complex.exp_ne_zero _)] at h1
    have hI_val := (hΘ_anU.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU_conn
      (Or.inr (Metric.mem_ball_self hr_pos)) hΘ_ev)
      (Or.inl (by simp [mem_openUpperHalfPlane_iff] : (x : ℂ) + I ∈ openUpperHalfPlane))
    have hI_lt : ‖Θ ((x : ℂ) + I)‖ < 1 := by
      dsimp [Θ]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hE.ne_zero_of_mem_openUpperHalfPlane (by simp)))]
      exact hE.norm_conjMirror_lt (by simp)
    have hx_norm : ‖Θ (x : ℂ)‖ = 1 := by rw [hΘ_unit x, Complex.norm_exp]; simp
    linarith [hI_val ▸ hx_norm ▸ hI_lt]
  obtain ⟨n, ψ, hψ_an, hψ0, hψ_eq⟩ :=
    ((hg_an.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hg_nconst
  have hn_ge2 : 2 ≤ n := by
    by_contra hn2; push Not at hn2; interval_cases n
    · have h0 := hψ_eq.self_of_nhds; dsimp only [Pi.sub_apply] at h0; simp [hg0] at h0
      exact hψ0 h0.symm
    · have h1 : HasDerivAt (fun w : ℂ ↦ w * ψ w) (ψ 0) 0 := by
        simpa [Pi.mul_def] using (hasDerivAt_id (0 : ℂ)).mul hψ_an.differentiableAt.hasDerivAt
      have hev1 : (fun w : ℂ ↦ g w - 1) =ᶠ[𝓝 0] fun w : ℂ ↦ w * ψ w :=
        Filter.Eventually.mono hψ_eq fun w hw ↦ by simpa using hw
      have hd0 : deriv (fun w : ℂ ↦ g w - 1) 0 = ψ 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev1, h1.deriv]
      rw [show deriv (fun w : ℂ ↦ g w - 1) 0 = deriv g 0 by simp, hg_deriv0] at hd0
      exact hψ0 hd0.symm
  obtain ⟨φ₀, hφ₀_pos, hφ₀_lt, hre_pos⟩ := exists_mem_Ioo_re_mul_cexp_pos (ψ 0) hψ0
  let θ : ℝ := φ₀ / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ_lt : θ < Real.pi := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    dsimp [θ]; rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  let u : ℂ := Complex.exp (I * (θ : ℂ))
  have hu_im : 0 < u.im := by
    dsimp [u]; rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos hφ₀_pos hn_pos) hθ_lt
  have hu_pow : u ^ n = Complex.exp (I * (φ₀ : ℂ)) := by
    have hnr : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [u]; rw [← Complex.exp_nat_mul]; congr 1; dsimp [θ]; push_cast
    rw [mul_left_comm ((n : ℕ) : ℂ) I, mul_div_cancel₀ _ hnr]
  have hre_u : 0 < (u ^ n * ψ 0).re := by rwa [hu_pow, mul_comm (Complex.exp _)]
  have hlim_u : Tendsto (fun r : ℝ ↦ (u ^ n * ψ ((r : ℂ) * u)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (u ^ n * ψ 0).re) := by
    have hmap : Tendsto (fun r : ℝ ↦ (r : ℂ) * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const u).mono_left nhdsWithin_le_nhds
    exact ((Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul hψ_an.continuousAt)).tendsto.comp
      hmap).congr fun _ ↦ rfl
  have hev_eq : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      g ((r : ℂ) * u) - 1 = ((r : ℂ) * u) ^ n * ψ ((r : ℂ) * u) := by
    have hmap : Tendsto (fun r : ℝ ↦ (r : ℂ) * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const u).mono_left nhdsWithin_le_nhds
    exact (hmap.eventually hψ_eq).mono fun r hr ↦ by simpa using hr
  have hmem0 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr_pos, hr_re, hr_eq⟩ :=
    (hmem0.and ((hlim_u.eventually (lt_mem_nhds hre_u)).and hev_eq)).exists
  have hgnorm_lt := hg_lt ((r : ℂ) * u) (by
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using mul_pos hr_pos hu_im)
  have hg_val : g ((r : ℂ) * u) = 1 + ((r ^ n : ℝ) : ℂ) * (u ^ n * ψ ((r : ℂ) * u)) := by
    rw [eq_add_of_sub_eq hr_eq, mul_pow, ← Complex.ofReal_pow, mul_assoc]; ring
  have hsq : 1 < ‖g ((r : ℂ) * u)‖ ^ 2 := by
    rw [hg_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, zero_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hrn : 0 < r ^ n := pow_pos hr_pos n
    nlinarith [sq_nonneg (r ^ n * (u ^ n * ψ ((r : ℂ) * u)).re),
      sq_nonneg (((r ^ n : ℝ) : ℂ) * (u ^ n * ψ ((r : ℂ) * u))).im]
  have hsq_lt : ‖g ((r : ℂ) * u)‖ ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hgnorm_lt (norm_nonneg _) two_ne_zero
  linarith

/-- Every de Branges phase function of a Hermite--Biehler function without real zeros is strictly
increasing on `ℝ`. -/
theorem IsDeBrangesPhase.strictMono {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) : StrictMono φ :=
  strictMono_of_deriv_pos (hφ.deriv_pos hE hE0)

/-- **Consecutive-zero `π`-spacing**: if `s < t` are consecutive real zeros of `deBrangesA E`
(i.e. `deBrangesA E s = 0`, `deBrangesA E t = 0`, and `deBrangesA E x ≠ 0` for all
`x ∈ Set.Ioo s t`), then `φ t - φ s = Real.pi`. -/
theorem IsDeBrangesPhase.sub_eq_pi_of_consecutive_zeros {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) {s t : ℝ} (hst : s < t)
    (hs : deBrangesA E (s : ℂ) = 0) (ht : deBrangesA E (t : ℂ) = 0)
    (hno : ∀ x ∈ Set.Ioo s t, deBrangesA E (x : ℂ) ≠ 0) :
    φ t - φ s = Real.pi := by
  have hcos_iff : ∀ x : ℝ, deBrangesA E (x : ℂ) = 0 ↔ Real.cos (φ x) = 0 := fun x ↦ by
    let U : ℂ := E (x : ℂ) * Complex.exp (I * (φ x : ℂ))
    have hU_im : U.im = 0 := hφ.2 x
    have hU_re_ne : U.re ≠ 0 := fun h0 ↦
      mul_ne_zero (hE0 x) (Complex.exp_ne_zero _) (Complex.ext h0 hU_im)
    have hE_eq : E (x : ℂ) = (U.re : ℂ) * Complex.exp (-I * (φ x : ℂ)) := by
      rw [show (U.re : ℂ) = U from Complex.ext rfl hU_im.symm]
      dsimp [U]; rw [mul_assoc, ← Complex.exp_add,
        show I * (φ x : ℂ) + -I * (φ x : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
    have hA_re : (deBrangesA E (x : ℂ)).re = U.re * Real.cos (φ x) := by
      have hconj : conjMirror E (x : ℂ) = starRingEnd ℂ (E (x : ℂ)) := by simp [conjMirror_apply]
      rw [deBrangesA_apply, hconj]
      have h1 : (E (x : ℂ) + starRingEnd ℂ (E (x : ℂ))) / 2 = ((E (x : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp
      rw [h1, Complex.ofReal_re, hE_eq, show -I * (φ x : ℂ) = (-(φ x : ℂ)) * I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos (φ x), ← Complex.ofReal_sin (φ x)]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, neg_zero]
      ring
    constructor
    · intro hA0
      exact (mul_eq_zero.mp (by rw [← hA_re, hA0, Complex.zero_re])).resolve_left hU_re_ne
    · intro hcos0
      exact Complex.ext (by rw [hA_re, hcos0, mul_zero, Complex.zero_re])
        (by rw [deBrangesA_ofReal_im, Complex.zero_im])
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.mp ((hcos_iff s).mp hs)
  obtain ⟨k₂, hk₂⟩ := Real.cos_eq_zero_iff.mp ((hcos_iff t).mp ht)
  have hlt_phi : φ s < φ t := hφ.strictMono hE hE0 hst
  have hk_lt : k₁ < k₂ := by
    rw [hk₁, hk₂] at hlt_phi
    have hk_r : (k₁ : ℝ) < (k₂ : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast hk_r
  have hk_eq : k₂ = k₁ + 1 := by
    by_contra hne
    have hk_le : k₁ + 2 ≤ k₂ := by omega
    let θ : ℝ := (2 * ((k₁ + 1 : ℤ) : ℝ) + 1) * Real.pi / 2
    have hθ_gt : φ s < θ := by rw [hk₁]; dsimp [θ]; push_cast; nlinarith [Real.pi_pos]
    have hθ_lt : θ < φ t := by
      rw [hk₂]; dsimp [θ]
      have hkr : ((k₁ + 2 : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk_le
      push_cast at hkr ⊢; nlinarith [Real.pi_pos]
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Ioo hst.le hφ.1.continuous.continuousOn
      ⟨hθ_gt, hθ_lt⟩
    exact hno x hx_mem ((hcos_iff x).mpr (hx_eq.symm ▸ Real.cos_eq_zero_iff.mpr ⟨k₁ + 1, rfl⟩))
  rw [hk₂, hk₁, hk_eq]; push_cast; ring

end PhaseFunction

end PaperLib.Complex
