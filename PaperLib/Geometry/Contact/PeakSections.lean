/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.HorizontalCalculus
import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Contact Model Peak Functions and Uniform Gaussian Decay Estimates

This module constructs localized $0$-jet and $1$-jet Gaussian contact peak model functions
`peakModel0` and `peakModel1` on `ℂ × ℝ`, and establishes their uniform exponential decay bounds in
$C^0$, horizontal $C^1$, horizontal $\bar\partial$ ($O(1)$), Reeb defect ($O(\sqrt{k})$),
horizontal derivatives of the Reeb defect ($O(k)$), and iterated horizontal second derivatives
($O(k)$).

## Main definitions and results

* `PaperLib.Contact.eucSq`, `PaperLib.Contact.bump`, `PaperLib.Contact.gaussPhase`,
  `PaperLib.Contact.gauss`: smooth Euclidean squared norm, radial cutoff bump, and contact model
  Gaussian on `ℂ × ℝ`.
* `PaperLib.Contact.peakModel0`, `PaperLib.Contact.peakModel1`: localized $0$-jet and $1$-jet
  model peak sections on `ℂ × ℝ`.
* `PaperLib.Contact.exists_peakModel_bounds`: uniform Gaussian decay estimates for `peakModel0` and
  `peakModel1` on `ℂ × ℝ`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705.
* A. Ibort, D. Martínez Torres, and F. Presas, *On the construction of contact submanifolds with
  prescribed topology*, Journal of Differential Geometry **56** (2000), no. 2, 235–283.
-/

public section

open Function Set Topology Metric TauCeti
open scoped ContDiff Manifold Contact

namespace PaperLib.Contact

/-! ### 1. Smooth Bump, Model Contact Gaussian, and Model Peak Sections -/

section ModelPeakFunctions

/-- Smooth Euclidean squared norm on `ℂ × ℝ`. -/
@[expose] def eucSq (z : ℂ × ℝ) : ℝ :=
  z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2

theorem eucSq_def (z : ℂ × ℝ) : eucSq z = z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2 := rfl

@[simp] theorem eucSq_zero : eucSq 0 = 0 := by simp [eucSq_def]

theorem eucSq_nonneg (z : ℂ × ℝ) : 0 ≤ eucSq z := by
  dsimp only [eucSq]; positivity

theorem norm_sq_le_eucSq (z : ℂ × ℝ) : ‖z‖ ^ 2 ≤ eucSq z := by
  have h1 : ‖z.1‖ ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖z.2‖ ^ 2 = z.2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [Prod.norm_def]
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax, h1]; dsimp only [eucSq]; nlinarith [sq_nonneg z.2]
  · rw [hmax, h2]; dsimp only [eucSq]; nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im]

theorem eucSq_le_two_mul_norm_sq (z : ℂ × ℝ) : eucSq z ≤ 2 * ‖z‖ ^ 2 := by
  have h1 : z.1.re ^ 2 + z.1.im ^ 2 = ‖z.1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h3 : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  dsimp only [eucSq]
  rw [h1]
  have h4 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_abs z.2, abs_nonneg z.2]
  have h5 : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z.1]
  linarith

theorem contDiff_eucSq : ContDiff ℝ ∞ eucSq :=
  (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add (contDiff_snd.pow 2)

/-- Smooth radial cutoff function on `ℂ × ℝ` equal to `1` on `eucSq z ≤ R²/4` and `0` on
`eucSq z ≥ R²/2`. -/
@[expose] noncomputable def bump (R : ℝ) (z : ℂ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * eucSq z / R ^ 2)

theorem bump_nonneg (R : ℝ) (z : ℂ × ℝ) : 0 ≤ bump R z :=
  Real.smoothTransition.nonneg _

theorem bump_le_one (R : ℝ) (z : ℂ × ℝ) : bump R z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem bump_eq_one_of_eucSq_le {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ} (hz : eucSq z ≤ R ^ 2 / 4) :
    bump R z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hR2 : 0 < R ^ 2 := by positivity
  have : 4 * eucSq z / R ^ 2 ≤ 1 := by rw [div_le_one hR2]; linarith
  linarith

theorem bump_eq_zero_of_eucSq_ge {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ} (hz : R ^ 2 / 2 ≤ eucSq z) :
    bump R z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hR2 : 0 < R ^ 2 := by positivity
  have : 2 ≤ 4 * eucSq z / R ^ 2 := by rw [le_div_iff₀ hR2]; linarith
  linarith

theorem contDiff_bump (R : ℝ) : ContDiff ℝ ∞ (bump R) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_eucSq).div_const (R ^ 2)))

private theorem bump_eventuallyEq_one_of_eucSq_lt {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ}
    (hz : eucSq z < R ^ 2 / 4) : bump R =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
  have hopen : IsOpen {u : ℂ × ℝ | eucSq u < R ^ 2 / 4} :=
    isOpen_lt contDiff_eucSq.continuous continuous_const
  filter_upwards [hopen.mem_nhds hz] with u hu
  exact bump_eq_one_of_eucSq_le hR hu.le

private theorem bump_eventuallyEq_zero_of_eucSq_gt {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ}
    (hz : R ^ 2 / 2 < eucSq z) : bump R =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
  have hopen : IsOpen {u : ℂ × ℝ | R ^ 2 / 2 < eucSq u} :=
    isOpen_lt continuous_const contDiff_eucSq.continuous
  filter_upwards [hopen.mem_nhds hz] with u hu
  exact bump_eq_zero_of_eucSq_ge hR hu.le

theorem bump_derivs_zero_of_eucSq_lt {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ}
    (hz : eucSq z < R ^ 2 / 4) :
    symHor1 (bump R) z = 0 ∧ symHor2 (bump R) z = 0 ∧ symRDeriv (bump R) z = 0 ∧
    symHor1 (symHor1 (bump R)) z = 0 ∧ symHor1 (symHor2 (bump R)) z = 0 ∧
    symHor2 (symHor1 (bump R)) z = 0 ∧ symHor2 (symHor2 (bump R)) z = 0 ∧
    symHor1 (symRDeriv (bump R)) z = 0 ∧ symHor2 (symRDeriv (bump R)) z = 0 := by
  have hopen : IsOpen {u : ℂ × ℝ | eucSq u < R ^ 2 / 4} :=
    isOpen_lt contDiff_eucSq.continuous continuous_const
  have hnhds := hopen.mem_nhds hz
  have hs1 : symHor1 (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symHor1_def]
    rw [(bump_eventuallyEq_one_of_eucSq_lt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  have hs2 : symHor2 (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symHor2_def]
    rw [(bump_eventuallyEq_one_of_eucSq_lt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  have hsR : symRDeriv (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symRDeriv_def]
    rw [(bump_eventuallyEq_one_of_eucSq_lt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨hs1.self_of_nhds, hs2.self_of_nhds, hsR.self_of_nhds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [symHor1_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl

theorem bump_derivs_zero_of_eucSq_gt {R : ℝ} (hR : 0 < R) {z : ℂ × ℝ}
    (hz : R ^ 2 / 2 < eucSq z) :
    symHor1 (bump R) z = 0 ∧ symHor2 (bump R) z = 0 ∧ symRDeriv (bump R) z = 0 ∧
    symHor1 (symHor1 (bump R)) z = 0 ∧ symHor1 (symHor2 (bump R)) z = 0 ∧
    symHor2 (symHor1 (bump R)) z = 0 ∧ symHor2 (symHor2 (bump R)) z = 0 ∧
    symHor1 (symRDeriv (bump R)) z = 0 ∧ symHor2 (symRDeriv (bump R)) z = 0 := by
  have hopen : IsOpen {u : ℂ × ℝ | R ^ 2 / 2 < eucSq u} :=
    isOpen_lt continuous_const contDiff_eucSq.continuous
  have hnhds := hopen.mem_nhds hz
  have hs1 : symHor1 (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symHor1_def]
    rw [(bump_eventuallyEq_zero_of_eucSq_gt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  have hs2 : symHor2 (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symHor2_def]
    rw [(bump_eventuallyEq_zero_of_eucSq_gt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  have hsR : symRDeriv (bump R) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnhds] with u hu
    dsimp only [symRDeriv_def]
    rw [(bump_eventuallyEq_zero_of_eucSq_gt hR hu).fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨hs1.self_of_nhds, hs2.self_of_nhds, hsR.self_of_nhds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [symHor1_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl

/-- Uniform `C¹`/`C²` bounds on `bump R` (and its horizontal/Reeb derivatives) on `ℂ × ℝ`. -/
theorem exists_bump_horiz_bounds {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ × ℝ,
      |symHor1 (bump R) z| ≤ B ∧ |symHor2 (bump R) z| ≤ B ∧ |symRDeriv (bump R) z| ≤ B ∧
      |symHor1 (symHor1 (bump R)) z| ≤ B ∧ |symHor1 (symHor2 (bump R)) z| ≤ B ∧
      |symHor2 (symHor1 (bump R)) z| ≤ B ∧ |symHor2 (symHor2 (bump R)) z| ≤ B ∧
      |symHor1 (symRDeriv (bump R)) z| ≤ B ∧ |symHor2 (symRDeriv (bump R)) z| ≤ B := by
  set K := Metric.closedBall (0 : ℂ × ℝ) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  have hcd := contDiff_bump R
  have h_s1 : ContDiff ℝ ∞ (symHor1 (bump R)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 hcd.contDiffAt
  have h_s2 : ContDiff ℝ ∞ (symHor2 (bump R)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 hcd.contDiffAt
  have h_sR : ContDiff ℝ ∞ (symRDeriv (bump R)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symRDeriv hcd.contDiffAt
  have h_s11 : ContDiff ℝ ∞ (symHor1 (symHor1 (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 h_s1.contDiffAt
  have h_s12 : ContDiff ℝ ∞ (symHor1 (symHor2 (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 h_s2.contDiffAt
  have h_s21 : ContDiff ℝ ∞ (symHor2 (symHor1 (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 h_s1.contDiffAt
  have h_s22 : ContDiff ℝ ∞ (symHor2 (symHor2 (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 h_s2.contDiffAt
  have h_s1R : ContDiff ℝ ∞ (symHor1 (symRDeriv (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 h_sR.contDiffAt
  have h_s2R : ContDiff ℝ ∞ (symHor2 (symRDeriv (bump R))) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 h_sR.contDiffAt
  have hmax : ∀ g : ℂ × ℝ → ℝ, Continuous g → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, |g z| ≤ M := by
    intro g hg
    obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hg.abs.continuousOn
    exact ⟨max 0 |g z₀|, le_max_left _ _, fun z hz ↦ (hz₀ hz).trans (le_max_right _ _)⟩
  obtain ⟨M1, hM1_nn, hM1⟩ := hmax _ h_s1.continuous
  obtain ⟨M2, hM2_nn, hM2⟩ := hmax _ h_s2.continuous
  obtain ⟨MR, hMR_nn, hMR⟩ := hmax _ h_sR.continuous
  obtain ⟨M11, hM11_nn, hM11⟩ := hmax _ h_s11.continuous
  obtain ⟨M12, hM12_nn, hM12⟩ := hmax _ h_s12.continuous
  obtain ⟨M21, hM21_nn, hM21⟩ := hmax _ h_s21.continuous
  obtain ⟨M22, hM22_nn, hM22⟩ := hmax _ h_s22.continuous
  obtain ⟨M1R, hM1R_nn, hM1R⟩ := hmax _ h_s1R.continuous
  obtain ⟨M2R, hM2R_nn, hM2R⟩ := hmax _ h_s2R.continuous
  set B := 1 + M1 + M2 + MR + M11 + M12 + M21 + M22 + M1R + M2R
  refine ⟨B, by linarith, fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · exact ⟨by linarith [hM1 z hz], by linarith [hM2 z hz], by linarith [hMR z hz],
      by linarith [hM11 z hz], by linarith [hM12 z hz], by linarith [hM21 z hz],
      by linarith [hM22 z hz], by linarith [hM1R z hz], by linarith [hM2R z hz]⟩
  · have hgt : R ^ 2 / 2 < eucSq z := by
      have hnz : R < ‖z‖ := by
        rw [mem_closedBall_zero_iff] at hz; push Not at hz; exact hz
      have hsq : R ^ 2 < ‖z‖ ^ 2 := by nlinarith
      nlinarith [norm_sq_le_eucSq z]
    obtain ⟨d1, d2, dR, d11, d12, d21, d22, d1R, d2R⟩ := bump_derivs_zero_of_eucSq_gt hR hgt
    rw [d1, d2, dR, d11, d12, d21, d22, d1R, d2R, abs_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Exponent of the model contact Gaussian on `ℂ × ℝ`. -/
@[expose] noncomputable def gaussPhase (k : ℝ) (z : ℂ × ℝ) : ℂ :=
  Complex.I * (k : ℂ) * (z.2 : ℂ) -
    ((k / 4 : ℂ) * ((z.1.re ^ 2 + z.1.im ^ 2 : ℝ) : ℂ) +
      (k / 2 : ℂ) * ((z.2 ^ 2 : ℝ) : ℂ))

theorem gaussPhase_def (k : ℝ) (z : ℂ × ℝ) :
    gaussPhase k z = Complex.I * (k : ℂ) * (z.2 : ℂ) -
      ((k / 4 : ℂ) * ((z.1.re ^ 2 + z.1.im ^ 2 : ℝ) : ℂ) +
        (k / 2 : ℂ) * ((z.2 ^ 2 : ℝ) : ℂ)) := rfl

/-- Model contact Gaussian `exp (i k t - (k/4)|w|² - (k/2)t²)` on `ℂ × ℝ`. -/
@[expose] noncomputable def gauss (k : ℝ) (z : ℂ × ℝ) : ℂ :=
  Complex.exp (gaussPhase k z)

theorem gauss_def (k : ℝ) (z : ℂ × ℝ) : gauss k z = Complex.exp (gaussPhase k z) := rfl

theorem contDiff_gaussPhase (k : ℝ) : ContDiff ℝ ∞ (gaussPhase k) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ ((z.1.re ^ 2 + z.1.im ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2))
  have h3 : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ ((z.2 ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.pow 2)
  exact (contDiff_const.mul h1).sub ((contDiff_const.mul h2).add (contDiff_const.mul h3))

theorem contDiff_gauss (k : ℝ) : ContDiff ℝ ∞ (gauss k) :=
  Complex.contDiff_exp.comp (contDiff_gaussPhase k)

theorem norm_gauss (k : ℝ) (z : ℂ × ℝ) :
    ‖gauss k z‖ = Real.exp (-(k / 4) * (z.1.re ^ 2 + z.1.im ^ 2) - (k / 2) * z.2 ^ 2) := by
  rw [gauss, Complex.norm_exp]
  congr 1
  simp only [gaussPhase, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.ofReal_re]
  ring

theorem norm_gauss_le {k : ℝ} (hk : 0 ≤ k) (z : ℂ × ℝ) :
    ‖gauss k z‖ ≤ Real.exp (-(k / 4) * eucSq z) := by
  rw [norm_gauss]
  apply Real.exp_le_exp.mpr
  dsimp only [eucSq]
  nlinarith [sq_nonneg z.2]

/-- Absorption of powers of `√k ‖z‖` into the model contact Gaussian `‖gauss k z‖`. -/
theorem gauss_poly_absorb {k : ℝ} (hk : 0 ≤ k) (z : ℂ × ℝ) :
    ‖gauss k z‖ ≤ Real.exp (-(k / 8) * eucSq z) ∧
    Real.sqrt k * ‖z‖ * ‖gauss k z‖ ≤ 5 * Real.exp (-(k / 8) * eucSq z) ∧
    k * ‖z‖ ^ 2 * ‖gauss k z‖ ≤ 8 * Real.exp (-(k / 8) * eucSq z) ∧
    k * Real.sqrt k * ‖z‖ ^ 3 * ‖gauss k z‖ ≤ 68 * Real.exp (-(k / 8) * eucSq z) := by
  set u := Real.sqrt k * ‖z‖
  have hu : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = k * ‖z‖ ^ 2 := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt hk]
  have hu3 : u ^ 3 = k * Real.sqrt k * ‖z‖ ^ 3 := by
    dsimp only [u]
    have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk
    calc (Real.sqrt k * ‖z‖) ^ 3
        = (Real.sqrt k * Real.sqrt k) * Real.sqrt k * ‖z‖ ^ 3 := by ring
      _ = k * Real.sqrt k * ‖z‖ ^ 3 := by rw [hsq]
  have hsplit : ‖gauss k z‖ ≤ Real.exp (-(u ^ 2 / 8)) * Real.exp (-(k / 8) * eucSq z) := by
    calc ‖gauss k z‖ ≤ Real.exp (-(k / 4) * eucSq z) := norm_gauss_le hk z
      _ = Real.exp (-(k / 8) * eucSq z) * Real.exp (-(k / 8) * eucSq z) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(u ^ 2 / 8)) * Real.exp (-(k / 8) * eucSq z) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply Real.exp_le_exp.mpr
            rw [hu2]
            nlinarith [norm_sq_le_eucSq z]
  have h0 : ‖gauss k z‖ ≤ Real.exp (-(k / 8) * eucSq z) := by
    calc ‖gauss k z‖ ≤ Real.exp (-(k / 4) * eucSq z) := norm_gauss_le hk z
      _ ≤ Real.exp (-(k / 8) * eucSq z) := by
            apply Real.exp_le_exp.mpr; nlinarith [eucSq_nonneg z]
  have hpow1 : u * Real.exp (-(u ^ 2 / 8)) ≤ 5 := by
    have h := PaperLib.Real.pow_two_mul_add_one_mul_exp_neg_mul_sq_le
      (a := (1 / 8 : ℝ)) (u := u) (by norm_num) 0
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Nat.factorial_one] at h
    norm_num at h
    rw [show u ^ 2 / 8 = (1 / 8 : ℝ) * u ^ 2 by ring]
    linarith
  have hpow2 : u ^ 2 * Real.exp (-(u ^ 2 / 8)) ≤ 8 := by
    have h := PaperLib.Real.pow_two_mul_exp_neg_mul_sq_le
      (a := (1 / 8 : ℝ)) (u := u) (by norm_num) 1
    simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h
    norm_num at h
    rw [show u ^ 2 / 8 = (1 / 8 : ℝ) * u ^ 2 by ring]
    exact h
  have hpow3 : u ^ 3 * Real.exp (-(u ^ 2 / 8)) ≤ 68 := by
    have h := PaperLib.Real.pow_two_mul_add_one_mul_exp_neg_mul_sq_le
      (a := (1 / 8 : ℝ)) (u := u) (by norm_num) 1
    norm_num [Nat.factorial] at h
    rw [show u ^ 2 / 8 = (1 / 8 : ℝ) * u ^ 2 by ring]
    exact h
  refine ⟨h0, ?_, ?_, ?_⟩
  · calc u * ‖gauss k z‖
        ≤ u * (Real.exp (-(u ^ 2 / 8)) * Real.exp (-(k / 8) * eucSq z)) :=
            mul_le_mul_of_nonneg_left hsplit hu
      _ = (u * Real.exp (-(u ^ 2 / 8))) * Real.exp (-(k / 8) * eucSq z) := by ring
      _ ≤ 5 * Real.exp (-(k / 8) * eucSq z) :=
            mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
  · rw [← hu2]
    calc u ^ 2 * ‖gauss k z‖
        ≤ u ^ 2 * (Real.exp (-(u ^ 2 / 8)) * Real.exp (-(k / 8) * eucSq z)) :=
            mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (u ^ 2 * Real.exp (-(u ^ 2 / 8))) * Real.exp (-(k / 8) * eucSq z) := by ring
      _ ≤ 8 * Real.exp (-(k / 8) * eucSq z) :=
            mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
  · rw [← hu3]
    calc u ^ 3 * ‖gauss k z‖
        ≤ u ^ 3 * (Real.exp (-(u ^ 2 / 8)) * Real.exp (-(k / 8) * eucSq z)) :=
            mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (u ^ 3 * Real.exp (-(u ^ 2 / 8))) * Real.exp (-(k / 8) * eucSq z) := by ring
      _ ≤ 68 * Real.exp (-(k / 8) * eucSq z) :=
            mul_le_mul_of_nonneg_right hpow3 (Real.exp_pos _).le

/-- Exact Fréchet derivative of `gaussPhase k` at `z` in direction `v`. -/
theorem fderiv_gaussPhase_apply (k : ℝ) (z v : ℂ × ℝ) :
    fderiv ℝ (gaussPhase k) z v =
      (Complex.I * (k : ℂ) - (k : ℂ) * (z.2 : ℂ)) * (v.2 : ℂ) -
        (k / 2 : ℂ) * ((z.1.re * v.1.re + z.1.im * v.1.im : ℝ) : ℂ) := by
  have ht : HasFDerivAt (fun u : ℂ × ℝ ↦ (u.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have hre : HasFDerivAt (fun u : ℂ × ℝ ↦ u.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have him : HasFDerivAt (fun u : ℂ × ℝ ↦ u.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have hts : HasFDerivAt (fun u : ℂ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have hw2 := Complex.ofRealCLM.hasFDerivAt.comp z ((hre.pow 2).add (him.pow 2))
  have ht2 := Complex.ofRealCLM.hasFDerivAt.comp z (hts.pow 2)
  have h1 := ((ContinuousLinearMap.mul ℝ ℂ (Complex.I * (k : ℂ))).hasFDerivAt.comp z ht)
  have h2 := ((ContinuousLinearMap.mul ℝ ℂ (k / 4 : ℂ)).hasFDerivAt.comp z hw2)
  have h3 := ((ContinuousLinearMap.mul ℝ ℂ (k / 2 : ℂ)).hasFDerivAt.comp z ht2)
  have hall : HasFDerivAt (gaussPhase k) _ z := h1.sub (h2.add h3)
  rw [hall.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.ofRealCLM_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    Complex.reCLM_apply, Complex.imCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- First horizontal logarithmic derivative polynomial of `gauss k`. -/
noncomputable def gaussP1 (k : ℝ) (z : ℂ × ℝ) : ℂ :=
  -(k / 2 : ℂ) * starRingEnd ℂ z.1 - (k / 2 : ℂ) * (z.1.im : ℂ) * (z.2 : ℂ)

/-- Second horizontal logarithmic derivative polynomial of `gauss k`. -/
noncomputable def gaussP2 (k : ℝ) (z : ℂ × ℝ) : ℂ :=
  -Complex.I * (k / 2 : ℂ) * starRingEnd ℂ z.1 + (k / 2 : ℂ) * (z.1.re : ℂ) * (z.2 : ℂ)

theorem fderiv_gauss_apply (k : ℝ) (z v : ℂ × ℝ) :
    fderiv ℝ (gauss k) z v = fderiv ℝ (gaussPhase k) z v * gauss k z := by
  have hexp : HasFDerivAt Complex.exp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (gaussPhase k z))) (gaussPhase k z) := by
    have h := (Complex.hasDerivAt_exp (gaussPhase k z)).hasFDerivAt.restrictScalars ℝ
    convert h using 1
    ext w
    simp [mul_comm]
  have hcomp : HasFDerivAt (gauss k) _ z :=
    hexp.comp z ((contDiff_gaussPhase k).differentiable (by simp) z).hasFDerivAt
  rw [hcomp.fderiv]
  simp [gauss, mul_comm]

theorem symHor1_gauss (k : ℝ) (z : ℂ × ℝ) :
    symHor1 (gauss k) z = gaussP1 k z * gauss k z := by
  dsimp only [symHor1_def]
  rw [fderiv_gauss_apply, fderiv_gaussPhase_apply]
  congr 1
  apply Complex.ext <;> simp [gaussP1, symX_def] <;> ring

theorem symHor2_gauss (k : ℝ) (z : ℂ × ℝ) :
    symHor2 (gauss k) z = gaussP2 k z * gauss k z := by
  dsimp only [symHor2_def]
  rw [fderiv_gauss_apply, fderiv_gaussPhase_apply]
  congr 1
  apply Complex.ext <;> simp [gaussP2, symY_def] <;> ring

theorem symDbar_gauss (k : ℝ) (z : ℂ × ℝ) :
    symDbar (gauss k) z = (Complex.I * (k / 4 : ℂ) * z.1 * (z.2 : ℂ)) * gauss k z := by
  dsimp only [symDbar_def]
  rw [symHor1_gauss, symHor2_gauss]
  have halg : (1 / 2 : ℂ) * (gaussP1 k z + Complex.I * gaussP2 k z) =
      Complex.I * (k / 4 : ℂ) * z.1 * (z.2 : ℂ) := by
    apply Complex.ext <;> simp [gaussP1, gaussP2] <;> ring
  calc (1 / 2 : ℂ) * (gaussP1 k z * gauss k z + Complex.I * (gaussP2 k z * gauss k z))
      = ((1 / 2 : ℂ) * (gaussP1 k z + Complex.I * gaussP2 k z)) * gauss k z := by ring
    _ = _ := by rw [halg]

theorem symReebErr_gauss (k : ℝ) (z : ℂ × ℝ) :
    symReebErr k (gauss k) z = (-(k : ℂ) * (z.2 : ℂ)) * gauss k z := by
  dsimp only [symReebErr_def, symRDeriv_def]
  rw [fderiv_gauss_apply, fderiv_gaussPhase_apply]
  simp only [symR_def, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, Complex.ofReal_zero,
    sub_zero, Complex.ofReal_one, mul_one]
  ring

private theorem contDiff_gaussP1 (k : ℝ) : ContDiff ℝ ∞ (gaussP1 k) := by
  have hconj : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ starRingEnd ℂ z.1) :=
    Complex.conjCLE.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (z.1.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul hconj).sub ((contDiff_const.mul him).mul ht)

private theorem contDiff_gaussP2 (k : ℝ) : ContDiff ℝ ∞ (gaussP2 k) := by
  have hconj : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ starRingEnd ℂ z.1) :=
    Complex.conjCLE.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (z.1.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun z : ℂ × ℝ ↦ (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul hconj).add ((contDiff_const.mul hre).mul ht)

private theorem norm_gaussP_le {k : ℝ} (hk : 0 ≤ k) {z : ℂ × ℝ} (hz : ‖z‖ ≤ 1) :
    ‖gaussP1 k z‖ ≤ k * ‖z‖ ∧ ‖gaussP2 k z‖ ≤ k * ‖z‖ := by
  have hw : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have ht : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  have hre : |z.1.re| ≤ ‖z‖ := (Complex.abs_re_le_norm z.1).trans hw
  have him : |z.1.im| ≤ ‖z‖ := (Complex.abs_im_le_norm z.1).trans hw
  have hk2 : ‖(k / 2 : ℂ)‖ = k / 2 := by
    rw [show (k / 2 : ℂ) = ((k / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hsq : ‖z‖ * ‖z‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  constructor
  · dsimp only [gaussP1]
    calc ‖-(k / 2 : ℂ) * starRingEnd ℂ z.1 - (k / 2 : ℂ) * (z.1.im : ℂ) * (z.2 : ℂ)‖
        ≤ ‖-(k / 2 : ℂ) * starRingEnd ℂ z.1‖ + ‖(k / 2 : ℂ) * (z.1.im : ℂ) * (z.2 : ℂ)‖ :=
          norm_sub_le _ _
      _ = (k / 2) * ‖z.1‖ + (k / 2) * |z.1.im| * |z.2| := by
          simp only [norm_mul, norm_neg, hk2, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ (k / 2) * ‖z‖ + (k / 2) * (‖z‖ * ‖z‖) := by
          have h1 : (k / 2) * ‖z.1‖ ≤ (k / 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_left hw (by linarith)
          have h2 : |z.1.im| * |z.2| ≤ ‖z‖ * ‖z‖ :=
            mul_le_mul him ht (abs_nonneg _) (norm_nonneg _)
          have h3 : (k / 2) * (|z.1.im| * |z.2|) ≤ (k / 2) * (‖z‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          linarith
      _ ≤ k * ‖z‖ := by nlinarith
  · dsimp only [gaussP2]
    calc ‖-Complex.I * (k / 2 : ℂ) * starRingEnd ℂ z.1 + (k / 2 : ℂ) * (z.1.re : ℂ) * (z.2 : ℂ)‖
        ≤ ‖-Complex.I * (k / 2 : ℂ) * starRingEnd ℂ z.1‖ +
          ‖(k / 2 : ℂ) * (z.1.re : ℂ) * (z.2 : ℂ)‖ := norm_add_le _ _
      _ = (k / 2) * ‖z.1‖ + (k / 2) * |z.1.re| * |z.2| := by
          simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, hk2, Complex.norm_conj,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (k / 2) * ‖z‖ + (k / 2) * (‖z‖ * ‖z‖) := by
          have h1 : (k / 2) * ‖z.1‖ ≤ (k / 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_left hw (by linarith)
          have h2 : |z.1.re| * |z.2| ≤ ‖z‖ * ‖z‖ :=
            mul_le_mul hre ht (abs_nonneg _) (norm_nonneg _)
          have h3 : (k / 2) * (|z.1.re| * |z.2|) ≤ (k / 2) * (‖z‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          linarith
      _ ≤ k * ‖z‖ := by nlinarith

private theorem fderiv_gaussP_bounds {k : ℝ} (hk : 0 ≤ k) {z : ℂ × ℝ} (hz : ‖z‖ ≤ 1) :
    ‖symHor1 (gaussP1 k) z‖ ≤ 2 * k ∧ ‖symHor2 (gaussP1 k) z‖ ≤ 2 * k ∧
    ‖symHor1 (gaussP2 k) z‖ ≤ 2 * k ∧ ‖symHor2 (gaussP2 k) z‖ ≤ 2 * k := by
  have hw : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have ht : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  have hre : |z.1.re| ≤ ‖z‖ := (Complex.abs_re_le_norm z.1).trans hw
  have him : |z.1.im| ≤ ‖z‖ := (Complex.abs_im_le_norm z.1).trans hw
  have hk2 : ‖(k / 2 : ℂ)‖ = k / 2 := by
    rw [show (k / 2 : ℂ) = ((k / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hconj : HasFDerivAt (fun u : ℂ × ℝ ↦ starRingEnd ℂ u.1)
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have hre_c : HasFDerivAt (fun u : ℂ × ℝ ↦ (u.1.re : ℂ))
      ((Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) z :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have him_c : HasFDerivAt (fun u : ℂ × ℝ ↦ (u.1.im : ℂ))
      ((Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) z :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have ht_c : HasFDerivAt (fun u : ℂ × ℝ ↦ (u.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have hP1 : ∀ v : ℂ × ℝ, fderiv ℝ (gaussP1 k) z v =
      -(k / 2 : ℂ) * starRingEnd ℂ v.1 -
        (k / 2 : ℂ) * ((z.1.im : ℂ) * (v.2 : ℂ) + (z.2 : ℂ) * (v.1.im : ℂ)) := by
    intro v
    have h1 := (ContinuousLinearMap.mul ℝ ℂ (-(k / 2 : ℂ))).hasFDerivAt.comp z hconj
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (k / 2 : ℂ)).hasFDerivAt.comp z (him_c.mul ht_c)
    have heq : gaussP1 k =
        ((ContinuousLinearMap.mul ℝ ℂ (-(k / 2 : ℂ))) ∘ fun u : ℂ × ℝ ↦ starRingEnd ℂ u.1) -
        ((ContinuousLinearMap.mul ℝ ℂ (k / 2 : ℂ)) ∘
          ((fun u : ℂ × ℝ ↦ (u.1.im : ℂ)) * fun u : ℂ × ℝ ↦ (u.2 : ℂ))) := by
      funext u; simp [gaussP1, mul_assoc]
    rw [heq, (h1.sub h2).fderiv]
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hP2 : ∀ v : ℂ × ℝ, fderiv ℝ (gaussP2 k) z v =
      -Complex.I * (k / 2 : ℂ) * starRingEnd ℂ v.1 +
        (k / 2 : ℂ) * ((z.1.re : ℂ) * (v.2 : ℂ) + (z.2 : ℂ) * (v.1.re : ℂ)) := by
    intro v
    have h1 := (ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (k / 2 : ℂ))).hasFDerivAt.comp z hconj
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (k / 2 : ℂ)).hasFDerivAt.comp z (hre_c.mul ht_c)
    have heq : gaussP2 k =
        ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I * (k / 2 : ℂ))) ∘
          fun u : ℂ × ℝ ↦ starRingEnd ℂ u.1) +
        ((ContinuousLinearMap.mul ℝ ℂ (k / 2 : ℂ)) ∘
          ((fun u : ℂ × ℝ ↦ (u.1.re : ℂ)) * fun u : ℂ × ℝ ↦ (u.2 : ℂ))) := by
      funext u; simp [gaussP2, mul_assoc]
    rw [heq, (h1.add h2).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, smul_eq_mul]
  have hbd : ∀ (c1 : ℂ) (a b : ℝ) (v : ℂ × ℝ),
      ‖c1‖ = 1 → |a| ≤ 1 → |b| ≤ 1 → ‖v.1‖ ≤ 1 → |v.2| ≤ 1 →
      ‖c1 * (k / 2 : ℂ) * starRingEnd ℂ v.1‖ +
        ‖(k / 2 : ℂ) * ((a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.im : ℂ))‖ ≤ 2 * k := by
    intro c1 a b v hc1 ha hb hv1 hv2
    have h1 : ‖c1 * (k / 2 : ℂ) * starRingEnd ℂ v.1‖ ≤ k / 2 := by
      simp only [norm_mul, hc1, one_mul, hk2, Complex.norm_conj]
      nlinarith
    have h2 : ‖(k / 2 : ℂ) * ((a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.im : ℂ))‖ ≤ k := by
      rw [norm_mul, hk2]
      have htri : ‖(a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.im : ℂ)‖ ≤ 2 := by
        calc _ ≤ ‖(a : ℂ) * (v.2 : ℂ)‖ + ‖(b : ℂ) * (v.1.im : ℂ)‖ := norm_add_le _ _
          _ = |a| * |v.2| + |b| * |v.1.im| := by
                simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul ha hv2 (abs_nonneg _) zero_le_one)
                (mul_le_mul hb ((Complex.abs_im_le_norm v.1).trans hv1) (abs_nonneg _) zero_le_one)
          _ = 2 := by norm_num
      nlinarith
    linarith
  have hbd' : ∀ (c1 : ℂ) (a b : ℝ) (v : ℂ × ℝ),
      ‖c1‖ = 1 → |a| ≤ 1 → |b| ≤ 1 → ‖v.1‖ ≤ 1 → |v.2| ≤ 1 →
      ‖c1 * (k / 2 : ℂ) * starRingEnd ℂ v.1‖ +
        ‖(k / 2 : ℂ) * ((a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.re : ℂ))‖ ≤ 2 * k := by
    intro c1 a b v hc1 ha hb hv1 hv2
    have h1 : ‖c1 * (k / 2 : ℂ) * starRingEnd ℂ v.1‖ ≤ k / 2 := by
      simp only [norm_mul, hc1, one_mul, hk2, Complex.norm_conj]
      nlinarith
    have h2 : ‖(k / 2 : ℂ) * ((a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.re : ℂ))‖ ≤ k := by
      rw [norm_mul, hk2]
      have htri : ‖(a : ℂ) * (v.2 : ℂ) + (b : ℂ) * (v.1.re : ℂ)‖ ≤ 2 := by
        calc _ ≤ ‖(a : ℂ) * (v.2 : ℂ)‖ + ‖(b : ℂ) * (v.1.re : ℂ)‖ := norm_add_le _ _
          _ = |a| * |v.2| + |b| * |v.1.re| := by
                simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul ha hv2 (abs_nonneg _) zero_le_one)
                (mul_le_mul hb ((Complex.abs_re_le_norm v.1).trans hv1) (abs_nonneg _) zero_le_one)
          _ = 2 := by norm_num
      nlinarith
    linarith
  have hX1 : ‖(symX z).1‖ ≤ 1 := by simp [symX_def]
  have hX2 : |(symX z).2| ≤ 1 := by
    simp only [symX_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [him.trans hz]
  have hY1 : ‖(symY z).1‖ ≤ 1 := by simp [symY_def]
  have hY2 : |(symY z).2| ≤ 1 := by
    simp only [symY_def, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hre.trans hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [symHor1_def]; rw [hP1]
    have h := hbd (-1) z.1.im z.2 (symX z) (by simp) (him.trans hz) (ht.trans hz) hX1 hX2
    simpa [neg_one_mul] using (norm_sub_le _ _).trans h
  · dsimp only [symHor2_def]; rw [hP1]
    have h := hbd (-1) z.1.im z.2 (symY z) (by simp) (him.trans hz) (ht.trans hz) hY1 hY2
    simpa [neg_one_mul] using (norm_sub_le _ _).trans h
  · dsimp only [symHor1_def]; rw [hP2]
    have h := hbd' (-Complex.I) z.1.re z.2 (symX z) (by simp) (hre.trans hz) (ht.trans hz) hX1 hX2
    exact (norm_add_le _ _).trans h
  · dsimp only [symHor2_def]; rw [hP2]
    have h := hbd' (-Complex.I) z.1.re z.2 (symY z) (by simp) (hre.trans hz) (ht.trans hz) hY1 hY2
    exact (norm_add_le _ _).trans h

/-- Weighted Gaussian derivative bounds on `‖z‖ ≤ 1` for `1 ≤ k`, simultaneously controlling both
the unweighted `gauss k` and the `√k ‖z‖`-weighted derivatives needed for `peakModel1`. -/
theorem gauss_model_bounds_weighted {k : ℝ} (hk : 1 ≤ k) {z : ℂ × ℝ} (hz : ‖z‖ ≤ 1) :
    let wgt := 1 + Real.sqrt k * ‖z‖
    let E := Real.exp (-(k / 8) * eucSq z)
    wgt * ‖gauss k z‖ ≤ 6 * E ∧
    wgt * ‖symHor1 (gauss k) z‖ ≤ 13 * Real.sqrt k * E ∧
    wgt * ‖symHor2 (gauss k) z‖ ≤ 13 * Real.sqrt k * E ∧
    wgt * ‖symDbar (gauss k) z‖ ≤ 20 * E ∧
    wgt * ‖symReebErr k (gauss k) z‖ ≤ 13 * Real.sqrt k * E ∧
    wgt * ‖symHor1 (symReebErr k (gauss k)) z‖ ≤ 90 * k * E ∧
    wgt * ‖symHor2 (symReebErr k (gauss k)) z‖ ≤ 90 * k * E ∧
    wgt * ‖symHor1 (symHor1 (gauss k)) z‖ ≤ 90 * k * E ∧
    wgt * ‖symHor1 (symHor2 (gauss k)) z‖ ≤ 90 * k * E ∧
    wgt * ‖symHor2 (symHor1 (gauss k)) z‖ ≤ 90 * k * E ∧
    wgt * ‖symHor2 (symHor2 (gauss k)) z‖ ≤ 90 * k * E := by
  intro wgt E
  have hk0 : 0 ≤ k := by linarith
  have hsqk_ge : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
  have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0
  have hwgt_nn : 0 ≤ wgt := by dsimp [wgt]; positivity
  obtain ⟨h0, h1, h2, h3⟩ := gauss_poly_absorb hk0 z
  have hP := norm_gaussP_le hk0 hz
  have hdP := fderiv_gaussP_bounds hk0 hz
  have hw : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have ht : |z.2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le z
  have hre : |z.1.re| ≤ ‖z‖ := (Complex.abs_re_le_norm z.1).trans hw
  have him : |z.1.im| ≤ ‖z‖ := (Complex.abs_im_le_norm z.1).trans hw
  have hgn : 0 ≤ ‖gauss k z‖ := norm_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h0_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hb0 : wgt * ‖gauss k z‖ ≤ 6 * E := by
    have hlin : wgt * ‖gauss k z‖ = ‖gauss k z‖ + Real.sqrt k * ‖z‖ * ‖gauss k z‖ := by
      dsimp only [wgt]; ring
    linarith
  have hwgt_k1 : wgt * (k * ‖z‖ * ‖gauss k z‖) ≤ 13 * Real.sqrt k * E := by
    have hexp : wgt * (k * ‖z‖ * ‖gauss k z‖) =
        Real.sqrt k * (Real.sqrt k * ‖z‖ * ‖gauss k z‖) +
          Real.sqrt k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by
      dsimp only [wgt]; calc
        (1 + Real.sqrt k * ‖z‖) * (k * ‖z‖ * ‖gauss k z‖)
            = (Real.sqrt k * Real.sqrt k) * ‖z‖ * ‖gauss k z‖ +
              Real.sqrt k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by rw [hsqk]; ring
        _ = _ := by ring
    rw [hexp]
    have ha := mul_le_mul_of_nonneg_left h1 h0_nn
    have hb := mul_le_mul_of_nonneg_left h2 h0_nn
    linarith
  have hwgt_k1_le_k : wgt * (k * ‖z‖ * ‖gauss k z‖) ≤ 13 * k * E := by
    have hle : Real.sqrt k ≤ k := by
      calc Real.sqrt k = Real.sqrt k * 1 := (mul_one _).symm
        _ ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_left hsqk_ge h0_nn
        _ = k := hsqk
    calc wgt * (k * ‖z‖ * ‖gauss k z‖) ≤ 13 * Real.sqrt k * E := hwgt_k1
      _ ≤ 13 * k * E := by
          have := mul_le_mul_of_nonneg_right hle hE
          linarith
  have hwgt_k2 : wgt * (k * (k * ‖z‖ ^ 2 * ‖gauss k z‖)) ≤ 76 * k * E := by
    have hexp : wgt * (k * (k * ‖z‖ ^ 2 * ‖gauss k z‖)) =
        k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) + k * (k * Real.sqrt k * ‖z‖ ^ 3 * ‖gauss k z‖) := by
      dsimp only [wgt]; ring
    rw [hexp]
    have ha := mul_le_mul_of_nonneg_left h2 hk0
    have hb := mul_le_mul_of_nonneg_left h3 hk0
    linarith
  have hb_s1 : wgt * ‖symHor1 (gauss k) z‖ ≤ 13 * Real.sqrt k * E := by
    rw [symHor1_gauss, norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP.1 hgn) hwgt_nn).trans hwgt_k1
  have hb_s2 : wgt * ‖symHor2 (gauss k) z‖ ≤ 13 * Real.sqrt k * E := by
    rw [symHor2_gauss, norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP.2 hgn) hwgt_nn).trans hwgt_k1
  have hb_dbar : wgt * ‖symDbar (gauss k) z‖ ≤ 20 * E := by
    rw [symDbar_gauss, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      show (k / 4 : ℂ) = ((k / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hprod : ‖z.1‖ * |z.2| ≤ ‖z‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hw ht (abs_nonneg _) (norm_nonneg _)
    have h1' : k / 4 * ‖z.1‖ * |z.2| * ‖gauss k z‖ ≤ (1 / 4) * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by
      have hmul := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ k / 4)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hgn
      linarith
    have h2' : wgt * ((1 / 4) * (k * ‖z‖ ^ 2 * ‖gauss k z‖)) =
        (1 / 4) * (k * ‖z‖ ^ 2 * ‖gauss k z‖) +
          (1 / 4) * (k * Real.sqrt k * ‖z‖ ^ 3 * ‖gauss k z‖) := by
      dsimp only [wgt]; ring
    have h3' := mul_le_mul_of_nonneg_left h1' hwgt_nn
    linarith
  have hb_R : wgt * ‖symReebErr k (gauss k) z‖ ≤ 13 * Real.sqrt k * E := by
    rw [symReebErr_gauss, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0]
    have h1' : k * |z.2| * ‖gauss k z‖ ≤ k * ‖z‖ * ‖gauss k z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hk0) hgn
    exact (mul_le_mul_of_nonneg_left h1' hwgt_nn).trans hwgt_k1
  have hkt_diff : DifferentiableAt ℝ (fun u : ℂ × ℝ ↦ -(k : ℂ) * (u.2 : ℂ)) z :=
    ((ContinuousLinearMap.mul ℝ ℂ (-(k : ℂ))).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))).differentiableAt
  have hkt_fd : ∀ v : ℂ × ℝ,
      fderiv ℝ (fun u : ℂ × ℝ ↦ -(k : ℂ) * (u.2 : ℂ)) z v = -(k : ℂ) * (v.2 : ℂ) := fun v ↦ by
    have h : HasFDerivAt (fun u : ℂ × ℝ ↦ -(k : ℂ) * (u.2 : ℂ))
        ((ContinuousLinearMap.mul ℝ ℂ (-(k : ℂ))).comp
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) z :=
      ((ContinuousLinearMap.mul ℝ ℂ (-(k : ℂ))).comp
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))).hasFDerivAt
    rw [h.fderiv]; rfl
  have hR_eq : symReebErr k (gauss k) = fun u ↦ (-(k : ℂ) * (u.2 : ℂ)) * gauss k u :=
    funext (symReebErr_gauss k)
  have hgd : DifferentiableAt ℝ (gauss k) z := (contDiff_gauss k).differentiable (by simp) z
  have hkE : 0 ≤ k * E := mul_nonneg hk0 hE
  have hb_s1R : wgt * ‖symHor1 (symReebErr k (gauss k)) z‖ ≤ 90 * k * E := by
    rw [hR_eq, symHor1_mul hkt_diff hgd, symHor1_def, hkt_fd, symHor1_gauss]
    have ht1 : ‖-(k : ℂ) * ((symX z).2 : ℂ) * gauss k z‖ ≤ k * ‖z‖ * ‖gauss k z‖ := by
      simp only [symX_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk0,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1' : |z.1.im| / 2 ≤ ‖z‖ := by linarith [abs_nonneg z.1.im]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hk0) hgn
    have ht2 : ‖-(k : ℂ) * (z.2 : ℂ) * (gaussP1 k z * gauss k z)‖ ≤
        k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
      have h1' : |z.2| * ‖gaussP1 k z‖ ≤ k * ‖z‖ ^ 2 := by
        calc |z.2| * ‖gaussP1 k z‖ ≤ ‖z‖ * (k * ‖z‖) :=
              mul_le_mul ht hP.1 (norm_nonneg _) (norm_nonneg _)
          _ = k * ‖z‖ ^ 2 := by ring
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hk0) hgn
      linarith
    have htri := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) hwgt_nn
    linarith [mul_add wgt (k * ‖z‖ * ‖gauss k z‖) (k * (k * ‖z‖ ^ 2 * ‖gauss k z‖))]
  have hb_s2R : wgt * ‖symHor2 (symReebErr k (gauss k)) z‖ ≤ 90 * k * E := by
    rw [hR_eq, symHor2_mul hkt_diff hgd, symHor2_def, hkt_fd, symHor2_gauss]
    have ht1 : ‖-(k : ℂ) * ((symY z).2 : ℂ) * gauss k z‖ ≤ k * ‖z‖ * ‖gauss k z‖ := by
      simp only [symY_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk0,
        abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1' : |z.1.re| / 2 ≤ ‖z‖ := by linarith [abs_nonneg z.1.re]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hk0) hgn
    have ht2 : ‖-(k : ℂ) * (z.2 : ℂ) * (gaussP2 k z * gauss k z)‖ ≤
        k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
      have h1' : |z.2| * ‖gaussP2 k z‖ ≤ k * ‖z‖ ^ 2 := by
        calc |z.2| * ‖gaussP2 k z‖ ≤ ‖z‖ * (k * ‖z‖) :=
              mul_le_mul ht hP.2 (norm_nonneg _) (norm_nonneg _)
          _ = k * ‖z‖ ^ 2 := by ring
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hk0) hgn
      linarith
    have htri := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) hwgt_nn
    linarith [mul_add wgt (k * ‖z‖ * ‖gauss k z‖) (k * (k * ‖z‖ ^ 2 * ‖gauss k z‖))]
  have hb_2nd : ∀ (dP P Q : ℂ), ‖dP‖ ≤ 2 * k → ‖P‖ ≤ k * ‖z‖ → ‖Q‖ ≤ k * ‖z‖ →
      wgt * ‖dP * gauss k z + P * (Q * gauss k z)‖ ≤ 90 * k * E := by
    intro dP P Q hdP_le hP_le hQ_le
    have ht1 : ‖dP * gauss k z‖ ≤ 2 * k * ‖gauss k z‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hdP_le hgn
    have ht2 : ‖P * (Q * gauss k z)‖ ≤ k * (k * ‖z‖ ^ 2 * ‖gauss k z‖) := by
      rw [norm_mul, norm_mul]
      have h1' : ‖P‖ * ‖Q‖ ≤ k * k * ‖z‖ ^ 2 := by
        calc ‖P‖ * ‖Q‖ ≤ (k * ‖z‖) * (k * ‖z‖) :=
              mul_le_mul hP_le hQ_le (norm_nonneg _) (by positivity)
          _ = k * k * ‖z‖ ^ 2 := by ring
      have h2' := mul_le_mul_of_nonneg_right h1' hgn
      linarith
    have htri := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) hwgt_nn
    have hle1 : wgt * (2 * k * ‖gauss k z‖) ≤ 12 * k * E := by
      have hmul := mul_le_mul_of_nonneg_left hb0 (by linarith : (0 : ℝ) ≤ 2 * k)
      linarith
    linarith [mul_add wgt (2 * k * ‖gauss k z‖) (k * (k * ‖z‖ ^ 2 * ‖gauss k z‖))]
  have hP1d : DifferentiableAt ℝ (gaussP1 k) z := (contDiff_gaussP1 k).differentiable (by simp) z
  have hP2d : DifferentiableAt ℝ (gaussP2 k) z := (contDiff_gaussP2 k).differentiable (by simp) z
  have hs1_eq : symHor1 (gauss k) = fun u ↦ gaussP1 k u * gauss k u := funext (symHor1_gauss k)
  have hs2_eq : symHor2 (gauss k) = fun u ↦ gaussP2 k u * gauss k u := funext (symHor2_gauss k)
  refine ⟨hb0, hb_s1, hb_s2, hb_dbar, hb_R, hb_s1R, hb_s2R, ?_, ?_, ?_, ?_⟩
  · rw [hs1_eq, symHor1_mul hP1d hgd, symHor1_gauss]
    exact hb_2nd _ _ _ hdP.1 hP.1 hP.1
  · rw [hs2_eq, symHor1_mul hP2d hgd, symHor1_gauss]
    exact hb_2nd _ _ _ hdP.2.2.1 hP.2 hP.1
  · rw [hs1_eq, symHor2_mul hP1d hgd, symHor2_gauss]
    exact hb_2nd _ _ _ hdP.2.1 hP.1 hP.2
  · rw [hs2_eq, symHor2_mul hP2d hgd, symHor2_gauss]
    exact hb_2nd _ _ _ hdP.2.2.2 hP.2 hP.2

/-- Localized $0$-jet model peak section on `ℂ × ℝ`. -/
@[expose] noncomputable def peakModel0 (R k : ℝ) (z : ℂ × ℝ) : ℂ :=
  (bump R z : ℂ) * gauss k z

theorem peakModel0_def (R k : ℝ) (z : ℂ × ℝ) :
    peakModel0 R k z = (bump R z : ℂ) * gauss k z := rfl

/-- Localized $1$-jet model peak section on `ℂ × ℝ`. -/
@[expose] noncomputable def peakModel1 (R k : ℝ) (z : ℂ × ℝ) : ℂ :=
  ((Real.sqrt k : ℂ) * z.1) * peakModel0 R k z

theorem peakModel1_def (R k : ℝ) (z : ℂ × ℝ) :
    peakModel1 R k z = ((Real.sqrt k : ℂ) * z.1) * peakModel0 R k z := rfl

theorem contDiff_peakModel0 (R k : ℝ) : ContDiff ℝ ∞ (peakModel0 R k) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_bump R)).mul (contDiff_gauss k)

theorem contDiff_peakModel1 (R k : ℝ) : ContDiff ℝ ∞ (peakModel1 R k) :=
  (contDiff_const.mul contDiff_fst).mul (contDiff_peakModel0 R k)

theorem peakModel0_eq_zero_of_eucSq_ge {R : ℝ} (hR : 0 < R) (k : ℝ) {z : ℂ × ℝ}
    (hz : R ^ 2 / 2 ≤ eucSq z) : peakModel0 R k z = 0 := by
  simp [peakModel0, bump_eq_zero_of_eucSq_ge hR hz]

theorem peakModel1_eq_zero_of_eucSq_ge {R : ℝ} (hR : 0 < R) (k : ℝ) {z : ℂ × ℝ}
    (hz : R ^ 2 / 2 ≤ eucSq z) : peakModel1 R k z = 0 := by
  simp [peakModel1, peakModel0_eq_zero_of_eucSq_ge hR k hz]

private theorem symHor1_ofReal {φ : ℂ × ℝ → ℝ} {z : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ z) :
    symHor1 (fun u ↦ (φ u : ℂ)) z = ((symHor1 (F := ℝ) φ z : ℝ) : ℂ) := by
  dsimp only [symHor1_def]
  have h : HasFDerivAt (fun u ↦ (φ u : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    (Complex.ofRealCLM.hasFDerivAt (x := φ z)).comp z hφ.hasFDerivAt
  rw [h.fderiv]; rfl

private theorem symHor2_ofReal {φ : ℂ × ℝ → ℝ} {z : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ z) :
    symHor2 (fun u ↦ (φ u : ℂ)) z = ((symHor2 (F := ℝ) φ z : ℝ) : ℂ) := by
  dsimp only [symHor2_def]
  have h : HasFDerivAt (fun u ↦ (φ u : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    (Complex.ofRealCLM.hasFDerivAt (x := φ z)).comp z hφ.hasFDerivAt
  rw [h.fderiv]; rfl

private theorem symRDeriv_ofReal {φ : ℂ × ℝ → ℝ} {z : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ z) :
    symRDeriv (fun u ↦ (φ u : ℂ)) z = ((symRDeriv (F := ℝ) φ z : ℝ) : ℂ) := by
  dsimp only [symRDeriv_def]
  have h : HasFDerivAt (fun u ↦ (φ u : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    (Complex.ofRealCLM.hasFDerivAt (x := φ z)).comp z hφ.hasFDerivAt
  rw [h.fderiv]; rfl

private theorem model_bounds_zero_of_eventuallyEq_zero {g : ℂ × ℝ → ℂ} {k : ℝ} {z : ℂ × ℝ}
    (hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ)) :
    g z = 0 ∧ symHor1 g z = 0 ∧ symHor2 g z = 0 ∧ symDbar g z = 0 ∧
    symReebErr k g z = 0 ∧ symHor1 (symReebErr k g) z = 0 ∧ symHor2 (symReebErr k g) z = 0 ∧
    symHor1 (symHor1 g) z = 0 ∧ symHor1 (symHor2 g) z = 0 ∧
    symHor2 (symHor1 g) z = 0 ∧ symHor2 (symHor2 g) z = 0 := by
  have hs1 : symHor1 g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hev.eventuallyEq_nhds] with u hu
    dsimp only [symHor1_def]; rw [hu.fderiv_eq, fderiv_const_apply]; rfl
  have hs2 : symHor2 g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hev.eventuallyEq_nhds] with u hu
    dsimp only [symHor2_def]; rw [hu.fderiv_eq, fderiv_const_apply]; rfl
  have hsR : symReebErr k g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hev.eventuallyEq_nhds, hev] with u hu hu0
    dsimp only [symReebErr_def, symRDeriv_def]; rw [hu.fderiv_eq, fderiv_const_apply, hu0]; simp
  refine ⟨hev.self_of_nhds, hs1.self_of_nhds, hs2.self_of_nhds, ?_, hsR.self_of_nhds,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [symDbar_def, hs1.self_of_nhds, hs2.self_of_nhds]
  · dsimp only [symHor1_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hsR.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor1_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs1.fderiv_eq, fderiv_const_apply]; rfl
  · dsimp only [symHor2_def]; rw [hs2.fderiv_eq, fderiv_const_apply]; rfl

/-- Uniform Gaussian decay bounds on `ℂ × ℝ` for both `peakModel0 R k` and `peakModel1 R k`
(all `11` required $C^0$, horizontal $C^1$, $\bar\partial$, Reeb defect, and iterated second
horizontal derivative norms). -/
theorem exists_peakModel_bounds {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ C_m : ℝ, 1 ≤ C_m ∧ ∀ {k : ℝ}, 1 ≤ k → ∀ z : ℂ × ℝ,
      let E := Real.exp (-(k / 8) * eucSq z)
      (‖peakModel0 R k z‖ ≤ C_m * E ∧
       ‖symHor1 (peakModel0 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symHor2 (peakModel0 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symDbar (peakModel0 R k) z‖ ≤ C_m * E ∧
       ‖symReebErr k (peakModel0 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symHor1 (symReebErr k (peakModel0 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symReebErr k (peakModel0 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor1 (symHor1 (peakModel0 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor1 (symHor2 (peakModel0 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symHor1 (peakModel0 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symHor2 (peakModel0 R k)) z‖ ≤ C_m * k * E) ∧
      (‖peakModel1 R k z‖ ≤ C_m * E ∧
       ‖symHor1 (peakModel1 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symHor2 (peakModel1 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symDbar (peakModel1 R k) z‖ ≤ C_m * E ∧
       ‖symReebErr k (peakModel1 R k) z‖ ≤ C_m * Real.sqrt k * E ∧
       ‖symHor1 (symReebErr k (peakModel1 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symReebErr k (peakModel1 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor1 (symHor1 (peakModel1 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor1 (symHor2 (peakModel1 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symHor1 (peakModel1 R k)) z‖ ≤ C_m * k * E ∧
       ‖symHor2 (symHor2 (peakModel1 R k)) z‖ ≤ C_m * k * E) := by
  obtain ⟨B, hB1, hB⟩ := exists_bump_horiz_bounds hR
  refine ⟨44 * B + 120, by linarith, fun {k} hk z ↦ ?_⟩
  intro E
  have hk0 : 0 ≤ k := by linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hsqk_ge : 1 ≤ Real.sqrt k := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
  have hsqk_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0
  have hsqk_le_k : Real.sqrt k ≤ k := by
    calc Real.sqrt k = Real.sqrt k * 1 := (mul_one _).symm
      _ ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_left hsqk_ge hsqk_nn
      _ = k := hsqk
  by_cases hout : R ^ 2 / 2 < eucSq z
  · have hopen : IsOpen {u : ℂ × ℝ | R ^ 2 / 2 < eucSq u} :=
      isOpen_lt continuous_const contDiff_eucSq.continuous
    have hev0 : peakModel0 R k =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hout] with u hu
      exact peakModel0_eq_zero_of_eucSq_ge hR k hu.le
    have hev1 : peakModel1 R k =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hout] with u hu
      exact peakModel1_eq_zero_of_eucSq_ge hR k hu.le
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ :=
      model_bounds_zero_of_eventuallyEq_zero (k := k) hev0
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ :=
      model_bounds_zero_of_eventuallyEq_zero (k := k) hev1
    have hnn0 : 0 ≤ (44 * B + 120) * E := by positivity
    have hnn1 : 0 ≤ (44 * B + 120) * Real.sqrt k * E := by positivity
    have hnn2 : 0 ≤ (44 * B + 120) * k * E := by positivity
    rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10,
      w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, norm_zero]
    exact ⟨⟨hnn0, hnn1, hnn1, hnn0, hnn1, hnn2, hnn2, hnn2, hnn2, hnn2, hnn2⟩,
      ⟨hnn0, hnn1, hnn1, hnn0, hnn1, hnn2, hnn2, hnn2, hnn2, hnn2, hnn2⟩⟩
  · push Not at hout
    have hz1 : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        calc ‖z‖ ^ 2 ≤ eucSq z := norm_sq_le_eucSq z
          _ ≤ R ^ 2 / 2 := hout
          _ ≤ 1 := by nlinarith
      nlinarith [norm_nonneg z]
    set wgt := 1 + Real.sqrt k * ‖z‖
    have hwgt_ge : 1 ≤ wgt := by dsimp only [wgt]; linarith [mul_nonneg hsqk_nn (norm_nonneg z)]
    have hwgt_nn : 0 ≤ wgt := by linarith
    obtain ⟨g0, gs1, gs2, gdbar, gR, gs1R, gs2R, gs11, gs12, gs21, gs22⟩ :=
      gauss_model_bounds_weighted hk hz1
    obtain ⟨b1, b2, bR, b11, b12, b21, b22, b1R, b2R⟩ := hB z
    set φ : ℂ × ℝ → ℂ := fun u ↦ (bump R u : ℂ)
    have hφ_cd : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp (contDiff_bump R)
    have hφ_d : ∀ u, DifferentiableAt ℝ φ u := fun u ↦ hφ_cd.differentiable (by simp) u
    have hg_d : ∀ u, DifferentiableAt ℝ (gauss k) u := fun u ↦
      (contDiff_gauss k).differentiable (by simp) u
    have hφ_abs : ‖φ z‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg R z)]
      exact bump_le_one R z
    have hφ_s1 : ‖symHor1 φ z‖ ≤ B := by
      rw [symHor1_ofReal ((contDiff_bump R).differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b1
    have hφ_s2 : ‖symHor2 φ z‖ ≤ B := by
      rw [symHor2_ofReal ((contDiff_bump R).differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b2
    have hφ_sR : ‖symRDeriv φ z‖ ≤ B := by
      rw [symRDeriv_ofReal ((contDiff_bump R).differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact bR
    have hφ_s1_eq : symHor1 φ = fun u ↦ ((symHor1 (bump R) u : ℝ) : ℂ) :=
      funext fun u ↦ symHor1_ofReal ((contDiff_bump R).differentiable (by simp) u)
    have hφ_s2_eq : symHor2 φ = fun u ↦ ((symHor2 (bump R) u : ℝ) : ℂ) :=
      funext fun u ↦ symHor2_ofReal ((contDiff_bump R).differentiable (by simp) u)
    have hφ_sR_eq : symRDeriv φ = fun u ↦ ((symRDeriv (bump R) u : ℝ) : ℂ) :=
      funext fun u ↦ symRDeriv_ofReal ((contDiff_bump R).differentiable (by simp) u)
    have hcd_b : ContDiff ℝ ∞ (bump R) := contDiff_bump R
    have hcd_bs1 : ContDiff ℝ ∞ (symHor1 (bump R)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 hcd_b.contDiffAt
    have hcd_bs2 : ContDiff ℝ ∞ (symHor2 (bump R)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 hcd_b.contDiffAt
    have hcd_bsR : ContDiff ℝ ∞ (symRDeriv (bump R)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symRDeriv hcd_b.contDiffAt
    have hφ_11 : ‖symHor1 (symHor1 φ) z‖ ≤ B := by
      rw [hφ_s1_eq, symHor1_ofReal (hcd_bs1.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b11
    have hφ_12 : ‖symHor1 (symHor2 φ) z‖ ≤ B := by
      rw [hφ_s2_eq, symHor1_ofReal (hcd_bs2.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b12
    have hφ_21 : ‖symHor2 (symHor1 φ) z‖ ≤ B := by
      rw [hφ_s1_eq, symHor2_ofReal (hcd_bs1.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b21
    have hφ_22 : ‖symHor2 (symHor2 φ) z‖ ≤ B := by
      rw [hφ_s2_eq, symHor2_ofReal (hcd_bs2.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b22
    have hφ_1R : ‖symHor1 (symRDeriv φ) z‖ ≤ B := by
      rw [hφ_sR_eq, symHor1_ofReal (hcd_bsR.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b1R
    have hφ_2R : ‖symHor2 (symRDeriv φ) z‖ ≤ B := by
      rw [hφ_sR_eq, symHor2_ofReal (hcd_bsR.differentiable (by simp) z), Complex.norm_real,
        Real.norm_eq_abs]; exact b2R
    have hφ_dbar : ‖symDbar φ z‖ ≤ B := by
      dsimp only [symDbar_def]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, hhalf]
      have htri : ‖symHor1 φ z + Complex.I * symHor2 φ z‖ ≤ 2 * B := by
        calc _ ≤ ‖symHor1 φ z‖ + ‖Complex.I * symHor2 φ z‖ := norm_add_le _ _
          _ = ‖symHor1 φ z‖ + ‖symHor2 φ z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ B + B := add_le_add hφ_s1 hφ_s2
          _ = 2 * B := by ring
      linarith
    have hBE : 0 ≤ B * E := by positivity
    have hBsqkE : 0 ≤ B * Real.sqrt k * E := by positivity
    have hBkE : 0 ≤ B * k * E := by positivity
    have hE_le_sqk : E ≤ Real.sqrt k * E := by
      calc E = 1 * E := (one_mul _).symm
        _ ≤ Real.sqrt k * E := mul_le_mul_of_nonneg_right hsqk_ge hE
    have hE_le_k : E ≤ k * E := by
      calc E = 1 * E := (one_mul _).symm
        _ ≤ k * E := mul_le_mul_of_nonneg_right hk hE
    have hsqkE_le_k : Real.sqrt k * E ≤ k * E := mul_le_mul_of_nonneg_right hsqk_le_k hE
    have hp0_eq : peakModel0 R k = fun u ↦ φ u * gauss k u := rfl
    -- Weighted bounds on `peakModel0 R k`.
    have w0 : wgt * ‖peakModel0 R k z‖ ≤ 6 * E := by
      rw [hp0_eq, norm_mul]
      calc wgt * (‖φ z‖ * ‖gauss k z‖) ≤ wgt * (1 * ‖gauss k z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ_abs (norm_nonneg _)) hwgt_nn
        _ = wgt * ‖gauss k z‖ := by rw [one_mul]
        _ ≤ 6 * E := g0
    have h1st : ∀ (dφ dg : ℂ), ‖dφ‖ ≤ B → wgt * ‖dg‖ ≤ 13 * Real.sqrt k * E →
        wgt * ‖dφ * gauss k z + φ z * dg‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
      intro dφ dg hdφ hdg
      have h1 : wgt * ‖dφ * gauss k z‖ ≤ 6 * B * Real.sqrt k * E := by
        rw [norm_mul]
        calc wgt * (‖dφ‖ * ‖gauss k z‖) = ‖dφ‖ * (wgt * ‖gauss k z‖) := by ring
          _ ≤ B * (6 * E) := mul_le_mul hdφ g0 (by positivity) (by linarith)
          _ ≤ B * (6 * (Real.sqrt k * E)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 6 * B * Real.sqrt k * E := by ring
      have h2 : wgt * ‖φ z * dg‖ ≤ 13 * Real.sqrt k * E := by
        rw [norm_mul]
        calc wgt * (‖φ z‖ * ‖dg‖) = ‖φ z‖ * (wgt * ‖dg‖) := by ring
          _ ≤ 1 * (13 * Real.sqrt k * E) := mul_le_mul hφ_abs hdg (by positivity) zero_le_one
          _ = 13 * Real.sqrt k * E := one_mul _
      have htri := mul_le_mul_of_nonneg_left (norm_add_le (dφ * gauss k z) (φ z * dg)) hwgt_nn
      linarith [mul_add wgt ‖dφ * gauss k z‖ ‖φ z * dg‖]
    have ws1 : wgt * ‖symHor1 (peakModel0 R k) z‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
      rw [hp0_eq, symHor1_mul (hφ_d z) (hg_d z)]; exact h1st _ _ hφ_s1 gs1
    have ws2 : wgt * ‖symHor2 (peakModel0 R k) z‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
      rw [hp0_eq, symHor2_mul (hφ_d z) (hg_d z)]; exact h1st _ _ hφ_s2 gs2
    have wR : wgt * ‖symReebErr k (peakModel0 R k) z‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
      rw [hp0_eq, symReebErr_mul k (hφ_d z) (hg_d z)]; exact h1st _ _ hφ_sR gR
    have wdbar : wgt * ‖symDbar (peakModel0 R k) z‖ ≤ (6 * B + 20) * E := by
      rw [hp0_eq, symDbar_mul (hφ_d z) (hg_d z)]
      have h1 : wgt * ‖symDbar φ z * gauss k z‖ ≤ 6 * B * E := by
        rw [norm_mul]
        calc wgt * (‖symDbar φ z‖ * ‖gauss k z‖) = ‖symDbar φ z‖ * (wgt * ‖gauss k z‖) := by ring
          _ ≤ B * (6 * E) := mul_le_mul hφ_dbar g0 (by positivity) (by linarith)
          _ = 6 * B * E := by ring
      have h2 : wgt * ‖φ z * symDbar (gauss k) z‖ ≤ 20 * E := by
        rw [norm_mul]
        calc wgt * (‖φ z‖ * ‖symDbar (gauss k) z‖)
            = ‖φ z‖ * (wgt * ‖symDbar (gauss k) z‖) := by ring
          _ ≤ 1 * (20 * E) := mul_le_mul hφ_abs gdbar (by positivity) zero_le_one
          _ = 20 * E := one_mul _
      have htri := mul_le_mul_of_nonneg_left
        (norm_add_le (symDbar φ z * gauss k z) (φ z * symDbar (gauss k) z)) hwgt_nn
      linarith [mul_add wgt ‖symDbar φ z * gauss k z‖ ‖φ z * symDbar (gauss k) z‖]
    have h2nd : ∀ (d2φ dφ1 dφ2 dg1 dg2 d2g : ℂ),
        ‖d2φ‖ ≤ B → ‖dφ1‖ ≤ B → ‖dφ2‖ ≤ B →
        wgt * ‖dg1‖ ≤ 13 * Real.sqrt k * E → wgt * ‖dg2‖ ≤ 13 * Real.sqrt k * E →
        wgt * ‖d2g‖ ≤ 90 * k * E →
        wgt * ‖(d2φ * gauss k z + dφ1 * dg2) + (dφ2 * dg1 + φ z * d2g)‖ ≤
          (32 * B + 90) * k * E := by
      intro d2φ dφ1 dφ2 dg1 dg2 d2g h2φ h1φ h2φ' h1g h2g h22g
      have t1 : wgt * ‖d2φ * gauss k z‖ ≤ 6 * B * k * E := by
        rw [norm_mul]
        calc wgt * (‖d2φ‖ * ‖gauss k z‖) = ‖d2φ‖ * (wgt * ‖gauss k z‖) := by ring
          _ ≤ B * (6 * E) := mul_le_mul h2φ g0 (by positivity) (by linarith)
          _ ≤ B * (6 * (k * E)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 6 * B * k * E := by ring
      have t2 : wgt * ‖dφ1 * dg2‖ ≤ 13 * B * k * E := by
        rw [norm_mul]
        calc wgt * (‖dφ1‖ * ‖dg2‖) = ‖dφ1‖ * (wgt * ‖dg2‖) := by ring
          _ ≤ B * (13 * Real.sqrt k * E) := mul_le_mul h1φ h2g (by positivity) (by linarith)
          _ ≤ B * (13 * (k * E)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 13 * B * k * E := by ring
      have t3 : wgt * ‖dφ2 * dg1‖ ≤ 13 * B * k * E := by
        rw [norm_mul]
        calc wgt * (‖dφ2‖ * ‖dg1‖) = ‖dφ2‖ * (wgt * ‖dg1‖) := by ring
          _ ≤ B * (13 * Real.sqrt k * E) := mul_le_mul h2φ' h1g (by positivity) (by linarith)
          _ ≤ B * (13 * (k * E)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 13 * B * k * E := by ring
      have t4 : wgt * ‖φ z * d2g‖ ≤ 90 * k * E := by
        rw [norm_mul]
        calc wgt * (‖φ z‖ * ‖d2g‖) = ‖φ z‖ * (wgt * ‖d2g‖) := by ring
          _ ≤ 1 * (90 * k * E) := mul_le_mul hφ_abs h22g (by positivity) zero_le_one
          _ = 90 * k * E := one_mul _
      have htri1 := (norm_add_le (d2φ * gauss k z + dφ1 * dg2) (dφ2 * dg1 + φ z * d2g)).trans
        (add_le_add (norm_add_le (d2φ * gauss k z) (dφ1 * dg2))
          (norm_add_le (dφ2 * dg1) (φ z * d2g)))
      have htri2 := mul_le_mul_of_nonneg_left htri1 hwgt_nn
      linarith [mul_add wgt (‖d2φ * gauss k z‖ + ‖dφ1 * dg2‖) (‖dφ2 * dg1‖ + ‖φ z * d2g‖),
        mul_add wgt ‖d2φ * gauss k z‖ ‖dφ1 * dg2‖, mul_add wgt ‖dφ2 * dg1‖ ‖φ z * d2g‖]
    have hcd_g := contDiff_gauss k
    have hcd_gs1 : ContDiff ℝ ∞ (symHor1 (gauss k)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 hcd_g.contDiffAt
    have hcd_gs2 : ContDiff ℝ ∞ (symHor2 (gauss k)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 hcd_g.contDiffAt
    have hcd_gR : ContDiff ℝ ∞ (symReebErr k (gauss k)) :=
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symRDeriv hcd_g.contDiffAt).sub
        (contDiff_const.mul hcd_g)
    have hcd_φs1 : ContDiff ℝ ∞ (symHor1 φ) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 hφ_cd.contDiffAt
    have hcd_φs2 : ContDiff ℝ ∞ (symHor2 φ) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 hφ_cd.contDiffAt
    have hcd_φsR : ContDiff ℝ ∞ (symRDeriv φ) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symRDeriv hφ_cd.contDiffAt
    have hp0_s1_fn : symHor1 (peakModel0 R k) =
        fun u ↦ symHor1 φ u * gauss k u + φ u * symHor1 (gauss k) u :=
      funext fun u ↦ symHor1_mul (hφ_d u) (hg_d u)
    have hp0_s2_fn : symHor2 (peakModel0 R k) =
        fun u ↦ symHor2 φ u * gauss k u + φ u * symHor2 (gauss k) u :=
      funext fun u ↦ symHor2_mul (hφ_d u) (hg_d u)
    have hp0_R_fn : symReebErr k (peakModel0 R k) =
        fun u ↦ symRDeriv φ u * gauss k u + φ u * symReebErr k (gauss k) u :=
      funext fun u ↦ symReebErr_mul k (hφ_d u) (hg_d u)
    have ws1R : wgt * ‖symHor1 (symReebErr k (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_R_fn, symHor1_add ((hcd_φsR.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gR.differentiable (by simp) z)),
        symHor1_mul (hcd_φsR.differentiable (by simp) z) (hg_d z),
        symHor1_mul (hφ_d z) (hcd_gR.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_1R hφ_sR hφ_s1 gR gs1 gs1R
    have ws2R : wgt * ‖symHor2 (symReebErr k (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_R_fn, symHor2_add ((hcd_φsR.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gR.differentiable (by simp) z)),
        symHor2_mul (hcd_φsR.differentiable (by simp) z) (hg_d z),
        symHor2_mul (hφ_d z) (hcd_gR.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_2R hφ_sR hφ_s2 gR gs2 gs2R
    have ws11 : wgt * ‖symHor1 (symHor1 (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_s1_fn, symHor1_add ((hcd_φs1.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gs1.differentiable (by simp) z)),
        symHor1_mul (hcd_φs1.differentiable (by simp) z) (hg_d z),
        symHor1_mul (hφ_d z) (hcd_gs1.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_11 hφ_s1 hφ_s1 gs1 gs1 gs11
    have ws12 : wgt * ‖symHor1 (symHor2 (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_s2_fn, symHor1_add ((hcd_φs2.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gs2.differentiable (by simp) z)),
        symHor1_mul (hcd_φs2.differentiable (by simp) z) (hg_d z),
        symHor1_mul (hφ_d z) (hcd_gs2.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_12 hφ_s2 hφ_s1 gs2 gs1 gs12
    have ws21 : wgt * ‖symHor2 (symHor1 (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_s1_fn, symHor2_add ((hcd_φs1.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gs1.differentiable (by simp) z)),
        symHor2_mul (hcd_φs1.differentiable (by simp) z) (hg_d z),
        symHor2_mul (hφ_d z) (hcd_gs1.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_21 hφ_s1 hφ_s2 gs1 gs2 gs21
    have ws22 : wgt * ‖symHor2 (symHor2 (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
      rw [hp0_s2_fn, symHor2_add ((hcd_φs2.differentiable (by simp) z).fun_mul (hg_d z))
        ((hφ_d z).fun_mul (hcd_gs2.differentiable (by simp) z)),
        symHor2_mul (hcd_φs2.differentiable (by simp) z) (hg_d z),
        symHor2_mul (hφ_d z) (hcd_gs2.differentiable (by simp) z)]
      exact h2nd _ _ _ _ _ _ hφ_22 hφ_s2 hφ_s2 gs2 gs2 gs22
    -- Unweighted bounds for `peakModel0` follow from `1 ≤ wgt`.
    have dropW : ∀ {a M : ℝ}, 0 ≤ a → wgt * a ≤ M → a ≤ M := fun ha h ↦
      (le_mul_of_one_le_left ha hwgt_ge).trans h
    have u0 := dropW (norm_nonneg _) w0
    have us1 := dropW (norm_nonneg _) ws1
    have us2 := dropW (norm_nonneg _) ws2
    have udbar := dropW (norm_nonneg _) wdbar
    have uR := dropW (norm_nonneg _) wR
    have us1R := dropW (norm_nonneg _) ws1R
    have us2R := dropW (norm_nonneg _) ws2R
    have us11 := dropW (norm_nonneg _) ws11
    have us12 := dropW (norm_nonneg _) ws12
    have us21 := dropW (norm_nonneg _) ws21
    have us22 := dropW (norm_nonneg _) ws22
    -- Now deduce all `11` bounds for `peakModel1 R k u = ((√k : ℂ) * u.1) * peakModel0 R k u`.
    set L : ℂ × ℝ → ℂ := fun u ↦ (Real.sqrt k : ℂ) * u.1
    have hL_d : ∀ u, DifferentiableAt ℝ L u := fun u ↦
      ((ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)).differentiableAt
    have hL_fd : ∀ u v, fderiv ℝ L u v = (Real.sqrt k : ℂ) * v.1 := fun u v ↦ by
      have h : HasFDerivAt L ((ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ)) u :=
        ((ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
      rw [h.fderiv]; rfl
    have hL_s1 : ∀ u, symHor1 L u = (Real.sqrt k : ℂ) := fun u ↦ by
      dsimp only [symHor1_def]; rw [hL_fd]; simp [symX_def]
    have hL_s2 : ∀ u, symHor2 L u = Complex.I * (Real.sqrt k : ℂ) := fun u ↦ by
      dsimp only [symHor2_def]; rw [hL_fd]; simp [symY_def, mul_comm]
    have hL_sR : ∀ u, symRDeriv L u = 0 := fun u ↦ by
      dsimp only [symRDeriv_def]; rw [hL_fd]; simp [symR_def]
    have hL_dbar : symDbar L z = 0 := by
      dsimp only [symDbar_def]; rw [hL_s1, hL_s2]; ring_nf; simp
    have hL_norm : ‖L z‖ ≤ wgt := by
      dsimp only [L, wgt]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqk_nn]
      have := mul_le_mul_of_nonneg_left (norm_fst_le z) hsqk_nn
      linarith
    have hsqk_c : ‖(Real.sqrt k : ℂ)‖ = Real.sqrt k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqk_nn]
    have hp0_d : ∀ u, DifferentiableAt ℝ (peakModel0 R k) u := fun u ↦
      (contDiff_peakModel0 R k).differentiable (by simp) u
    have hcd_p0 := contDiff_peakModel0 R k
    have hcd_p0s1 : ContDiff ℝ ∞ (symHor1 (peakModel0 R k)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor1 hcd_p0.contDiffAt
    have hcd_p0s2 : ContDiff ℝ ∞ (symHor2 (peakModel0 R k)) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symHor2 hcd_p0.contDiffAt
    have hcd_p0R : ContDiff ℝ ∞ (symReebErr k (peakModel0 R k)) :=
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symRDeriv hcd_p0.contDiffAt).sub
        (contDiff_const.mul hcd_p0)
    have hp1_eq : peakModel1 R k = fun u ↦ L u * peakModel0 R k u := rfl
    have hp1_s1_fn : symHor1 (peakModel1 R k) =
        fun u ↦ (Real.sqrt k : ℂ) * peakModel0 R k u + L u * symHor1 (peakModel0 R k) u :=
      funext fun u ↦ by rw [hp1_eq, symHor1_mul (hL_d u) (hp0_d u), hL_s1]
    have hp1_s2_fn : symHor2 (peakModel1 R k) =
        fun u ↦ (Complex.I * (Real.sqrt k : ℂ)) * peakModel0 R k u +
          L u * symHor2 (peakModel0 R k) u :=
      funext fun u ↦ by rw [hp1_eq, symHor2_mul (hL_d u) (hp0_d u), hL_s2]
    have hp1_R_fn : symReebErr k (peakModel1 R k) =
        fun u ↦ L u * symReebErr k (peakModel0 R k) u :=
      funext fun u ↦ by rw [hp1_eq, symReebErr_mul k (hL_d u) (hp0_d u), hL_sR, zero_mul, zero_add]
    have hmulL : ∀ {a M : ℝ}, 0 ≤ a → wgt * a ≤ M → ‖L z‖ * a ≤ M := fun ha h ↦
      (mul_le_mul_of_nonneg_right hL_norm ha).trans h
    have p1_0 : ‖peakModel1 R k z‖ ≤ (44 * B + 120) * E := by
      rw [hp1_eq, norm_mul]
      have h1 := hmulL (norm_nonneg _) w0
      linarith
    have p1_s1 : ‖symHor1 (peakModel1 R k) z‖ ≤ (44 * B + 120) * Real.sqrt k * E := by
      rw [hp1_s1_fn]
      have h1 : ‖(Real.sqrt k : ℂ) * peakModel0 R k z‖ ≤ 6 * Real.sqrt k * E := by
        rw [norm_mul, hsqk_c]
        calc Real.sqrt k * ‖peakModel0 R k z‖ ≤ Real.sqrt k * (6 * E) :=
              mul_le_mul_of_nonneg_left u0 hsqk_nn
          _ = 6 * Real.sqrt k * E := by ring
      have h2 : ‖L z * symHor1 (peakModel0 R k) z‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
        rw [norm_mul]; exact hmulL (norm_nonneg _) ws1
      linarith [norm_add_le ((Real.sqrt k : ℂ) * peakModel0 R k z)
        (L z * symHor1 (peakModel0 R k) z)]
    have p1_s2 : ‖symHor2 (peakModel1 R k) z‖ ≤ (44 * B + 120) * Real.sqrt k * E := by
      rw [hp1_s2_fn]
      have h1 : ‖(Complex.I * (Real.sqrt k : ℂ)) * peakModel0 R k z‖ ≤ 6 * Real.sqrt k * E := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hsqk_c]
        calc Real.sqrt k * ‖peakModel0 R k z‖ ≤ Real.sqrt k * (6 * E) :=
              mul_le_mul_of_nonneg_left u0 hsqk_nn
          _ = 6 * Real.sqrt k * E := by ring
      have h2 : ‖L z * symHor2 (peakModel0 R k) z‖ ≤ (6 * B + 13) * Real.sqrt k * E := by
        rw [norm_mul]; exact hmulL (norm_nonneg _) ws2
      linarith [norm_add_le ((Complex.I * (Real.sqrt k : ℂ)) * peakModel0 R k z)
        (L z * symHor2 (peakModel0 R k) z)]
    have p1_dbar : ‖symDbar (peakModel1 R k) z‖ ≤ (44 * B + 120) * E := by
      rw [hp1_eq, symDbar_mul (hL_d z) (hp0_d z), hL_dbar, zero_mul, zero_add, norm_mul]
      have h1 := hmulL (norm_nonneg _) wdbar
      linarith
    have p1_R : ‖symReebErr k (peakModel1 R k) z‖ ≤ (44 * B + 120) * Real.sqrt k * E := by
      rw [hp1_R_fn, norm_mul]
      have h1 := hmulL (norm_nonneg _) wR
      linarith
    have p1_s1R : ‖symHor1 (symReebErr k (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_R_fn, symHor1_mul (hL_d z) (hcd_p0R.differentiable (by simp) z), hL_s1]
      have h1 : ‖(Real.sqrt k : ℂ) * symReebErr k (peakModel0 R k) z‖ ≤
          (6 * B + 13) * k * E := by
        rw [norm_mul, hsqk_c]
        calc Real.sqrt k * ‖symReebErr k (peakModel0 R k) z‖
            ≤ Real.sqrt k * ((6 * B + 13) * Real.sqrt k * E) :=
              mul_le_mul_of_nonneg_left uR hsqk_nn
          _ = (6 * B + 13) * (Real.sqrt k * Real.sqrt k) * E := by ring
          _ = (6 * B + 13) * k * E := by rw [hsqk]
      have h2 : ‖L z * symHor1 (symReebErr k (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
        rw [norm_mul]; exact hmulL (norm_nonneg _) ws1R
      linarith [norm_add_le ((Real.sqrt k : ℂ) * symReebErr k (peakModel0 R k) z)
        (L z * symHor1 (symReebErr k (peakModel0 R k)) z)]
    have p1_s2R : ‖symHor2 (symReebErr k (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_R_fn, symHor2_mul (hL_d z) (hcd_p0R.differentiable (by simp) z), hL_s2]
      have h1 : ‖(Complex.I * (Real.sqrt k : ℂ)) * symReebErr k (peakModel0 R k) z‖ ≤
          (6 * B + 13) * k * E := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hsqk_c]
        calc Real.sqrt k * ‖symReebErr k (peakModel0 R k) z‖
            ≤ Real.sqrt k * ((6 * B + 13) * Real.sqrt k * E) :=
              mul_le_mul_of_nonneg_left uR hsqk_nn
          _ = (6 * B + 13) * (Real.sqrt k * Real.sqrt k) * E := by ring
          _ = (6 * B + 13) * k * E := by rw [hsqk]
      have h2 : ‖L z * symHor2 (symReebErr k (peakModel0 R k)) z‖ ≤ (32 * B + 90) * k * E := by
        rw [norm_mul]; exact hmulL (norm_nonneg _) ws2R
      linarith [norm_add_le ((Complex.I * (Real.sqrt k : ℂ)) * symReebErr k (peakModel0 R k) z)
        (L z * symHor2 (symReebErr k (peakModel0 R k)) z)]
    have h2nd_p1 : ∀ (c₁ c₂ d₁ d₂ d₁₂ : ℂ), ‖c₁‖ = Real.sqrt k → ‖c₂‖ = Real.sqrt k →
        ‖d₁‖ ≤ (6 * B + 13) * Real.sqrt k * E → ‖d₂‖ ≤ (6 * B + 13) * Real.sqrt k * E →
        wgt * ‖d₁₂‖ ≤ (32 * B + 90) * k * E →
        ‖c₁ * d₁ + (c₂ * d₂ + L z * d₁₂)‖ ≤ (44 * B + 120) * k * E := by
      intro c₁ c₂ d₁ d₂ d₁₂ hc₁ hc₂ hd₁ hd₂ hd₁₂
      have t1 : ‖c₁ * d₁‖ ≤ (6 * B + 13) * k * E := by
        rw [norm_mul, hc₁]
        calc Real.sqrt k * ‖d₁‖ ≤ Real.sqrt k * ((6 * B + 13) * Real.sqrt k * E) :=
              mul_le_mul_of_nonneg_left hd₁ hsqk_nn
          _ = (6 * B + 13) * (Real.sqrt k * Real.sqrt k) * E := by ring
          _ = (6 * B + 13) * k * E := by rw [hsqk]
      have t2 : ‖c₂ * d₂‖ ≤ (6 * B + 13) * k * E := by
        rw [norm_mul, hc₂]
        calc Real.sqrt k * ‖d₂‖ ≤ Real.sqrt k * ((6 * B + 13) * Real.sqrt k * E) :=
              mul_le_mul_of_nonneg_left hd₂ hsqk_nn
          _ = (6 * B + 13) * (Real.sqrt k * Real.sqrt k) * E := by ring
          _ = (6 * B + 13) * k * E := by rw [hsqk]
      have t3 : ‖L z * d₁₂‖ ≤ (32 * B + 90) * k * E := by
        rw [norm_mul]; exact hmulL (norm_nonneg _) hd₁₂
      have htri := (norm_add_le (c₁ * d₁) (c₂ * d₂ + L z * d₁₂)).trans
        (add_le_add le_rfl (norm_add_le (c₂ * d₂) (L z * d₁₂)))
      linarith
    have hIsqk : ‖Complex.I * (Real.sqrt k : ℂ)‖ = Real.sqrt k := by
      rw [norm_mul, Complex.norm_I, one_mul, hsqk_c]
    have p1_s11 : ‖symHor1 (symHor1 (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_s1_fn, symHor1_add ((differentiableAt_const _).fun_mul (hp0_d z))
        ((hL_d z).fun_mul (hcd_p0s1.differentiable (by simp) z)),
        symHor1_const_mul (hp0_d z),
        symHor1_mul (hL_d z) (hcd_p0s1.differentiable (by simp) z), hL_s1]
      exact h2nd_p1 _ _ _ _ _ hsqk_c hsqk_c us1 us1 ws11
    have p1_s12 : ‖symHor1 (symHor2 (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_s2_fn, symHor1_add ((differentiableAt_const _).fun_mul (hp0_d z))
        ((hL_d z).fun_mul (hcd_p0s2.differentiable (by simp) z)),
        symHor1_const_mul (hp0_d z),
        symHor1_mul (hL_d z) (hcd_p0s2.differentiable (by simp) z), hL_s1]
      exact h2nd_p1 _ _ _ _ _ hIsqk hsqk_c us1 us2 ws12
    have p1_s21 : ‖symHor2 (symHor1 (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_s1_fn, symHor2_add ((differentiableAt_const _).fun_mul (hp0_d z))
        ((hL_d z).fun_mul (hcd_p0s1.differentiable (by simp) z)),
        symHor2_const_mul (hp0_d z),
        symHor2_mul (hL_d z) (hcd_p0s1.differentiable (by simp) z), hL_s2]
      exact h2nd_p1 _ _ _ _ _ hsqk_c hIsqk us2 us1 ws21
    have p1_s22 : ‖symHor2 (symHor2 (peakModel1 R k)) z‖ ≤ (44 * B + 120) * k * E := by
      rw [hp1_s2_fn, symHor2_add ((differentiableAt_const _).fun_mul (hp0_d z))
        ((hL_d z).fun_mul (hcd_p0s2.differentiable (by simp) z)),
        symHor2_const_mul (hp0_d z),
        symHor2_mul (hL_d z) (hcd_p0s2.differentiable (by simp) z), hL_s2]
      exact h2nd_p1 _ _ _ _ _ hIsqk hIsqk us2 us2 ws22
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      ⟨p1_0, p1_s1, p1_s2, p1_dbar, p1_R, p1_s1R, p1_s2R, p1_s11, p1_s12, p1_s21, p1_s22⟩⟩

end ModelPeakFunctions

end PaperLib.Contact
