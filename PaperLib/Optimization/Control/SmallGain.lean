module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Continuous-Time SISO $\mathcal{H}_\infty$ Transfer Functions and $L^2(\mathbb{R})$ Multipliers

This module develops the continuous-time single-input single-output (SISO) $\mathcal{H}_\infty$
transfer-function algebra on the closed right half-plane `Complex.closedRightHalfPlane`, its
Plancherel $L^2(\mathbb{R})$ multiplier representation on complex and real signal spaces, exact
$L^2$-induced norm identities, explicit delay and first-order all-pass destabilizing perturbations,
and imaginary-axis lower bounds for invertible LTI multipliers, following Doyle, Francis &
Tannenbaum (1992), *Feedback Control Theory*, and Zhou, Doyle & Glover (1996), *Essentials of
Robust Control*, Chapter 8.

## Main declarations

- **Right-half-plane $\mathcal{H}_\infty$ algebra and Phragmén–Lindelöf boundary identity**:
  `Dynamics.IsRHPTransferFun`, `Dynamics.IsRealRHPTransferFun`, `Dynamics.rhpHInfNorm`,
  `Dynamics.IsRHPTransferFun.rhpHInfNorm_eq_iSup_imagAxis`,
  `Dynamics.IsRHPTransferFun.rhpHInfNorm_eq_sSup_imagAxis`.
- **Plancherel $L^2(\mathbb{R})$ multipliers and exact induced-norm identities**:
  `Dynamics.ltiFreqMultiplier`, `Dynamics.ltiComplexMultiplier`, `Dynamics.realToComplexL2`,
  `Dynamics.ltiRealOperator`, `Dynamics.norm_ltiComplexMultiplier`,
  `Dynamics.norm_ltiRealOperator`.
- **Explicit destabilizing perturbations and invertibility lower bounds**:
  `Dynamics.delayTransferFun`, `Dynamics.allPassTransferFun`,
  `Dynamics.exists_delayTransferFun_destabilizer`,
  `Dynamics.exists_const_or_allPassTransferFun_destabilizer`,
  `Dynamics.bddBelow_imagAxis_of_isUnit_ltiRealOperator`,
  `Dynamics.bddBelow_imagAxis_of_isUnit_ltiComplexMultiplier`.
-/

public section

open Asymptotics Bornology Filter FourierTransform MeasureTheory Metric Set SchwartzMap
open scoped ComplexInnerProductSpace ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Right-Half-Plane $\mathcal{H}_\infty$ Transfer Functions & Phragmén–Lindelöf -/

private lemma closure_openRightHalfPlane :
    closure Complex.openRightHalfPlane = Complex.closedRightHalfPlane := by
  rw [Complex.openRightHalfPlane_def, Complex.closedRightHalfPlane_def,
    Complex.closure_setOfPred_lt_re]

private lemma zero_mem_closedRightHalfPlane : (0 : ℂ) ∈ Complex.closedRightHalfPlane := by simp

private lemma imag_mem_closedRightHalfPlane (ω : ℝ) :
    Complex.I * (ω : ℂ) ∈ Complex.closedRightHalfPlane := by simp

/-- A complex scalar function $M : \mathbb{C} \to \mathbb{C}$ is an $\mathcal{H}_\infty$ transfer
function on the right half-plane if it is holomorphic on `Complex.openRightHalfPlane`, continuous up
to the imaginary-axis closure, and uniformly bounded in norm on `Complex.closedRightHalfPlane`. -/
def IsRHPTransferFun (M : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ M Complex.openRightHalfPlane ∧
    BddAbove ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane)

/-- Definitional expansion of `Dynamics.IsRHPTransferFun`. -/
theorem isRHPTransferFun_def (M : ℂ → ℂ) :
    IsRHPTransferFun M =
      (DiffContOnCl ℂ M Complex.openRightHalfPlane ∧
        BddAbove ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane)) := by rfl

@[simp, grind =]
theorem isRHPTransferFun_iff {M : ℂ → ℂ} :
    IsRHPTransferFun M ↔
      DiffContOnCl ℂ M Complex.openRightHalfPlane ∧
        BddAbove ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane) := by rfl

/-- A real-symmetric right-half-plane $\mathcal{H}_\infty$ transfer function satisfies
$M(\bar{s}) = \overline{M(s)}$ on `Complex.closedRightHalfPlane`. -/
def IsRealRHPTransferFun (M : ℂ → ℂ) : Prop :=
  IsRHPTransferFun M ∧ ∀ s ∈ Complex.closedRightHalfPlane, M (star s) = star (M s)

/-- Definitional expansion of `Dynamics.IsRealRHPTransferFun`. -/
theorem isRealRHPTransferFun_def (M : ℂ → ℂ) :
    IsRealRHPTransferFun M =
      (IsRHPTransferFun M ∧ ∀ s ∈ Complex.closedRightHalfPlane, M (star s) = star (M s)) := by
  rfl

@[simp, grind =]
theorem isRealRHPTransferFun_iff {M : ℂ → ℂ} :
    IsRealRHPTransferFun M ↔
      IsRHPTransferFun M ∧ ∀ s ∈ Complex.closedRightHalfPlane, M (star s) = star (M s) := by rfl

/-- Extract the underlying `IsRHPTransferFun` predicate from `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.toRHP {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) :
    IsRHPTransferFun M :=
  (isRealRHPTransferFun_iff.mp hM).1

/-- Extract conjugate symmetry on `Complex.closedRightHalfPlane` from `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.conjSymm {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : M (star s) = star (M s) :=
  (isRealRHPTransferFun_iff.mp hM).2 s hs

/-- The right-half-plane $\mathcal{H}_\infty$ norm
$\sup_{\mathrm{Re}\,s \ge 0} \|M(s)\|$. -/
noncomputable def rhpHInfNorm (M : ℂ → ℂ) : ℝ :=
  sSup ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane)

/-- Definitional expansion of `Dynamics.rhpHInfNorm`. -/
theorem rhpHInfNorm_def (M : ℂ → ℂ) :
    rhpHInfNorm M = sSup ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane) := by rfl

private lemma norm_image_closedRightHalfPlane_nonempty (M : ℂ → ℂ) :
    ((fun s : ℂ ↦ ‖M s‖) '' Complex.closedRightHalfPlane).Nonempty :=
  ⟨‖M 0‖, 0, zero_mem_closedRightHalfPlane, rfl⟩

/-- Continuity of an $\mathcal{H}_\infty$ transfer function on `Complex.closedRightHalfPlane`. -/
theorem IsRHPTransferFun.continuousOn {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    ContinuousOn M Complex.closedRightHalfPlane := by
  simpa only [closure_openRightHalfPlane] using hM.1.continuousOn

/-- Continuity of the imaginary-axis frequency response $\omega \mapsto M(i\omega)$. -/
theorem IsRHPTransferFun.continuous_imagAxis {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    Continuous fun ω : ℝ ↦ M (Complex.I * (ω : ℂ)) :=
  hM.continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
    imag_mem_closedRightHalfPlane

/-- Nonnegativity of `rhpHInfNorm`. -/
theorem rhpHInfNorm_nonneg (M : ℂ → ℂ) : 0 ≤ rhpHInfNorm M := by
  rw [rhpHInfNorm_def]
  exact Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_nonneg (M s)

/-- Pointwise norm bound $\|M(s)\| \le \|M\|_{\mathcal{H}_\infty}$ on
`Complex.closedRightHalfPlane`. -/
theorem IsRHPTransferFun.norm_le_rhpHInfNorm {M : ℂ → ℂ} (hM : IsRHPTransferFun M) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : ‖M s‖ ≤ rhpHInfNorm M :=
  le_csSup hM.2 ⟨s, hs, rfl⟩

/-- Characterization of upper bounds on `rhpHInfNorm`. -/
theorem IsRHPTransferFun.rhpHInfNorm_le_iff {M : ℂ → ℂ} (hM : IsRHPTransferFun M) {C : ℝ} :
    rhpHInfNorm M ≤ C ↔ ∀ s ∈ Complex.closedRightHalfPlane, ‖M s‖ ≤ C := by
  rw [rhpHInfNorm_def, csSup_le_iff hM.2 (norm_image_closedRightHalfPlane_nonempty M)]
  simp

/-- Constant complex functions belong to the right-half-plane $\mathcal{H}_\infty$ algebra. -/
theorem isRHPTransferFun_const (c : ℂ) : IsRHPTransferFun (fun _ ↦ c) :=
  ⟨diffContOnCl_const, ⟨‖c‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩

/-- Constant real functions belong to the real-symmetric $\mathcal{H}_\infty$ algebra. -/
theorem isRealRHPTransferFun_const (r : ℝ) : IsRealRHPTransferFun (fun _ ↦ (r : ℂ)) :=
  ⟨isRHPTransferFun_const r, fun _ _ ↦ by simp⟩

@[simp]
theorem rhpHInfNorm_const (c : ℂ) : rhpHInfNorm (fun _ ↦ c) = ‖c‖ := by
  apply le_antisymm
  · exact ((isRHPTransferFun_const c).rhpHInfNorm_le_iff).mpr fun _ _ ↦ le_rfl
  · exact (isRHPTransferFun_const c).norm_le_rhpHInfNorm zero_mem_closedRightHalfPlane

/-- Zero belongs to `IsRHPTransferFun`. -/
theorem isRHPTransferFun_zero : IsRHPTransferFun (0 : ℂ → ℂ) := isRHPTransferFun_const 0

/-- Zero belongs to `IsRealRHPTransferFun`. -/
theorem isRealRHPTransferFun_zero : IsRealRHPTransferFun (0 : ℂ → ℂ) := by
  rw [Pi.zero_def]; exact_mod_cast isRealRHPTransferFun_const 0

@[simp, grind =]
theorem rhpHInfNorm_zero : rhpHInfNorm (0 : ℂ → ℂ) = 0 := by
  rw [Pi.zero_def, rhpHInfNorm_const, norm_zero]

/-- One belongs to `IsRHPTransferFun`. -/
theorem isRHPTransferFun_one : IsRHPTransferFun (1 : ℂ → ℂ) := isRHPTransferFun_const 1

/-- One belongs to `IsRealRHPTransferFun`. -/
theorem isRealRHPTransferFun_one : IsRealRHPTransferFun (1 : ℂ → ℂ) := by
  rw [Pi.one_def]; exact_mod_cast isRealRHPTransferFun_const 1

@[simp, grind =]
theorem rhpHInfNorm_one : rhpHInfNorm (1 : ℂ → ℂ) = 1 := by
  rw [Pi.one_def, rhpHInfNorm_const, norm_one]

/-- Sum closure of `IsRHPTransferFun`. -/
theorem IsRHPTransferFun.add {M N : ℂ → ℂ} (hM : IsRHPTransferFun M) (hN : IsRHPTransferFun N) :
    IsRHPTransferFun (M + N) :=
  ⟨hM.1.add hN.1, ⟨rhpHInfNorm M + rhpHInfNorm N, by
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_add_le (M s) (N s)).trans
      (add_le_add (hM.norm_le_rhpHInfNorm hs) (hN.norm_le_rhpHInfNorm hs))⟩⟩

/-- Negation closure of `IsRHPTransferFun`. -/
theorem IsRHPTransferFun.neg {M : ℂ → ℂ} (hM : IsRHPTransferFun M) : IsRHPTransferFun (-M) :=
  ⟨hM.1.neg, ⟨rhpHInfNorm M, by
    rintro _ ⟨s, hs, rfl⟩; simpa using hM.norm_le_rhpHInfNorm hs⟩⟩

/-- Difference closure of `IsRHPTransferFun`. -/
theorem IsRHPTransferFun.sub {M N : ℂ → ℂ} (hM : IsRHPTransferFun M) (hN : IsRHPTransferFun N) :
    IsRHPTransferFun (M - N) :=
  ⟨hM.1.sub hN.1, ⟨rhpHInfNorm M + rhpHInfNorm N, by
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_sub_le (M s) (N s)).trans
      (add_le_add (hM.norm_le_rhpHInfNorm hs) (hN.norm_le_rhpHInfNorm hs))⟩⟩

/-- Scalar-multiplication closure of `IsRHPTransferFun`. -/
theorem IsRHPTransferFun.smul {M : ℂ → ℂ} (c : ℂ) (hM : IsRHPTransferFun M) :
    IsRHPTransferFun (c • M) :=
  ⟨hM.1.const_smul c, ⟨‖c‖ * rhpHInfNorm M, by
    rintro _ ⟨s, hs, rfl⟩
    simpa [norm_smul] using
      mul_le_mul_of_nonneg_left (hM.norm_le_rhpHInfNorm hs) (norm_nonneg c)⟩⟩

/-- Product closure of `IsRHPTransferFun`. -/
theorem IsRHPTransferFun.mul {M N : ℂ → ℂ} (hM : IsRHPTransferFun M) (hN : IsRHPTransferFun N) :
    IsRHPTransferFun (M * N) :=
  ⟨⟨hM.1.differentiableOn.mul hN.1.differentiableOn, hM.1.continuousOn.mul hN.1.continuousOn⟩,
    ⟨rhpHInfNorm M * rhpHInfNorm N, by
      rintro _ ⟨s, hs, rfl⟩
      simpa [norm_mul] using mul_le_mul (hM.norm_le_rhpHInfNorm hs) (hN.norm_le_rhpHInfNorm hs)
        (norm_nonneg _) (rhpHInfNorm_nonneg M)⟩⟩

/-- Submultiplicativity of `rhpHInfNorm`. -/
theorem IsRHPTransferFun.rhpHInfNorm_mul_le {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) : rhpHInfNorm (M * N) ≤ rhpHInfNorm M * rhpHInfNorm N :=
  ((hM.mul hN).rhpHInfNorm_le_iff).mpr fun s hs ↦ by
    simpa [norm_mul] using mul_le_mul (hM.norm_le_rhpHInfNorm hs) (hN.norm_le_rhpHInfNorm hs)
      (norm_nonneg _) (rhpHInfNorm_nonneg M)

/-- Pointwise inversion closure of `IsRHPTransferFun` under a uniform lower norm bound on
`Complex.closedRightHalfPlane`. -/
theorem IsRHPTransferFun.inv {M : ℂ → ℂ} (hM : IsRHPTransferFun M) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ s ∈ Complex.closedRightHalfPlane, c ≤ ‖M s‖) :
    IsRHPTransferFun (fun s ↦ (M s)⁻¹) := by
  have hne : ∀ s ∈ Complex.closedRightHalfPlane, M s ≠ 0 := fun s hs h0 ↦ by
    have := hlow s hs; simp [h0] at this; linarith
  refine ⟨⟨hM.1.differentiableOn.inv fun s hs ↦
      hne s (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs), ?_⟩, ⟨c⁻¹, ?_⟩⟩
  · rw [closure_openRightHalfPlane]; exact hM.continuousOn.inv₀ hne
  · rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [norm_inv]; exact inv_anti₀ hc (hlow s hs)

/-- An $\mathcal{H}_\infty$ transfer function admits a multiplicative inverse in
`IsRHPTransferFun` if and only if its modulus is uniformly bounded away from zero on
`Complex.closedRightHalfPlane`. -/
theorem IsRHPTransferFun.exists_inv_iff_bddBelow_norm {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    (∃ N : ℂ → ℂ, IsRHPTransferFun N ∧ ∀ s ∈ Complex.closedRightHalfPlane, M s * N s = 1) ↔
      ∃ c > 0, ∀ s ∈ Complex.closedRightHalfPlane, c ≤ ‖M s‖ := by
  constructor
  · rintro ⟨N, hN, hMN⟩
    have hN0 : 0 < ‖N 0‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := hMN 0 zero_mem_closedRightHalfPlane; simp [h0] at this
    have hNpos : 0 < rhpHInfNorm N :=
      hN0.trans_le (hN.norm_le_rhpHInfNorm zero_mem_closedRightHalfPlane)
    refine ⟨(rhpHInfNorm N)⁻¹, inv_pos.mpr hNpos,
      fun s hs ↦ (inv_le_iff_one_le_mul₀' hNpos).mpr ?_⟩
    calc (1 : ℝ) = ‖M s * N s‖ := by rw [hMN s hs, norm_one]
      _ = ‖N s‖ * ‖M s‖ := by rw [norm_mul, mul_comm]
      _ ≤ rhpHInfNorm N * ‖M s‖ :=
        mul_le_mul_of_nonneg_right (hN.norm_le_rhpHInfNorm hs) (norm_nonneg _)
  · rintro ⟨c, hc, hlow⟩
    refine ⟨fun s ↦ (M s)⁻¹, hM.inv hc hlow, fun s hs ↦ mul_inv_cancel₀ fun h0 ↦ ?_⟩
    have := hlow s hs; simp [h0] at this; linarith

/-- Sum closure of `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.add {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) : IsRealRHPTransferFun (M + N) :=
  ⟨hM.toRHP.add hN.toRHP, fun s hs ↦ by
    rw [Pi.add_apply, Pi.add_apply, hM.conjSymm hs, hN.conjSymm hs, star_add]⟩

/-- Negation closure of `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.neg {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) :
    IsRealRHPTransferFun (-M) :=
  ⟨hM.toRHP.neg, fun s hs ↦ by rw [Pi.neg_apply, Pi.neg_apply, hM.conjSymm hs, star_neg]⟩

/-- Difference closure of `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.sub {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) : IsRealRHPTransferFun (M - N) :=
  ⟨hM.toRHP.sub hN.toRHP, fun s hs ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, hM.conjSymm hs, hN.conjSymm hs, star_sub]⟩

/-- Real scalar-multiplication closure of `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.smul {M : ℂ → ℂ} (r : ℝ) (hM : IsRealRHPTransferFun M) :
    IsRealRHPTransferFun ((r : ℂ) • M) :=
  ⟨hM.toRHP.smul r, fun s hs ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hM.conjSymm hs, star_mul',
      Complex.star_def, Complex.conj_ofReal]⟩

/-- Product closure of `IsRealRHPTransferFun`. -/
theorem IsRealRHPTransferFun.mul {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) : IsRealRHPTransferFun (M * N) :=
  ⟨hM.toRHP.mul hN.toRHP, fun s hs ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, hM.conjSymm hs, hN.conjSymm hs, star_mul']⟩

/-- Inversion closure of `IsRealRHPTransferFun` under a uniform lower norm bound. -/
theorem IsRealRHPTransferFun.inv {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ s ∈ Complex.closedRightHalfPlane, c ≤ ‖M s‖) :
    IsRealRHPTransferFun (fun s ↦ (M s)⁻¹) :=
  ⟨hM.toRHP.inv hc hlow, fun s hs ↦ by dsimp only; rw [hM.conjSymm hs, star_inv₀]⟩

/-- Conjugate symmetry of a real $\mathcal{H}_\infty$ transfer function along the imaginary axis:
$M(-i\omega) = \overline{M(i\omega)}$. -/
theorem IsRealRHPTransferFun.imagAxis_neg {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) (ω : ℝ) :
    M (Complex.I * ((-ω : ℝ) : ℂ)) = star (M (Complex.I * (ω : ℂ))) := by
  have hstar : star (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by simp
  rw [← hstar, hM.conjSymm (imag_mem_closedRightHalfPlane ω)]

/-- Evenness of $\omega \mapsto \|M(i\omega)\|$ for real $\mathcal{H}_\infty$ transfer
functions. -/
theorem IsRealRHPTransferFun.norm_imagAxis_neg {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) (ω : ℝ) :
    ‖M (Complex.I * ((-ω : ℝ) : ℂ))‖ = ‖M (Complex.I * (ω : ℂ))‖ := by
  rw [hM.imagAxis_neg, norm_star]

/-- Zero-frequency value $M(0)$ of a real $\mathcal{H}_\infty$ transfer function has zero
imaginary part. -/
theorem IsRealRHPTransferFun.im_zero_eq_zero {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) :
    (M 0).im = 0 := by
  have h0 := hM.conjSymm zero_mem_closedRightHalfPlane
  rw [star_zero] at h0
  exact Complex.conj_eq_iff_im.mp h0.symm

/-- **Phragmén–Lindelöf Boundary Norm Identity (`iSup` form)**: for any right-half-plane
$\mathcal{H}_\infty$ transfer function $M$, its supremum norm over $\mathrm{Re}\,s \ge 0$ equals
its supremum norm along the imaginary axis $i\mathbb{R}$. -/
theorem IsRHPTransferFun.rhpHInfNorm_eq_iSup_imagAxis {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    rhpHInfNorm M = ⨆ ω : ℝ, ‖M (Complex.I * (ω : ℂ))‖ := by
  have hbdd_im : BddAbove (range fun ω : ℝ ↦ ‖M (Complex.I * (ω : ℂ))‖) :=
    ⟨rhpHInfNorm M, by
      rintro _ ⟨ω, rfl⟩; exact hM.norm_le_rhpHInfNorm (imag_mem_closedRightHalfPlane ω)⟩
  apply le_antisymm
  · rw [hM.rhpHInfNorm_le_iff]
    intro s hs
    have hopen : Complex.openRightHalfPlane = {z : ℂ | 0 < z.re} := Complex.openRightHalfPlane_def
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real (hopen ▸ hM.1) ?_ ?_ (fun ω ↦ ?_)
      (Complex.mem_closedRightHalfPlane_iff.mp hs)
    · refine ⟨1, one_lt_two, 0, isBigO_iff.mpr ⟨rhpHInfNorm M, ?_⟩⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦ ?_)
      simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
      exact hM.norm_le_rhpHInfNorm (Complex.mem_closedRightHalfPlane_iff.mpr (le_of_lt hz))
    · refine ⟨rhpHInfNorm M, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact hM.norm_le_rhpHInfNorm (by simpa using hx)
    · rw [mul_comm]; exact le_ciSup hbdd_im ω
  · exact ciSup_le fun ω ↦ hM.norm_le_rhpHInfNorm (imag_mem_closedRightHalfPlane ω)

/-- **Phragmén–Lindelöf Boundary Norm Identity (`sSup` form)**. -/
theorem IsRHPTransferFun.rhpHInfNorm_eq_sSup_imagAxis {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    rhpHInfNorm M = sSup ((fun ω : ℝ ↦ ‖M (Complex.I * (ω : ℂ))‖) '' Set.univ) := by
  rw [hM.rhpHInfNorm_eq_iSup_imagAxis, image_univ, sSup_range]

/-! ### Section 2: Plancherel $L^2(\mathbb{R})$ Multiplier Operators & Induced-Norm Identity -/

private lemma imag_two_pi_mul_mem_closedRightHalfPlane (ξ : ℝ) :
    2 * Real.pi * Complex.I * (ξ : ℂ) ∈ Complex.closedRightHalfPlane := by
  have h : 2 * Real.pi * Complex.I * (ξ : ℂ) =
      Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact imag_mem_closedRightHalfPlane _

private lemma continuous_freqEval {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    Continuous fun ξ : ℝ ↦ M (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  have h : (fun ξ : ℝ ↦ M (2 * Real.pi * Complex.I * (ξ : ℂ))) =
      fun ξ : ℝ ↦ M (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
    ext ξ; congr 1; push_cast; ring
  rw [h]
  exact hM.continuous_imagAxis.comp (continuous_const.mul continuous_id)

private lemma memLp_freqMulFun (M : ℂ → ℂ) (hM : IsRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun ξ : ℝ ↦ M (2 * Real.pi * Complex.I * (ξ : ℂ)) * (f : ℝ → ℂ) ξ) 2 volume :=
  (Lp.memLp f).of_le_mul
    ((continuous_freqEval hM).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ ↦ by
      change ‖M (2 * Real.pi * Complex.I * (ξ : ℂ)) * (f : ℝ → ℂ) ξ‖ ≤
        rhpHInfNorm M * ‖(f : ℝ → ℂ) ξ‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hM.norm_le_rhpHInfNorm (imag_two_pi_mul_mem_closedRightHalfPlane ξ)) (norm_nonneg _))

private noncomputable def freqMulFun (M : ℂ → ℂ) (hM : IsRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_freqMulFun M hM f).toLp _

private lemma coeFn_freqMulFun {M : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (freqMulFun M hM f : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ M (2 * Real.pi * Complex.I * (ξ : ℂ)) * (f : ℝ → ℂ) ξ :=
  (memLp_freqMulFun M hM f).coeFn_toLp

/-- Pointwise frequency-domain multiplication by $\xi \mapsto M(2\pi i \xi)$ on
$L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable def ltiFreqMultiplier (M : ℂ → ℂ) (hM : IsRHPTransferFun M) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := freqMulFun M hM
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [coeFn_freqMulFun hM (f + g), coeFn_freqMulFun hM f,
          coeFn_freqMulFun hM g, Lp.coeFn_add f g,
          Lp.coeFn_add (freqMulFun M hM f) (freqMulFun M hM g)] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [coeFn_freqMulFun hM (c • f), coeFn_freqMulFun hM f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (freqMulFun M hM f)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h1, h4, h2, h3, mul_left_comm] }
    (rhpHInfNorm M) fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [coeFn_freqMulFun hM f] with ξ hξ
      change ‖(freqMulFun M hM f : ℝ → ℂ) ξ‖ ≤ rhpHInfNorm M * ‖(f : ℝ → ℂ) ξ‖
      rw [hξ, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hM.norm_le_rhpHInfNorm (imag_two_pi_mul_mem_closedRightHalfPlane ξ)) (norm_nonneg _)

private lemma coeFn_ltiFreqMultiplier {M : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (ltiFreqMultiplier M hM f : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ M (2 * Real.pi * Complex.I * (ξ : ℂ)) * (f : ℝ → ℂ) ξ :=
  coeFn_freqMulFun hM f

/-- Time-domain complex $L^2(\mathbb{R}, \mathbb{C})$ LTI operator induced by an
$\mathcal{H}_\infty$ transfer function $M$ via Plancherel conjugation:
$\mathcal{F}^{-1} \circ M(2\pi i \cdot) \circ \mathcal{F}$. -/
noncomputable def ltiComplexMultiplier (M : ℂ → ℂ) (hM : IsRHPTransferFun M) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap) ∘L
    ltiFreqMultiplier M hM ∘L
    ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap)

/-- Definitional expansion of `Dynamics.ltiComplexMultiplier`. -/
theorem ltiComplexMultiplier_def (M : ℂ → ℂ) (hM : IsRHPTransferFun M) :
    ltiComplexMultiplier M hM =
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap) ∘L
        ltiFreqMultiplier M hM ∘L
        ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp]
theorem ltiComplexMultiplier_apply (M : ℂ → ℂ) (hM : IsRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ltiComplexMultiplier M hM f =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (ltiFreqMultiplier M hM (Lp.fourierTransformₗᵢ ℝ ℂ f)) := by
  rw [ltiComplexMultiplier_def]
  rfl

private lemma ltiFreqMultiplier_one :
    ltiFreqMultiplier (1 : ℂ → ℂ) isRHPTransferFun_one = 1 := by
  ext1 f; ext1
  filter_upwards [coeFn_ltiFreqMultiplier isRHPTransferFun_one f] with ξ hξ
  simpa using hξ

private lemma ltiFreqMultiplier_mul {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiFreqMultiplier (M * N) (hM.mul hN) = ltiFreqMultiplier M hM * ltiFreqMultiplier N hN := by
  ext1 f; ext1
  filter_upwards [coeFn_ltiFreqMultiplier (hM.mul hN) f,
    coeFn_ltiFreqMultiplier hM (ltiFreqMultiplier N hN f),
    coeFn_ltiFreqMultiplier hN f] with ξ hMN hM' hN'
  change (ltiFreqMultiplier (M * N) (hM.mul hN) f : ℝ → ℂ) ξ =
    (ltiFreqMultiplier M hM (ltiFreqMultiplier N hN f) : ℝ → ℂ) ξ
  rw [hMN, hM', hN', Pi.mul_apply, mul_assoc]

private lemma ltiFreqMultiplier_add {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiFreqMultiplier (M + N) (hM.add hN) = ltiFreqMultiplier M hM + ltiFreqMultiplier N hN := by
  ext1 f; ext1
  filter_upwards [coeFn_ltiFreqMultiplier (hM.add hN) f, coeFn_ltiFreqMultiplier hM f,
    coeFn_ltiFreqMultiplier hN f,
    Lp.coeFn_add (ltiFreqMultiplier M hM f) (ltiFreqMultiplier N hN f)] with ξ hMN hM' hN' hadd
  rw [add_apply, hadd, Pi.add_apply, hMN, hM', hN', Pi.add_apply, add_mul]

private lemma ltiFreqMultiplier_sub {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiFreqMultiplier (M - N) (hM.sub hN) = ltiFreqMultiplier M hM - ltiFreqMultiplier N hN := by
  ext1 f; ext1
  filter_upwards [coeFn_ltiFreqMultiplier (hM.sub hN) f, coeFn_ltiFreqMultiplier hM f,
    coeFn_ltiFreqMultiplier hN f,
    Lp.coeFn_sub (ltiFreqMultiplier M hM f) (ltiFreqMultiplier N hN f)] with ξ hMN hM' hN' hsub
  rw [sub_apply, hsub, Pi.sub_apply, hMN, hM', hN', Pi.sub_apply, sub_mul]

private lemma ltiFreqMultiplier_smul (c : ℂ) {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    ltiFreqMultiplier (c • M) (hM.smul c) = c • ltiFreqMultiplier M hM := by
  ext1 f; ext1
  filter_upwards [coeFn_ltiFreqMultiplier (hM.smul c) f, coeFn_ltiFreqMultiplier hM f,
    Lp.coeFn_smul c (ltiFreqMultiplier M hM f)] with ξ hcM hM' hsmul
  rw [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hcM, hM', Pi.smul_apply,
    smul_eq_mul, mul_assoc]

/-- Identity law for `Dynamics.ltiComplexMultiplier`. -/
@[simp, grind =]
theorem ltiComplexMultiplier_one :
    ltiComplexMultiplier (1 : ℂ → ℂ) isRHPTransferFun_one = 1 := by
  ext1 f
  rw [ltiComplexMultiplier_apply, ltiFreqMultiplier_one]
  simp

/-- Multiplicativity of `Dynamics.ltiComplexMultiplier`. -/
theorem ltiComplexMultiplier_mul {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiComplexMultiplier (M * N) (hM.mul hN) =
      ltiComplexMultiplier M hM * ltiComplexMultiplier N hN := by
  ext1 f
  change ltiComplexMultiplier (M * N) (hM.mul hN) f =
    ltiComplexMultiplier M hM (ltiComplexMultiplier N hN f)
  rw [ltiComplexMultiplier_apply, ltiComplexMultiplier_apply, ltiComplexMultiplier_apply,
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, ltiFreqMultiplier_mul hM hN]
  rfl

/-- Additivity of `Dynamics.ltiComplexMultiplier`. -/
theorem ltiComplexMultiplier_add {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiComplexMultiplier (M + N) (hM.add hN) =
      ltiComplexMultiplier M hM + ltiComplexMultiplier N hN := by
  ext1 f
  rw [ltiComplexMultiplier_apply, ltiFreqMultiplier_add, add_apply, add_apply, map_add,
    ltiComplexMultiplier_apply, ltiComplexMultiplier_apply]

/-- Subtractivity of `Dynamics.ltiComplexMultiplier`. -/
theorem ltiComplexMultiplier_sub {M N : ℂ → ℂ} (hM : IsRHPTransferFun M)
    (hN : IsRHPTransferFun N) :
    ltiComplexMultiplier (M - N) (hM.sub hN) =
      ltiComplexMultiplier M hM - ltiComplexMultiplier N hN := by
  ext1 f
  rw [ltiComplexMultiplier_apply, ltiFreqMultiplier_sub, sub_apply, sub_apply, map_sub,
    ltiComplexMultiplier_apply, ltiComplexMultiplier_apply]

/-- Scalar homogeneity of `Dynamics.ltiComplexMultiplier`. -/
theorem ltiComplexMultiplier_smul (c : ℂ) {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    ltiComplexMultiplier (c • M) (hM.smul c) = c • ltiComplexMultiplier M hM := by
  ext1 f
  rw [ltiComplexMultiplier_apply, ltiFreqMultiplier_smul, smul_apply, smul_apply, map_smul,
    ltiComplexMultiplier_apply]

private lemma norm_ltiComplexMultiplier_eq_freq (M : ℂ → ℂ) (hM : IsRHPTransferFun M) :
    ‖ltiComplexMultiplier M hM‖ = ‖ltiFreqMultiplier M hM‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [ltiComplexMultiplier_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map]
    calc ‖ltiFreqMultiplier M hM (Lp.fourierTransformₗᵢ ℝ ℂ f)‖
        ≤ ‖ltiFreqMultiplier M hM‖ * ‖Lp.fourierTransformₗᵢ ℝ ℂ f‖ :=
          (ltiFreqMultiplier M hM).le_opNorm _
      _ = ‖ltiFreqMultiplier M hM‖ * ‖f‖ := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    set f := (Lp.fourierTransformₗᵢ ℝ ℂ).symm g
    have h1 := (ltiComplexMultiplier M hM).le_opNorm f
    rwa [ltiComplexMultiplier_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply,
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map,
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map] at h1

private lemma measure_Ioo_ne_top (a b : ℝ) : (volume : Measure ℝ) (Ioo a b) ≠ ∞ :=
  (measure_Ioo_lt_top (μ := (volume : Measure ℝ))).ne

private lemma norm_indicator_interval_pos (ξ₀ r : ℝ) (hr : 0 < r) :
    0 < ‖indicatorConstLp 2 (measurableSet_Ioo (a := ξ₀ - r) (b := ξ₀ + r))
      (measure_Ioo_ne_top _ _) (1 : ℂ)‖ := by
  rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
    Real.volume_real_Ioo_of_le (by linarith)]
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma le_norm_ltiFreqMultiplier_of_freq (M : ℂ → ℂ) (hM : IsRHPTransferFun M)
    (ω₀ : ℝ) : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ ‖ltiFreqMultiplier M hM‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases h0 : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ δ
  · exact h0.trans (le_add_of_nonneg_left (norm_nonneg _))
  · push Not at h0
    set c : ℝ := ‖M (Complex.I * (ω₀ : ℂ))‖ - δ / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hc_lt : c < ‖M (Complex.I * (ω₀ : ℂ))‖ := by dsimp [c]; linarith
    set ξ₀ : ℝ := ω₀ / (2 * Real.pi)
    have hξ₀ : 2 * Real.pi * Complex.I * (ξ₀ : ℂ) = Complex.I * (ω₀ : ℂ) := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
      push_cast [ξ₀]; field_simp
    have hcont : ContinuousAt (fun ξ : ℝ ↦ ‖M (2 * Real.pi * Complex.I * (ξ : ℂ))‖) ξ₀ :=
      (continuous_freqEval hM).norm.continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <|
      hcont.eventually (Ioi_mem_nhds (by simpa only [hξ₀] using hc_lt))
    set s : Set ℝ := Ioo (ξ₀ - r) (ξ₀ + r)
    set u : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 measurableSet_Ioo (measure_Ioo_ne_top _ _) (1 : ℂ)
    have hu_pos : 0 < ‖u‖ := norm_indicator_interval_pos ξ₀ r hr
    have hle : ‖(c : ℂ) • u‖ ≤ ‖ltiFreqMultiplier M hM u‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_smul (c : ℂ) u, coeFn_ltiFreqMultiplier hM u,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioo (a := ξ₀ - r)
          (b := ξ₀ + r)) (hμs := measure_Ioo_ne_top _ _) (c := (1 : ℂ))] with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      by_cases hξ : ξ ∈ s
      · rw [Set.indicator_of_mem hξ, norm_one, mul_one, mul_one]
        exact (hball (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hξ.2],
          by linarith [hξ.1]⟩)).le
      · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
    have hnorm_smul : ‖(c : ℂ) • u‖ = c * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hcle : c ≤ ‖ltiFreqMultiplier M hM‖ :=
      le_of_mul_le_mul_right
        (hnorm_smul ▸ hle.trans ((ltiFreqMultiplier M hM).le_opNorm u)) hu_pos
    have : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ c + δ := by dsimp [c]; linarith
    linarith

/-- **Exact Complex $L^2$-Induced Operator Norm Identity**:
$\|\mathcal{M}_M\|_{L^2(\mathbb{R},\mathbb{C}) \to L^2(\mathbb{R},\mathbb{C})} =
\|M\|_{\mathcal{H}_\infty}$. -/
@[simp]
theorem norm_ltiComplexMultiplier (M : ℂ → ℂ) (hM : IsRHPTransferFun M) :
    ‖ltiComplexMultiplier M hM‖ = rhpHInfNorm M := by
  rw [norm_ltiComplexMultiplier_eq_freq]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (rhpHInfNorm_nonneg M) _) ?_
  rw [hM.rhpHInfNorm_eq_iSup_imagAxis]
  exact ciSup_le (le_norm_ltiFreqMultiplier_of_freq M hM)

/-- Isometric embedding of real-valued $L^2(\mathbb{R}, \mathbb{R})$ signals into complex-valued
$L^2(\mathbb{R}, \mathbb{C})$ signals. -/
noncomputable def realToComplexL2 :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).toLinearMap
  norm_map' u := by
    apply le_antisymm
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u]
        with x hx
      have hx' : (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) u : ℝ → ℂ) x =
          ((u : ℝ → ℝ) x : ℂ) := hx
      change ‖(Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) u : ℝ → ℂ) x‖ ≤ ‖(u : ℝ → ℝ) x‖
      rw [hx', Complex.norm_real]
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u]
        with x hx
      have hx' : (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) u : ℝ → ℂ) x =
          ((u : ℝ → ℝ) x : ℂ) := hx
      change ‖(u : ℝ → ℝ) x‖ ≤ ‖(Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) u : ℝ → ℂ) x‖
      rw [hx', Complex.norm_real]

private lemma coeFn_realToComplexL2 (u : Lp ℝ 2 (volume : Measure ℝ)) :
    (realToComplexL2 u : ℝ → ℂ) =ᵐ[volume] fun x ↦ ((u : ℝ → ℝ) x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u

private noncomputable def conjL2 :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure ℝ)

private noncomputable def negL2 :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ (Neg.neg : ℝ → ℝ)
    (Measure.measurePreserving_neg (μ := (volume : Measure ℝ)))).toContinuousLinearMap

private lemma coeFn_conjL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjL2 f : ℝ → ℂ) =ᵐ[volume] fun x ↦ star ((f : ℝ → ℂ) x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) f

private lemma coeFn_negL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (negL2 f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (f : ℝ → ℂ) (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg (μ := (volume : Measure ℝ)))

private lemma conjL2_realToComplexL2 (u : Lp ℝ 2 (volume : Measure ℝ)) :
    conjL2 (realToComplexL2 u) = realToComplexL2 u := by
  ext1
  filter_upwards [coeFn_conjL2 (realToComplexL2 u), coeFn_realToComplexL2 u] with x hx1 hx2
  rw [hx1, hx2, Complex.star_def, Complex.conj_ofReal]

private lemma realToComplexL2_re_of_conjL2_eq {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : conjL2 f = f) :
    realToComplexL2 (Complex.reCLM.compLpL 2 (volume : Measure ℝ) f) = f := by
  ext1
  have hcongr : (conjL2 f : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by rw [hf]
  filter_upwards [coeFn_realToComplexL2 (Complex.reCLM.compLpL 2 (volume : Measure ℝ) f),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) f,
    coeFn_conjL2 f, hcongr] with x hx1 hx2 hx3 h4
  rw [hx1, hx2, Complex.reCLM_apply]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (hx3.symm.trans h4)).symm

private lemma negL2_negL2 (f : Lp ℂ 2 (volume : Measure ℝ)) : negL2 (negL2 f) = f := by
  ext1
  have hmp := Measure.measurePreserving_neg (μ := (volume : Measure ℝ))
  have h1 := coeFn_negL2 (negL2 f)
  have h2 := hmp.quasiMeasurePreserving.ae (coeFn_negL2 f)
  filter_upwards [h1, h2] with x hx1 hx2
  have hx2' : (negL2 f : ℝ → ℂ) (-x) = (f : ℝ → ℂ) (- -x) := hx2
  rw [hx1, hx2', neg_neg]

private lemma conjL2_schwartz (φ : 𝓢(ℝ, ℂ)) :
    conjL2 (φ.toLp 2) = (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 := by
  ext1
  filter_upwards [coeFn_conjL2 (φ.toLp 2), (φ.memLp 2 volume).coeFn_toLp,
    ((φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).memLp 2 volume).coeFn_toLp] with x hx1 hx2 hx3
  have hx2' : ((φ.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) x) = φ x := hx2
  have hx3' : (((φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 (volume : Measure ℝ) :
      ℝ → ℂ) x) = star (φ x) := hx3
  rw [hx1, hx2', hx3']

private lemma conjL2_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    conjL2 (Lp.fourierTransformₗᵢ ℝ ℂ f) = negL2 (Lp.fourierTransformₗᵢ ℝ ℂ (conjL2 f)) := by
  change conjL2 (𝓕 f) = negL2 (𝓕 (conjL2 f))
  set p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ conjL2 (𝓕 g) = negL2 (𝓕 (conjL2 g))
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f (isClosed_eq ?_ ?_) ?_
  · exact conjL2.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  · exact negL2.continuous.comp ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp conjL2.continuous)
  · intro φ
    dsimp [p]
    rw [SchwartzMap.toLp_fourier_eq, conjL2_schwartz, conjL2_schwartz,
      SchwartzMap.toLp_fourier_eq]
    ext1
    have hmp := Measure.measurePreserving_neg (μ := (volume : Measure ℝ))
    have h1 := ((𝓕 φ).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).memLp 2 (volume : Measure ℝ)
      |>.coeFn_toLp
    have h2 := coeFn_negL2 ((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).toLp 2)
    have h3 := hmp.quasiMeasurePreserving.ae
      (((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).memLp 2
        (volume : Measure ℝ)).coeFn_toLp)
    filter_upwards [h1, h2, h3] with ξ hx1 hx2 hx3
    have hx1' : (((𝓕 φ).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 : ℝ → ℂ) ξ =
        star (((𝓕 φ : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ) := hx1
    have hx2' : (negL2 ((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).toLp 2) :
        ℝ → ℂ) ξ =
        ((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).toLp 2 : ℝ → ℂ) (-ξ) := hx2
    have hx3' : ((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).toLp 2 : ℝ → ℂ) (-ξ) =
        ((𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) : SchwartzMap ℝ ℂ) : ℝ → ℂ) (-ξ) :=
      hx3
    rw [hx1', hx2', hx3', SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
      Real.fourier_eq]
    have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm
      ((Real.fourierIntegral_convergent_iff (μ := (volume : Measure ℝ))
        (f := (φ : ℝ → ℂ)) ξ).mpr (φ.integrable (μ := volume)))
    have hstar : star (∫ v : ℝ, 𝐞 (-inner ℝ v ξ) • (φ : ℝ → ℂ) v) =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ v : ℝ, 𝐞 (-inner ℝ v ξ) • (φ : ℝ → ℂ) v) := rfl
    rw [hstar, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change star ((𝐞 (-inner ℝ x ξ) : Circle) • (φ : ℝ → ℂ) x) =
      (𝐞 (-inner ℝ x (-ξ)) : Circle) • ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ((φ : ℝ → ℂ) x))
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, star_mul',
      show star ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) = ((𝐞 (-inner ℝ x (-ξ)) : Circle) : ℂ) by
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv,
          inner_neg_right, neg_neg]]
    rfl

private lemma conjL2_fourierInv (g : Lp ℂ 2 (volume : Measure ℝ)) :
    conjL2 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (negL2 (conjL2 g)) := by
  have h := conjL2_fourier ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g)
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g] at h
  have hneg := congrArg negL2 h
  rw [negL2_negL2] at hneg
  exact (congrArg (Lp.fourierTransformₗᵢ ℝ ℂ).symm hneg |>.trans
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _)).symm

private lemma negL2_conjL2_ltiFreqMultiplier {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    negL2 (conjL2 (ltiFreqMultiplier M hM.toRHP g)) =
      ltiFreqMultiplier M hM.toRHP (negL2 (conjL2 g)) := by
  ext1
  have hmp := Measure.measurePreserving_neg (μ := (volume : Measure ℝ))
  have h1 := coeFn_negL2 (conjL2 (ltiFreqMultiplier M hM.toRHP g))
  have h2 := hmp.quasiMeasurePreserving.ae (coeFn_conjL2 (ltiFreqMultiplier M hM.toRHP g))
  have h3 := hmp.quasiMeasurePreserving.ae (coeFn_ltiFreqMultiplier hM.toRHP g)
  have h4 := coeFn_ltiFreqMultiplier hM.toRHP (negL2 (conjL2 g))
  have h5 := coeFn_negL2 (conjL2 g)
  have h6 := hmp.quasiMeasurePreserving.ae (coeFn_conjL2 g)
  filter_upwards [h1, h2, h3, h4, h5, h6] with ξ hx1 hx2 hx3 hx4 hx5 hx6
  have hx2' : (conjL2 (ltiFreqMultiplier M hM.toRHP g) : ℝ → ℂ) (-ξ) =
      star ((ltiFreqMultiplier M hM.toRHP g : ℝ → ℂ) (-ξ)) := hx2
  have hx3' : (ltiFreqMultiplier M hM.toRHP g : ℝ → ℂ) (-ξ) =
      M (2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ)) * (g : ℝ → ℂ) (-ξ) := hx3
  have hx6' : (conjL2 g : ℝ → ℂ) (-ξ) = star ((g : ℝ → ℂ) (-ξ)) := hx6
  rw [hx1, hx2', hx3', hx4, hx5, hx6', star_mul']
  have hsymm : star (M (2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ))) =
      M (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
    have ha : 2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) =
        Complex.I * ((-(2 * Real.pi * ξ) : ℝ) : ℂ) := by push_cast; ring
    have hb : 2 * Real.pi * Complex.I * (ξ : ℂ) =
        Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [ha, hM.imagAxis_neg (2 * Real.pi * ξ), star_star, hb]
  rw [hsymm, mul_comm]

private lemma conjL2_ltiComplexMultiplier {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    conjL2 (ltiComplexMultiplier M hM.toRHP f) = ltiComplexMultiplier M hM.toRHP (conjL2 f) := by
  rw [ltiComplexMultiplier_apply, conjL2_fourierInv, negL2_conjL2_ltiFreqMultiplier hM]
  have hf := congrArg negL2 (conjL2_fourier f)
  rw [negL2_negL2] at hf
  rw [hf]
  rfl

/-- Time-domain real $L^2(\mathbb{R}, \mathbb{R})$ LTI operator induced by a real-symmetric
$\mathcal{H}_\infty$ transfer function $M$. -/
noncomputable def ltiRealOperator (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Complex.reCLM.compLpL 2 (volume : Measure ℝ)) ∘L
    ((ltiComplexMultiplier M hM.toRHP).restrictScalars ℝ) ∘L
    realToComplexL2.toContinuousLinearMap

private lemma ltiRealOperator_apply (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ltiRealOperator M hM u =
      Complex.reCLM.compLpL 2 (volume : Measure ℝ)
        (ltiComplexMultiplier M hM.toRHP (realToComplexL2 u)) := rfl

/-- Intertwining identity between `Dynamics.ltiRealOperator` and
`Dynamics.ltiComplexMultiplier` via `Dynamics.realToComplexL2`. -/
theorem realToComplexL2_ltiRealOperator (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    realToComplexL2 (ltiRealOperator M hM u) =
      ltiComplexMultiplier M hM.toRHP (realToComplexL2 u) := by
  rw [ltiRealOperator_apply]
  refine realToComplexL2_re_of_conjL2_eq ?_
  rw [conjL2_ltiComplexMultiplier hM, conjL2_realToComplexL2]

/-- Identity law for `Dynamics.ltiRealOperator`. -/
@[simp, grind =]
theorem ltiRealOperator_one : ltiRealOperator (1 : ℂ → ℂ) isRealRHPTransferFun_one = 1 := by
  ext1 u
  apply realToComplexL2.injective
  rw [realToComplexL2_ltiRealOperator, ltiComplexMultiplier_one]
  rfl

/-- Multiplicativity of `Dynamics.ltiRealOperator`. -/
theorem ltiRealOperator_mul {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) :
    ltiRealOperator (M * N) (hM.mul hN) = ltiRealOperator M hM * ltiRealOperator N hN := by
  ext1 u
  apply realToComplexL2.injective
  change realToComplexL2 (ltiRealOperator (M * N) (hM.mul hN) u) =
    realToComplexL2 (ltiRealOperator M hM (ltiRealOperator N hN u))
  rw [realToComplexL2_ltiRealOperator, realToComplexL2_ltiRealOperator,
    realToComplexL2_ltiRealOperator, ltiComplexMultiplier_mul]
  rfl

/-- Additivity of `Dynamics.ltiRealOperator`. -/
theorem ltiRealOperator_add {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) :
    ltiRealOperator (M + N) (hM.add hN) = ltiRealOperator M hM + ltiRealOperator N hN := by
  ext1 u
  apply realToComplexL2.injective
  change realToComplexL2 (ltiRealOperator (M + N) (hM.add hN) u) =
    realToComplexL2 (ltiRealOperator M hM u + ltiRealOperator N hN u)
  rw [map_add, realToComplexL2_ltiRealOperator, realToComplexL2_ltiRealOperator,
    realToComplexL2_ltiRealOperator, ltiComplexMultiplier_add]
  rfl

/-- Subtractivity of `Dynamics.ltiRealOperator`. -/
theorem ltiRealOperator_sub {M N : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hN : IsRealRHPTransferFun N) :
    ltiRealOperator (M - N) (hM.sub hN) = ltiRealOperator M hM - ltiRealOperator N hN := by
  ext1 u
  apply realToComplexL2.injective
  change realToComplexL2 (ltiRealOperator (M - N) (hM.sub hN) u) =
    realToComplexL2 (ltiRealOperator M hM u - ltiRealOperator N hN u)
  rw [map_sub, realToComplexL2_ltiRealOperator, realToComplexL2_ltiRealOperator,
    realToComplexL2_ltiRealOperator, ltiComplexMultiplier_sub]
  rfl

/-- Real scalar homogeneity of `Dynamics.ltiRealOperator`. -/
theorem ltiRealOperator_smul (r : ℝ) {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) :
    ltiRealOperator ((r : ℂ) • M) (hM.smul r) = r • ltiRealOperator M hM := by
  ext1 u
  apply realToComplexL2.injective
  change realToComplexL2 (ltiRealOperator ((r : ℂ) • M) (hM.smul r) u) =
    realToComplexL2 (r • ltiRealOperator M hM u)
  rw [map_smul, realToComplexL2_ltiRealOperator, realToComplexL2_ltiRealOperator,
    ltiComplexMultiplier_smul (r : ℂ) hM.toRHP, smul_apply]
  exact (algebraMap_smul ℂ r _).symm

private lemma norm_ltiRealOperator_le (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M) :
    ‖ltiRealOperator M hM‖ ≤ rhpHInfNorm M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (rhpHInfNorm_nonneg M) fun u ↦ ?_
  rw [← realToComplexL2.norm_map, realToComplexL2_ltiRealOperator]
  calc ‖ltiComplexMultiplier M hM.toRHP (realToComplexL2 u)‖
      ≤ ‖ltiComplexMultiplier M hM.toRHP‖ * ‖realToComplexL2 u‖ :=
        (ltiComplexMultiplier M hM.toRHP).le_opNorm _
    _ = rhpHInfNorm M * ‖u‖ := by rw [norm_ltiComplexMultiplier, realToComplexL2.norm_map]

private lemma exists_real_l2_freq_bump (ξ₀ r : ℝ) (hr : 0 < r) :
    let s : Set ℝ := Ioo (ξ₀ - r) (ξ₀ + r) ∪ Ioo (-ξ₀ - r) (-ξ₀ + r)
    ∃ (u : Lp ℝ 2 (volume : Measure ℝ)) (hs : MeasurableSet s) (hμs : volume s ≠ ∞),
      0 < ‖u‖ ∧
        Lp.fourierTransformₗᵢ ℝ ℂ (realToComplexL2 u) = indicatorConstLp 2 hs hμs (1 : ℂ) := by
  intro s
  have hs_meas : MeasurableSet s := measurableSet_Ioo.union measurableSet_Ioo
  have hμs : volume s ≠ ∞ := (measure_union_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
  set g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs_meas hμs (1 : ℂ)
  have hsymm_s : ∀ ξ : ℝ, -ξ ∈ s ↔ ξ ∈ s := fun ξ ↦ by
    simp only [s, mem_union, mem_Ioo]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  have hconj_g : conjL2 g = g := by
    ext1
    filter_upwards [coeFn_conjL2 g,
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hμs) (c := (1 : ℂ))]
      with ξ hx1 hx2
    rw [hx1, hx2]
    by_cases hξ : ξ ∈ s <;> simp [hξ]
  have hneg_g : negL2 g = g := by
    ext1
    have hmp := Measure.measurePreserving_neg (μ := (volume : Measure ℝ))
    have h2 := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := hs_meas) (hμs := hμs) (c := (1 : ℂ))
    filter_upwards [coeFn_negL2 g, h2, hmp.quasiMeasurePreserving.ae h2] with ξ hx1 hx2 hx3
    rw [hx1, hx3, hx2]
    by_cases hξ : ξ ∈ s
    · rw [Set.indicator_of_mem ((hsymm_s ξ).mpr hξ), Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem (fun h ↦ hξ ((hsymm_s ξ).mp h)), Set.indicator_of_notMem hξ]
  set f : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm g
  have hconj_f : conjL2 f = f := by dsimp [f]; rw [conjL2_fourierInv, hconj_g, hneg_g]
  set u : Lp ℝ 2 (volume : Measure ℝ) := Complex.reCLM.compLpL 2 (volume : Measure ℝ) f
  have hu_eq : realToComplexL2 u = f := realToComplexL2_re_of_conjL2_eq hconj_f
  have hg_pos : 0 < ‖g‖ := by
    refine (norm_indicator_interval_pos ξ₀ r hr).trans_le (Lp.norm_le_norm_of_ae_le ?_)
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
        (hs := measurableSet_Ioo (a := ξ₀ - r) (b := ξ₀ + r)) (hμs := measure_Ioo_ne_top _ _)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hμs) (c := (1 : ℂ))]
      with ξ h1 h2
    rw [h1, h2]
    by_cases hξ : ξ ∈ Ioo (ξ₀ - r) (ξ₀ + r)
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (Set.mem_union_left _ hξ)]
    · rw [Set.indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _
  have hu_pos : 0 < ‖u‖ := by
    rwa [← realToComplexL2.norm_map, hu_eq, (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map]
  exact ⟨u, hs_meas, hμs, hu_pos, hu_eq ▸ (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g⟩

private lemma le_norm_ltiRealOperator_of_freq (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M)
    (ω₀ : ℝ) : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ ‖ltiRealOperator M hM‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases h0 : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ δ
  · exact h0.trans (le_add_of_nonneg_left (norm_nonneg _))
  · push Not at h0
    set c : ℝ := ‖M (Complex.I * (ω₀ : ℂ))‖ - δ / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hc_lt : c < ‖M (Complex.I * (ω₀ : ℂ))‖ := by dsimp [c]; linarith
    set ξ₀ : ℝ := ω₀ / (2 * Real.pi)
    have hξ₀ : 2 * Real.pi * Complex.I * (ξ₀ : ℂ) = Complex.I * (ω₀ : ℂ) := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
      push_cast [ξ₀]; field_simp
    have hcont : ContinuousAt (fun ξ : ℝ ↦ ‖M (2 * Real.pi * Complex.I * (ξ : ℂ))‖) ξ₀ :=
      (continuous_freqEval hM.toRHP).norm.continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <|
      hcont.eventually (Ioi_mem_nhds (by simpa only [hξ₀] using hc_lt))
    obtain ⟨u, hs_meas, hμs, hu_pos, hFu⟩ := exists_real_l2_freq_bump ξ₀ r hr
    set s : Set ℝ := Ioo (ξ₀ - r) (ξ₀ + r) ∪ Ioo (-ξ₀ - r) (-ξ₀ + r)
    set g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs_meas hμs (1 : ℂ)
    have hle : c * ‖g‖ ≤ ‖ltiFreqMultiplier M hM.toRHP g‖ := by
      have hsmul_le : ‖(c : ℂ) • g‖ ≤ ‖ltiFreqMultiplier M hM.toRHP g‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [Lp.coeFn_smul (c : ℂ) g, coeFn_ltiFreqMultiplier hM.toRHP g,
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hμs) (c := (1 : ℂ))]
          with ξ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc.le]
        rcases em (ξ ∈ s) with hξ | hξ
        · rw [Set.indicator_of_mem hξ, norm_one, mul_one, mul_one]
          rcases hξ with hpos | hneg
          · exact (hball (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hpos.2],
              by linarith [hpos.1]⟩)).le
          · have ha : 2 * Real.pi * Complex.I * (ξ : ℂ) =
                Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by push_cast; ring
            have hb : 2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) =
                Complex.I * ((-(2 * Real.pi * ξ) : ℝ) : ℂ) := by push_cast; ring
            rw [ha, ← hM.norm_imagAxis_neg (2 * Real.pi * ξ), ← hb]
            exact (hball (by
              rw [Real.dist_eq, abs_sub_lt_iff]
              exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩)).le
        · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hsmul_le
    have hnorm_op : ‖ltiRealOperator M hM u‖ = ‖ltiFreqMultiplier M hM.toRHP g‖ := by
      rw [← realToComplexL2.norm_map, realToComplexL2_ltiRealOperator, ltiComplexMultiplier_apply,
        (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map, hFu]
    have hnorm_u : ‖u‖ = ‖g‖ := by
      rw [← realToComplexL2.norm_map, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, hFu]
    have hcle : c ≤ ‖ltiRealOperator M hM‖ :=
      le_of_mul_le_mul_right
        ((hnorm_u ▸ hnorm_op ▸ hle).trans ((ltiRealOperator M hM).le_opNorm u)) hu_pos
    have : ‖M (Complex.I * (ω₀ : ℂ))‖ ≤ c + δ := by dsimp [c]; linarith
    linarith

/-- **Exact Real $L^2$-Induced Operator Norm Identity**:
$\|\mathcal{M}_M^{\mathbb{R}}\|_{L^2(\mathbb{R},\mathbb{R}) \to L^2(\mathbb{R},\mathbb{R})} =
\|M\|_{\mathcal{H}_\infty}$. -/
@[simp]
theorem norm_ltiRealOperator (M : ℂ → ℂ) (hM : IsRealRHPTransferFun M) :
    ‖ltiRealOperator M hM‖ = rhpHInfNorm M := by
  apply le_antisymm (norm_ltiRealOperator_le M hM)
  rw [hM.toRHP.rhpHInfNorm_eq_iSup_imagAxis]
  exact ciSup_le (le_norm_ltiRealOperator_of_freq M hM)

/-! ### Section 3: Explicit Delay and First-Order All-Pass Destabilizing Perturbations -/

/-- Pure time-delay transfer function $g e^{-Ts}$. -/
noncomputable def delayTransferFun (gain T : ℝ) (s : ℂ) : ℂ :=
  (gain : ℂ) * Complex.exp (-(T : ℂ) * s)

/-- Definitional expansion of `Dynamics.delayTransferFun`. -/
theorem delayTransferFun_def (gain T : ℝ) (s : ℂ) :
    delayTransferFun gain T s = (gain : ℂ) * Complex.exp (-(T : ℂ) * s) := by rfl

/-- Any nonnegative time delay $T \ge 0$ defines a real-symmetric right-half-plane
$\mathcal{H}_\infty$ transfer function. -/
theorem isRealRHPTransferFun_delayTransferFun (gain : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsRealRHPTransferFun (delayTransferFun gain T) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hdiff : Differentiable ℂ (delayTransferFun gain T) :=
      (differentiable_const _).mul ((differentiable_id.const_mul (-(T : ℂ))).cexp)
    exact hdiff.diffContOnCl
  · refine ⟨|gain|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [delayTransferFun_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(T : ℂ) * s).re = -T * s.re := by simp
    rw [hre]
    exact mul_le_of_le_one_right (abs_nonneg gain)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT)
        (Complex.mem_closedRightHalfPlane_iff.mp hs)))
  · intro s _
    simp [delayTransferFun_def, ← Complex.exp_conj]

/-- The $\mathcal{H}_\infty$ norm of a causal pure delay $g e^{-Ts}$ ($T \ge 0$) equals
$|g|$. -/
@[simp]
theorem rhpHInfNorm_delayTransferFun (gain : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    rhpHInfNorm (delayTransferFun gain T) = |gain| := by
  have hD := isRealRHPTransferFun_delayTransferFun gain hT
  apply le_antisymm
  · rw [hD.toRHP.rhpHInfNorm_le_iff]
    intro s hs
    rw [delayTransferFun_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(T : ℂ) * s).re = -T * s.re := by simp
    rw [hre]
    exact mul_le_of_le_one_right (abs_nonneg gain)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT)
        (Complex.mem_closedRightHalfPlane_iff.mp hs)))
  · have h0 := hD.toRHP.norm_le_rhpHInfNorm zero_mem_closedRightHalfPlane
    simpa [delayTransferFun_def] using h0

/-- First-order all-pass rational transfer function $g \frac{s - a}{s + a}$. -/
noncomputable def allPassTransferFun (gain a : ℝ) (s : ℂ) : ℂ :=
  (gain : ℂ) * (s - (a : ℂ)) / (s + (a : ℂ))

/-- Definitional expansion of `Dynamics.allPassTransferFun`. -/
theorem allPassTransferFun_def (gain a : ℝ) (s : ℂ) :
    allPassTransferFun gain a s = (gain : ℂ) * (s - (a : ℂ)) / (s + (a : ℂ)) := by rfl

private lemma add_ofReal_ne_zero_of_mem_rhp {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : s + (a : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]

private lemma norm_sub_ofReal_le_add_ofReal {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : ‖s - (a : ℂ)‖ ≤ ‖s + (a : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith [Complex.mem_closedRightHalfPlane_iff.mp hs]

/-- Every stable first-order all-pass filter $g (s - a)/(s + a)$ with $a > 0$ is a
real-symmetric right-half-plane $\mathcal{H}_\infty$ transfer function. -/
theorem isRealRHPTransferFun_allPassTransferFun (gain : ℝ) {a : ℝ} (ha : 0 < a) :
    IsRealRHPTransferFun (allPassTransferFun gain a) := by
  have hnum : Differentiable ℂ (fun s : ℂ ↦ (gain : ℂ) * (s - (a : ℂ))) :=
    (differentiable_const _).mul (differentiable_id.sub_const _)
  have hden : Differentiable ℂ (fun s : ℂ ↦ s + (a : ℂ)) := differentiable_id.add_const _
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hnum.differentiableOn.div hden.differentiableOn fun s hs ↦
      add_ofReal_ne_zero_of_mem_rhp ha (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)
  · rw [closure_openRightHalfPlane]
    exact hnum.continuous.continuousOn.div hden.continuous.continuousOn fun s hs ↦
      add_ofReal_ne_zero_of_mem_rhp ha hs
  · refine ⟨|gain|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [allPassTransferFun_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < ‖s + (a : ℂ)‖ := norm_pos_iff.mpr (add_ofReal_ne_zero_of_mem_rhp ha hs)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (abs_nonneg gain)
      ((div_le_one hpos).mpr (norm_sub_ofReal_le_add_ofReal ha hs))
  · intro s _
    simp only [allPassTransferFun_def, Complex.star_def, map_div₀, map_mul, map_sub, map_add,
      Complex.conj_ofReal]

/-- The $\mathcal{H}_\infty$ norm of a stable all-pass filter $g (s - a)/(s + a)$ ($a > 0$)
equals $|g|$. -/
@[simp]
theorem rhpHInfNorm_allPassTransferFun (gain : ℝ) {a : ℝ} (ha : 0 < a) :
    rhpHInfNorm (allPassTransferFun gain a) = |gain| := by
  have hA := isRealRHPTransferFun_allPassTransferFun gain ha
  apply le_antisymm
  · rw [hA.toRHP.rhpHInfNorm_le_iff]
    intro s hs
    rw [allPassTransferFun_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_div_assoc]
    exact mul_le_of_le_one_right (abs_nonneg gain)
      ((div_le_one (norm_pos_iff.mpr (add_ofReal_ne_zero_of_mem_rhp ha hs))).mpr
        (norm_sub_ofReal_le_add_ofReal ha hs))
  · have h0 := hA.toRHP.norm_le_rhpHInfNorm zero_mem_closedRightHalfPlane
    simpa [allPassTransferFun_def, ha.ne'] using h0

/-- Explicit phase-matching pure-delay destabilizer at any positive frequency $\omega_0 > 0$
where $\|M(i\omega_0)\| \ge \varepsilon^{-1}$. -/
theorem exists_delayTransferFun_destabilizer {M : ℂ → ℂ} {ε ω₀ : ℝ} (hε : 0 < ε)
    (hω₀ : 0 < ω₀) (hgain : ε⁻¹ ≤ ‖M (Complex.I * (ω₀ : ℂ))‖) :
    ∃ T ≥ 0, ∃ gain : ℝ, |gain| ≤ ε ∧ 0 < gain ∧
      M (Complex.I * (ω₀ : ℂ)) * delayTransferFun gain T (Complex.I * (ω₀ : ℂ)) = 1 := by
  set z : ℂ := M (Complex.I * (ω₀ : ℂ))
  have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hε).trans_le hgain
  set gain : ℝ := ‖z‖⁻¹
  have hgain_pos : 0 < gain := inv_pos.mpr hz_pos
  have hgain_le : |gain| ≤ ε := by
    rw [abs_of_pos hgain_pos]
    exact (inv_le_iff_one_le_mul₀' hz_pos).mpr
      ((inv_le_iff_one_le_mul₀' hε).mp hgain |>.trans_eq (mul_comm _ _))
  set θ : ℝ := Complex.arg z
  set θ' : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hθ'_nonneg : 0 ≤ θ' := by
    by_cases hθ : 0 ≤ θ
    · simp [θ', hθ]
    · push Not at hθ
      simp only [θ', hθ.not_ge, ↓reduceIte]
      linarith [Complex.neg_pi_lt_arg z]
  set T : ℝ := θ' / ω₀
  have hT_nonneg : 0 ≤ T := div_nonneg hθ'_nonneg hω₀.le
  refine ⟨T, hT_nonneg, gain, hgain_le, hgain_pos, ?_⟩
  have hexp_eq : Complex.exp (-(T : ℂ) * (Complex.I * (ω₀ : ℂ))) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hmul : -(T : ℂ) * (Complex.I * (ω₀ : ℂ)) = -((θ' : ℂ) * Complex.I) := by
      have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
      dsimp only [T]; push_cast; field_simp [hωc]
    rw [hmul]
    by_cases hθ : 0 ≤ θ
    · simp [θ', hθ]
    · simp only [θ', hθ, ↓reduceIte]
      rw [show -(((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          -(θ : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [delayTransferFun_def, hexp_eq]
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  calc z * ((gain : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))
      = ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((gain : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) := by rw [← hpolar]
    _ = ((‖z‖ : ℂ) * (gain : ℂ)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
    _ = 1 * Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one, Complex.exp_add]
    _ = 1 := by simp

/-- Explicit first-order all-pass destabilizer at any nonzero frequency $\omega_0 \neq 0$
where $\mathrm{Im}\,M(i\omega_0) \neq 0$ and $\|M(i\omega_0)\| \ge \varepsilon^{-1}$. -/
theorem exists_allPassTransferFun_destabilizer {M : ℂ → ℂ} {ε ω₀ : ℝ} (hε : 0 < ε)
    (hω₀ : ω₀ ≠ 0) (him : (M (Complex.I * (ω₀ : ℂ))).im ≠ 0)
    (hgain : ε⁻¹ ≤ ‖M (Complex.I * (ω₀ : ℂ))‖) :
    ∃ a > 0, ∃ gain : ℝ, |gain| ≤ ε ∧
      M (Complex.I * (ω₀ : ℂ)) * allPassTransferFun gain a (Complex.I * (ω₀ : ℂ)) = 1 := by
  set z : ℂ := M (Complex.I * (ω₀ : ℂ))
  set x : ℝ := z.re
  set y : ℝ := z.im
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := (inv_pos.mpr hε).trans_le hgain
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hy_abs_pos : 0 < |y| := abs_pos.mpr him
  have hx_lt_r : |x| < r := by
    rw [← sq_lt_sq₀ (abs_nonneg x) hr_pos.le, sq_abs]
    nlinarith [sq_pos_of_ne_zero him]
  have hxw_lt : |x * ω₀| < r * |ω₀| := by
    rw [abs_mul]; exact mul_lt_mul_of_pos_right hx_lt_r (abs_pos.mpr hω₀)
  set a : ℝ := (r * |ω₀| + (if 0 < y then x * ω₀ else -x * ω₀)) / |y|
  have ha_num_pos : 0 < r * |ω₀| + (if 0 < y then x * ω₀ else -x * ω₀) := by
    split_ifs <;> linarith [neg_abs_le (x * ω₀), le_abs_self (x * ω₀)]
  have ha_pos : 0 < a := div_pos ha_num_pos hy_abs_pos
  set gain : ℝ := if 0 < y * ω₀ then -r⁻¹ else r⁻¹
  have hgain_abs : |gain| = r⁻¹ := by
    dsimp only [gain]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hr_pos)]
  have hgain_le : |gain| ≤ ε := by
    rw [hgain_abs]
    exact (inv_le_iff_one_le_mul₀' hr_pos).mpr
      ((inv_le_iff_one_le_mul₀' hε).mp hgain |>.trans_eq (mul_comm _ _))
  refine ⟨a, ha_pos, gain, hgain_le, ?_⟩
  have hden_ne : Complex.I * (ω₀ : ℂ) + (a : ℂ) ≠ 0 :=
    add_ofReal_ne_zero_of_mem_rhp ha_pos (imag_mem_closedRightHalfPlane ω₀)
  rw [allPassTransferFun_def, mul_div_assoc', div_eq_one_iff_eq hden_ne]
  have ha_eq : a * |y| = r * |ω₀| + (if 0 < y then x * ω₀ else -x * ω₀) :=
    div_mul_cancel₀ _ hy_abs_pos.ne'
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.add_re, zero_mul, one_mul,
      mul_zero, sub_zero, zero_add, add_zero, sub_self]
    rcases lt_or_gt_of_ne him with hy | hy <;> rcases lt_or_gt_of_ne hω₀ with hw | hw
    · have hyw : 0 < y * ω₀ := mul_pos_of_neg_of_neg hy hw
      simp only [gain, hyw, ↓reduceIte, abs_of_neg hy, abs_of_neg hw,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_gt)] at ha_eq ⊢
      have hr2 : x * (-r⁻¹ * (0 - a)) - y * (-r⁻¹ * ω₀) = (x * a + y * ω₀) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      calc x * a + y * ω₀
          = x * ((r * -ω₀ + -x * ω₀) / (-y)) + y * ω₀ := by rw [← ha_eq]; field_simp [hy.ne]
        _ = (x * r * (-ω₀) - (x ^ 2 + y ^ 2) * ω₀) / (-y) := by field_simp [hy.ne]; ring
        _ = ((r * -ω₀ + -x * ω₀) / (-y)) * r := by rw [hxy]; field_simp [hy.ne]; ring
        _ = a * r := by rw [← ha_eq]; field_simp [hy.ne]
    · have hyw : ¬ 0 < y * ω₀ := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hy.le hw.le)
      simp only [gain, hyw, ↓reduceIte, abs_of_neg hy, abs_of_pos hw,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_gt)] at ha_eq ⊢
      have hr2 : x * (r⁻¹ * (0 - a)) - y * (r⁻¹ * ω₀) = (-x * a - y * ω₀) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      calc -x * a - y * ω₀
          = -x * ((r * ω₀ + -x * ω₀) / (-y)) - y * ω₀ := by rw [← ha_eq]; field_simp [hy.ne]
        _ = (-x * r * ω₀ + (x ^ 2 + y ^ 2) * ω₀) / (-y) := by field_simp [hy.ne]; ring
        _ = ((r * ω₀ + -x * ω₀) / (-y)) * r := by rw [hxy]; field_simp [hy.ne]; ring
        _ = a * r := by rw [← ha_eq]; field_simp [hy.ne]
    · have hyw : ¬ 0 < y * ω₀ := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hy.le hw.le)
      simp only [gain, hyw, ↓reduceIte, abs_of_pos hy, abs_of_neg hw,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h)] at ha_eq ⊢
      have hr2 : x * (r⁻¹ * (0 - a)) - y * (r⁻¹ * ω₀) = (-x * a - y * ω₀) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      calc -x * a - y * ω₀
          = -x * ((r * -ω₀ + x * ω₀) / y) - y * ω₀ := by rw [← ha_eq]; field_simp [hy.ne']
        _ = (-x * r * (-ω₀) - (x ^ 2 + y ^ 2) * ω₀) / y := by field_simp [hy.ne']; ring
        _ = ((r * -ω₀ + x * ω₀) / y) * r := by rw [hxy]; field_simp [hy.ne']; ring
        _ = a * r := by rw [← ha_eq]; field_simp [hy.ne']
    · have hyw : 0 < y * ω₀ := mul_pos hy hw
      simp only [gain, hyw, ↓reduceIte, abs_of_pos hy, abs_of_pos hw,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h)] at ha_eq ⊢
      have hr2 : x * (-r⁻¹ * (0 - a)) - y * (-r⁻¹ * ω₀) = (x * a + y * ω₀) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      calc x * a + y * ω₀
          = x * ((r * ω₀ + x * ω₀) / y) + y * ω₀ := by rw [← ha_eq]; field_simp [hy.ne']
        _ = (x * r * ω₀ + (x ^ 2 + y ^ 2) * ω₀) / y := by field_simp [hy.ne']; ring
        _ = ((r * ω₀ + x * ω₀) / y) * r := by rw [hxy]; field_simp [hy.ne']; ring
        _ = a * r := by rw [← ha_eq]; field_simp [hy.ne']
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.add_im, zero_mul, one_mul,
      mul_zero, sub_zero, zero_add, add_zero, sub_self]
    rcases lt_or_gt_of_ne him with hy | hy <;> rcases lt_or_gt_of_ne hω₀ with hw | hw
    · have hyw : 0 < y * ω₀ := mul_pos_of_neg_of_neg hy hw
      simp only [gain, hyw, ↓reduceIte, abs_of_neg hy, abs_of_neg hw,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_gt)] at ha_eq ⊢
      have hr2 : x * (-r⁻¹ * ω₀) + y * (-r⁻¹ * (0 - a)) = (-x * ω₀ + y * a) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      linarith
    · have hyw : ¬ 0 < y * ω₀ := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hy.le hw.le)
      simp only [gain, hyw, ↓reduceIte, abs_of_neg hy, abs_of_pos hw,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy.not_gt)] at ha_eq ⊢
      have hr2 : x * (r⁻¹ * ω₀) + y * (r⁻¹ * (0 - a)) = (x * ω₀ - y * a) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      linarith
    · have hyw : ¬ 0 < y * ω₀ := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hy.le hw.le)
      simp only [gain, hyw, ↓reduceIte, abs_of_pos hy, abs_of_neg hw,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h)] at ha_eq ⊢
      have hr2 : x * (r⁻¹ * ω₀) + y * (r⁻¹ * (0 - a)) = (x * ω₀ - y * a) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      linarith
    · have hyw : 0 < y * ω₀ := mul_pos hy hw
      simp only [gain, hyw, ↓reduceIte, abs_of_pos hy, abs_of_pos hw,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h)] at ha_eq ⊢
      have hr2 : x * (-r⁻¹ * ω₀) + y * (-r⁻¹ * (0 - a)) = (-x * ω₀ + y * a) / r := by
        rw [div_eq_mul_inv]; ring
      rw [hr2, div_eq_iff hr_pos.ne']
      linarith

/-- Explicit constant-or-all-pass real-symmetric $\mathcal{H}_\infty$ destabilizer at any
frequency $\omega_0 \in \mathbb{R}$ where $\|M(i\omega_0)\| \ge \varepsilon^{-1}$. -/
theorem exists_const_or_allPassTransferFun_destabilizer {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    {ε ω₀ : ℝ} (hε : 0 < ε) (hgain : ε⁻¹ ≤ ‖M (Complex.I * (ω₀ : ℂ))‖) :
    ∃ Δ₀ : ℂ → ℂ, IsRealRHPTransferFun Δ₀ ∧ rhpHInfNorm Δ₀ ≤ ε ∧
      M (Complex.I * (ω₀ : ℂ)) * Δ₀ (Complex.I * (ω₀ : ℂ)) = 1 := by
  by_cases him : (M (Complex.I * (ω₀ : ℂ))).im = 0
  · set z := M (Complex.I * (ω₀ : ℂ))
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    have hz_re_ne : z.re ≠ 0 := fun h0 ↦ by
      have hzn : ‖z‖ = 0 := by rw [hz_eq, h0, Complex.ofReal_zero, norm_zero]
      linarith [inv_pos.mpr hε]
    refine ⟨fun _ ↦ ((z.re⁻¹ : ℝ) : ℂ), isRealRHPTransferFun_const z.re⁻¹, ?_, ?_⟩
    · rw [rhpHInfNorm_const, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have hnorm : ‖z‖ = |z.re| := by
        have h1 : ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz_eq
        rwa [Complex.norm_real, Real.norm_eq_abs] at h1
      rw [← hnorm]
      exact (inv_le_iff_one_le_mul₀' ((inv_pos.mpr hε).trans_le hgain)).mpr
        ((inv_le_iff_one_le_mul₀' hε).mp hgain |>.trans_eq (mul_comm _ _))
    · dsimp only
      have hmul : z * ((z.re⁻¹ : ℝ) : ℂ) = ((z.re * z.re⁻¹ : ℝ) : ℂ) := by
        calc
          z * ((z.re⁻¹ : ℝ) : ℂ) = ((z.re : ℝ) : ℂ) * ((z.re⁻¹ : ℝ) : ℂ) := by
            nth_rw 1 [hz_eq]
          _ = ((z.re * z.re⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
      rw [hmul, mul_inv_cancel₀ hz_re_ne, Complex.ofReal_one]
  · have hω₀ : ω₀ ≠ 0 := fun h0 ↦ by
      apply him
      rw [h0, Complex.ofReal_zero, mul_zero]
      exact hM.im_zero_eq_zero
    obtain ⟨a, ha, gain, hgain_le, hmul⟩ :=
      exists_allPassTransferFun_destabilizer hε hω₀ him hgain
    exact ⟨allPassTransferFun gain a, isRealRHPTransferFun_allPassTransferFun gain ha,
      (rhpHInfNorm_allPassTransferFun gain ha).trans_le hgain_le, hmul⟩

/-- Lower-bound criterion along the imaginary axis when `ltiRealOperator Q hQ` is invertible on
real $L^2(\mathbb{R})$. -/
theorem bddBelow_imagAxis_of_isUnit_ltiRealOperator {Q : ℂ → ℂ} (hQ : IsRealRHPTransferFun Q)
    (hunit : IsUnit (ltiRealOperator Q hQ)) :
    ∃ c > 0, ∀ ω : ℝ, c ≤ ‖Q (Complex.I * (ω : ℂ))‖ := by
  rcases hunit with ⟨u, hu⟩
  set R : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := ↑u⁻¹
  have hRu : ∀ v : Lp ℝ 2 (volume : Measure ℝ), R (ltiRealOperator Q hQ v) = v := fun v ↦ by
    have h1 : R ((u : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) v) = v :=
      DFunLike.congr_fun u.inv_mul v
    rwa [← hu]
  have hR_pos : 0 < ‖R‖ := by
    by_contra! hle
    obtain ⟨v₀, _, _, hv₀_pos, _⟩ := exists_real_l2_freq_bump 0 1 one_pos
    have h0 : ‖v₀‖ ≤ 0 := calc
      ‖v₀‖ = ‖R (ltiRealOperator Q hQ v₀)‖ := by rw [hRu]
        _ ≤ ‖R‖ * ‖ltiRealOperator Q hQ v₀‖ := R.le_opNorm _
        _ ≤ 0 * ‖ltiRealOperator Q hQ v₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = 0 := zero_mul _
    linarith
  set c : ℝ := (2 * ‖R‖)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  refine ⟨c, hc, fun ω₀ ↦ ?_⟩
  by_contra! hlt
  set ξ₀ : ℝ := ω₀ / (2 * Real.pi)
  have hξ₀ : 2 * Real.pi * Complex.I * (ξ₀ : ℂ) = Complex.I * (ω₀ : ℂ) := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    push_cast [ξ₀]; field_simp
  have hcont : ContinuousAt (fun ξ : ℝ ↦ ‖Q (2 * Real.pi * Complex.I * (ξ : ℂ))‖) ξ₀ :=
    (continuous_freqEval hQ.toRHP).norm.continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <|
    hcont.eventually (Iio_mem_nhds (by simpa only [hξ₀] using hlt))
  obtain ⟨v, hs_meas, hμs, hv_pos, hFv⟩ := exists_real_l2_freq_bump ξ₀ r hr
  set s : Set ℝ := Ioo (ξ₀ - r) (ξ₀ + r) ∪ Ioo (-ξ₀ - r) (-ξ₀ + r)
  set g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs_meas hμs (1 : ℂ)
  have hle : ‖ltiFreqMultiplier Q hQ.toRHP g‖ ≤ c * ‖g‖ := by
    have hsmul_le : ‖ltiFreqMultiplier Q hQ.toRHP g‖ ≤ ‖(c : ℂ) • g‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_smul (c : ℂ) g, coeFn_ltiFreqMultiplier hQ.toRHP g,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hμs) (c := (1 : ℂ))]
        with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      rcases em (ξ ∈ s) with hξ | hξ
      · rw [Set.indicator_of_mem hξ, norm_one, mul_one, mul_one]
        rcases hξ with hpos | hneg
        · exact (hball (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hpos.2],
            by linarith [hpos.1]⟩)).le
        · have ha : 2 * Real.pi * Complex.I * (ξ : ℂ) =
              Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by push_cast; ring
          have hb : 2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) =
              Complex.I * ((-(2 * Real.pi * ξ) : ℝ) : ℂ) := by push_cast; ring
          rw [ha, ← hQ.norm_imagAxis_neg (2 * Real.pi * ξ), ← hb]
          exact (hball (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hneg.1],
            by linarith [hneg.2]⟩)).le
      · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hsmul_le
  have hnorm_op : ‖ltiRealOperator Q hQ v‖ = ‖ltiFreqMultiplier Q hQ.toRHP g‖ := by
    rw [← realToComplexL2.norm_map, realToComplexL2_ltiRealOperator, ltiComplexMultiplier_apply,
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map, hFv]
  have hnorm_v : ‖v‖ = ‖g‖ := by
    rw [← realToComplexL2.norm_map, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, hFv]
  have hcontr : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := calc
    ‖v‖ = ‖R (ltiRealOperator Q hQ v)‖ := by rw [hRu]
      _ ≤ ‖R‖ * ‖ltiRealOperator Q hQ v‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (c * ‖v‖) := mul_le_mul_of_nonneg_left (hnorm_v ▸ hnorm_op ▸ hle) (norm_nonneg _)
      _ = (‖R‖ * c) * ‖v‖ := by ring
      _ = (1 / 2 : ℝ) * ‖v‖ := by dsimp [c]; field_simp [hR_pos.ne']
  linarith

/-- Lower-bound criterion along the imaginary axis when `ltiComplexMultiplier Q hQ` is
invertible on complex $L^2(\mathbb{R})$. -/
theorem bddBelow_imagAxis_of_isUnit_ltiComplexMultiplier {Q : ℂ → ℂ}
    (hQ : IsRHPTransferFun Q) (hunit : IsUnit (ltiComplexMultiplier Q hQ)) :
    ∃ c > 0, ∀ ω : ℝ, c ≤ ‖Q (Complex.I * (ω : ℂ))‖ := by
  rcases hunit with ⟨u, hu⟩
  set R : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := ↑u⁻¹
  have hRu : ∀ v : Lp ℂ 2 (volume : Measure ℝ), R (ltiComplexMultiplier Q hQ v) = v := fun v ↦ by
    have h1 : R ((u : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) v) = v :=
      DFunLike.congr_fun u.inv_mul v
    rwa [← hu]
  have hR_pos : 0 < ‖R‖ := by
    by_contra! hle
    set v₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 (measurableSet_Ioo (a := 0) (b := 1)) (measure_Ioo_ne_top _ _) (1 : ℂ)
    have hv₀_pos : 0 < ‖v₀‖ := by
      convert norm_indicator_interval_pos (1 / 2) (1 / 2) (by norm_num) using 4 <;> norm_num
    have h0 : ‖v₀‖ ≤ 0 := calc
      ‖v₀‖ = ‖R (ltiComplexMultiplier Q hQ v₀)‖ := by rw [hRu]
        _ ≤ ‖R‖ * ‖ltiComplexMultiplier Q hQ v₀‖ := R.le_opNorm _
        _ ≤ 0 * ‖ltiComplexMultiplier Q hQ v₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = 0 := zero_mul _
    linarith
  set c : ℝ := (2 * ‖R‖)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  refine ⟨c, hc, fun ω₀ ↦ ?_⟩
  by_contra! hlt
  set ξ₀ : ℝ := ω₀ / (2 * Real.pi)
  have hξ₀ : 2 * Real.pi * Complex.I * (ξ₀ : ℂ) = Complex.I * (ω₀ : ℂ) := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    push_cast [ξ₀]; field_simp
  have hcont : ContinuousAt (fun ξ : ℝ ↦ ‖Q (2 * Real.pi * Complex.I * (ξ : ℂ))‖) ξ₀ :=
    (continuous_freqEval hQ).norm.continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <|
    hcont.eventually (Iio_mem_nhds (by simpa only [hξ₀] using hlt))
  set s : Set ℝ := Ioo (ξ₀ - r) (ξ₀ + r)
  set g : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo (measure_Ioo_ne_top _ _) (1 : ℂ)
  set v : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm g
  have hv_pos : 0 < ‖v‖ := by
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map]; exact norm_indicator_interval_pos ξ₀ r hr
  have hle : ‖ltiFreqMultiplier Q hQ g‖ ≤ c * ‖g‖ := by
    have hsmul_le : ‖ltiFreqMultiplier Q hQ g‖ ≤ ‖(c : ℂ) • g‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_smul (c : ℂ) g, coeFn_ltiFreqMultiplier hQ g,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioo (a := ξ₀ - r)
          (b := ξ₀ + r)) (hμs := measure_Ioo_ne_top _ _) (c := (1 : ℂ))] with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      by_cases hξ : ξ ∈ s
      · rw [Set.indicator_of_mem hξ, norm_one, mul_one, mul_one]
        exact (hball (by
          rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hξ.2], by linarith [hξ.1]⟩)).le
      · rw [Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hsmul_le
  have hnorm_op : ‖ltiComplexMultiplier Q hQ v‖ = ‖ltiFreqMultiplier Q hQ g‖ := by
    rw [ltiComplexMultiplier_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map,
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  have hnorm_v : ‖v‖ = ‖g‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map g
  have hcontr : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := calc
    ‖v‖ = ‖R (ltiComplexMultiplier Q hQ v)‖ := by rw [hRu]
      _ ≤ ‖R‖ * ‖ltiComplexMultiplier Q hQ v‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (c * ‖v‖) := mul_le_mul_of_nonneg_left (hnorm_v ▸ hnorm_op ▸ hle) (norm_nonneg _)
      _ = (‖R‖ * c) * ‖v‖ := by ring
      _ = (1 / 2 : ℝ) * ‖v‖ := by dsimp [c]; field_simp [hR_pos.ne']
  linarith

end Dynamics
