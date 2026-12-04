/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Finite-Type End Decompositions of Fuchsian Groups

Given a Fuchsian group `Γ ≤ PSL(2, ℝ)`, this file defines `Fuchsian.FunnelCuspDecomposition Γ`: a
canonical geometric decomposition of the upper half-plane `ℍ` under `Γ` into a compact core,
finitely many cusp horodiscs, and finitely many precisely-invariant, pairwise disjoint funnel
sectors.

It develops the basic API for funnel radii, open funnel sectors, conjugated integer powers of cusp
and funnel generators, automatic triviality of point stabilizers on funnel sectors, and strict
hyperbolic distance separation between disjoint closed angular sectors in `ℍ`.

## Main declarations

* `Fuchsian.FunnelCuspDecomposition` — compact core, cusp horodiscs, and precisely-invariant
  disjoint funnel sectors covering `ℍ` under `Γ`.
* `Fuchsian.FunnelCuspDecomposition.funnelOuterRadius`,
  `Fuchsian.FunnelCuspDecomposition.funnelSector`,
  `Fuchsian.FunnelCuspDecomposition.funnelGen_zpow_conj`,
  `Fuchsian.FunnelCuspDecomposition.cuspGen_zpow_conj`,
  `Fuchsian.FunnelCuspDecomposition.stabilizer_eq_bot_of_mem_funnelSector` — funnel and cusp
  coordinate geometry and freeness on funnel sectors.
* `Fuchsian.exists_pos_dist_le_of_arg_le_of_le_arg` — strict hyperbolic separation between disjoint
  closed angular sectors in `ℍ`.

## Source correspondence

* Finite-type end decomposition into a compact core, cusp ends, and funnel ends.
-/

noncomputable section

open Complex Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups NNReal UpperHalfPlane

namespace Fuchsian

/-- A geometric finite-type end decomposition of `ℍ` under a Fuchsian group `Γ ≤ PSL(2, ℝ)` into a
compact core, finitely many cusp horodiscs, and finitely many precisely-invariant, pairwise
disjoint funnel sectors. -/
public structure FunnelCuspDecomposition (Γ : Subgroup PSL(2, ℝ)) where
  /-- Compact core subset of `ℍ`. -/
  compactCore : Set ℍ
  /-- Compactness of the core. -/
  isCompact_compactCore : IsCompact compactCore
  /-- Number of cusp ends. -/
  numCusps : ℕ
  /-- Conjugating elements sending each cusp to `∞`. -/
  cuspScaling : Fin numCusps → PSL(2, ℝ)
  /-- Positive horizontal translation widths of the cusps. -/
  cuspWidth : Fin numCusps → ℝ
  /-- Positivity of cusp widths. -/
  cuspWidth_pos : ∀ i, 0 < cuspWidth i
  /-- Positive horodisc cut-off heights of the cusps. -/
  cuspHeight : Fin numCusps → ℝ
  /-- Positivity of cusp heights. -/
  cuspHeight_pos : ∀ i, 0 < cuspHeight i
  /-- Parabolic generators in `Γ` for each cusp. -/
  cuspGen : Fin numCusps → Γ
  /-- Conjugation action of each cusp generator is horizontal translation by `cuspWidth i`. -/
  cuspGen_conj : ∀ i (z : ℍ),
    (cuspScaling i * (cuspGen i : PSL(2, ℝ)) * (cuspScaling i)⁻¹) • z =
      ⟨(z : ℂ) + cuspWidth i, by
        simp only [Complex.add_im, Complex.ofReal_im, add_zero, UpperHalfPlane.coe_im]
        exact z.im_pos⟩
  /-- Number of funnel ends. -/
  numFunnels : ℕ
  /-- Conjugating elements normalizing each funnel axis to the positive imaginary axis. -/
  funnelScaling : Fin numFunnels → PSL(2, ℝ)
  /-- Hyperbolic dilation factors `a_j > 1` of the funnels. -/
  funnelScale : Fin numFunnels → ℝ
  /-- Strict positivity of `funnelScale j - 1`. -/
  one_lt_funnelScale : ∀ j, 1 < funnelScale j
  /-- Opening angles `θ_j ∈ (0, π)` of the funnel sectors. -/
  funnelAngle : Fin numFunnels → ℝ
  /-- Positivity of the funnel opening angles. -/
  funnelAngle_pos : ∀ j, 0 < funnelAngle j
  /-- Upper bound `< π` on the funnel opening angles. -/
  funnelAngle_lt_pi : ∀ j, funnelAngle j < Real.pi
  /-- Hyperbolic generators in `Γ` for each funnel. -/
  funnelGen : Fin numFunnels → Γ
  /-- Conjugation action of each funnel generator is scaling by `funnelScale j`. -/
  funnelGen_conj : ∀ j (z : ℍ),
    (funnelScaling j * (funnelGen j : PSL(2, ℝ)) * (funnelScaling j)⁻¹) • z =
      ⟨funnelScale j * (z : ℂ), by
        rw [Complex.im_ofReal_mul]
        exact mul_pos (zero_lt_one.trans (one_lt_funnelScale j)) z.im_pos⟩
  /-- Each funnel sector is precisely invariant under its cyclic subgroup `⟨funnelGen j⟩`. -/
  funnel_preciselyInvariant : ∀ j (g : Γ) (z : ℍ),
    ((funnelScaling j • z : ℍ) : ℂ).arg < funnelAngle j →
    ((funnelScaling j • (g • z) : ℍ) : ℂ).arg < funnelAngle j →
    g ∈ Subgroup.zpowers (funnelGen j)
  /-- Distinct funnel sectors have disjoint `Γ`-orbits. -/
  funnel_disjoint : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ (g : Γ) (z : ℍ),
    ((funnelScaling j₁ • z : ℍ) : ℂ).arg < funnelAngle j₁ →
    ¬ (((funnelScaling j₂ • (g • z) : ℍ) : ℂ).arg < funnelAngle j₂)
  /-- The `Γ`-translates of the compact core, cusp horodiscs, and funnel sectors cover `ℍ`. -/
  cover : ∀ z : ℍ,
    (∃ g : Γ, g • z ∈ compactCore) ∨
    (∃ (i : Fin numCusps) (g : Γ), cuspHeight i < (cuspScaling i • (g • z)).im) ∨
    (∃ (j : Fin numFunnels) (g : Γ), ((funnelScaling j • (g • z) : ℍ) : ℂ).arg < funnelAngle j)

namespace FunnelCuspDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ)

/-- Outer radius `R_j = exp (2π θ_j / log a_j) > 1` of the `j`-th funnel annulus. -/
@[expose] public def funnelOuterRadius (j : Fin D.numFunnels) : ℝ :=
  Real.exp (2 * Real.pi * D.funnelAngle j / Real.log (D.funnelScale j))

/-- Definitional unfolding of `funnelOuterRadius`. -/
public theorem funnelOuterRadius_def (j : Fin D.numFunnels) :
    D.funnelOuterRadius j =
      Real.exp (2 * Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) := rfl

/-- Every funnel outer radius satisfies `1 < R_j`. -/
public theorem one_lt_funnelOuterRadius (j : Fin D.numFunnels) : 1 < D.funnelOuterRadius j := by
  rw [funnelOuterRadius_def, Real.one_lt_exp_iff]
  exact div_pos (mul_pos Real.two_pi_pos (D.funnelAngle_pos j))
    (Real.log_pos (D.one_lt_funnelScale j))

/-- Every funnel outer radius is strictly positive. -/
public theorem funnelOuterRadius_pos (j : Fin D.numFunnels) : 0 < D.funnelOuterRadius j :=
  zero_lt_one.trans (D.one_lt_funnelOuterRadius j)

/-- The open `j`-th funnel sector in `ℍ` before quotienting by `Γ`. -/
@[expose] public def funnelSector (j : Fin D.numFunnels) : Set ℍ :=
  {z : ℍ | ((D.funnelScaling j • z : ℍ) : ℂ).arg < D.funnelAngle j}

/-- Membership characterization for `funnelSector`. -/
@[simp]
public theorem mem_funnelSector_iff (j : Fin D.numFunnels) (z : ℍ) :
    z ∈ D.funnelSector j ↔ ((D.funnelScaling j • z : ℍ) : ℂ).arg < D.funnelAngle j := Iff.rfl

/-- Continuity of `z ↦ (z : ℂ).arg` on the upper half-plane `ℍ`. -/
public theorem continuous_arg_upperHalfPlane : Continuous (fun z : ℍ ↦ (z : ℂ).arg) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (Complex.continuousAt_arg (Or.inr z.im_pos.ne')).comp UpperHalfPlane.continuous_coe.continuousAt

/-- Each funnel sector `D.funnelSector j` is open in `ℍ`. -/
public theorem isOpen_funnelSector (j : Fin D.numFunnels) : IsOpen (D.funnelSector j) :=
  isOpen_lt (continuous_arg_upperHalfPlane.comp (continuous_const_smul (D.funnelScaling j)))
    continuous_const

/-- Integer powers of the `j`-th funnel generator act in funnel coordinates by scaling
by `a_j^n`. -/
public theorem funnelGen_zpow_conj (j : Fin D.numFunnels) (n : ℤ) (z : ℍ) :
    (((D.funnelScaling j * ((D.funnelGen j : PSL(2, ℝ)) ^ n) * (D.funnelScaling j)⁻¹) • z : ℍ) :
      ℂ) = ((D.funnelScale j : ℂ) ^ n) * (z : ℂ) := by
  have ha0 : 0 < D.funnelScale j := zero_lt_one.trans (D.one_lt_funnelScale j)
  have haC : (D.funnelScale j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  set h : PSL(2, ℝ) := D.funnelScaling j * (D.funnelGen j : PSL(2, ℝ)) * (D.funnelScaling j)⁻¹
  rw [show D.funnelScaling j * ((D.funnelGen j : PSL(2, ℝ)) ^ n) * (D.funnelScaling j)⁻¹ = h ^ n
    from by rw [conj_zpow]]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ haC, add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_smul]
    have hstep := congrArg UpperHalfPlane.coe (D.funnelGen_conj j (h ^ (k : ℤ) • z))
    dsimp only at hstep
    rw [hstep, ih]; ring
  | pred k ih =>
    have hstep := congrArg UpperHalfPlane.coe (D.funnelGen_conj j (h ^ (-(k : ℤ) - 1) • z))
    have hpow : h * h ^ (-(k : ℤ) - 1) = h ^ (-(k : ℤ)) := by rw [← zpow_one_add]; ring_nf
    rw [← mul_smul, hpow, ih] at hstep
    have hpowC : (D.funnelScale j : ℂ) ^ (-(k : ℤ)) =
        (D.funnelScale j : ℂ) * (D.funnelScale j : ℂ) ^ (-(k : ℤ) - 1) := by
      rw [← zpow_one_add₀ haC]; ring_nf
    rw [hpowC, mul_assoc] at hstep
    exact mul_left_cancel₀ haC hstep.symm

/-- Conjugated form of `funnelGen_zpow_conj`:
`g_j • ((funnelGen j)^n • z) = a_j^n * (g_j • z)`. -/
public theorem funnelScaling_funnelGen_zpow (j : Fin D.numFunnels) (n : ℤ) (z : ℍ) :
    ((D.funnelScaling j • (((D.funnelGen j) ^ n : Γ) • z) : ℍ) : ℂ) =
      ((D.funnelScale j : ℂ) ^ n) * ((D.funnelScaling j • z : ℍ) : ℂ) := by
  have h := D.funnelGen_zpow_conj j n (D.funnelScaling j • z)
  have hsmul : (D.funnelScaling j * ((D.funnelGen j : PSL(2, ℝ)) ^ n) *
      (D.funnelScaling j)⁻¹) • (D.funnelScaling j • z) =
      D.funnelScaling j • (((D.funnelGen j) ^ n : Γ) • z) := by
    simp only [mul_smul, inv_smul_smul, Subgroup.smul_def, Subgroup.coe_zpow]
  rwa [hsmul] at h

/-- Integer powers of the `i`-th cusp generator act in cusp coordinates by translation by
`n * cuspWidth i`. -/
public theorem cuspGen_zpow_conj (i : Fin D.numCusps) (n : ℤ) (z : ℍ) :
    (((D.cuspScaling i * ((D.cuspGen i : PSL(2, ℝ)) ^ n) * (D.cuspScaling i)⁻¹) • z : ℍ) : ℂ) =
      (z : ℂ) + (n : ℂ) * (D.cuspWidth i : ℂ) := by
  set h : PSL(2, ℝ) := D.cuspScaling i * (D.cuspGen i : PSL(2, ℝ)) * (D.cuspScaling i)⁻¹
  rw [show D.cuspScaling i * ((D.cuspGen i : PSL(2, ℝ)) ^ n) * (D.cuspScaling i)⁻¹ = h ^ n
    from by rw [conj_zpow]]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_smul]
    have hstep := congrArg UpperHalfPlane.coe (D.cuspGen_conj i (h ^ (k : ℤ) • z))
    dsimp only at hstep
    rw [hstep, ih]; push_cast; ring
  | pred k ih =>
    have hstep := congrArg UpperHalfPlane.coe (D.cuspGen_conj i (h ^ (-(k : ℤ) - 1) • z))
    have hpow : h * h ^ (-(k : ℤ) - 1) = h ^ (-(k : ℤ)) := by rw [← zpow_one_add]; ring_nf
    dsimp only at hstep
    rw [← mul_smul, hpow, ih] at hstep
    push_cast at hstep ⊢
    linear_combination -hstep

/-- Every point of a funnel sector has trivial stabilizer in `Γ`. -/
public theorem stabilizer_eq_bot_of_mem_funnelSector {j : Fin D.numFunnels} {z : ℍ}
    (hz : z ∈ D.funnelSector j) : stabilizer Γ z = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have hgz : g • z = z := hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (D.funnel_preciselyInvariant j g z hz (by rwa [hgz]))
  have hscale := D.funnelScaling_funnelGen_zpow j n z
  rw [hgz] at hscale
  have hne : ((D.funnelScaling j • z : ℍ) : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    exact (D.funnelScaling j • z).im_pos.ne' (by simpa using him)
  have hpow1 : (D.funnelScale j : ℂ) ^ n = 1 :=
    mul_right_cancel₀ hne (hscale.symm.trans (one_mul _).symm)
  have hpowR : (D.funnelScale j) ^ n = 1 :=
    Complex.ofReal_injective (by rw [Complex.ofReal_zpow, Complex.ofReal_one]; exact hpow1)
  have hn0 : n = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · linarith [show (D.funnelScale j) ^ n < 1 by
        simpa using zpow_lt_zpow_right₀ (D.one_lt_funnelScale j) hlt]
    · linarith [show (1 : ℝ) < (D.funnelScale j) ^ n by
        simpa using zpow_lt_zpow_right₀ (D.one_lt_funnelScale j) hgt]
  simp [hn0]

end FunnelCuspDecomposition

/-- **Strict hyperbolic separation of angular sectors.** For any `0 < θ₁ < θ₂ < π`, the closed
angular sectors `{z : ℍ | z.arg ≤ θ₁}` and `{w : ℍ | θ₂ ≤ w.arg}` are separated by a strictly
positive hyperbolic distance. -/
public theorem exists_pos_dist_le_of_arg_le_of_le_arg {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z w : ℍ, (z : ℂ).arg ≤ θ₁ → θ₂ ≤ (w : ℂ).arg → δ ≤ dist z w := by
  have hdiff_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ₁₂
  have hdiff_lt_pi : θ₂ - θ₁ < Real.pi := by linarith
  have hcos_lt : Real.cos (θ₂ - θ₁) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hdiff_pos.le, hdiff_lt_pi.le⟩ hdiff_pos
  set c : ℝ := 1 - Real.cos (θ₂ - θ₁)
  have hc_pos : 0 < c := sub_pos.mpr hcos_lt
  refine ⟨Real.arcosh (1 + c), Real.arcosh_pos (by linarith), fun z w hz hw ↦ ?_⟩
  have hargz_pos : 0 < (z : ℂ).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le)
    (fun h0 ↦ z.im_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
  have hargw_lt_pi : (w : ℂ).arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi (w : ℂ)) fun hpi ↦
      w.im_pos.ne' (Complex.arg_eq_pi_iff.mp hpi).2
  have hcos_le : Real.cos ((w : ℂ).arg - (z : ℂ).arg) ≤ Real.cos (θ₂ - θ₁) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hdiff_pos.le, hdiff_lt_pi.le⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hinner : (z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im =
      ‖(z : ℂ)‖ * ‖(w : ℂ)‖ * Real.cos ((w : ℂ).arg - (z : ℂ).arg) := by
    rw [Real.cos_sub, ← Complex.norm_mul_cos_arg (z : ℂ), ← Complex.norm_mul_cos_arg (w : ℂ),
      ← Complex.norm_mul_sin_arg (z : ℂ), ← Complex.norm_mul_sin_arg (w : ℂ)]
    ring
  have hdist_sq : dist (z : ℂ) (w : ℂ) ^ 2 =
      ‖(z : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 -
        2 * ((z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im) := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  have hdist_ge : 2 * c * (z.im * w.im) ≤ dist (z : ℂ) (w : ℂ) ^ 2 := by
    have hamgm : 2 * (‖(z : ℂ)‖ * ‖(w : ℂ)‖) ≤ ‖(z : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(z : ℂ)‖ - ‖(w : ℂ)‖)]
    have him_le : z.im * w.im ≤ ‖(z : ℂ)‖ * ‖(w : ℂ)‖ :=
      mul_le_mul (by simpa using Complex.im_le_norm (z : ℂ))
        (by simpa using Complex.im_le_norm (w : ℂ)) w.im_pos.le (norm_nonneg _)
    have hcos_mul :=
      mul_le_mul_of_nonneg_left hcos_le (mul_nonneg (norm_nonneg (z : ℂ)) (norm_nonneg (w : ℂ)))
    rw [hdist_sq, hinner]
    have h1 : 2 * c * (‖(z : ℂ)‖ * ‖(w : ℂ)‖) ≤
        ‖(z : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 -
          2 * (‖(z : ℂ)‖ * ‖(w : ℂ)‖ * Real.cos ((w : ℂ).arg - (z : ℂ).arg)) := by
      dsimp only [c]; nlinarith
    exact (mul_le_mul_of_nonneg_left him_le (by positivity)).trans h1
  have hcosh : 1 + c ≤ Real.cosh (dist z w) := by
    rw [UpperHalfPlane.cosh_dist]
    have hden : 0 < 2 * z.im * w.im := by positivity
    have hdiv : c ≤ dist (z : ℂ) (w : ℂ) ^ 2 / (2 * z.im * w.im) :=
      (le_div_iff₀ hden).mpr (by linarith)
    linarith
  have hmono := (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hcosh
  rwa [Real.arcosh_cosh dist_nonneg] at hmono

end Fuchsian
