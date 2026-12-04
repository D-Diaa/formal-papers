/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.Cracktip
public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.Defs
public import PaperLib.Analysis.MumfordShah.HalfLineRigidity

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.CracktipProfile
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.LooseEndCompactness
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.LooseEndMinimality
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcHolder
import PaperLib.Analysis.MumfordShah.Basic
import PaperLib.Analysis.MumfordShah.Dirichlet
import PaperLib.Analysis.MumfordShah.LocalGeometry

/-!
# Cracktip Amplitude Determination and Loose-End Blow-Up Classification

This module completes the direct proof under standard Lean axioms of the Bonnet / Bonnet–David /
De Lellis–Focardi loose-end blow-up compactness and half-line cracktip rigidity theorem:

1. `PaperLib.MumfordShah.abs_eq_one_of_isAbsoluteGlobalMinimizer_smul_cracktip`: any absolute
   global minimizer `(λ u_*, K_*)` satisfies `|λ| = 1`, proved via an explicit horizontal domain
   inner variation `Φ_t(z) = z + t ψ(|z|)` and exact polar-coordinate evaluation of the first
   variation.
2. `PaperLib.MumfordShah.exists_isMSBlowUp_cracktip_of_isC1LooseEnd_proof`: assembling affine
   isometry normalization, `exists_looseEnd_harmonic_blowUp`,
   `isAbsoluteGlobalMinimizer_of_looseEnd_blowUp`,
   `exists_linear_cracktip_profile_of_absoluteGlobalMinimizer`, and amplitude determination to prove
   `MeasureTheory.exists_isMSBlowUp_cracktip_of_isC1LooseEnd`.

## Main results

- `PaperLib.MumfordShah.abs_eq_one_of_isAbsoluteGlobalMinimizer_smul_cracktip`
- `PaperLib.MumfordShah.exists_isMSBlowUp_cracktip_of_isC1LooseEnd_proof`

## References

- A. Bonnet, *On the regularity of edges in image segmentation*, Ann. Inst. H. Poincaré C Anal.
  Non Linéaire **13** (1996), no. 4, 485–528. DOI: `10.1016/s0294-1449(16)30111-1`.
- A. Bonnet and G. David, *Cracktip is a global Mumford–Shah minimizer*, Astérisque **274**
  (2001), vi+259 pp.
- G. David, *Singular Sets of Minimizers for the Mumford–Shah Functional*, Progress in Mathematics,
  vol. 233, Birkhäuser, Basel, 2005. ISBN: `978-3-7643-7182-1`.
- C. De Lellis and M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the
  Plane*, Lecture Notes in Mathematics, vol. 2354, Springer, Cham, 2024.
  DOI: `10.1007/978-3-031-59907-1`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal MeasureTheory NNReal

namespace PaperLib.MumfordShah

/-! ### Elementary planar linear-algebra and determinant identities -/

private theorem opNorm_clm_complex_sq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  set v : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm L
  have hnorm : ‖L‖ = ‖v‖ := ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map L).symm
  have hre : L 1 = v.re := by
    have h : ⟪v, 1⟫_ℝ = L 1 := InnerProductSpace.toDual_symm_apply
    rw [← h, Complex.inner]; simp
  have him : L Complex.I = v.im := by
    have h : ⟪v, Complex.I⟫_ℝ = L Complex.I := InnerProductSpace.toDual_symm_apply
    rw [← h, Complex.inner]; simp
  rw [hnorm, hre, him, Complex.sq_norm, Complex.normSq_apply, sq, sq]

private theorem det_clm_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

private theorem complex_inner_basis (z w : ℂ) :
    ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  simp [Complex.inner, mul_comm]

/-! ### Step 2: Horizontal inner variation and determination of the cracktip amplitude -/

/-- Exact partial derivatives of `cracktipFun` in polar coordinates. -/
private theorem fderiv_cracktipFun_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    let z : ℂ := Complex.polarCoord.symm (r, θ)
    fderiv ℝ cracktipFun z 1 =
      -(Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.sin (θ / 2) ∧
    fderiv ℝ cracktipFun z Complex.I =
      (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.cos (θ / 2) := by
  intro z
  have hz_exp : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [z, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  have hz_slit : z ∈ Complex.slitPlane := by
    have h1 : Complex.polarCoord.symm (r, θ) ∈ Complex.polarCoord.source :=
      Complex.polarCoord.map_target ⟨hr, hθ⟩
    simpa [z, Complex.polarCoord_source] using h1
  have hnorm : ‖z‖ = r := by
    rw [hz_exp, norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg z = θ := by
    simpa [z, Complex.polarCoord_symm_apply] using
      Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  have hfd := (hasFDerivAt_cracktipFun (cracktipSet_compl.symm ▸ hz_slit)).fderiv
  have hhalf : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  have hre : (z ^ (-(1 / 2 : ℂ))).re = r ^ (-(1 / 2 : ℝ)) * Real.cos (θ / 2) := by
    rw [hhalf, Complex.cpow_ofReal_re, hnorm, harg]
    have : θ * -(1 / 2 : ℝ) = -(θ / 2) := by ring
    rw [this, Real.cos_neg]
  have him : (z ^ (-(1 / 2 : ℂ))).im = -(r ^ (-(1 / 2 : ℝ)) * Real.sin (θ / 2)) := by
    rw [hhalf, Complex.cpow_ofReal_im, hnorm, harg]
    have : θ * -(1 / 2 : ℝ) = -(θ / 2) := by ring
    rw [this, Real.sin_neg, mul_neg]
  rw [hfd]
  constructor
  · have h1 : ((ContinuousLinearMap.restrictScalars ℝ
        ((1 / 2 * z ^ (-(1 / 2 : ℂ))) • ContinuousLinearMap.id ℂ ℂ)) 1).im =
        (1 / 2 : ℝ) * (z ^ (-(1 / 2 : ℂ))).im := by
      simp [Complex.mul_im]
    change Real.sqrt (2 / Real.pi) *
      ((ContinuousLinearMap.restrictScalars ℝ
        ((1 / 2 * z ^ (-(1 / 2 : ℂ))) • ContinuousLinearMap.id ℂ ℂ)) 1).im = _
    rw [h1, him]; ring
  · have h1 : ((ContinuousLinearMap.restrictScalars ℝ
        ((1 / 2 * z ^ (-(1 / 2 : ℂ))) • ContinuousLinearMap.id ℂ ℂ)) Complex.I).im =
        (1 / 2 : ℝ) * (z ^ (-(1 / 2 : ℂ))).re := by
      simp [Complex.mul_im]
    change Real.sqrt (2 / Real.pi) *
      ((ContinuousLinearMap.restrictScalars ℝ
        ((1 / 2 * z ^ (-(1 / 2 : ℂ))) • ContinuousLinearMap.id ℂ ℂ)) Complex.I).im = _
    rw [h1, hre]; ring

private noncomputable def ivBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def ivEta (z : ℂ) : ℝ := ivBump ‖z‖

private noncomputable def ivAnnulus : Set ℂ :=
  (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) \ cracktipSet

private noncomputable def ivA (lam : ℝ) (z : ℂ) : ℝ := lam * fderiv ℝ cracktipFun z 1

private noncomputable def ivB (lam : ℝ) (z : ℂ) : ℝ := lam * fderiv ℝ cracktipFun z Complex.I

private noncomputable def ivAlpha (z : ℂ) : ℝ := fderiv ℝ ivEta z 1

private noncomputable def ivBeta (z : ℂ) : ℝ := fderiv ℝ ivEta z Complex.I

private noncomputable def ivF (lam t : ℝ) (z : ℂ) : ℝ :=
  ivA lam z ^ 2 / (1 + t * ivAlpha z) +
    ((1 + t * ivAlpha z) * ivB lam z - t * ivBeta z * ivA lam z) ^ 2 / (1 + t * ivAlpha z)

private lemma ivBump_one {r : ℝ} (hr : |r| ≤ 1) : ivBump r = 1 :=
  ivBump.one_of_mem_closedBall
    (by simpa [ivBump, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hr)

private lemma ivBump_zero {r : ℝ} (hr : 2 ≤ |r|) : ivBump r = 0 :=
  ivBump.zero_of_le_dist (by simpa [ivBump, dist_zero_right, Real.norm_eq_abs] using hr)

private lemma ivEta_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ivEta z = 1 :=
  ivBump_one (by rwa [abs_of_nonneg (norm_nonneg z)])

private lemma ivEta_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : ivEta z = 0 :=
  ivBump_zero (by rwa [abs_of_nonneg (norm_nonneg z)])

private lemma abs_ivEta_le_one (z : ℂ) : |ivEta z| ≤ 1 := by
  rw [ivEta, abs_of_nonneg (ivBump.nonneg' _)]
  exact ivBump.le_one

private lemma ivEta_contDiff : ContDiff ℝ (⊤ : ℕ∞) ivEta := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < 1
  · have hev : ivEta =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem
        ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
          (by simpa [mem_ball, dist_zero_right] using hz))
        fun w hw ↦ ivEta_one (le_of_lt (by simpa [mem_ball, dist_zero_right] using hw))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; exact hz zero_lt_one
    exact ivBump.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz0)

private lemma ivEta_fderiv_zero {z : ℂ} (hz : 2 < ‖z‖) : fderiv ℝ ivEta z = 0 := by
  have hev : ivEta =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
      fun w hw ↦ ivEta_zero hw.le
  rw [hev.fderiv_eq]; simp

private lemma ivEta_fderiv_zero_in {z : ℂ} (hz : ‖z‖ < 1) : fderiv ℝ ivEta z = 0 := by
  have hev : ivEta =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem
      ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
        (by simpa [mem_ball, dist_zero_right] using hz))
      fun w hw ↦ ivEta_one (le_of_lt (by simpa [mem_ball, dist_zero_right] using hw))
  rw [hev.fderiv_eq]; simp

private lemma ivAnnulus_measurableSet : MeasurableSet ivAnnulus :=
  (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet).diff
    isClosed_cracktipSet.measurableSet

private lemma iv_energy_ge {lam M t : ℝ}
    (hglob : IsAbsoluteGlobalMinimizer (fun z ↦ lam * cracktipFun z) cracktipSet)
    (hM_pos : 0 < M) (hη_fd_le : ∀ z : ℂ, ‖fderiv ℝ ivEta z‖ ≤ M)
    (ht : |t| < min (1 / (2 * M)) (1 / 2)) :
    0 ≤ (∫ z in ivAnnulus, (ivF lam t z - ivF lam 0 z) ∂volume) + t := by
  let η : ℂ → ℝ := ivEta
  let A : Set ℂ := ivAnnulus
  let aF : ℂ → ℝ := ivA lam
  let bF : ℂ → ℝ := ivB lam
  let αF : ℂ → ℝ := ivAlpha
  let βF : ℂ → ℝ := ivBeta
  let F : ℝ → ℂ → ℝ := ivF lam
  have hη_one : ∀ z : ℂ, ‖z‖ ≤ 1 → η z = 1 := fun _ hz ↦ ivEta_one hz
  have hη_zero : ∀ z : ℂ, 2 ≤ ‖z‖ → η z = 0 := fun _ hz ↦ ivEta_zero hz
  have hη_cd1 : ContDiff ℝ 1 η := ivEta_contDiff.of_le (by norm_num)
  have hη_fd_zero : ∀ z : ℂ, 2 < ‖z‖ → fderiv ℝ η z = 0 := fun _ hz ↦ ivEta_fderiv_zero hz
  have hη_fd_zero_in : ∀ z : ℂ, ‖z‖ < 1 → fderiv ℝ η z = 0 := fun _ hz ↦ ivEta_fderiv_zero_in hz
  have hη_lip : LipschitzWith ⟨M, hM_pos.le⟩ η :=
    lipschitzWith_of_nnNorm_fderiv_le (hη_cd1.differentiable one_ne_zero) fun z ↦ hη_fd_le z
  set δ : ℝ := min (1 / (2 * M)) (1 / 2)
  let Φ : ℝ → ℂ → ℂ := fun s z ↦ z + ((s * η z : ℝ) : ℂ)
  have hΦ_cd1 : ∀ s, ContDiff ℝ 1 (Φ s) := fun s ↦
    contDiff_id.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hη_cd1))
  have hΦ_fd : ∀ s z, HasFDerivAt (Φ s)
      (ContinuousLinearMap.id ℝ ℂ +
        (s • Complex.ofRealCLM).comp (fderiv ℝ η z)) z := fun s z ↦ by
    have h1 := ((hη_cd1.differentiable one_ne_zero z).hasFDerivAt.const_mul s)
    have h2 : HasFDerivAt (fun w : ℂ ↦ ((s * η w : ℝ) : ℂ))
        ((s • Complex.ofRealCLM).comp (fderiv ℝ η z)) z := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp] using Complex.ofRealCLM.hasFDerivAt.comp z h1
    exact (hasFDerivAt_id z).add h2
  have hΦ_det : ∀ s z, (fderiv ℝ (Φ s) z).det = 1 + s * αF z := fun s z ↦ by
    rw [(hΦ_fd s z).fderiv, det_clm_complex]
    simp [αF, ivAlpha, η, Complex.ofRealCLM_apply]
  have hΦ_det_pos : ∀ s, |s| < δ → ∀ z, (1 / 2 : ℝ) ≤ 1 + s * αF z := fun s hs z ↦ by
    have h1 : |s * αF z| ≤ 1 / 2 := by
      have hfd1 : |αF z| ≤ M :=
        ((fderiv ℝ η z).le_opNorm 1).trans (by simpa using hη_fd_le z)
      have ht1 : |s| ≤ 1 / (2 * M) := (hs.trans_le (min_le_left _ _)).le
      rw [abs_mul]
      calc |s| * |αF z| ≤ (1 / (2 * M)) * M := by gcongr
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    linarith [(abs_le.1 h1).1]
  have hinv : ∀ s, |s| < δ →
      ∃ Ψ : ℂ → ℂ, ContDiff ℝ 1 Ψ ∧ (∀ z, Ψ (Φ s z) = z) ∧ (∀ w, Φ s (Ψ w) = w) := by
    intro s hs
    have hK_lt : |s| * M < 1 := by
      have ht1 : |s| < 1 / (2 * M) := hs.trans_le (min_le_left _ _)
      have : |s| * M < (1 / (2 * M)) * M := mul_lt_mul_of_pos_right ht1 hM_pos
      have heq : (1 / (2 * M)) * M = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    have hlip : LipschitzWith ⟨|s| * M, by positivity⟩ (fun z ↦ Φ s z - z) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        simp only [Φ, add_sub_cancel_left]
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
          abs_mul]
        have h : |η z₁ - η z₂| ≤ M * dist z₁ z₂ := by
          have h1 := hη_lip.dist_le_mul z₁ z₂
          simp only [Real.dist_eq] at h1
          exact h1
        calc |s| * |η z₁ - η z₂| ≤ |s| * (M * dist z₁ z₂) := by gcongr
          _ = (⟨|s| * M, by positivity⟩ : ℝ≥0) * dist z₁ z₂ := by simp [mul_assoc]
    exact exists_global_c1_inverse_of_contraction (hΦ_cd1 s)
      (show (⟨|s| * M, by positivity⟩ : ℝ≥0) < 1 from hK_lt) hlip
  have hA_meas : MeasurableSet A := ivAnnulus_measurableSet
  change 0 ≤ (∫ z in A, (F t z - F 0 z) ∂volume) + t
  · obtain ⟨Ψ, hΨ_cd1, hΨΦ, hΦΨ⟩ := hinv t ht
    have hΦ_inj : Function.Injective (Φ t) := Function.LeftInverse.injective hΨΦ
    have hΦ_out : ∀ z, 2 ≤ ‖z‖ → Φ t z = z := fun z hz ↦ by simp [Φ, hη_zero z hz]
    have hΨ_out : ∀ w, 2 ≤ ‖w‖ → Ψ w = w := fun w hw ↦ by
      have := hΨΦ w; rwa [hΦ_out w hw] at this
    have hΦ_ball3 : Φ t '' ball (0 : ℂ) 3 = ball (0 : ℂ) 3 := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases h2 : 2 ≤ ‖z‖
        · rwa [hΦ_out z h2]
        · rw [mem_ball, dist_zero_right]
          have hlt2 : ‖z‖ < 2 := not_le.1 h2
          have hη1 : |η z| ≤ 1 := abs_ivEta_le_one z
          have ht1 : |t| < 1 / 2 := ht.trans_le (min_le_right _ _)
          have hmul : |t| * |η z| ≤ 1 / 2 := by nlinarith [abs_nonneg t, abs_nonneg (η z)]
          calc ‖Φ t z‖ ≤ ‖z‖ + ‖((t * η z : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = ‖z‖ + |t| * |η z| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            _ < 3 := by linarith
      · intro hw
        refine ⟨Ψ w, ?_, hΦΨ w⟩
        by_cases h2 : 2 ≤ ‖w‖
        · rwa [hΨ_out w h2]
        · by_contra hnot
          have hge : 3 ≤ ‖Ψ w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hnot
          have h1 : w = Ψ w := (hΦΨ w).symm.trans (hΦ_out (Ψ w) (by linarith))
          rw [← h1] at hge; linarith
    -- Image of `cracktipSet` under `Φ t` is `{w | w.im = 0 ∧ w.re ≤ t}`.
    let Jt : Set ℂ := Φ t '' cracktipSet
    have hJt_eq : Jt = {w : ℂ | w.im = 0 ∧ w.re ≤ t} := by
      let g : ℝ → ℝ := fun x ↦ x + t * η (x : ℂ)
      have hg_strict : StrictMono g := by
        refine strictMono_of_deriv_pos fun x ↦ ?_
        have hd : HasDerivAt g (1 + t * αF (x : ℂ)) x := by
          have h1 : HasDerivAt (fun s : ℝ ↦ η (s : ℂ)) (αF (x : ℂ)) x :=
            (hη_cd1.differentiable one_ne_zero (x : ℂ)).hasFDerivAt.comp_hasDerivAt x
              Complex.ofRealCLM.hasDerivAt
          exact (hasDerivAt_id x).add (h1.const_mul t)
        rw [hd.deriv]; linarith [hΦ_det_pos t ht (x : ℂ)]
      have hg_0 : g 0 = t := by simp [g, hη_one 0 (by norm_num)]
      have hg_neg : ∀ x ≤ -2, g x = x := fun x hx ↦ by
        have hx2 : 2 ≤ ‖(x : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
        simp [g, hη_zero (x : ℂ) hx2]
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨him, hre⟩ := mem_cracktipSet_iff.1 hz
        refine ⟨by simp [Φ, him], ?_⟩
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        have hre_eq : (Φ t z).re = g z.re := by conv_lhs => rw [hz_eq]; simp [Φ, g]
        rw [hre_eq, ← hg_0]; exact hg_strict.monotone hre
      · rintro ⟨him, hre⟩
        have hg_cont : Continuous g := by
          change Continuous fun x : ℝ ↦ x + t * η (x : ℂ)
          exact continuous_id.add
            (continuous_const.mul (hη_cd1.continuous.comp Complex.continuous_ofReal))
        set a := min (-2) (w.re - 1)
        have ha_le : a ≤ 0 := (min_le_left _ _).trans (by norm_num)
        have hga : g a ≤ w.re := by
          rw [hg_neg a (min_le_left _ _)]; linarith [min_le_right (-2) (w.re - 1)]
        obtain ⟨x, hx, hgx⟩ :=
          intermediate_value_Icc ha_le hg_cont.continuousOn ⟨hga, by rwa [hg_0]⟩
        refine ⟨(x : ℂ), mem_cracktipSet_iff.2 ⟨rfl, hx.2⟩, Complex.ext ?_ ?_⟩
        · simpa [Φ, g] using hgx
        · simp [Φ, him]
    have hJt_cl : IsClosed Jt := by
      rw [hJt_eq]
      exact (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const)
    have hJt_len : μH[1] (Jt ∩ ball (0 : ℂ) 3) = ENNReal.ofReal (3 + t) := by
      have ht1 : |t| < 1 / 2 := ht.trans_le (min_le_right _ _)
      have ht_lo : -3 < t := by linarith [(abs_lt.1 ht1).1]
      have ht_hi : t < 3 := by linarith [(abs_lt.1 ht1).2]
      have heq : Jt ∩ ball (0 : ℂ) 3 = Complex.ofReal '' Ioc (-3) t := by
        rw [hJt_eq]; ext w
        simp only [mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right, mem_image, mem_Ioc]
        constructor
        · rintro ⟨⟨him, hre⟩, hnorm⟩
          refine ⟨w.re, ⟨?_, hre⟩, Complex.ext rfl him.symm⟩
          have : |w.re| < 3 := by
            simpa [Complex.norm_def, Complex.normSq_apply, him,
              Real.sqrt_mul_self_eq_abs] using hnorm
          linarith [(abs_lt.1 this).1]
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          refine ⟨⟨rfl, hs2⟩, ?_⟩
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨hs1, hs2.trans_lt ht_hi⟩
      rw [heq, Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
        MeasureTheory.hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, add_comm]
    -- Define competitor `vt w := lam * cracktipFun (Ψ w)`.
    let vt : ℂ → ℝ := fun w ↦ lam * cracktipFun (Ψ w)
    have hΨ_maps : MapsTo Ψ Jtᶜ cracktipSetᶜ := fun w hw hk ↦ hw ⟨Ψ w, hk, hΦΨ w⟩
    have hvt_cd1 : ContDiffOn ℝ 1 vt Jtᶜ :=
      contDiffOn_const.mul ((contDiffOn_cracktipFun.of_le (by norm_num)).comp
        hΨ_cd1.contDiffOn hΨ_maps)
    -- Pointwise Jacobian integrand identity: `‖fderiv ℝ vt (Φ t z)‖ ^ 2 * |det DΦ_t| = F t z`.
    have hvt_integrand : ∀ z ∈ cracktipSetᶜ,
        |(fderiv ℝ (Φ t) z).det| * ‖fderiv ℝ vt (Φ t z)‖ ^ 2 = F t z := by
      intro z hz
      have hdet_z : |(fderiv ℝ (Φ t) z).det| = 1 + t * αF z := by
        rw [hΦ_det t z, abs_of_pos (by linarith [hΦ_det_pos t ht z])]
      have hpos_d : 0 < 1 + t * αF z := by linarith [hΦ_det_pos t ht z]
      have hΦz : Φ t z ∈ Jtᶜ := fun ⟨z', hz', heq⟩ ↦ hz (hΦ_inj heq ▸ hz')
      have hvt_diff : DifferentiableAt ℝ vt (Φ t z) :=
        (hvt_cd1.differentiableOn one_ne_zero).differentiableAt (hJt_cl.isOpen_compl.mem_nhds hΦz)
      have hcomp_eq : vt ∘ Φ t = fun w ↦ lam * cracktipFun w :=
        funext fun w ↦ by simp [vt, hΨΦ w]
      have hchain : (fderiv ℝ vt (Φ t z)).comp (fderiv ℝ (Φ t) z) =
          lam • fderiv ℝ cracktipFun z := by
        have h1 := (hvt_diff.hasFDerivAt.comp z (hΦ_fd t z)).fderiv
        have h2 : fderiv ℝ (vt ∘ Φ t) z = lam • fderiv ℝ cracktipFun z := by
          rw [hcomp_eq]
          have hdu : DifferentiableAt ℝ cracktipFun z :=
            (contDiffOn_cracktipFun.differentiableOn (by simp)).differentiableAt
              (isClosed_cracktipSet.isOpen_compl.mem_nhds hz)
          exact fderiv_const_mul hdu lam
        rw [(hΦ_fd t z).fderiv, ← h1, h2]
      have hD1 : fderiv ℝ (Φ t) z 1 = ((1 + t * αF z : ℝ) : ℂ) := by
        rw [(hΦ_fd t z).fderiv]; simp [αF, ivAlpha, η, Complex.ofRealCLM_apply]
      have hDI : fderiv ℝ (Φ t) z Complex.I = Complex.I + ((t * βF z : ℝ) : ℂ) := by
        rw [(hΦ_fd t z).fderiv]; simp [βF, ivBeta, η, Complex.ofRealCLM_apply]
      set p := fderiv ℝ vt (Φ t z) 1
      set q := fderiv ℝ vt (Φ t z) Complex.I
      have hp_eq : (1 + t * αF z) * p = aF z := by
        have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hchain
        simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hD1] at h
        have hsmul : ((1 + t * αF z : ℝ) : ℂ) = (1 + t * αF z) • (1 : ℂ) := by simp
        rw [hsmul, map_smul, smul_eq_mul] at h
        exact h
      have hq_eq : q + t * βF z * p = bF z := by
        have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hchain
        simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hDI] at h
        have hsmul : ((t * βF z : ℝ) : ℂ) = (t * βF z) • (1 : ℂ) := by simp
        rw [map_add, hsmul, map_smul, smul_eq_mul] at h
        exact h
      have hp : p = aF z / (1 + t * αF z) := by
        rw [eq_div_iff hpos_d.ne']; linarith
      have hq : q = ((1 + t * αF z) * bF z - t * βF z * aF z) / (1 + t * αF z) := by
        rw [eq_div_iff hpos_d.ne']
        have h1 : q = bF z - t * βF z * p := by linarith
        rw [h1, hp]; field_simp [hpos_d.ne']
      rw [hdet_z, opNorm_clm_complex_sq]
      change (1 + t * αF z) * (p ^ 2 + q ^ 2) = F t z
      rw [hp, hq]
      dsimp only [F, ivF, aF, bF, αF, βF] at hpos_d ⊢
      field_simp [hpos_d.ne']
    -- Check `IsMSAdmissible vt Jt`.
    have hvt_adm : IsMSAdmissible vt Jt := by
      have hJt_int : (Opens.interior Jtᶜ : Set ℂ) = Jtᶜ := hJt_cl.isOpen_compl.interior_eq
      refine isMSAdmissible_iff.2 ⟨hJt_cl,
        hvt_cd1.memWkpLoc (Ω := ⟨Jtᶜ, hJt_cl.isOpen_compl⟩) Subset.rfl, fun B' hB'o hB'b ↦ ?_⟩
      obtain ⟨R', hB'R'⟩ := hB'b.subset_closedBall (0 : ℂ)
      set R := max 3 (R' + 1)
      have hR3 : 3 ≤ R := le_max_left _ _
      have hB'R : B' ⊆ ball (0 : ℂ) R :=
        hB'R'.trans (closedBall_subset_ball (by linarith [le_max_right 3 (R' + 1)]))
      have hΦ_ballR : Φ t '' (ball (0 : ℂ) R \ cracktipSet) = ball (0 : ℂ) R \ Jt := by
        ext w
        constructor
        · rintro ⟨z, ⟨hzR, hzc⟩, rfl⟩
          refine ⟨?_, fun ⟨z', hz', heq⟩ ↦ hzc (hΦ_inj heq ▸ hz')⟩
          by_cases h2 : 2 ≤ ‖z‖
          · rwa [hΦ_out z h2]
          · rw [mem_ball, dist_zero_right]
            have h2' : ‖z‖ < 2 := not_le.1 h2
            have hη1 : |η z| ≤ 1 := abs_ivEta_le_one z
            have ht1 : |t| < 1 / 2 := ht.trans_le (min_le_right _ _)
            have hmul : |t| * |η z| ≤ 1 / 2 := by
              calc |t| * |η z| ≤ (1 / 2) * 1 := by gcongr
                _ = 1 / 2 := by ring
            calc ‖Φ t z‖ ≤ ‖z‖ + ‖((t * η z : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = ‖z‖ + |t| * |η z| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
              _ < R := by linarith
        · rintro ⟨hwR, hwJ⟩
          refine ⟨Ψ w, ⟨?_, hΨ_maps hwJ⟩, hΦΨ w⟩
          by_cases h2 : 2 ≤ ‖w‖
          · rwa [hΨ_out w h2]
          · by_contra hnot
            have hge : R ≤ ‖Ψ w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hnot
            have h1 : w = Ψ w := by
              conv_lhs => rw [← hΦΨ w]
              exact hΦ_out (Ψ w) (by linarith)
            rw [← h1] at hge; linarith
      refine lt_of_le_of_lt (mumfordShahEnergy_mono_set hB'R) ?_
      rw [mumfordShahEnergy_def]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn (by rw [hJt_int]; exact hvt_cd1)
          (by rw [hJt_int]; exact fun _ h ↦ h.2), ← hΦ_ballR]
        have hf' : ∀ z ∈ ball (0 : ℂ) R \ cracktipSet,
            HasFDerivWithinAt (Φ t) (fderiv ℝ (Φ t) z) (ball (0 : ℂ) R \ cracktipSet) z :=
          fun z _ ↦ ((hΦ_cd1 t).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet hf' hΦ_inj.injOn]
        have hF_bound : ∀ z ∈ ball (0 : ℂ) R \ cracktipSet,
            ENNReal.ofReal |(fderiv ℝ (Φ t) z).det| *
              ENNReal.ofReal (‖fderiv ℝ vt (Φ t z)‖ ^ 2) ≤
            ENNReal.ofReal (16 * lam ^ 2) * ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2) := by
          intro z hz
          rw [← ENNReal.ofReal_mul (abs_nonneg _), hvt_integrand z hz.2,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos_d : (1 / 2 : ℝ) ≤ 1 + t * αF z := hΦ_det_pos t ht z
          have hle_d : 1 + t * αF z ≤ 3 / 2 := by
            have hfd1 : |αF z| ≤ M :=
              ((fderiv ℝ η z).le_opNorm 1).trans (by simpa using hη_fd_le z)
            have ht1 : |t| ≤ 1 / (2 * M) := (ht.trans_le (min_le_left _ _)).le
            have hmul : |t * αF z| ≤ 1 / 2 := by
              rw [abs_mul]; calc |t| * |αF z| ≤ (1 / (2 * M)) * M := by gcongr
                _ = 1 / 2 := by field_simp [hM_pos.ne']
            linarith [(abs_le.1 hmul).2]
          have hle_b : |t * βF z| ≤ 1 / 2 := by
            have hfd2 : |βF z| ≤ M :=
              ((fderiv ℝ η z).le_opNorm Complex.I).trans (by simpa using hη_fd_le z)
            have ht1 : |t| ≤ 1 / (2 * M) := (ht.trans_le (min_le_left _ _)).le
            rw [abs_mul]; calc |t| * |βF z| ≤ (1 / (2 * M)) * M := by gcongr
              _ = 1 / 2 := by field_simp [hM_pos.ne']
          have hsum_sq : aF z ^ 2 + bF z ^ 2 = lam ^ 2 * ‖fderiv ℝ cracktipFun z‖ ^ 2 := by
            rw [opNorm_clm_complex_sq]; dsimp [aF, bF, ivA, ivB]; ring
          have hnum : ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 ≤
              5 * (bF z ^ 2 + aF z ^ 2) := by
            have h1 : (1 + t * αF z) ^ 2 ≤ 9 / 4 := by nlinarith
            have h2 : (t * βF z) ^ 2 ≤ 1 / 4 := by
              have h := mul_self_le_mul_self (abs_nonneg _) hle_b
              rw [← sq, sq_abs] at h
              linarith
            nlinarith [sq_nonneg ((1 + t * αF z) * bF z + t * βF z * aF z)]
          dsimp only [F, ivF]
          have hdiv1 : aF z ^ 2 / (1 + t * αF z) ≤ 2 * aF z ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (aF z)]
          have hdiv2 : ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 / (1 + t * αF z) ≤
              10 * (bF z ^ 2 + aF z ^ 2) := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (bF z), sq_nonneg (aF z)]
          nlinarith [sq_nonneg (aF z), sq_nonneg (bF z)]
        have hcr_fin : ∫⁻ z in ball (0 : ℂ) R \ cracktipSet,
            ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2) ∂volume < ⊤ := by
          have hcr_int : (Opens.interior cracktipSetᶜ : Set ℂ) = cracktipSetᶜ :=
            isClosed_cracktipSet.isOpen_compl.interior_eq
          have hD := dirichletEnergyOn_cracktipFun_ball (R := R)
          rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
            (by rw [hcr_int]; exact contDiffOn_cracktipFun.of_le (by norm_num))
            (by rw [hcr_int]; exact fun _ h ↦ h.2)] at hD
          rw [hD]; exact ENNReal.ofReal_lt_top
        calc ∫⁻ z in ball (0 : ℂ) R \ cracktipSet,
              ENNReal.ofReal |(fderiv ℝ (Φ t) z).det| *
                ENNReal.ofReal (‖fderiv ℝ vt (Φ t z)‖ ^ 2) ∂volume
            ≤ ∫⁻ z in ball (0 : ℂ) R \ cracktipSet,
                ENNReal.ofReal (16 * lam ^ 2) *
                  ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2) ∂volume :=
              setLIntegral_mono_ae' (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet
                (Eventually.of_forall hF_bound)
          _ = ENNReal.ofReal (16 * lam ^ 2) *
                ∫⁻ z in ball (0 : ℂ) R \ cracktipSet,
                  ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2) ∂volume :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (((measurable_fderiv ℝ cracktipFun).norm).pow_const 2))
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcr_fin
      · have hsub : Jt ∩ ball (0 : ℂ) R ⊆ Complex.ofReal '' Icc (-R) R := by
          rw [hJt_eq]; rintro w ⟨⟨him, hre⟩, hnorm⟩
          refine ⟨w.re, ⟨?_, ?_⟩, Complex.ext rfl him.symm⟩
          · have : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.1 hnorm).le
            exact (abs_le.1 this).1
          · have : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.1 hnorm).le
            exact (abs_le.1 this).2
        calc μH[1] (Jt ∩ ball (0 : ℂ) R)
            ≤ μH[1] (Complex.ofReal '' Icc (-R) R) := measure_mono hsub
          _ = ENNReal.ofReal (R - -R) := by
              rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
                MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
          _ < ⊤ := ENNReal.ofReal_lt_top
    -- Agreement outside `closedBall 0 (5 / 2) ⊆ ball 0 3`.
    have hagree : AgreesOutsideCompactIn (fun z ↦ lam * cracktipFun z) cracktipSet vt Jt
        (ball (0 : ℂ) 3) := by
      refine agreesOutsideCompactIn_iff.2 ⟨closedBall (0 : ℂ) (5 / 2), isCompact_closedBall 0 _,
        closedBall_subset_ball (by norm_num), ?_, ?_⟩
      · ext w
        simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hgt⟩
          have hz2 : 2 ≤ ‖z‖ := by
            by_contra hlt; push Not at hlt
            have hη1 : |η z| ≤ 1 := abs_ivEta_le_one z
            have ht1 : |t| < 1 / 2 := ht.trans_le (min_le_right _ _)
            have hmul : |t| * |η z| ≤ 1 / 2 := by nlinarith [abs_nonneg t, abs_nonneg (η z)]
            have hle : ‖Φ t z‖ < 5 / 2 := by
              calc ‖Φ t z‖ ≤ ‖z‖ + ‖((t * η z : ℝ) : ℂ)‖ := norm_add_le _ _
                _ = ‖z‖ + |t| * |η z| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
                _ < 5 / 2 := by linarith
            linarith
          have hΦz : Φ t z = z := hΦ_out z hz2
          exact ⟨hΦz.symm ▸ hz, hgt⟩
        · rintro ⟨hw, hgt⟩
          exact ⟨⟨w, hw, hΦ_out w (by linarith)⟩, hgt⟩
      · filter_upwards [ae_restrict_mem
          (isClosed_closedBall.isOpen_compl.sdiff isClosed_cracktipSet).measurableSet] with w hw
        have hgt : 5 / 2 < ‖w‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hw.1
        simp [vt, hΨ_out w (by linarith)]
    -- Apply `hglob.energy_le` on `ball 0 3` (actually let's use compact `closedBall 0 (5 / 2)`!).
    have hmin_le := hglob.energy_le isOpen_ball isBounded_ball hvt_adm hagree
    -- Compare energies on `ball 0 3`.
    have hcr_int : (Opens.interior cracktipSetᶜ : Set ℂ) = cracktipSetᶜ :=
      isClosed_cracktipSet.isOpen_compl.interior_eq
    have hJt_int : (Opens.interior Jtᶜ : Set ℂ) = Jtᶜ := hJt_cl.isOpen_compl.interior_eq
    have hΦ_ball3' : Φ t '' (ball (0 : ℂ) 3 \ cracktipSet) = ball (0 : ℂ) 3 \ Jt := by
      ext w
      constructor
      · rintro ⟨z, ⟨hz3, hzc⟩, rfl⟩
        exact ⟨hΦ_ball3 ▸ ⟨z, hz3, rfl⟩, fun ⟨z', hz', heq⟩ ↦ hzc (hΦ_inj heq ▸ hz')⟩
      · rintro ⟨hw3, hwJ⟩
        obtain ⟨z, hz3, rfl⟩ := hΦ_ball3.symm ▸ hw3
        exact ⟨z, ⟨hz3, fun hzc ↦ hwJ ⟨z, hzc, rfl⟩⟩, rfl⟩
    rw [mumfordShahEnergy_def, mumfordShahEnergy_def,
      hausdorffMeasure_cracktipSet_inter_ball 3, hJt_len,
      dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
        (by rw [hcr_int]; exact contDiffOn_const.mul (contDiffOn_cracktipFun.of_le (by norm_num)))
        (by rw [hcr_int]; exact fun _ h ↦ h.2),
      dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
        (by rw [hJt_int]; exact hvt_cd1)
        (by rw [hJt_int]; exact fun _ h ↦ h.2),
      ← hΦ_ball3'] at hmin_le
    have hf'3 : ∀ z ∈ ball (0 : ℂ) 3 \ cracktipSet,
        HasFDerivWithinAt (Φ t) (fderiv ℝ (Φ t) z) (ball (0 : ℂ) 3 \ cracktipSet) z :=
      fun z _ ↦ ((hΦ_cd1 t).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet hf'3 hΦ_inj.injOn] at hmin_le
    -- Rewrite both `lintegral`s using `F 0` and `F t`.
    have hF0_eq : ∀ z ∈ ball (0 : ℂ) 3 \ cracktipSet,
        ‖fderiv ℝ (fun w ↦ lam * cracktipFun w) z‖ ^ 2 = F 0 z := fun z hz ↦ by
      have hdu : DifferentiableAt ℝ cracktipFun z :=
        (contDiffOn_cracktipFun.differentiableOn (by simp)).differentiableAt
          (isClosed_cracktipSet.isOpen_compl.mem_nhds hz.2)
      rw [fderiv_const_mul hdu lam, opNorm_clm_complex_sq]
      simp [F, ivF, ivA, ivB]
    have hFt_eq : ∀ z ∈ ball (0 : ℂ) 3 \ cracktipSet,
        ENNReal.ofReal |(fderiv ℝ (Φ t) z).det| * ENNReal.ofReal (‖fderiv ℝ vt (Φ t z)‖ ^ 2) =
          ENNReal.ofReal (F t z) := fun z hz ↦ by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hvt_integrand z hz.2]
    rw [setLIntegral_congr_fun (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet
        (fun z hz ↦ by rw [hF0_eq z hz]),
      setLIntegral_congr_fun
        (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet hFt_eq] at hmin_le
    -- Integrability of `F 0` and `F t` on `ball 0 3 \ cracktipSet`.
    have hF0_nonneg : ∀ z, 0 ≤ F 0 z := fun z ↦ by
      dsimp [F, ivF]; simp only [zero_mul, add_zero, div_one]; positivity
    have hFt_nonneg : ∀ z, 0 ≤ F t z := fun z ↦ by
      have hpos : 0 < 1 + t * αF z := by linarith [hΦ_det_pos t ht z]
      dsimp [F, ivF]; positivity
    have hF0_int : IntegrableOn (F 0) (ball (0 : ℂ) 3 \ cracktipSet) volume := by
      have hcr_int3 : IntegrableOn (fun z ↦ lam ^ 2 * ‖fderiv ℝ cracktipFun z‖ ^ 2)
          (ball (0 : ℂ) 3 \ cracktipSet) volume := by
        have hcont : ContinuousOn (fun z ↦ lam ^ 2 * ‖fderiv ℝ cracktipFun z‖ ^ 2)
            (ball (0 : ℂ) 3 \ cracktipSet) :=
          continuousOn_const.mul
            (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
              isClosed_cracktipSet.isOpen_compl (by simp)).mono
              (fun _ h ↦ h.2 : ball (0 : ℂ) 3 \ cracktipSet ⊆ cracktipSetᶜ)).norm.pow 2)
        refine ⟨hcont.aestronglyMeasurable
          (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
        have hD := dirichletEnergyOn_cracktipFun_ball (R := 3)
        rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
          (by rw [hcr_int]; exact contDiffOn_cracktipFun.of_le (by norm_num))
          (by rw [hcr_int]; exact fun _ h ↦ h.2)] at hD
        have heq : ∫⁻ z in ball (0 : ℂ) 3 \ cracktipSet,
            ENNReal.ofReal (lam ^ 2 * ‖fderiv ℝ cracktipFun z‖ ^ 2) ∂volume =
            ENNReal.ofReal (lam ^ 2) * ENNReal.ofReal 3 := by
          simp_rw [ENNReal.ofReal_mul (sq_nonneg lam)]
          rw [lintegral_const_mul (f := fun z ↦ ENNReal.ofReal (‖fderiv ℝ cracktipFun z‖ ^ 2)) _
            (ENNReal.measurable_ofReal.comp
              (((measurable_fderiv ℝ cracktipFun).norm).pow_const 2)), hD]
        rw [heq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact hcr_int3.congr_fun
        (fun z _ ↦ by
          dsimp only; rw [opNorm_clm_complex_sq]; dsimp [F, ivF, aF, bF, ivA, ivB]; ring)
        (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet
    have hFt_int : IntegrableOn (F t) (ball (0 : ℂ) 3 \ cracktipSet) volume := by
      have hcont : ContinuousOn (F t) (ball (0 : ℂ) 3 \ cracktipSet) := by
        have ha : ContinuousOn aF (ball (0 : ℂ) 3 \ cracktipSet) :=
          continuousOn_const.mul <|
            (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
              isClosed_cracktipSet.isOpen_compl (by simp)).mono
              (fun _ h ↦ h.2 : ball (0 : ℂ) 3 \ cracktipSet ⊆ cracktipSetᶜ)).clm_apply
              continuousOn_const)
        have hb : ContinuousOn bF (ball (0 : ℂ) 3 \ cracktipSet) :=
          continuousOn_const.mul <|
            (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
              isClosed_cracktipSet.isOpen_compl (by simp)).mono
              (fun _ h ↦ h.2 : ball (0 : ℂ) 3 \ cracktipSet ⊆ cracktipSetᶜ)).clm_apply
              continuousOn_const)
        have hα : ContinuousOn αF (ball (0 : ℂ) 3 \ cracktipSet) :=
          ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
        have hβ : ContinuousOn βF (ball (0 : ℂ) 3 \ cracktipSet) :=
          ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
        have hden : ∀ z ∈ ball (0 : ℂ) 3 \ cracktipSet, 1 + t * αF z ≠ 0 :=
          fun z _ ↦ (by linarith [hΦ_det_pos t ht z] : 0 < 1 + t * αF z).ne'
        exact ((ha.pow 2).div (continuousOn_const.add (continuousOn_const.mul hα)) hden).add
          ((((continuousOn_const.add (continuousOn_const.mul hα)).mul hb).sub
            ((continuousOn_const.mul hβ).mul ha)).pow 2 |>.div
            (continuousOn_const.add (continuousOn_const.mul hα)) hden)
      refine (hF0_int.const_mul 16).mono'
        (hcont.aestronglyMeasurable (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet) ?_
      filter_upwards [ae_restrict_mem
        (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet] with z _
      rw [Real.norm_eq_abs, abs_of_nonneg (hFt_nonneg z)]
      have hpos_d : (1 / 2 : ℝ) ≤ 1 + t * αF z := hΦ_det_pos t ht z
      have hle_d : 1 + t * αF z ≤ 3 / 2 := by
        have hfd1 : |αF z| ≤ M := ((fderiv ℝ η z).le_opNorm 1).trans (by simpa using hη_fd_le z)
        have ht1 : |t| ≤ 1 / (2 * M) := (ht.trans_le (min_le_left _ _)).le
        have hmul : |t * αF z| ≤ 1 / 2 := by
          rw [abs_mul]; calc |t| * |αF z| ≤ (1 / (2 * M)) * M := by gcongr
            _ = 1 / 2 := by field_simp [hM_pos.ne']
        linarith [(abs_le.1 hmul).2]
      have hle_b : |t * βF z| ≤ 1 / 2 := by
        have hfd2 : |βF z| ≤ M :=
          ((fderiv ℝ η z).le_opNorm Complex.I).trans (by simpa using hη_fd_le z)
        have ht1 : |t| ≤ 1 / (2 * M) := (ht.trans_le (min_le_left _ _)).le
        rw [abs_mul]; calc |t| * |βF z| ≤ (1 / (2 * M)) * M := by gcongr
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have hnum : ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 ≤ 5 * (bF z ^ 2 + aF z ^ 2) := by
        have h1 : (1 + t * αF z) ^ 2 ≤ 9 / 4 := by nlinarith
        have h2 : (t * βF z) ^ 2 ≤ 1 / 4 := by
          have h := mul_self_le_mul_self (abs_nonneg _) hle_b
          rw [← sq, sq_abs] at h
          linarith
        nlinarith [sq_nonneg ((1 + t * αF z) * bF z + t * βF z * aF z)]
      have hdiv1 : aF z ^ 2 / (1 + t * αF z) ≤ 2 * aF z ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (aF z)]
      have hdiv2 : ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 / (1 + t * αF z) ≤
          10 * (bF z ^ 2 + aF z ^ 2) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (bF z), sq_nonneg (aF z)]
      simp only [F, ivF, zero_mul, add_zero, div_one, one_mul, sub_zero] at hdiv1 hdiv2 ⊢
      nlinarith [sq_nonneg (aF z), sq_nonneg (bF z)]
    have ht3 : 0 ≤ 3 + t := by linarith [(abs_lt.1 (ht.trans_le (min_le_right _ _))).1]
    rw [← ofReal_integral_eq_lintegral_ofReal hF0_int (Eventually.of_forall hF0_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hFt_int (Eventually.of_forall hFt_nonneg),
      ← ENNReal.ofReal_add (integral_nonneg hF0_nonneg) (by norm_num),
      ← ENNReal.ofReal_add (integral_nonneg hFt_nonneg) ht3,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg hFt_nonneg) ht3)] at hmin_le
    -- Reduce `∫_{B_3 \ K_*} (F t - F 0)` to `∫_A (F t - F 0)` since `F t = F 0` outside `A`.
    have hdiff_eq : (∫ z in ball (0 : ℂ) 3 \ cracktipSet, F t z ∂volume) -
        (∫ z in ball (0 : ℂ) 3 \ cracktipSet, F 0 z ∂volume) =
        ∫ z in A, (F t z - F 0 z) ∂volume := by
      rw [← integral_sub hFt_int hF0_int]
      have hA_sub : A ⊆ ball (0 : ℂ) 3 \ cracktipSet := fun z hz ↦
        ⟨closedBall_subset_ball (by norm_num) hz.1.1, hz.2⟩
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet.nullMeasurableSet hA_sub
        (Eventually.of_forall fun z hz ↦ ?_)
      have hnotA : z ∉ closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 := fun h ↦ hz.2 ⟨h, hz.1.2⟩
      have hαβ : ivAlpha z = 0 ∧ ivBeta z = 0 := by
        by_cases h1 : ‖z‖ < 1
        · simp [ivAlpha, ivBeta, ivEta_fderiv_zero_in h1]
        · have h2 : 2 < ‖z‖ := by
            by_contra hle; apply hnotA
            exact ⟨by simpa [mem_closedBall, dist_zero_right] using not_lt.1 hle,
              by simpa [mem_ball, dist_zero_right] using h1⟩
          simp [ivAlpha, ivBeta, ivEta_fderiv_zero h2]
      simp [F, ivF, hαβ.1, hαβ.2]
    linarith

private lemma iv_deriv_zero {lam M : ℝ} (hM_pos : 0 < M)
    (hη_fd_le : ∀ z : ℂ, ‖fderiv ℝ ivEta z‖ ≤ M)
    (hE_ge : ∀ t, |t| < min (1 / (2 * M)) (1 / 2) →
      0 ≤ (∫ z in ivAnnulus, (ivF lam t z - ivF lam 0 z) ∂volume) + t) :
    (∫ z in ivAnnulus,
      (ivAlpha z * (ivB lam z ^ 2 - ivA lam z ^ 2) - 2 * ivBeta z * ivA lam z * ivB lam z)
      ∂volume) + 1 = 0 := by
  set δ : ℝ := min (1 / (2 * M)) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hη_cd1 : ContDiff ℝ 1 ivEta := ivEta_contDiff.of_le (by norm_num)
  have hA_meas : MeasurableSet ivAnnulus := ivAnnulus_measurableSet
  let η : ℂ → ℝ := ivEta
  let A : Set ℂ := ivAnnulus
  let F : ℝ → ℂ → ℝ := ivF lam
  let αF : ℂ → ℝ := ivAlpha
  let βF : ℂ → ℝ := ivBeta
  let aF : ℂ → ℝ := ivA lam
  let bF : ℂ → ℝ := ivB lam
  have hΦ_det_pos : ∀ s, |s| < δ → ∀ z, (1 / 2 : ℝ) ≤ 1 + s * αF z := fun s hs z ↦ by
    have h1 : |s * αF z| ≤ 1 / 2 := by
      have hfd1 : |αF z| ≤ M :=
        ((fderiv ℝ η z).le_opNorm 1).trans (by simpa using hη_fd_le z)
      have ht1 : |s| ≤ 1 / (2 * M) := (hs.trans_le (min_le_left _ _)).le
      rw [abs_mul]
      calc |s| * |αF z| ≤ (1 / (2 * M)) * M := by gcongr
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    linarith [(abs_le.1 h1).1]
  -- Differentiate `t ↦ ∫_A (F t z - F 0 z) + t` at `t = 0`.
  let F' : ℝ → ℂ → ℝ := fun t z ↦
    -(aF z ^ 2 * αF z) / (1 + t * αF z) ^ 2 +
      (2 * ((1 + t * αF z) * bF z - t * βF z * aF z) * (αF z * bF z - βF z * aF z) *
        (1 + t * αF z) - ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z) /
      (1 + t * αF z) ^ 2
  have hF_hasDeriv : ∀ z ∈ A, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun s ↦ F s z - F 0 z) (F' t z) t := by
    intro z _ t ht
    have htd : |t| < δ := abs_lt.2 ht
    have hden_pos : 0 < 1 + t * αF z := by linarith [hΦ_det_pos t htd z]
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + s * αF z) (αF z) t := by
      simpa using ((hasDerivAt_id t).mul_const (αF z)).const_add 1
    have hd_num : HasDerivAt (fun s ↦ (1 + s * αF z) * bF z - s * βF z * aF z)
        (αF z * bF z - βF z * aF z) t := by
      have h1 := hd_den.mul_const (bF z)
      have h2 : HasDerivAt (fun s ↦ s * βF z * aF z) (βF z * aF z) t := by
        simpa [mul_assoc] using (hasDerivAt_id t).mul_const (βF z * aF z)
      exact h1.sub h2
    have h1 : HasDerivAt (fun s ↦ aF z ^ 2 / (1 + s * αF z))
        (-(aF z ^ 2 * αF z) / (1 + t * αF z) ^ 2) t := by
      convert (hasDerivAt_const t (aF z ^ 2)).div hd_den hden_pos.ne' using 1
      ring
    have h2 : HasDerivAt (fun s ↦ ((1 + s * αF z) * bF z - s * βF z * aF z) ^ 2 / (1 + s * αF z))
        ((2 * ((1 + t * αF z) * bF z - t * βF z * aF z) * (αF z * bF z - βF z * aF z) *
          (1 + t * αF z) - ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z) /
          (1 + t * αF z) ^ 2) t := by
      have hsq : HasDerivAt (fun s ↦ ((1 + s * αF z) * bF z - s * βF z * aF z) ^ 2)
          (2 * ((1 + t * αF z) * bF z - t * βF z * aF z) * (αF z * bF z - βF z * aF z)) t := by
        convert hd_num.pow 2 using 1
        ring
      exact hsq.div hd_den hden_pos.ne'
    simpa [F, ivF, F'] using (h1.add h2).sub_const (F 0 z)
  -- Uniform bound on `|F' t z|` on `A` for `t ∈ (-δ, δ)` (since `‖z‖ ≥ 1` on `A`).
  have hab_bd : ∀ z ∈ A, |aF z| ≤ |lam| * Real.sqrt (2 * Real.pi)⁻¹ ∧
      |bF z| ≤ |lam| * Real.sqrt (2 * Real.pi)⁻¹ := by
    intro z hz
    have hge1 : 1 ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hz.1.2
    have hnsq : ‖fderiv ℝ cracktipFun z‖ ^ 2 ≤ (2 * Real.pi)⁻¹ := by
      rw [norm_fderiv_cracktipFun_sq hz.2]
      exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
    have hn : ‖fderiv ℝ cracktipFun z‖ ≤ Real.sqrt (2 * Real.pi)⁻¹ := by
      have := Real.sqrt_le_sqrt hnsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at this
    refine ⟨?_, ?_⟩
    · dsimp [aF, ivA]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ cracktipFun z).le_opNorm 1).trans (by simpa using hn)) (abs_nonneg _)
    · dsimp [bF, ivB]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ cracktipFun z).le_opNorm Complex.I).trans (by simpa using hn)) (abs_nonneg _)
  set C₀ : ℝ := |lam| * Real.sqrt (2 * Real.pi)⁻¹
  have hC₀ : 0 ≤ C₀ := by positivity
  set B_unif : ℝ := 100 * C₀ ^ 2 * M
  have hF'_bd : ∀ z ∈ A, ∀ t ∈ Ioo (-δ) δ, ‖F' t z‖ ≤ B_unif := by
    intro z hz t ht
    have htd : |t| < δ := abs_lt.2 ht
    have hpos_d : (1 / 2 : ℝ) ≤ 1 + t * αF z := hΦ_det_pos t htd z
    have hα : |αF z| ≤ M := ((fderiv ℝ η z).le_opNorm 1).trans (by simpa using hη_fd_le z)
    have hβ : |βF z| ≤ M := ((fderiv ℝ η z).le_opNorm Complex.I).trans (by simpa using hη_fd_le z)
    have hle_d : |1 + t * αF z| ≤ 3 / 2 := by
      rw [abs_of_pos (by linarith)]
      have ht1 : |t| ≤ 1 / (2 * M) := (htd.trans_le (min_le_left _ _)).le
      have hmul : |t * αF z| ≤ 1 / 2 := by
        rw [abs_mul]; calc |t| * |αF z| ≤ (1 / (2 * M)) * M := by gcongr
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      linarith [(abs_le.1 hmul).2]
    have hle_b : |t * βF z| ≤ 1 / 2 := by
      have ht1 : |t| ≤ 1 / (2 * M) := (htd.trans_le (min_le_left _ _)).le
      rw [abs_mul]; calc |t| * |βF z| ≤ (1 / (2 * M)) * M := by gcongr
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    obtain ⟨ha, hb⟩ := hab_bd z hz
    have hden_sq : (1 / 4 : ℝ) ≤ (1 + t * αF z) ^ 2 := by nlinarith
    have hlin1 : |(1 + t * αF z) * bF z - t * βF z * aF z| ≤ 2 * C₀ := by
      calc |(1 + t * αF z) * bF z - t * βF z * aF z|
          ≤ |(1 + t * αF z) * bF z| + |t * βF z * aF z| := abs_sub _ _
        _ = |1 + t * αF z| * |bF z| + |t * βF z| * |aF z| := by
            rw [abs_mul (1 + t * αF z), abs_mul (t * βF z)]
        _ ≤ (3 / 2) * C₀ + (1 / 2) * C₀ := by gcongr
        _ = 2 * C₀ := by ring
    have hlin2 : |αF z * bF z - βF z * aF z| ≤ 2 * M * C₀ := by
      calc |αF z * bF z - βF z * aF z|
          ≤ |αF z| * |bF z| + |βF z| * |aF z| := by
            simpa [abs_mul] using abs_sub (αF z * bF z) (βF z * aF z)
        _ ≤ M * C₀ + M * C₀ := by gcongr
        _ = 2 * M * C₀ := by ring
    have ha2 : aF z ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs (aF z)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hlin1_sq : ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 ≤ 4 * C₀ ^ 2 := by
      rw [← sq_abs]
      calc _ ≤ (2 * C₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlin1 2
        _ = 4 * C₀ ^ 2 := by ring
    have hCM : 0 ≤ C₀ ^ 2 * M := by positivity
    rw [Real.norm_eq_abs]
    dsimp only [F']
    have ht1 : |-(aF z ^ 2 * αF z) / (1 + t * αF z) ^ 2| ≤ 4 * C₀ ^ 2 * M := by
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (aF z)),
        abs_of_pos (by linarith : 0 < (1 + t * αF z) ^ 2), div_le_iff₀ (by linarith)]
      calc aF z ^ 2 * |αF z| ≤ C₀ ^ 2 * M := by gcongr
        _ = 4 * (C₀ ^ 2 * M) * (1 / 4) := by ring
        _ ≤ 4 * (C₀ ^ 2 * M) * (1 + t * αF z) ^ 2 := by gcongr
        _ = 4 * C₀ ^ 2 * M * (1 + t * αF z) ^ 2 := by ring
    have ht2 : |(2 * ((1 + t * αF z) * bF z - t * βF z * aF z) * (αF z * bF z - βF z * aF z) *
        (1 + t * αF z) - ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z) /
        (1 + t * αF z) ^ 2| ≤ 64 * C₀ ^ 2 * M := by
      rw [abs_div, abs_of_pos (by linarith : 0 < (1 + t * αF z) ^ 2), div_le_iff₀ (by linarith)]
      have hnum_le : |2 * ((1 + t * αF z) * bF z - t * βF z * aF z) *
            (αF z * bF z - βF z * aF z) * (1 + t * αF z) -
            ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z| ≤ 16 * C₀ ^ 2 * M := by
        calc _ ≤ |2 * ((1 + t * αF z) * bF z - t * βF z * aF z) *
                  (αF z * bF z - βF z * aF z) * (1 + t * αF z)| +
                |((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z| := abs_sub _ _
          _ = 2 * |(1 + t * αF z) * bF z - t * βF z * aF z| * |αF z * bF z - βF z * aF z| *
                |1 + t * αF z| +
                ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * |αF z| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (sq_nonneg ((1 + t * αF z) * bF z - t * βF z * aF z))]
          _ ≤ 2 * (2 * C₀) * (2 * M * C₀) * (3 / 2) + (4 * C₀ ^ 2) * M := by gcongr
          _ = 16 * C₀ ^ 2 * M := by ring
      calc _ ≤ 16 * C₀ ^ 2 * M := hnum_le
        _ = 64 * (C₀ ^ 2 * M) * (1 / 4) := by ring
        _ ≤ 64 * (C₀ ^ 2 * M) * (1 + t * αF z) ^ 2 := by gcongr
        _ = 64 * C₀ ^ 2 * M * (1 + t * αF z) ^ 2 := by ring
    calc _ ≤ |-(aF z ^ 2 * αF z) / (1 + t * αF z) ^ 2| +
            |(2 * ((1 + t * αF z) * bF z - t * βF z * aF z) * (αF z * bF z - βF z * aF z) *
              (1 + t * αF z) - ((1 + t * αF z) * bF z - t * βF z * aF z) ^ 2 * αF z) /
              (1 + t * αF z) ^ 2| := abs_add_le _ _
      _ ≤ 4 * C₀ ^ 2 * M + 64 * C₀ ^ 2 * M := add_le_add ht1 ht2
      _ ≤ B_unif := by dsimp [B_unif]; linarith
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
  have hA_fin_vol : volume A < ⊤ :=
    lt_of_le_of_lt (measure_mono fun _ h ↦ h.1.1) (isCompact_closedBall (0 : ℂ) 2).measure_lt_top
  have hF_meas_all : ∀ t, |t| < δ → AEStronglyMeasurable (fun z ↦ F t z - F 0 z)
      (volume.restrict A) := by
    intro t ht
    have hcont : ContinuousOn (fun z ↦ F t z - F 0 z) A := by
      have ha : ContinuousOn aF A := continuousOn_const.mul <|
        (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
          isClosed_cracktipSet.isOpen_compl (by simp)).mono
          (fun _ h ↦ h.2 : A ⊆ cracktipSetᶜ)).clm_apply continuousOn_const)
      have hb : ContinuousOn bF A := continuousOn_const.mul <|
        (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
          isClosed_cracktipSet.isOpen_compl (by simp)).mono
          (fun _ h ↦ h.2 : A ⊆ cracktipSetᶜ)).clm_apply continuousOn_const)
      have hα : ContinuousOn αF A :=
        ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      have hβ : ContinuousOn βF A :=
        ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      have hden : ∀ z ∈ A, 1 + t * αF z ≠ 0 :=
        fun z _ ↦ (by linarith [hΦ_det_pos t ht z] : 0 < 1 + t * αF z).ne'
      have hFt_c : ContinuousOn (F t) A :=
        ((ha.pow 2).div (continuousOn_const.add (continuousOn_const.mul hα)) hden).add
          ((((continuousOn_const.add (continuousOn_const.mul hα)).mul hb).sub
            ((continuousOn_const.mul hβ).mul ha)).pow 2 |>.div
            (continuousOn_const.add (continuousOn_const.mul hα)) hden)
      have hF0_c : ContinuousOn (F 0) A := by
        have h0 : F 0 = fun z ↦ aF z ^ 2 + bF z ^ 2 := funext fun z ↦ by simp [F, ivF, aF, bF]
        rw [h0]
        exact (ha.pow 2).add (hb.pow 2)
      exact hFt_c.sub hF0_c
    exact hcont.aestronglyMeasurable hA_meas
  have hF'0_eq : ∀ z, F' 0 z = αF z * (bF z ^ 2 - aF z ^ 2) - 2 * βF z * aF z * bF z := fun z ↦ by
    dsimp only [F']; ring
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict A) := by
    have ha : ContinuousOn aF A := continuousOn_const.mul <|
      (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
        isClosed_cracktipSet.isOpen_compl (by simp)).mono
        (fun _ h ↦ h.2 : A ⊆ cracktipSetᶜ)).clm_apply continuousOn_const)
    have hb : ContinuousOn bF A := continuousOn_const.mul <|
      (((contDiffOn_cracktipFun.continuousOn_fderiv_of_isOpen
        isClosed_cracktipSet.isOpen_compl (by simp)).mono
        (fun _ h ↦ h.2 : A ⊆ cracktipSetᶜ)).clm_apply continuousOn_const)
    have hα : ContinuousOn αF A :=
      ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hβ : ContinuousOn βF A :=
      ((hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hcont : ContinuousOn (F' 0) A := by
      have heq : F' 0 = fun z ↦ αF z * (bF z ^ 2 - aF z ^ 2) - 2 * βF z * aF z * bF z :=
        funext hF'0_eq
      rw [heq]
      exact (hα.mul ((hb.pow 2).sub (ha.pow 2))).sub
        (((continuousOn_const.mul hβ).mul ha).mul hb)
    exact hcont.aestronglyMeasurable hA_meas
  have hD_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (-δ) δ) (x₀ := (0 : ℝ)) (μ := volume.restrict A)
    (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun t ht ↦
      hF_meas_all t (abs_lt.2 ht))
    (by simp)
    hF'0_meas
    (by filter_upwards [ae_restrict_mem hA_meas] with z hz t ht; exact hF'_bd z hz t ht)
    (integrableOn_const (hs := hA_fin_vol.ne))
    (by filter_upwards [ae_restrict_mem hA_meas] with z hz t ht; exact hF_hasDeriv z hz t ht)
  -- Since `t ↦ ∫_A (F t z - F 0 z) + t` has a local minimum at `0`, its derivative at `0` is `0`.
  have hderiv_zero : (∫ z in A, F' 0 z ∂volume) + 1 = 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (∫ z in A, (F t z - F 0 z) ∂volume) + t)
        ((∫ z in A, F' 0 z ∂volume) + 1) 0 := hD_deriv.2.add (hasDerivAt_id 0)
    have hloc : IsLocalMin (fun t : ℝ ↦ (∫ z in A, (F t z - F 0 z) ∂volume) + t) 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun t ht ↦ ?_
      have h0 : (∫ z in A, (F 0 z - F 0 z) ∂volume) + 0 = 0 := by simp
      dsimp only
      rw [h0]
      exact hE_ge t (abs_lt.2 ht)
    exact hloc.hasDerivAt_eq_zero hd
  have heq : (∫ z in A, F' 0 z ∂volume) =
      ∫ z in A, (αF z * (bF z ^ 2 - aF z ^ 2) - 2 * βF z * aF z * bF z) ∂volume :=
    setIntegral_congr_fun hA_meas fun z _ ↦ hF'0_eq z
  linarith

/-- **Proposition 2 (Inner-Variation Determination of the Cracktip Amplitude).** If `λ ∈ ℝ` and
`(λ u_*, K_*)` is an absolute global minimizer of the planar Mumford–Shah functional, then
`|λ| = 1`. -/
theorem abs_eq_one_of_isAbsoluteGlobalMinimizer_smul_cracktip
    {lam : ℝ} (hglob : IsAbsoluteGlobalMinimizer (fun z ↦ lam * cracktipFun z) cracktipSet) :
    |lam| = 1 := by
  have hη_cd1 : ContDiff ℝ 1 ivEta := ivEta_contDiff.of_le (by norm_num)
  have hA_meas : MeasurableSet ivAnnulus := ivAnnulus_measurableSet
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
    (hη_cd1.continuous_fderiv one_ne_zero).continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_fd_le : ∀ z : ℂ, ‖fderiv ℝ ivEta z‖ ≤ M := fun z ↦ by
    by_cases hz : ‖z‖ ≤ 3
    · exact (hM₀ z (by simpa [mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
    · rw [ivEta_fderiv_zero (by linarith), norm_zero]; exact hM_pos.le
  let ψ : ContDiffBump (0 : ℝ) := ivBump
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (ψ : ℝ → ℝ) := ψ.contDiff
  have hψ_one : ∀ r : ℝ, |r| ≤ 1 → ψ r = 1 := fun _ hr ↦ ivBump_one hr
  have hψ_zero : ∀ r : ℝ, 2 ≤ |r| → ψ r = 0 := fun _ hr ↦ ivBump_zero hr
  let η : ℂ → ℝ := ivEta
  let A : Set ℂ := ivAnnulus
  let aF : ℂ → ℝ := ivA lam
  let bF : ℂ → ℝ := ivB lam
  let αF : ℂ → ℝ := ivAlpha
  let βF : ℂ → ℝ := ivBeta
  let G0 : ℂ → ℝ := fun z ↦ αF z * (bF z ^ 2 - aF z ^ 2) - 2 * βF z * aF z * bF z
  have hderiv_zero : (∫ z in A, G0 z ∂volume) + 1 = 0 :=
    iv_deriv_zero hM_pos hη_fd_le fun _ ht ↦ iv_energy_ge hglob hM_pos hη_fd_le ht
  -- Evaluate `∫ z in A, G0 z ∂volume = -lam ^ 2` via polar coordinates.
  have hpolar_val : ∫ z in A, G0 z ∂volume = -(lam ^ 2) := by
    rw [← integral_indicator hA_meas, ← Complex.integral_comp_polarCoord_symm]
    change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
    have hη_polar : ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
        let z := Complex.polarCoord.symm (r, θ)
        αF z = deriv (ψ : ℝ → ℝ) r * Real.cos θ ∧
        βF z = deriv (ψ : ℝ → ℝ) r * Real.sin θ := by
      intro r hr θ z
      have hz0 : z ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr, norm_zero] at this
        linarith
      have hnorm_z : ‖z‖ = r := by rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      have hfd_n : HasFDerivAt (fun w : ℂ ↦ ‖w‖) ((‖z‖⁻¹ : ℝ) • innerSL ℝ z) z := by
        have hnsq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ z) z := by
          simpa using (hasFDerivAt_id z).norm_sq
        have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0))
        have hcomp := hsqrt.comp_hasFDerivAt z hnsq
        have heq_f : (Real.sqrt ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ :=
          funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
        rw [heq_f, Real.sqrt_sq (norm_nonneg z)] at hcomp
        convert hcomp using 1
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [norm_ne_zero_iff.2 hz0]
      have hfd_η : HasFDerivAt η ((deriv (ψ : ℝ → ℝ) r) • ((‖z‖⁻¹ : ℝ) • innerSL ℝ z)) z := by
        have hψd : HasDerivAt (ψ : ℝ → ℝ) (deriv (ψ : ℝ → ℝ) r) ‖z‖ := by
          rw [hnorm_z]; exact ((hψ_cd.differentiable (by simp)) r).hasDerivAt
        exact hψd.comp_hasFDerivAt z hfd_n
      have hfd := hfd_η.fderiv
      constructor
      · dsimp [αF, ivAlpha]; rw [hfd]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hnorm_z,
          complex_inner_basis, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero]
        have hzre : z.re = r * Real.cos θ := by
          simp [z, Complex.polarCoord_symm_apply, -Complex.ofReal_cos]
        rw [hzre]; field_simp [hr.ne']
      · dsimp [βF, ivBeta]; rw [hfd]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hnorm_z,
          complex_inner_basis, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add]
        have hzim : z.im = r * Real.sin θ := by
          simp [z, Complex.polarCoord_symm_apply, -Complex.ofReal_sin]
        rw [hzim]; field_simp [hr.ne']
    have hint_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • A.indicator G0 (Complex.polarCoord.symm p) =
          (Icc (1 : ℝ) 2).indicator
            (fun r ↦ lam ^ 2 / (2 * Real.pi) * deriv (ψ : ℝ → ℝ) r) p.1 := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      have hslit : Complex.polarCoord.symm (r, θ) ∈ cracktipSetᶜ := by
        have h1 : Complex.polarCoord.symm (r, θ) ∈ Complex.polarCoord.source :=
          Complex.polarCoord.map_target ⟨hr, hθ⟩
        rwa [Complex.polarCoord_source, ← cracktipSet_compl] at h1
      by_cases hr12 : r ∈ Icc (1 : ℝ) 2
      · have hmemA : Complex.polarCoord.symm (r, θ) ∈ A :=
          ⟨⟨by rw [mem_closedBall, dist_zero_right, hnorm]; exact hr12.2,
            by rw [mem_ball, dist_zero_right, hnorm, not_lt]; exact hr12.1⟩, hslit⟩
        rw [Set.indicator_of_mem hmemA, Set.indicator_of_mem hr12, smul_eq_mul]
        dsimp only [G0]
        obtain ⟨hα, hβ⟩ := hη_polar r hr θ
        obtain ⟨ha0, hb0⟩ := fderiv_cracktipFun_polar hr hθ
        have ha : aF (Complex.polarCoord.symm (r, θ)) =
            -(lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.sin (θ / 2)) := by
          dsimp [aF, ivA]; rw [ha0]; ring
        have hb : bF (Complex.polarCoord.symm (r, θ)) =
            lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.cos (θ / 2) := by
          dsimp [bF, ivB]; rw [hb0]; ring
        have hr_pow : (r ^ (-(1 / 2 : ℝ))) ^ 2 = r⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num; exact Real.rpow_neg_one r
        have hsq_rt : (Real.sqrt (2 / Real.pi)) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
        have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
          have := Real.cos_two_mul (θ / 2)
          have hsc := Real.sin_sq_add_cos_sq (θ / 2)
          have h2 : 2 * (θ / 2) = θ := by ring
          rw [h2] at this; linarith
        have hsin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
          have := Real.sin_two_mul (θ / 2)
          have h2 : 2 * (θ / 2) = θ := by ring
          rw [h2] at this; linarith
        have hba : bF (Complex.polarCoord.symm (r, θ)) ^ 2 -
            aF (Complex.polarCoord.symm (r, θ)) ^ 2 =
            lam ^ 2 / (2 * Real.pi * r) * Real.cos θ := by
          rw [ha, hb]
          calc (lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.cos (θ / 2)) ^ 2 -
                (-(lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) *
                  Real.sin (θ / 2))) ^ 2
              = lam ^ 2 * ((Real.sqrt (2 / Real.pi)) ^ 2 / 4) * (r ^ (-(1 / 2 : ℝ))) ^ 2 *
                  (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) := by ring
            _ = lam ^ 2 * ((2 / Real.pi) / 4) * r⁻¹ * Real.cos θ := by rw [hsq_rt, hr_pow, hcos]
            _ = lam ^ 2 / (2 * Real.pi * r) * Real.cos θ := by
                field_simp [Real.pi_pos.ne', hr.ne']; ring
        have hab2 : -(2 * aF (Complex.polarCoord.symm (r, θ)) *
            bF (Complex.polarCoord.symm (r, θ))) =
            lam ^ 2 / (2 * Real.pi * r) * Real.sin θ := by
          rw [ha, hb]
          calc -(2 * (-(lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) *
                  Real.sin (θ / 2))) *
                (lam * (Real.sqrt (2 / Real.pi) / 2) * r ^ (-(1 / 2 : ℝ)) * Real.cos (θ / 2)))
              = lam ^ 2 * ((Real.sqrt (2 / Real.pi)) ^ 2 / 4) * (r ^ (-(1 / 2 : ℝ))) ^ 2 *
                  (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by ring
            _ = lam ^ 2 * ((2 / Real.pi) / 4) * r⁻¹ * Real.sin θ := by rw [hsq_rt, hr_pow, hsin]
            _ = lam ^ 2 / (2 * Real.pi * r) * Real.sin θ := by
                field_simp [Real.pi_pos.ne', hr.ne']; ring
        rw [hα, hβ]
        have hcomb : deriv (ψ : ℝ → ℝ) r * Real.cos θ *
              (bF (Complex.polarCoord.symm (r, θ)) ^ 2 - aF (Complex.polarCoord.symm (r, θ)) ^ 2) -
            2 * (deriv (ψ : ℝ → ℝ) r * Real.sin θ) *
              aF (Complex.polarCoord.symm (r, θ)) * bF (Complex.polarCoord.symm (r, θ)) =
            deriv (ψ : ℝ → ℝ) r * (lam ^ 2 / (2 * Real.pi * r)) *
              (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          have hrew : - (2 * (deriv (ψ : ℝ → ℝ) r * Real.sin θ) *
              aF (Complex.polarCoord.symm (r, θ)) * bF (Complex.polarCoord.symm (r, θ))) =
              deriv (ψ : ℝ → ℝ) r * Real.sin θ *
                (-(2 * aF (Complex.polarCoord.symm (r, θ)) *
                  bF (Complex.polarCoord.symm (r, θ)))) :=
            by ring
          rw [sub_eq_add_neg, hrew, hba, hab2]; ring
        rw [hcomb, Real.cos_sq_add_sin_sq, mul_one]
        field_simp [Real.pi_pos.ne', hr.ne']
      · have hnotA : Complex.polarCoord.symm (r, θ) ∉ A := fun hm ↦
          hr12 ⟨by have h := hm.1.2; rw [mem_ball, dist_zero_right, hnorm, not_lt] at h; exact h,
            by have h := hm.1.1; rw [mem_closedBall, dist_zero_right, hnorm] at h; exact h⟩
        rw [Set.indicator_of_notMem hnotA, Set.indicator_of_notMem hr12, smul_zero]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hint_eq,
      Measure.volume_eq_prod]
    have hmul1 : (fun x : ℝ × ℝ ↦ (Icc (1 : ℝ) 2).indicator
          (fun r ↦ lam ^ 2 / (2 * Real.pi) * deriv (ψ : ℝ → ℝ) r) x.1) =
        fun x ↦ (Icc (1 : ℝ) 2).indicator
          (fun r ↦ lam ^ 2 / (2 * Real.pi) * deriv (ψ : ℝ → ℝ) r) x.1 * (1 : ℝ) :=
      funext fun _ ↦ (mul_one _).symm
    rw [hmul1,
      setIntegral_prod_mul
        (f := (Icc (1 : ℝ) 2).indicator (fun r ↦ lam ^ 2 / (2 * Real.pi) * deriv (ψ : ℝ → ℝ) r))
        (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_const,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    have hsub12 : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le zero_lt_one hr.1
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub12,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hftc : ∫ r in (1 : ℝ)..2, lam ^ 2 / (2 * Real.pi) * deriv (ψ : ℝ → ℝ) r =
        lam ^ 2 / (2 * Real.pi) * (ψ 2 - ψ 1) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub
          (fun r _ ↦ hψ_cd.differentiable (by simp) r)
          ((hψ_cd.continuous_deriv (by simp)).intervalIntegrable 1 2)]
    rw [hftc, hψ_zero 2 (by norm_num), hψ_one 1 (by norm_num)]
    simp only [smul_eq_mul, sub_neg_eq_add]
    field_simp [Real.pi_pos.ne']
    ring
  have hsq1 : lam ^ 2 = 1 := by linarith
  have habs := sq_eq_one_iff.1 hsq1
  rcases habs with rfl | rfl <;> simp

/-! ### Step 3: Main assembly for `exists_isMSBlowUp_cracktip_of_isC1LooseEnd` -/

private noncomputable def unitMulIsom {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ζ * z
  invFun w := ζ⁻¹ * w
  left_inv z := by
    have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    simp [← mul_assoc, inv_mul_cancel₀ hζ0]
  right_inv w := by
    have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    simp [← mul_assoc, mul_inv_cancel₀ hζ0]
  map_add' a b := mul_add ζ a b
  map_smul' r z := by simp [Complex.real_smul, mul_left_comm]
  norm_map' z := by simp [hζ]

/-- **Proof of Loose-End Blow-Up Compactness and Half-Line Cracktip Rigidity.** This theorem
provides the complete standard-Lean-axioms proof of
`MeasureTheory.exists_isMSBlowUp_cracktip_of_isC1LooseEnd`. -/
theorem exists_isMSBlowUp_cracktip_of_isC1LooseEnd_proof
    {c : ℂ} {r : ℝ} (hr : 0 < r) {g u : ℂ → ℝ} {K : Set ℂ} (_hg : ContDiff ℝ ⊤ g)
    (hmin : IsNormalizedMSDirichletMinimizer (ball c r) g u K)
    {p : ℂ} (hp : p ∈ K ∩ ball c r) (hloose : IsC1LooseEnd K p) :
    ∃ (uLim : ℂ → ℝ) (KLim : Set ℂ),
      IsMSBlowUp u K p uLim KLim ∧ IsGeneralizedGlobalMinimizer uLim KLim ∧
      IsMSPairSymmEquiv uLim KLim cracktipFun cracktipSet := by
  have _ := hr
  obtain ⟨hpK, r₀, hr₀, γ, hγ_cd, hγ_inj, hγ_dne, hγ0, hγ1, hγ_subK, hK_subγ⟩ :=
    isC1LooseEnd_def.1 hloose
  have hd0_ne : deriv γ 0 ≠ 0 := hγ_dne 0 ⟨le_rfl, zero_le_one⟩
  have hd0_norm_pos : 0 < ‖deriv γ 0‖ := norm_pos_iff.2 hd0_ne
  set ζ : ℂ := -(((‖deriv γ 0‖⁻¹ : ℝ) : ℂ) * deriv γ 0)
  have hζ : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hd0_norm_pos),
      inv_mul_cancel₀ hd0_norm_pos.ne']
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have hζinv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  -- Affine isometry `T z = p + ζ * z` normalizing the loose end to `0`.
  let T : ℂ ≃ᵃⁱ[ℝ] ℂ :=
    (unitMulIsom hζ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p)
  have hT_apply : ∀ z : ℂ, T z = p + ζ * z := fun z ↦ by
    simp [T, unitMulIsom, vadd_eq_add, add_comm]
  have hTsymm_apply : ∀ w : ℂ, T.symm w = ζ⁻¹ * (w - p) := fun w ↦ by
    apply T.injective
    rw [T.apply_symm_apply, hT_apply, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul, add_sub_cancel]
  let B' : Set ℂ := T ⁻¹' ball c r
  let K' : Set ℂ := T ⁻¹' K
  let u' : ℂ → ℝ := u ∘ T
  let g' : ℂ → ℝ := g ∘ T
  have hB'o : IsOpen B' := isOpen_ball.preimage T.continuous
  have h0B' : (0 : ℂ) ∈ B' := by
    change T 0 ∈ ball c r; rw [hT_apply, mul_zero, add_zero]; exact hp.2
  have hmin' : IsMSDirichletMinimizer B' g' u' K' :=
    isMSDirichletMinimizer_comp_affineIsometryEquiv T hmin.isMSDirichletMinimizer
  -- Verify `IsNormalizedC1LooseEndAtZero K'`.
  have hloose' : IsNormalizedC1LooseEndAtZero K' := by
    refine ⟨hmin'.isMSDirichletAdmissible.isClosed, by change T 0 ∈ K; simp [hT_apply, hpK],
      r₀, hr₀, T.symm ∘ γ, ?_, T.symm.injective.injOn.comp hγ_inj (mapsTo_image _ _), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · have hcd : ContDiff ℝ 1 (T.symm : ℂ → ℂ) := by
        have heq : (T.symm : ℂ → ℂ) = fun w ↦ ζ⁻¹ * (w - p) := funext hTsymm_apply
        rw [heq]; fun_prop
      exact hcd.comp_contDiffOn hγ_cd
    · intro t ht
      have hγd : DifferentiableAt ℝ γ t := by
        by_contra hnd; exact hγ_dne t ht (deriv_zero_of_not_differentiableAt hnd)
      have hd : HasDerivAt (T.symm ∘ γ) (ζ⁻¹ * deriv γ t) t := by
        have h1 : (T.symm ∘ γ) = fun s ↦ ζ⁻¹ * (γ s - p) := funext fun s ↦ hTsymm_apply (γ s)
        rw [h1]
        exact ((hγd.hasDerivAt.sub_const p).const_mul ζ⁻¹)
      rw [hd.deriv]; exact mul_ne_zero (inv_ne_zero hζ0) (hγ_dne t ht)
    · simp [hTsymm_apply, hγ0]
    · have hγd : DifferentiableAt ℝ γ 0 := by
        by_contra hnd; exact hd0_ne (deriv_zero_of_not_differentiableAt hnd)
      have hd : HasDerivAt (T.symm ∘ γ) (ζ⁻¹ * deriv γ 0) 0 := by
        have h1 : (T.symm ∘ γ) = fun s ↦ ζ⁻¹ * (γ s - p) := funext fun s ↦ hTsymm_apply (γ s)
        rw [h1]; exact ((hγd.hasDerivAt.sub_const p).const_mul ζ⁻¹)
      have hval : ζ⁻¹ * deriv γ 0 = -((‖deriv γ 0‖ : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hζ0
        rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
        dsimp [ζ]; rw [neg_mul, mul_neg, neg_neg, mul_comm _ (deriv γ 0), mul_assoc,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hd0_norm_pos.ne', Complex.ofReal_one, mul_one]
      rw [hd.deriv, hval]; simp [hd0_norm_pos]
    · have hγd : DifferentiableAt ℝ γ 0 := by
        by_contra hnd; exact hd0_ne (deriv_zero_of_not_differentiableAt hnd)
      have hd : HasDerivAt (T.symm ∘ γ) (ζ⁻¹ * deriv γ 0) 0 := by
        have h1 : (T.symm ∘ γ) = fun s ↦ ζ⁻¹ * (γ s - p) := funext fun s ↦ hTsymm_apply (γ s)
        rw [h1]; exact ((hγd.hasDerivAt.sub_const p).const_mul ζ⁻¹)
      have hval : ζ⁻¹ * deriv γ 0 = -((‖deriv γ 0‖ : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hζ0
        rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
        dsimp [ζ]; rw [neg_mul, mul_neg, neg_neg, mul_comm _ (deriv γ 0), mul_assoc,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hd0_norm_pos.ne', Complex.ofReal_one, mul_one]
      rw [hd.deriv, hval]; simp
    · intro hmem; apply hγ1
      have hdist : dist (T.symm (γ 1)) (T.symm p) = dist (γ 1) p := T.symm.dist_map (γ 1) p
      have h0 : T.symm p = 0 := by simp [hTsymm_apply]
      rw [mem_ball] at hmem ⊢; rwa [← hdist, h0]
    · rintro _ ⟨t, ht, rfl⟩
      change T (T.symm (γ t)) ∈ K; rw [T.apply_symm_apply]; exact hγ_subK ⟨t, ht, rfl⟩
    · rintro z ⟨hzK, hzb⟩
      have hzb' : T z ∈ ball p r₀ := by
        have hdist : dist (T z) (T 0) = dist z 0 := T.dist_map z 0
        have h0 : T 0 = p := by simp [hT_apply]
        rw [mem_ball] at hzb ⊢; rwa [← h0, hdist]
      obtain ⟨t, ht, hγt⟩ := hK_subγ ⟨hzK, hzb'⟩
      exact ⟨t, ht, by simp [hγt]⟩
  -- Extract harmonic blow-up limit `(uLim', cracktipSet)` of `(u', K')` at `0`.
  obtain ⟨h', hh'_harm, hu'_ae⟩ := exists_harmonicOnNhd_ae_eq_of_isMSDirichletMinimizer hB'o hmin'
  obtain ⟨rn, cn, uLim', hrn_pos, hrn_lim, huLim'_harm, hKur', hconv', hblow', hen'⟩ :=
    exists_looseEnd_harmonic_blowUp hB'o h0B' hmin' hh'_harm hu'_ae hloose'
  have hglob' : IsAbsoluteGlobalMinimizer uLim' cracktipSet :=
    isAbsoluteGlobalMinimizer_of_looseEnd_blowUp hB'o h0B' hmin' hh'_harm hu'_ae hloose'
      hrn_pos hrn_lim huLim'_harm hconv' hen'
  -- Classify `uLim' = lam * cracktipFun + c₀` with `|lam| = 1`.
  obtain ⟨b, c₀, huLim'_eq⟩ :=
    exists_linear_cracktip_profile_of_absoluteGlobalMinimizer huLim'_harm hglob' hen'
  set lam : ℝ := b / Real.sqrt (2 / Real.pi)
  have hrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have huLim'_cr : ∀ z ∈ cracktipSetᶜ, uLim' z = lam * cracktipFun z + c₀ := fun z hz ↦ by
    rw [huLim'_eq z hz, cracktipFun_apply]
    dsimp [lam]; field_simp [hrt_pos.ne']
  have hglob_lam : IsAbsoluteGlobalMinimizer (fun z ↦ lam * cracktipFun z) cracktipSet := by
    have h1 := (hglob'.isGeneralizedGlobalMinimizer.add_const (-c₀)).congr_ae
      (v := fun z ↦ lam * cracktipFun z) ?_
    · exact h1.isAbsoluteGlobalMinimizer_of_isPreconnected_compl isPreconnected_cracktipSet_compl
    · filter_upwards [ae_restrict_mem isClosed_cracktipSet.isOpen_compl.measurableSet] with z hz
      rw [huLim'_cr z hz]; ring
  have hlam : |lam| = 1 := abs_eq_one_of_isAbsoluteGlobalMinimizer_smul_cracktip hglob_lam
  -- Rotate `(uLim', cracktipSet)` back by `ζ⁻¹`.
  let uLim : ℂ → ℝ := fun z ↦ uLim' (ζ⁻¹ * z)
  let KLim : Set ℂ := {z : ℂ | ζ⁻¹ * z ∈ cracktipSet}
  refine ⟨uLim, KLim, ?_, ?_, ?_⟩
  · -- `IsMSBlowUp u K p uLim KLim`.
    obtain ⟨r_b, hr_b, hr_b0, hKur_b, hconv_b⟩ := isMSBlowUp_iff.1 hblow'
    let Rinv : ℂ ≃ₗᵢ[ℝ] ℂ := unitMulIsom hζinv
    have hRinv : ∀ z : ℂ, Rinv z = ζ⁻¹ * z := fun _ ↦ rfl
    have hres_set : ∀ n, msRescaleSet p (r_b n) K = Rinv ⁻¹' msRescaleSet 0 (r_b n) K' := fun n ↦ by
      ext z
      simp only [mem_msRescaleSet, mem_preimage, hRinv, K', hT_apply, zero_add]
      have harg : p + (r_b n : ℂ) * z = p + ζ * ((r_b n : ℂ) * (ζ⁻¹ * z)) := by
        rw [mul_left_comm ζ, ← mul_assoc ζ, mul_inv_cancel₀ hζ0, one_mul]
      rw [harg]
    have hres_fun : ∀ n z, msRescaleFun p (r_b n) u z = msRescaleFun 0 (r_b n) u' (Rinv z) :=
      fun n z ↦ by
        simp only [msRescaleFun_apply, u', Function.comp_apply, hT_apply, hRinv, zero_add]
        have harg : p + (r_b n : ℂ) * z = p + ζ * ((r_b n : ℂ) * (ζ⁻¹ * z)) := by
          rw [mul_left_comm ζ, ← mul_assoc ζ, mul_inv_cancel₀ hζ0, one_mul]
        rw [harg]
    have hKur : KuratowskiLim (fun n ↦ msRescaleSet p (r_b n) K) KLim := by
      rw [kuratowskiLim_iff_exists_tendsto] at hKur_b ⊢
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨y, hy_mem, hy_lim⟩ := hKur_b.1 (Rinv x) hx
        refine ⟨fun n ↦ Rinv.symm (y n), hy_mem.mono fun n hn ↦ ?_, ?_⟩
        · rw [hres_set n]; simpa using hn
        · have h := (Rinv.symm.continuous.tendsto (Rinv x)).comp hy_lim
          rw [Rinv.symm_apply_apply] at h
          exact h
      · obtain ⟨φ, hφ_mono, y, hy_mem, hy_lim⟩ := hx
        have hy' : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y' : ℕ → ℂ,
            (∀ n, y' n ∈ msRescaleSet 0 (r_b (φ n)) K') ∧ Tendsto y' atTop (𝓝 (Rinv x)) :=
          ⟨φ, hφ_mono, fun n ↦ Rinv (y n), fun n ↦ by
            have := hy_mem n; rwa [hres_set (φ n)] at this, (Rinv.continuous.tendsto x).comp hy_lim⟩
        exact hKur_b.2 (Rinv x) hy'
    refine isMSBlowUp_iff.2 ⟨r_b, hr_b, hr_b0, hKur, fun U hUo hUc hUK ↦ ?_⟩
    have hRU_o : IsOpen (Rinv '' U) := Rinv.toHomeomorph.isOpenMap U hUo
    have hRU_c : IsConnected (Rinv '' U) := hUc.image Rinv Rinv.continuous.continuousOn
    have hRU_sub : Rinv '' U ⊆ cracktipSetᶜ := by
      rintro _ ⟨z, hz, rfl⟩; exact hUK hz
    obtain ⟨c_U, hc_U⟩ := hconv_b (Rinv '' U) hRU_o hRU_c hRU_sub
    refine ⟨c_U, fun C hCc hCU ↦ ?_⟩
    obtain ⟨hev_C, hlim_C⟩ := hc_U (Rinv '' C) (hCc.image Rinv.continuous) (image_mono hCU)
    refine ⟨hev_C.mono fun n hn z hz ↦ ?_, ?_⟩
    · rw [hres_set n]; exact hn ⟨z, hz, rfl⟩
    · have hnorm_eq' : ∀ n,
          eLpNorm (fun z ↦ msRescaleFun p (r_b n) u z + c_U n - uLim z) 2 (volume.restrict C) =
          eLpNorm (fun w ↦ msRescaleFun 0 (r_b n) u' w + c_U n - uLim' w) 2
            (volume.restrict (Rinv '' C)) := fun n ↦ by
        let g_n : ℂ → ℝ := fun w ↦ msRescaleFun 0 (r_b n) u' w + c_U n - uLim' w
        have hcomp_eq : (fun z ↦ msRescaleFun p (r_b n) u z + c_U n - uLim z) = g_n ∘ Rinv :=
          funext fun z ↦ by
            simp only [Function.comp_apply, g_n, uLim]
            rw [hres_fun n z, hRinv]
        rw [hcomp_eq]
        have hpre : Rinv ⁻¹' (Rinv '' C) = C := Rinv.injective.preimage_image C
        have hmp := Rinv.measurePreserving.restrict_preimage_emb
          Rinv.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Rinv '' C)
        rw [hpre] at hmp
        by_cases hg : AEStronglyMeasurable g_n (volume.restrict (Rinv '' C))
        · exact eLpNorm_comp_measurePreserving hg hmp
        · have hng : ¬ AEStronglyMeasurable (g_n ∘ Rinv) (volume.restrict C) := by
            intro h
            have hpre' : Rinv.symm ⁻¹' C = Rinv '' C := by
              ext w
              constructor
              · intro hw; exact ⟨Rinv.symm w, hw, Rinv.apply_symm_apply w⟩
              · rintro ⟨x, hx, rfl⟩; simpa using hx
            have hmp' := Rinv.symm.measurePreserving.restrict_preimage_emb
              Rinv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding C
            rw [hpre'] at hmp'
            have h2 := h.comp_quasiMeasurePreserving hmp'.quasiMeasurePreserving
            have heq : (g_n ∘ Rinv) ∘ Rinv.symm = g_n := funext fun w ↦ by simp
            rw [heq] at h2
            exact hg h2
          rw [eLpNorm_of_not_aestronglyMeasurable hng, eLpNorm_of_not_aestronglyMeasurable hg]
      simpa only [hnorm_eq'] using hlim_C
  · -- `IsGeneralizedGlobalMinimizer uLim KLim`.
    exact hglob'.isGeneralizedGlobalMinimizer.comp_unitMul hζinv
  · -- `IsMSPairSymmEquiv uLim KLim cracktipFun cracktipSet`.
    have hlamsq : lam * lam = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hlam with h | h <;> rw [h] <;> ring
    refine isMSPairSymmEquiv_iff.2 ⟨ζ, -(lam * c₀), lam, hζ, hlam, ?_, ?_⟩
    · ext z
      simp only [KLim, mem_ofPred_eq, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
    · filter_upwards [ae_restrict_mem isClosed_cracktipSet.isOpen_compl.measurableSet] with z hz
      simp only [uLim, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
      rw [huLim'_cr z hz]
      calc cracktipFun z = (lam * lam) * cracktipFun z := by rw [hlamsq, one_mul]
        _ = lam * (lam * cracktipFun z + c₀) + -(lam * c₀) := by ring

end PaperLib.MumfordShah
