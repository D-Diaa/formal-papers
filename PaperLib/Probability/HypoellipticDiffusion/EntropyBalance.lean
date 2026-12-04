/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin

import PaperLib.Probability.HypoellipticDiffusion.RadialCutoff

/-!
# Stationary Entropy-Production Balance and Fisher Integrability

This module proves that any generator-stationary probability measure $\mu_{\mathrm{ss}}$ of a
linear-bulk boundary-driven Langevin diffusion with positive bulk noise $\gamma > 0$,
polynomial-growth moments, and a smooth strictly positive Lebesgue density $\rho$ satisfies the
full stationary NESS specification `IsStationaryLangevinNESS B μ_ss f_ss` with relative density
$f_{\mathrm{ss}} = \rho / g_{T_+}$.

## Proof outline

1. Regularize the logarithm by $\phi_\varepsilon(t) = \log\frac{t+\varepsilon}{1+\varepsilon t}$
   with bounded antiderivatives $H_\varepsilon' = w_\varepsilon = t\,\phi_\varepsilon'$ and
   $\Phi_\varepsilon' = \phi_\varepsilon$.
2. Test $L_0^{(0)}(\chi_R (\phi_\varepsilon \circ f_{\mathrm{ss}}))$ against $\mu_{\mathrm{ss}}$,
   using Gaussian Stein integration by parts under $\nu_{T_+}$ and $\nu_{T_-}$ together with
   radial-cutoff annihilation under the skew-symmetric bulk vector fields $A_0, X_k$.
3. Pass first to $R \to \infty$ (at fixed $\varepsilon \in (0, 1)$) and then to
   $\varepsilon \to 0^+$ via Fatou's lemma and dominated convergence to obtain finiteness of all
   boundary and bulk Fisher informations together with the exact stationary entropy-production
   identity.

## Main declarations

* `ProbabilityTheory.BoundaryLangevinDiffusion.isStationaryLangevinNESS_of_smooth_pos_density`:
  upgrades a smooth strictly positive stationary density with polynomial moments and $\gamma > 0$
  to a full `IsStationaryLangevinNESS`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section RegularizedLog

private noncomputable def phiReg (ε t : ℝ) : ℝ :=
  Real.log ((t + ε) / (1 + ε * t))

private noncomputable def wReg (ε t : ℝ) : ℝ :=
  t * (1 - ε ^ 2) / ((t + ε) * (1 + ε * t))

private noncomputable def HReg (ε t : ℝ) : ℝ :=
  (1 / ε) * Real.log (1 + ε * t) - ε * Real.log (1 + t / ε)

private noncomputable def PhiReg (ε t : ℝ) : ℝ :=
  (t + ε) * Real.log (t + ε) - ε * Real.log ε -
    (1 / ε) * (1 + ε * t) * Real.log (1 + ε * t)

private lemma abs_phiReg_le {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    |phiReg ε t| ≤ -Real.log ε := by
  have hden : 0 < 1 + ε * t := by nlinarith
  have hnum : 0 < t + ε := by linarith
  have hlo : ε ≤ (t + ε) / (1 + ε * t) := by
    rw [le_div_iff₀ hden]
    linarith [mul_nonneg (show 0 ≤ 1 - ε ^ 2 by nlinarith) ht]
  have hhi : (t + ε) / (1 + ε * t) ≤ ε⁻¹ := by
    rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hε0]; nlinarith
  have h1 : Real.log ε ≤ phiReg ε t := Real.log_le_log hε0 hlo
  have h2 : phiReg ε t ≤ -Real.log ε := by
    rw [← Real.log_inv]
    exact Real.log_le_log (div_pos hnum hden) hhi
  exact abs_le.mpr ⟨by linarith, h2⟩

private lemma wReg_pos {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) :
    0 < wReg ε t := by
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  have h2 : 0 < (t + ε) * (1 + ε * t) := mul_pos (by linarith) (by nlinarith)
  exact div_pos (mul_pos ht h1) h2

private lemma wReg_nonneg {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    0 ≤ wReg ε t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [wReg]
  · exact (wReg_pos hε0 hε1 hpos).le

private lemma wReg_le_one {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    wReg ε t ≤ 1 := by
  have h2 : 0 < (t + ε) * (1 + ε * t) := mul_pos (by linarith) (by nlinarith)
  rw [wReg, div_le_one h2]
  have h3 : 0 ≤ ε * t ^ 2 := by positivity
  have h4 : 0 ≤ ε ^ 2 * t := by positivity
  nlinarith [sq_nonneg ε]

private lemma hasDerivAt_phiReg {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    HasDerivAt (phiReg ε) (wReg ε t / t) t := by
  have h1 : 0 < t + ε := by linarith
  have h2 : 0 < 1 + ε * t := by nlinarith
  have hq : HasDerivAt (fun s ↦ (s + ε) / (1 + ε * s))
      ((1 - ε ^ 2) / (1 + ε * t) ^ 2) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ s + ε) 1 t := (hasDerivAt_id t).add_const ε
    have hb : HasDerivAt (fun s : ℝ ↦ 1 + ε * s) ε t := by
      simpa using ((hasDerivAt_id t).const_mul ε).const_add (1 : ℝ)
    exact (ha.fun_div hb h2.ne').congr_deriv (by field_simp [h2.ne']; ring)
  have hlog := hq.log (div_pos h1 h2).ne'
  refine hlog.congr_deriv ?_
  dsimp only [wReg]
  field_simp [h1.ne', h2.ne', ht.ne']

private lemma hasDerivAt_HReg {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (HReg ε) (wReg ε t) t := by
  have h1 : 0 < 1 + ε * t := by nlinarith
  have h2 : 0 < 1 + t / ε := by positivity
  have h3 : 0 < t + ε := by linarith
  have ha : HasDerivAt (fun s : ℝ ↦ 1 + ε * s) ε t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_add (1 : ℝ)
  have hb : HasDerivAt (fun s : ℝ ↦ 1 + s / ε) (1 / ε) t := by
    simpa using ((hasDerivAt_id t).div_const ε).const_add (1 : ℝ)
  have hA := (ha.log h1.ne').const_mul (1 / ε)
  have hB := (hb.log h2.ne').const_mul ε
  refine (hA.fun_sub hB).congr_deriv ?_
  dsimp only [wReg]
  have h2eq : 1 + t / ε = (t + ε) / ε := by field_simp [hε0.ne']; ring
  rw [h2eq]
  field_simp [hε0.ne', h1.ne', h3.ne']
  ring

private lemma hasDerivAt_PhiReg {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (PhiReg ε) (phiReg ε t) t := by
  have h1 : 0 < t + ε := by linarith
  have h2 : 0 < 1 + ε * t := by nlinarith
  have ha : HasDerivAt (fun s : ℝ ↦ s + ε) 1 t := (hasDerivAt_id t).add_const ε
  have hA : HasDerivAt (fun s : ℝ ↦ (s + ε) * Real.log (s + ε))
      (Real.log (t + ε) + 1) t :=
    (ha.fun_mul (ha.log h1.ne')).congr_deriv (by field_simp [h1.ne'])
  have hb : HasDerivAt (fun s : ℝ ↦ 1 + ε * s) ε t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_add (1 : ℝ)
  have hB : HasDerivAt (fun s : ℝ ↦ (1 / ε) * (1 + ε * s) * Real.log (1 + ε * s))
      (Real.log (1 + ε * t) + 1) t :=
    ((hb.const_mul (1 / ε)).fun_mul (hb.log h2.ne')).congr_deriv (by field_simp [hε0.ne', h2.ne'])
  refine ((hA.sub_const (ε * Real.log ε)).fun_sub hB).congr_deriv ?_
  rw [phiReg, Real.log_div h1.ne' h2.ne']; ring

private lemma HReg_bounds {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    0 ≤ HReg ε t ∧ HReg ε t ≤ t := by
  have h0 : HReg ε 0 = 0 := by simp [HReg]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [h0]
  · have hdiff : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (HReg ε) (wReg ε s) s :=
      fun s hs ↦ hasDerivAt_HReg hε0 hs.1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (HReg ε) (wReg ε) hpos
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le⟩)
    rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hmv
    have hlo := wReg_nonneg hε0 hε1 hc.1.le
    have hhi := wReg_le_one hε0 hε1 hc.1.le
    exact ⟨by rw [← hmv]; exact mul_nonneg hlo hpos.le, by rw [← hmv]; nlinarith⟩

private lemma abs_PhiReg_le {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    |PhiReg ε t| ≤ (-Real.log ε) * t := by
  have h0 : PhiReg ε 0 = 0 := by simp [PhiReg]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [h0]
  · have hdiff : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (PhiReg ε) (phiReg ε s) s :=
      fun s hs ↦ hasDerivAt_PhiReg hε0 hs.1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (PhiReg ε) (phiReg ε) hpos
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le⟩)
    rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hmv
    rw [← hmv, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (abs_phiReg_le hε0 hε1 hc.1.le) hpos.le

private lemma contDiff_phiReg_comp {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x) {ε : ℝ} (hε0 : 0 < ε) :
    ContDiff ℝ ∞ (fun x ↦ phiReg ε (f x)) := by
  have hnum : ContDiff ℝ ∞ (fun x ↦ f x + ε) := hf.add contDiff_const
  have hden : ContDiff ℝ ∞ (fun x ↦ 1 + ε * f x) :=
    contDiff_const.add (contDiff_const.mul hf)
  refine (hnum.div hden fun x ↦ by linarith [mul_pos hε0 (hf_pos x)]).log fun x ↦ ?_
  exact (div_pos (by linarith [hf_pos x]) (by linarith [mul_pos hε0 (hf_pos x)])).ne'

private lemma contDiff_HReg_comp {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x) {ε : ℝ} (hε0 : 0 < ε) :
    ContDiff ℝ ∞ (fun x ↦ HReg ε (f x)) := by
  have h1 : ContDiff ℝ ∞ (fun x ↦ Real.log (1 + ε * f x)) :=
    (contDiff_const.add (contDiff_const.mul hf)).log fun x ↦ by linarith [mul_pos hε0 (hf_pos x)]
  have h2 : ContDiff ℝ ∞ (fun x ↦ Real.log (1 + f x / ε)) :=
    (contDiff_const.add (hf.div_const ε)).log fun x ↦ by linarith [div_pos (hf_pos x) hε0]
  exact (contDiff_const.mul h1).sub (contDiff_const.mul h2)

private lemma contDiff_PhiReg_comp {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x) {ε : ℝ} (hε0 : 0 < ε) :
    ContDiff ℝ ∞ (fun x ↦ PhiReg ε (f x)) := by
  have h1 : ContDiff ℝ ∞ (fun x ↦ f x + ε) := hf.add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x ↦ 1 + ε * f x) :=
    contDiff_const.add (contDiff_const.mul hf)
  have hA := h1.mul (h1.log fun x ↦ by linarith [hf_pos x])
  have hB := ((contDiff_const (c := 1 / ε)).mul h2).mul
    (h2.log fun x ↦ by linarith [mul_pos hε0 (hf_pos x)])
  exact (hA.sub contDiff_const).sub hB

private lemma continuous_wReg_comp {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) {ε : ℝ} (hε0 : 0 < ε) :
    Continuous (fun x ↦ wReg ε (f x)) := by
  unfold wReg
  exact ((hf.mul continuous_const).div
    ((hf.add continuous_const).mul (continuous_const.add (continuous_const.mul hf)))
    fun x ↦ (mul_pos (by linarith [hf_pos x]) (by nlinarith [hf_pos x])).ne')

private lemma tendsto_wReg {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ wReg ((n + 2 : ℝ)⁻¹) t) atTop (𝓝 1) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnum : Tendsto (fun n : ℕ ↦ t * (1 - ((n + 2 : ℝ)⁻¹) ^ 2))
      atTop (𝓝 (t * (1 - 0 ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hε.pow 2))
  have hden : Tendsto (fun n : ℕ ↦ (t + (n + 2 : ℝ)⁻¹) * (1 + (n + 2 : ℝ)⁻¹ * t))
      atTop (𝓝 ((t + 0) * (1 + 0 * t))) :=
    (tendsto_const_nhds.add hε).mul (tendsto_const_nhds.add (hε.mul tendsto_const_nhds))
  have hdiv : Tendsto (fun n : ℕ ↦ wReg ((n + 2 : ℝ)⁻¹) t) atTop
      (𝓝 ((t * (1 - 0 ^ 2)) / ((t + 0) * (1 + 0 * t)))) :=
    (hnum.div hden (by simp [ht.ne'])).congr fun _ ↦ rfl
  simpa [ht.ne'] using hdiv

private lemma tendsto_HReg {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ HReg ((n + 2 : ℝ)⁻¹) t) atTop (𝓝 t) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hA : Tendsto (fun n : ℕ ↦ (1 / ((n + 2 : ℝ)⁻¹)) *
      Real.log (1 + (n + 2 : ℝ)⁻¹ * t)) atTop (𝓝 t) := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u * t)) t 0 := by
      have hl : HasDerivAt (fun u : ℝ ↦ 1 + u * t) t 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add (1 : ℝ)
      simpa using hl.log (by norm_num : (1 : ℝ) + 0 * t ≠ 0)
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp hε).congr fun n ↦ ?_
    simp [slope, vsub_eq_sub, smul_eq_mul]
  have hB : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹) * Real.log (1 + t / ((n + 2 : ℝ)⁻¹)))
      atTop (𝓝 0) := by
    have hhi : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (1 + t) / Real.sqrt (n + 2 : ℝ))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 2 : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 2 * Real.sqrt (1 + t))).mul (tendsto_inv_atTop_zero.comp hsq)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hhi
    · have hpos : (0 : ℝ) < n + 2 := by positivity
      exact mul_nonneg (inv_nonneg.mpr hpos.le)
        (Real.log_nonneg (by linarith [div_nonneg ht.le (inv_nonneg.mpr hpos.le)]))
    · have hpos : (0 : ℝ) < n + 2 := by positivity
      have hspos : 0 < Real.sqrt (1 + t * (n + 2 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hlog : Real.log (1 + t * (n + 2 : ℝ)) ≤ 2 * Real.sqrt (1 + t * (n + 2 : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos hspos
        rw [Real.log_sqrt (by positivity)] at h1; linarith
      have hrt : Real.sqrt (1 + t * (n + 2 : ℝ)) ≤
          Real.sqrt (1 + t) * Real.sqrt (n + 2 : ℝ) := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by nlinarith)
      rw [div_inv_eq_mul]
      calc (n + 2 : ℝ)⁻¹ * Real.log (1 + t * (n + 2 : ℝ))
          ≤ (n + 2 : ℝ)⁻¹ * (2 * (Real.sqrt (1 + t) * Real.sqrt (n + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = 2 * Real.sqrt (1 + t) / Real.sqrt (n + 2 : ℝ) := by
            have hsr : Real.sqrt (n + 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            have hsq := Real.mul_self_sqrt hpos.le
            field_simp [hpos.ne', hsr]; nlinarith
  simpa [HReg] using hA.sub hB

end RegularizedLog

section GaussianIBP

private lemma vecFieldAct_comp_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {g : ℝ → ℝ} {f : E → ℝ} {g' : ℝ} {x : E}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    vecFieldAct M (fun y ↦ g (f y)) x = g' * vecFieldAct M f x := by
  have hcomp : HasFDerivAt (fun y ↦ g (f y)) (g' • fderiv ℝ f x) x :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  rw [vecFieldAct_eq_fderiv M hcomp.differentiableAt, hcomp.fderiv, vecFieldAct_eq_fderiv M hf]
  simp [smul_eq_mul]

private lemma coordPartial_comp_of_hasDerivAt {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : ℝ → ℝ} {f : (ι → ℝ) → ℝ} {g' : ℝ} {x : ι → ℝ}
    (i : ι) (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    coordPartial i (fun y ↦ g (f y)) x = g' * coordPartial i f x := by
  obtain ⟨_⟩ := nonempty_fintype ι
  exact vecFieldAct_comp_of_hasDerivAt (fun _ ↦ Pi.single i 1) hg hf

private lemma coordPartial_mul_of_differentiable {ι : Type*} [Finite ι] [DecidableEq ι]
    (i : ι) {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y * g y) x =
      coordPartial i f x * g x + f x * coordPartial i g x := by
  obtain ⟨_⟩ := nonempty_fintype ι
  exact vecFieldAct_mul (fun _ ↦ Pi.single i 1) hf hg

private lemma coordPartial_gaussianRefRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0) (i : ι) (x : ι → ℝ) :
    coordPartial i (gaussianRefRatio ι TMinus TPlus) x =
      ((TPlus : ℝ)⁻¹ - (TMinus : ℝ)⁻¹) * x i * gaussianRefRatio ι TMinus TPlus x := by
  set Δ : ℝ := (TPlus : ℝ)⁻¹ - (TMinus : ℝ)⁻¹
  set c : ℝ := (2 * Real.pi * (TMinus : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2) /
      (2 * Real.pi * (TPlus : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2)
  have hq : ∀ y : ι → ℝ,
      gaussianRefRatio ι TMinus TPlus y = c * Real.exp (Δ * halfSumSq y) := fun y ↦ by
    rw [gaussianRefRatio_apply, gaussianRefDensity_eq_exp_halfSumSq hTm y,
      gaussianRefDensity_eq_exp_halfSumSq hTp y, mul_div_mul_comm, ← Real.exp_sub]
    congr 1; congr 1; dsimp only [Δ]; ring
  have hupd : ∀ t : ℝ, halfSumSq (Function.update x i t) =
      halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    have hsum : ∑ j : ι, (Function.update x i t j) ^ 2 =
        (∑ j : ι, (x j) ^ 2) - (x i) ^ 2 + t ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (Function.update x i t j) ^ 2)
        (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (x j) ^ 2) (Finset.mem_univ i)
      have her : ∑ j ∈ Finset.univ.erase i, (Function.update x i t j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, her] at h1; linarith
    simp only [halfSumSq_apply, hsum]; ring
  let g0 : ℝ → ℝ := fun t ↦ halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2
  rw [coordPartial_eq_deriv_update, hq x, show (fun t : ℝ ↦
      gaussianRefRatio ι TMinus TPlus (Function.update x i t)) =
      fun t : ℝ ↦ c * Real.exp (Δ * g0 t) from funext fun t ↦ by rw [hq, hupd]]
  have hd_arg : HasDerivAt (fun t : ℝ ↦ Δ * g0 t) (Δ * x i) (x i) :=
    ((((by simpa using hasDerivAt_pow 2 (x i) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i)
      ).const_mul (1 / 2 : ℝ)).const_add (halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2)
      ).const_mul Δ).congr_deriv (by ring)
  exact ((hd_arg.exp.const_mul c).congr_deriv (by
    have hgx : g0 (x i) = halfSumSq x := by dsimp only [g0]; ring
    rw [hgx]; ring)).deriv

private lemma hasCompactSupport_vecFieldAct' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [R1Space E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (M : E → E) {F : E → ℝ} (hsupp : HasCompactSupport F) :
    HasCompactSupport (vecFieldAct M F) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hcont_fn : Continuous (fun t : ℝ ↦ x + t • M x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Tendsto (fun t : ℝ ↦ x + t • M x) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (hcont_fn.continuousAt (x := (0 : ℝ))).tendsto
  have hev0 : (fun t : ℝ ↦ F (x + t • M x)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hev.comp_tendsto hcont
  exact hx (by rw [vecFieldAct_apply, lineDeriv, hev0.deriv_eq, deriv_const])

private lemma hasCompactSupport_coordPartial {ι : Type*} [DecidableEq ι]
    (i : ι) {F : (ι → ℝ) → ℝ} (hsupp : HasCompactSupport F) :
    HasCompactSupport (coordPartial i F) :=
  hasCompactSupport_vecFieldAct' (fun _ ↦ Pi.single i 1) hsupp

private lemma integral_coordPartial_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {T : ℝ≥0} (hT : T ≠ 0) {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hsupp : HasCompactSupport G) :
    ∫ x, coordPartial i G x ∂(gaussianRefMeasure ι T) =
      (T : ℝ)⁻¹ * ∫ x, x i * G x ∂(gaussianRefMeasure ι T) :=
  integral_coordPartial_of_differentiable i hT (hG.differentiable (by simp))
    ((contDiff_coordPartial i hG).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial i hsupp))
    (((continuous_apply i).fun_mul hG.continuous).integrable_of_hasCompactSupport hsupp.mul_left)

private lemma integral_coordOrnsteinUhlenbeck_mul_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {T : ℝ≥0} {F u : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : HasCompactSupport F) (hu : ContDiff ℝ ∞ u) :
    ∫ x, coordOrnsteinUhlenbeck i T F x * u x ∂(gaussianRefMeasure ι T) =
      -(T : ℝ) * ∫ x, coordPartial i F x * coordPartial i u x ∂(gaussianRefMeasure ι T) := by
  have hF1 := contDiff_coordPartial i hF
  have hF2 := contDiff_coordPartial i hF1
  have hu1 := contDiff_coordPartial i hu
  have hs1 := hasCompactSupport_coordPartial i hsupp
  have hs2 := hasCompactSupport_coordPartial i hs1
  have hprod_sm : ContDiff ℝ ∞ (fun x ↦ coordPartial i F x * u x) := hF1.mul hu
  have hprod_supp : HasCompactSupport (fun x ↦ coordPartial i F x * u x) := hs1.mul_right
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i T
    (F := fun x ↦ coordPartial i F x * u x)
    (fun x ↦ (hprod_sm.differentiable (by simp)).comp (differentiable_update_coord x i))
    ((contDiff_coordPartial i hprod_sm).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial i hprod_supp))
    (((continuous_apply i).fun_mul hprod_sm.continuous).integrable_of_hasCompactSupport
      hprod_supp.mul_left)
  have hcp : coordPartial i (fun x ↦ coordPartial i F x * u x) =
      fun x ↦ coordPartial i (coordPartial i F) x * u x +
        coordPartial i F x * coordPartial i u x :=
    funext fun x ↦ coordPartial_mul_of_differentiable i
      (hF1.differentiable (by simp) x) (hu.differentiable (by simp) x)
  have hintA : Integrable (fun x ↦ coordPartial i (coordPartial i F) x * u x)
      (gaussianRefMeasure ι T) :=
    (hF2.continuous.mul hu.continuous).integrable_of_hasCompactSupport hs2.mul_right
  have hintB : Integrable (fun x ↦ coordPartial i F x * coordPartial i u x)
      (gaussianRefMeasure ι T) :=
    (hF1.continuous.mul hu1.continuous).integrable_of_hasCompactSupport hs1.mul_right
  have hintC : Integrable (fun x ↦ x i * coordPartial i F x * u x) (gaussianRefMeasure ι T) :=
    (((continuous_apply i).fun_mul hF1.continuous).mul
      hu.continuous).integrable_of_hasCompactSupport (hs1.mul_left.mul_right)
  rw [hcp, integral_add hintA hintB] at hstein
  have hsplit : (fun x ↦ coordOrnsteinUhlenbeck i T F x * u x) =
      fun x ↦ (T : ℝ) * (coordPartial i (coordPartial i F) x * u x) -
        x i * coordPartial i F x * u x := funext fun x ↦ by
    simp only [coordOrnsteinUhlenbeck_apply]; ring
  rw [hsplit, integral_sub (hintA.const_mul (T : ℝ)) hintC, integral_const_mul]
  have hassoc : ∫ x, x i * coordPartial i F x * u x ∂(gaussianRefMeasure ι T) =
      ∫ x, x i * (coordPartial i F x * u x) ∂(gaussianRefMeasure ι T) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_assoc _ _ _)
  rw [hassoc, hstein]; ring

private lemma integral_vecFieldAct_skew_linear_eq_zero {ι : Type*} [Fintype ι]
    {T : ℝ≥0} (hT : T ≠ 0) {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hsupp : HasCompactSupport G) :
    ∫ x, vecFieldAct M G x ∂(gaussianRefMeasure ι T) = 0 := by
  classical
  let ML : (ι → ℝ) →L[ℝ] (ι → ℝ) := hM_lin.mk'.toContinuousLinearMap
  have hM_sm : ContDiff ℝ ∞ M := ML.contDiff
  have hdiag : ∀ i : ι, M (Pi.single i 1) i = 0 := fun i ↦ by
    simpa [Pi.single_apply] using hM_skew (Pi.single i 1)
  have hM_cp : ∀ (i : ι) (x : ι → ℝ),
      coordPartial i (fun y ↦ M y i) x = 0 := fun i x ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hlin : (fun y : ι → ℝ ↦ M y i) = pr.comp ML := rfl
    rw [hlin, coordPartial_apply,
      (pr.comp ML).hasFDerivAt.differentiableAt.lineDeriv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    exact hdiag i
  have hterm : ∀ i : ι, ∫ x, M x i * coordPartial i G x ∂(gaussianRefMeasure ι T) =
      (T : ℝ)⁻¹ * ∫ x, x i * M x i * G x ∂(gaussianRefMeasure ι T) := fun i ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hMi_sm : ContDiff ℝ ∞ (fun y ↦ M y i) := pr.contDiff.comp hM_sm
    have hcp : coordPartial i (fun y ↦ M y i * G y) = fun x ↦ M x i * coordPartial i G x :=
      funext fun x ↦ by
        rw [coordPartial_mul_of_differentiable i (hMi_sm.differentiable (by simp) x)
          (hG.differentiable (by simp) x), hM_cp i x, zero_mul, zero_add]
    have hst := integral_coordPartial_compact i hT (hMi_sm.mul hG) hsupp.mul_left
    rw [hcp] at hst; rw [hst]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm)
  have hexp : vecFieldAct M G =
      fun x ↦ ∑ i : ι, M x i * coordPartial i G x := funext fun x ↦ by
    rw [vecFieldAct_eq_fderiv M (hG.differentiable (by simp) x)]
    have hMx : M x = ∑ i : ι, M x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hMx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordPartial_apply,
      (hG.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hint_i : ∀ i : ι, Integrable (fun x ↦ M x i * coordPartial i G x)
      (gaussianRefMeasure ι T) := fun i ↦ by
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ((pr.continuous.comp hM_sm.continuous).mul
      (contDiff_coordPartial i hG).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial i hsupp).mul_left
  have hint_r : ∀ i : ι, Integrable (fun x ↦ x i * M x i * G x) (gaussianRefMeasure ι T) :=
    fun i ↦ by
      let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact (((continuous_apply i).fun_mul (pr.continuous.comp hM_sm.continuous)).mul
        hG.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  rw [hexp, integral_finsetSum _ fun i _ ↦ hint_i i]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_r i]
  have hzero : (fun x ↦ ∑ i : ι, x i * M x i * G x) = fun _ ↦ (0 : ℝ) :=
    funext fun x ↦ by rw [← Finset.sum_mul, hM_skew x, zero_mul]
  rw [hzero, integral_zero, mul_zero]

private lemma integral_vecFieldAct_self_mul_compact {ι : Type*} [Fintype ι]
    {T : ℝ≥0} (hT : T ≠ 0) {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    {F u : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F)
    (hu : ContDiff ℝ ∞ u) :
    ∫ x, vecFieldAct M (vecFieldAct M F) x * u x ∂(gaussianRefMeasure ι T) =
      -∫ x, vecFieldAct M F x * vecFieldAct M u x ∂(gaussianRefMeasure ι T) := by
  let ML : (ι → ℝ) →L[ℝ] (ι → ℝ) := hM_lin.mk'.toContinuousLinearMap
  have hM_sm : ContDiff ℝ ∞ M := ML.contDiff
  have hF1 := contDiff_vecFieldAct hM_sm hF
  have hF2 := contDiff_vecFieldAct hM_sm hF1
  have hu1 := contDiff_vecFieldAct hM_sm hu
  have hs1 := hasCompactSupport_vecFieldAct' M hsupp
  have hs2 := hasCompactSupport_vecFieldAct' M hs1
  have h0 := integral_vecFieldAct_skew_linear_eq_zero hT hM_lin hM_skew (hF1.mul hu) hs1.mul_right
  have hleib : vecFieldAct M (fun x ↦ vecFieldAct M F x * u x) =
      fun x ↦ vecFieldAct M (vecFieldAct M F) x * u x +
        vecFieldAct M F x * vecFieldAct M u x :=
    funext fun x ↦ vecFieldAct_mul M (hF1.differentiable (by simp) x)
      (hu.differentiable (by simp) x)
  have hint1 : Integrable (fun x ↦ vecFieldAct M (vecFieldAct M F) x * u x)
      (gaussianRefMeasure ι T) :=
    (hF2.continuous.mul hu.continuous).integrable_of_hasCompactSupport hs2.mul_right
  have hint2 : Integrable (fun x ↦ vecFieldAct M F x * vecFieldAct M u x)
      (gaussianRefMeasure ι T) :=
    (hF1.continuous.mul hu1.continuous).integrable_of_hasCompactSupport hs1.mul_right
  rw [hleib, integral_add hint1 hint2] at h0; linarith

end GaussianIBP

section MainEntropyBalance

private lemma integrable_of_nonneg_le_integrable {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hh_int : Integrable h ν) (hle : ∀ x, g x ≤ h x) : Integrable g ν :=
  hh_int.mono' hg_cont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hle x)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Every generator-stationary measure $\mu_{\mathrm{ss}}$ of a linear-bulk boundary-driven
Langevin diffusion with positive bulk noise $\gamma > 0$, polynomial-growth moments, and a smooth
strictly positive Lebesgue density $\rho$ yields a smooth stationary non-equilibrium state
`IsStationaryLangevinNESS B μ_ss f_ss` with relative density $f_{\mathrm{ss}} = \rho / g_{T_+}$
together with the exact stationary entropy-production balance equation. -/
theorem BoundaryLangevinDiffusion.isStationaryLangevinNESS_of_smooth_pos_density
    (B : BoundaryLangevinDiffusion ι κ)
    (hγ : 0 < B.γ) (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {μ_ss : Measure (ι → ℝ)} {ρ : (ι → ℝ) → ℝ}
    (hstat : IsGeneratorStationaryMeasure B μ_ss)
    (hpoly : ∀ {G : (ι → ℝ) → ℝ},
      Continuous G → HasPolynomialGrowth G → Integrable G μ_ss)
    (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hμ_dens : μ_ss =
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    IsStationaryLangevinNESS B μ_ss (fun x ↦ ρ x / gaussianRefDensity ι B.TPlus x) ∧
      B.totalDissipation (fun x ↦ ρ x / gaussianRefDensity ι B.TPlus x) =
        2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss) +
          B.γTilde * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
            ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_ss) := by
  have : IsProbabilityMeasure μ_ss := hstat.1
  let νp : Measure (ι → ℝ) := gaussianRefMeasure ι B.TPlus
  let νm : Measure (ι → ℝ) := gaussianRefMeasure ι B.TMinus
  let gTp : (ι → ℝ) → ℝ := gaussianRefDensity ι B.TPlus
  let r : (ι → ℝ) → ℝ := gaussianRefRatio ι B.TMinus B.TPlus
  let f : (ι → ℝ) → ℝ := fun x ↦ ρ x / gTp x
  let h : (ι → ℝ) → ℝ := fun x ↦ f x / r x
  have hTp_pos : 0 < (B.TPlus : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hTm_pos : 0 < (B.TMinus : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)
  have hf_sm : ContDiff ℝ ∞ f :=
    hρ_sm.div (contDiff_gaussianRefDensity B.TPlus) fun x ↦
      (gaussianRefDensity_pos B.TPlus_ne_zero x).ne'
  have hf_pos : ∀ x, 0 < f x := fun x ↦
    div_pos (hρ_pos x) (gaussianRefDensity_pos B.TPlus_ne_zero x)
  have hr_sm : ContDiff ℝ ∞ r := contDiff_gaussianRefRatio B.TMinus B.TPlus_ne_zero
  have hr_pos : ∀ x, 0 < r x := fun x ↦
    gaussianRefRatio_pos B.TMinus_ne_zero B.TPlus_ne_zero x
  have hh_sm : ContDiff ℝ ∞ h := hf_sm.div hr_sm fun x ↦ (hr_pos x).ne'
  have hh_pos : ∀ x, 0 < h x := fun x ↦ div_pos (hf_pos x) (hr_pos x)
  have hμ_wd : μ_ss = νp.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [hμ_dens]
    have hνp_wd : νp = (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (gTp x)) :=
      gaussianRefMeasure_eq_withDensity B.TPlus_ne_zero
    rw [hνp_wd, ← withDensity_mul (volume : Measure (ι → ℝ))
      ((contDiff_gaussianRefDensity B.TPlus).continuous.measurable.ennreal_ofReal)
      (hf_sm.continuous.measurable.ennreal_ofReal)]
    congr 1 with x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianRefDensity_nonneg B.TPlus x)]
    congr 1
    exact (mul_div_cancel₀ (ρ x) (gaussianRefDensity_pos B.TPlus_ne_zero x).ne').symm
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    hf_sm.continuous.measurable.ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂νp, ENNReal.ofReal (f x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hf_int : Integrable f νp := by
    have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂νp = 1 := by
      have h1 : μ_ss Set.univ = 1 := measure_univ
      rwa [hμ_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    refine ⟨hf_sm.continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (hf_pos x).le), hlin]
    exact ENNReal.one_lt_top
  have hf_mass : ∫ x, f x ∂νp = 1 := by
    have h1 : μ_ss Set.univ = 1 := measure_univ
    rw [hμ_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x ↦ (hf_pos x).le),
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hf_pos x).le) zero_le_one).mp h1
  have hpoly_all : ∀ {G : (ι → ℝ) → ℝ}, Continuous G → HasPolynomialGrowth G →
      Integrable G μ_ss ∧ Integrable (fun x ↦ G x * f x) νp ∧
        ∫ x, G x ∂μ_ss = ∫ x, G x * f x ∂νp := fun {G} hGc hGp ↦ by
    have hG_int : Integrable G μ_ss := hpoly hGc hGp
    have hGf_int : Integrable (fun x ↦ G x * f x) νp :=
      ((integrable_withDensity_iff hf_meas hf_lt).mp (hμ_wd ▸ hG_int)).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hf_pos x).le, mul_comm])
    have hG_eq : ∫ x, G x ∂μ_ss = ∫ x, G x * f x ∂νp := by
      rw [hμ_wd, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hf_pos x).le, smul_eq_mul, mul_comm]
    exact ⟨hG_int, hGf_int, hG_eq⟩
  have hstat_unscaled : ∀ {F : (ι → ℝ) → ℝ},
      ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ x, B.unscaledGeneratorAt 0 F x * f x ∂νp = 0 := fun {F} hF hsupp ↦ by
    have hadm : IsAdmissibleObservable F := IsAdmissibleObservable.of_hasCompactSupport hF hsupp
    have hgen0 : ∫ x, B.generatorAt 0 F x ∂μ_ss = 0 := (hstat.2 hadm).2
    have hsc : ∫ x, B.unscaledGeneratorAt 0 F x ∂μ_ss = 0 := by
      simp only [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul] at hgen0
      exact (mul_eq_zero.mp hgen0).resolve_left B.scale_pos.ne'
    have htr := (hpoly_all (B.contDiff_unscaledGeneratorAt 0 hF).continuous
      (B.hasPolynomialGrowth_unscaledGeneratorAt 0 hadm)).2.2
    linarith
  obtain ⟨χ, C, hC_nn, hχ_sm, hχ_bnd, hχ_supp, hχ_one, _, hχ_der, hχ_d0, hχ_ann, _⟩ :=
    B.exists_radial_cutoff_family
  let Δ : ℝ := (B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹
  let D_dens : (ι → ℝ) → ℝ := fun x ↦
    B.γ * ∑ k : κ, (vecFieldAct (B.X k) f x) ^ 2 / f x +
      B.γTilde * (B.TMinus : ℝ) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x) +
      B.γTilde * (B.TPlus : ℝ) * ((coordPartial B.iPlus f x) ^ 2 / f x)
  have hD_cont : Continuous D_dens :=
    (((continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (((contDiff_vecFieldAct (B.contDiff_X k) hf_sm).continuous.pow 2).div
        hf_sm.continuous fun x ↦ (hf_pos x).ne'))).add
      (continuous_const.mul ((((contDiff_coordPartial B.iMinus hh_sm).continuous.pow 2).div
        hh_sm.continuous fun x ↦ (hh_pos x).ne').mul hr_sm.continuous))).add
      (continuous_const.mul (((contDiff_coordPartial B.iPlus hf_sm).continuous.pow 2).div
        hf_sm.continuous fun x ↦ (hf_pos x).ne')))
  have hD1_nn : ∀ x, 0 ≤ B.γ * ∑ k : κ, (vecFieldAct (B.X k) f x) ^ 2 / f x := fun x ↦
    mul_nonneg hγ.le (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hf_pos x).le)
  have hD2_nn : ∀ x, 0 ≤ B.γTilde * (B.TMinus : ℝ) *
      ((coordPartial B.iMinus h x) ^ 2 / h x * r x) := fun x ↦
    mul_nonneg (mul_nonneg B.γTilde_pos.le hTm_pos.le)
      (mul_nonneg (div_nonneg (sq_nonneg _) (hh_pos x).le) (hr_pos x).le)
  have hD3_nn : ∀ x, 0 ≤ B.γTilde * (B.TPlus : ℝ) * ((coordPartial B.iPlus f x) ^ 2 / f x) :=
    fun x ↦ mul_nonneg (mul_nonneg B.γTilde_pos.le hTp_pos.le)
      (div_nonneg (sq_nonneg _) (hf_pos x).le)
  have hD_nn : ∀ x, 0 ≤ D_dens x := fun x ↦ by
    dsimp only [D_dens]; linarith [hD1_nn x, hD2_nn x, hD3_nn x]
  have hxiP_int : Integrable (fun x ↦ x B.iPlus * f x) νp :=
    (hpoly_all (continuous_apply B.iPlus)
      (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth).2.1
  have habs_xiP_int : Integrable (fun x ↦ |x B.iPlus| * f x) νp :=
    hxiP_int.norm.congr (ae_of_all _ fun x ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (hf_pos x)])
  have hxiM2_int : Integrable (fun x ↦ (x B.iMinus) ^ 2 * f x) νp :=
    (hpoly_all ((continuous_apply B.iMinus).pow 2)
      (isAdmissibleObservable_eval_sq B.iMinus).hasPolynomialGrowth).2.1
  have hdom2_int : Integrable (fun x ↦ (1 + (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x) νp := by
    have heq : (fun x ↦ (1 + (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x) =
        fun x ↦ f x + (B.TPlus : ℝ)⁻¹ * ((x B.iMinus) ^ 2 * f x) := funext fun x ↦ by ring
    rw [heq]; exact hf_int.add (hxiM2_int.const_mul _)
  have habs2 : ∀ x : ι → ℝ,
      |1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)| ≤ 1 + (x B.iMinus) ^ 2 / (B.TPlus : ℝ) :=
    fun x ↦ by
      have h1 := abs_sub (1 : ℝ) ((x B.iMinus) ^ 2 / (B.TPlus : ℝ))
      rwa [abs_of_nonneg zero_le_one, abs_of_nonneg (div_nonneg (sq_nonneg _) hTp_pos.le)] at h1
  have hcut_id : ∀ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {R : ℝ} (hR : 0 < R),
      ∫ x, χ R x * wReg ε (f x) * D_dens x ∂νp =
        2 * (B.τExt 0 / (B.TPlus : ℝ)) * ∫ x, χ R x * x B.iPlus * HReg ε (f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) * Δ *
          ∫ x, χ R x * (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg ε (f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) * Δ ^ 2 *
          ∫ x, χ R x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp +
        (2 * B.τExt 0 *
          ∫ x, coordPartial B.iPlus (χ R) x * (phiReg ε (f x) * f x - HReg ε (f x)) ∂νp +
        B.γTilde *
          ∫ x, ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x -
            x B.iPlus * coordPartial B.iPlus (χ R) x) * PhiReg ε (f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) * Δ *
          ∫ x, (x B.iMinus * coordPartial B.iMinus (χ R) x) *
            (HReg ε (f x) + phiReg ε (f x) * f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) *
          ∫ x, (coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x -
            (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ R) x) *
              PhiReg ε (f x) ∂νp) := by
    intro ε hε0 hε1 R hR
    let ψ : (ι → ℝ) → ℝ := fun x ↦ phiReg ε (f x)
    let F : (ι → ℝ) → ℝ := fun x ↦ χ R x * ψ x
    let Hf : (ι → ℝ) → ℝ := fun x ↦ HReg ε (f x)
    let Phif : (ι → ℝ) → ℝ := fun x ↦ PhiReg ε (f x)
    have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_phiReg_comp hf_sm hf_pos hε0
    have hHf_sm : ContDiff ℝ ∞ Hf := contDiff_HReg_comp hf_sm hf_pos hε0
    have hPhif_sm : ContDiff ℝ ∞ Phif := contDiff_PhiReg_comp hf_sm hf_pos hε0
    have hw_cont : Continuous (fun x ↦ wReg ε (f x)) :=
      continuous_wReg_comp hf_sm.continuous hf_pos hε0
    have hF_sm : ContDiff ℝ ∞ F := (hχ_sm R).mul hψ_sm
    have hF_supp : HasCompactSupport F := (hχ_supp hR).mul_right
    have hDp : Integrable (fun x ↦ χ R x * wReg ε (f x) *
        ((coordPartial B.iPlus f x) ^ 2 / f x)) νp :=
      (((hχ_sm R).continuous.mul hw_cont).mul
        (((contDiff_coordPartial B.iPlus hf_sm).continuous.pow 2).div
          hf_sm.continuous fun x ↦ (hf_pos x).ne')).integrable_of_hasCompactSupport
        ((hχ_supp hR).mul_right.mul_right)
    have hDm : Integrable (fun x ↦ χ R x * wReg ε (f x) *
        ((coordPartial B.iMinus h x) ^ 2 / h x * r x)) νp :=
      (((hχ_sm R).continuous.mul hw_cont).mul
        ((((contDiff_coordPartial B.iMinus hh_sm).continuous.pow 2).div
          hh_sm.continuous fun x ↦ (hh_pos x).ne').mul
          hr_sm.continuous)).integrable_of_hasCompactSupport
        ((hχ_supp hR).mul_right.mul_right)
    have h0 : 2 * ∫ x, B.unscaledGeneratorAt 0 F x * f x ∂νp = 0 := by
      rw [hstat_unscaled hF_sm hF_supp, mul_zero]
    have hψ_vf : ∀ (M : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ),
        vecFieldAct M ψ x = wReg ε (f x) / f x * vecFieldAct M f x := fun M x ↦
      vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_phiReg hε0 (hf_pos x))
        (hf_sm.differentiable (by simp) x)
    have hHf_vf : ∀ (M : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ),
        vecFieldAct M Hf x = wReg ε (f x) * vecFieldAct M f x := fun M x ↦
      vecFieldAct_comp_of_hasDerivAt M (hasDerivAt_HReg hε0 (hf_pos x).le)
        (hf_sm.differentiable (by simp) x)
    have hPhif_cp : ∀ (i : ι) (x : ι → ℝ),
        coordPartial i Phif x = ψ x * coordPartial i f x := fun i x ↦
      coordPartial_comp_of_hasDerivAt i (hasDerivAt_PhiReg hε0 (hf_pos x).le)
        (hf_sm.differentiable (by simp) x)
    have hψ_cp : ∀ (i : ι) (x : ι → ℝ),
        coordPartial i ψ x = wReg ε (f x) / f x * coordPartial i f x := fun i x ↦
      hψ_vf (fun _ ↦ Pi.single i 1) x
    have hHf_cp : ∀ (i : ι) (x : ι → ℝ),
        coordPartial i Hf x = wReg ε (f x) * coordPartial i f x := fun i x ↦
      hHf_vf (fun _ ↦ Pi.single i 1) x
    -- Term 1: A₀ vanishes identically
    have hT1 : ∫ x, vecFieldAct B.A₀ F x * f x ∂νp = 0 := by
      have heq : (fun x ↦ vecFieldAct B.A₀ F x * f x) =
          vecFieldAct B.A₀ (fun x ↦ χ R x * Hf x) := funext fun x ↦ by
        rw [vecFieldAct_mul B.A₀ ((hχ_sm R).differentiable (by simp) x)
            (hψ_sm.differentiable (by simp) x),
          vecFieldAct_mul B.A₀ ((hχ_sm R).differentiable (by simp) x)
            (hHf_sm.differentiable (by simp) x),
          (hχ_ann R x).1, zero_mul, zero_add, zero_mul, zero_add, hψ_vf, hHf_vf]
        have hfne := (hf_pos x).ne'; field_simp [hfne]
      rw [heq]
      exact integral_vecFieldAct_skew_linear_eq_zero B.TPlus_ne_zero hA₀ B.sum_mul_A₀_eq_zero
        ((hχ_sm R).mul hHf_sm) (hχ_supp hR).mul_right
    -- Term 2: forcing at iPlus
    have hT2 : ∫ x, coordPartial B.iPlus F x * f x ∂νp =
        (B.TPlus : ℝ)⁻¹ * ∫ x, χ R x * x B.iPlus * Hf x ∂νp +
          ∫ x, coordPartial B.iPlus (χ R) x * (ψ x * f x - Hf x) ∂νp := by
      have heq : (fun x ↦ coordPartial B.iPlus F x * f x) = fun x ↦
          coordPartial B.iPlus (fun y ↦ χ R y * Hf y) x +
            coordPartial B.iPlus (χ R) x * (ψ x * f x - Hf x) := funext fun x ↦ by
        rw [coordPartial_mul_of_differentiable B.iPlus ((hχ_sm R).differentiable (by simp) x)
            (hψ_sm.differentiable (by simp) x),
          coordPartial_mul_of_differentiable B.iPlus ((hχ_sm R).differentiable (by simp) x)
            (hHf_sm.differentiable (by simp) x),
          hψ_cp, hHf_cp]
        have hfne := (hf_pos x).ne'; field_simp [hfne]; ring
      have hIntA : Integrable (coordPartial B.iPlus (fun y ↦ χ R y * Hf y)) νp :=
        (contDiff_coordPartial B.iPlus
          ((hχ_sm R).mul hHf_sm)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial B.iPlus (hχ_supp hR).mul_right)
      have hIntB : Integrable
          (fun x ↦ coordPartial B.iPlus (χ R) x * (ψ x * f x - Hf x)) νp :=
        ((contDiff_coordPartial B.iPlus (hχ_sm R)).continuous.mul
          ((hψ_sm.continuous.mul hf_sm.continuous).sub
            hHf_sm.continuous)).integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial B.iPlus (hχ_supp hR)).mul_right
      rw [heq, integral_add hIntA hIntB,
        integral_coordPartial_compact B.iPlus B.TPlus_ne_zero ((hχ_sm R).mul hHf_sm)
          (hχ_supp hR).mul_right]
      congr 2; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    -- Term 3: bulk noise
    have hT3 : ∀ k : κ,
        ∫ x, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x * f x ∂νp =
          -∫ x, χ R x * wReg ε (f x) *
            ((vecFieldAct (B.X k) f x) ^ 2 / f x) ∂νp := fun k ↦ by
      rw [integral_vecFieldAct_self_mul_compact B.TPlus_ne_zero (hX k) (B.sum_mul_X_eq_zero k)
        hF_sm hF_supp hf_sm]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [F]
      rw [vecFieldAct_mul (B.X k) ((hχ_sm R).differentiable (by simp) x)
          (hψ_sm.differentiable (by simp) x),
        (hχ_ann R x).2 k, zero_mul, zero_add, hψ_vf]
      ring
    -- Cutoff Phif identity shared by iPlus and iMinus
    have hPhi_ibp : ∀ i : ι,
        ∫ x, coordPartial i (χ R) x * (ψ x * coordPartial i f x) ∂νp =
          ∫ x, ((x i / (B.TPlus : ℝ)) * coordPartial i (χ R) x -
            coordPartial i (coordPartial i (χ R)) x) * Phif x ∂νp := fun i ↦ by
      have hχ1 := contDiff_coordPartial i (hχ_sm R)
      have hχ2 := contDiff_coordPartial i hχ1
      have hs1 := hasCompactSupport_coordPartial i (hχ_supp hR)
      have hs2 := hasCompactSupport_coordPartial i hs1
      have heq : (fun x ↦ coordPartial i (χ R) x * (ψ x * coordPartial i f x)) = fun x ↦
          coordPartial i (fun y ↦ coordPartial i (χ R) y * Phif y) x -
            coordPartial i (coordPartial i (χ R)) x * Phif x := funext fun x ↦ by
        rw [coordPartial_mul_of_differentiable i (hχ1.differentiable (by simp) x)
          (hPhif_sm.differentiable (by simp) x), hPhif_cp]; ring
      have hA : Integrable (coordPartial i (fun y ↦ coordPartial i (χ R) y * Phif y)) νp :=
        (contDiff_coordPartial i (hχ1.mul hPhif_sm)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial i hs1.mul_right)
      have hB : Integrable (fun x ↦ coordPartial i (coordPartial i (χ R)) x * Phif x) νp :=
        (hχ2.continuous.mul hPhif_sm.continuous).integrable_of_hasCompactSupport hs2.mul_right
      have hC : Integrable
          (fun x ↦ (x i / (B.TPlus : ℝ)) * coordPartial i (χ R) x * Phif x) νp :=
        ((((continuous_apply i).div_const _).mul hχ1.continuous).mul
          hPhif_sm.continuous).integrable_of_hasCompactSupport (hs1.mul_left.mul_right)
      rw [heq, integral_sub hA hB,
        integral_coordPartial_compact i B.TPlus_ne_zero (hχ1.mul hPhif_sm) hs1.mul_right]
      have h1 : (B.TPlus : ℝ)⁻¹ * ∫ x, x i * (coordPartial i (χ R) x * Phif x) ∂νp =
          ∫ x, (x i / (B.TPlus : ℝ)) * coordPartial i (χ R) x * Phif x ∂νp := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [h1, ← integral_sub hC hB]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    -- Term 4: OU bath at iPlus
    have hT4 : ∫ x, coordOrnsteinUhlenbeck B.iPlus B.TPlus F x * f x ∂νp =
        -(B.TPlus : ℝ) *
          ∫ x, χ R x * wReg ε (f x) * ((coordPartial B.iPlus f x) ^ 2 / f x) ∂νp +
        ∫ x, ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x -
          x B.iPlus * coordPartial B.iPlus (χ R) x) * Phif x ∂νp := by
      rw [integral_coordOrnsteinUhlenbeck_mul_compact B.iPlus hF_sm hF_supp hf_sm]
      have hsplit : (fun x ↦ coordPartial B.iPlus F x * coordPartial B.iPlus f x) = fun x ↦
          χ R x * wReg ε (f x) * ((coordPartial B.iPlus f x) ^ 2 / f x) +
            coordPartial B.iPlus (χ R) x * (ψ x * coordPartial B.iPlus f x) := funext fun x ↦ by
        rw [coordPartial_mul_of_differentiable B.iPlus ((hχ_sm R).differentiable (by simp) x)
          (hψ_sm.differentiable (by simp) x), hψ_cp]; ring
      have hB : Integrable (fun x ↦ coordPartial B.iPlus (χ R) x *
          (ψ x * coordPartial B.iPlus f x)) νp :=
        ((contDiff_coordPartial B.iPlus (hχ_sm R)).continuous.mul
          (hψ_sm.continuous.mul
            (contDiff_coordPartial B.iPlus hf_sm).continuous)).integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial B.iPlus (hχ_supp hR)).mul_right
      rw [hsplit, integral_add hDp hB, hPhi_ibp B.iPlus]
      have hmul : -(B.TPlus : ℝ) * ∫ x, ((x B.iPlus / (B.TPlus : ℝ)) *
            coordPartial B.iPlus (χ R) x -
            coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x) * Phif x ∂νp =
          ∫ x, ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x -
            x B.iPlus * coordPartial B.iPlus (χ R) x) * Phif x ∂νp := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        field_simp [hTp_pos.ne']; ring
      linarith
    -- Term 5: OU bath at iMinus
    have hT5 : ∫ x, coordOrnsteinUhlenbeck B.iMinus B.TMinus F x * f x ∂νp =
        -(B.TMinus : ℝ) *
          ∫ x, χ R x * wReg ε (f x) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x) ∂νp +
        (B.TMinus : ℝ) * Δ *
          ∫ x, χ R x * (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * Hf x ∂νp +
        (B.TMinus : ℝ) * Δ ^ 2 *
          ∫ x, χ R x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp +
        (B.TMinus : ℝ) * Δ *
          ∫ x, (x B.iMinus * coordPartial B.iMinus (χ R) x) * (Hf x + ψ x * f x) ∂νp +
        (B.TMinus : ℝ) *
          ∫ x, (coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x -
            (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ R) x) * Phif x ∂νp := by
      have htr1 : ∫ x, coordOrnsteinUhlenbeck B.iMinus B.TMinus F x * f x ∂νp =
          ∫ x, coordOrnsteinUhlenbeck B.iMinus B.TMinus F x * h x ∂νm := by
        rw [integral_gaussianRefMeasure_eq_integral_mul_ratio B.TMinus_ne_zero B.TPlus_ne_zero]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [h]; rw [mul_assoc, div_mul_cancel₀ _ (hr_pos x).ne']
      rw [htr1, integral_coordOrnsteinUhlenbeck_mul_compact B.iMinus hF_sm hF_supp hh_sm,
        integral_gaussianRefMeasure_eq_integral_mul_ratio B.TMinus_ne_zero B.TPlus_ne_zero]
      change -(B.TMinus : ℝ) *
          ∫ x, coordPartial B.iMinus F x * coordPartial B.iMinus h x * r x ∂νp = _
      have hcp_f_eq : ∀ x, coordPartial B.iMinus f x =
          coordPartial B.iMinus h x * r x + Δ * x B.iMinus * f x := fun x ↦ by
        have hfr : f = fun y ↦ h y * r y :=
          funext fun y ↦ (div_mul_cancel₀ (f y) (hr_pos y).ne').symm
        conv_lhs => rw [hfr]
        rw [coordPartial_mul_of_differentiable B.iMinus (hh_sm.differentiable (by simp) x)
          (hr_sm.differentiable (by simp) x),
          coordPartial_gaussianRefRatio B.TMinus_ne_zero B.TPlus_ne_zero]
        dsimp only [h, Δ]; have hrne := (hr_pos x).ne'; field_simp [hrne]; ring
      let pm : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj B.iMinus
      have hpt : (fun x ↦ coordPartial B.iMinus F x * coordPartial B.iMinus h x * r x) =
          fun x ↦
            (χ R x * wReg ε (f x) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x) +
              Δ * coordPartial B.iMinus (fun y ↦ χ R y * y B.iMinus * Hf y) x -
              Δ * (χ R x * Hf x) -
              Δ * ((x B.iMinus * coordPartial B.iMinus (χ R) x) * (Hf x + ψ x * f x)) -
              Δ ^ 2 * (χ R x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x)) +
            coordPartial B.iMinus (χ R) x * (ψ x * coordPartial B.iMinus f x) :=
        funext fun x ↦ by
          have hF_cp : coordPartial B.iMinus F x =
              coordPartial B.iMinus (χ R) x * ψ x + χ R x * (wReg ε (f x) / f x *
                coordPartial B.iMinus f x) := by
            rw [coordPartial_mul_of_differentiable B.iMinus ((hχ_sm R).differentiable (by simp) x)
              (hψ_sm.differentiable (by simp) x), hψ_cp]
          have hprod_cp : coordPartial B.iMinus (fun y ↦ χ R y * y B.iMinus * Hf y) x =
              (coordPartial B.iMinus (χ R) x * x B.iMinus + χ R x) * Hf x +
                χ R x * x B.iMinus * (wReg ε (f x) * coordPartial B.iMinus f x) := by
            have h1 : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ χ R y * y B.iMinus) :=
              (hχ_sm R).mul pm.contDiff
            have hpm_d : DifferentiableAt ℝ (fun y : ι → ℝ ↦ y B.iMinus) x :=
              pm.differentiableAt
            rw [coordPartial_mul_of_differentiable B.iMinus (h1.differentiable (by simp) x)
                (hHf_sm.differentiable (by simp) x),
              coordPartial_mul_of_differentiable B.iMinus ((hχ_sm R).differentiable (by simp) x)
                hpm_d,
              coordPartial_eval, hHf_cp]
            simp only [↓reduceIte]
            ring
          rw [hF_cp, hprod_cp, hcp_f_eq x]
          have hfne := (hf_pos x).ne'; have hrne := (hr_pos x).ne'
          have h_def : h x = f x / r x := rfl
          rw [h_def]; field_simp [hfne, hrne]; ring
      have hsm_xH : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ χ R y * y B.iMinus * Hf y) :=
        ((hχ_sm R).mul pm.contDiff).mul hHf_sm
      have hsp_xH : HasCompactSupport (fun y : ι → ℝ ↦ χ R y * y B.iMinus * Hf y) :=
        ((hχ_supp hR).mul_right).mul_right
      have hI2 : Integrable (fun x ↦ Δ *
          coordPartial B.iMinus (fun y ↦ χ R y * y B.iMinus * Hf y) x) νp :=
        ((contDiff_coordPartial B.iMinus hsm_xH).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial B.iMinus hsp_xH)).const_mul Δ
      have hI3 : Integrable (fun x ↦ Δ * (χ R x * Hf x)) νp :=
        (((hχ_sm R).continuous.mul hHf_sm.continuous).integrable_of_hasCompactSupport
          (hχ_supp hR).mul_right).const_mul Δ
      have hI4 : Integrable (fun x ↦ Δ * ((x B.iMinus * coordPartial B.iMinus (χ R) x) *
          (Hf x + ψ x * f x))) νp := by
        have hc : Continuous (fun x ↦ (x B.iMinus * coordPartial B.iMinus (χ R) x) *
            (Hf x + ψ x * f x)) :=
          ((continuous_apply B.iMinus).fun_mul
            (contDiff_coordPartial B.iMinus (hχ_sm R)).continuous).mul
            (hHf_sm.continuous.add (hψ_sm.continuous.mul hf_sm.continuous))
        exact (hc.integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial B.iMinus (hχ_supp hR)).mul_left.mul_right)).const_mul Δ
      have hI5 : Integrable (fun x ↦ Δ ^ 2 *
          (χ R x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x)) νp :=
        (((((hχ_sm R).continuous.mul ((continuous_apply B.iMinus).pow 2)).mul hw_cont).mul
          hf_sm.continuous).integrable_of_hasCompactSupport
          (((hχ_supp hR).mul_right.mul_right).mul_right)).const_mul (Δ ^ 2)
      have hI6 : Integrable (fun x ↦ coordPartial B.iMinus (χ R) x *
          (ψ x * coordPartial B.iMinus f x)) νp :=
        ((contDiff_coordPartial B.iMinus (hχ_sm R)).continuous.mul
          (hψ_sm.continuous.mul
            (contDiff_coordPartial B.iMinus hf_sm).continuous)).integrable_of_hasCompactSupport
          (hasCompactSupport_coordPartial B.iMinus (hχ_supp hR)).mul_right
      have h12 : Integrable _ νp := hDm.fun_add hI2
      have h123 : Integrable _ νp := h12.sub' hI3
      have h1234 : Integrable _ νp := h123.sub' hI4
      have h12345 : Integrable _ νp := h1234.sub' hI5
      rw [hpt, integral_add h12345 hI6, integral_sub h1234 hI5, integral_sub h123 hI4,
        integral_sub h12 hI3, integral_add hDm hI2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_coordPartial_compact B.iMinus B.TPlus_ne_zero hsm_xH hsp_xH,
        hPhi_ibp B.iMinus]
      have hcomb : (B.TPlus : ℝ)⁻¹ * ∫ x, x B.iMinus * (χ R x * x B.iMinus * Hf x) ∂νp -
          ∫ x, χ R x * Hf x ∂νp =
          -∫ x, χ R x * (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * Hf x ∂νp := by
        have hIA : Integrable (fun x ↦ χ R x * Hf x) νp :=
          ((hχ_sm R).continuous.mul hHf_sm.continuous).integrable_of_hasCompactSupport
            (hχ_supp hR).mul_right
        have hIB : Integrable (fun x ↦ (B.TPlus : ℝ)⁻¹ * (x B.iMinus *
            (χ R x * x B.iMinus * Hf x))) νp :=
          (((continuous_apply B.iMinus).fun_mul hsm_xH.continuous).integrable_of_hasCompactSupport
            hsp_xH.mul_left).const_mul _
        rw [← integral_const_mul, ← integral_sub hIB hIA, ← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hneg_phi : -∫ x, ((x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ R) x -
            coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x) * Phif x ∂νp =
          ∫ x, (coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x -
            (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ R) x) * Phif x ∂νp := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      linear_combination -(B.TMinus : ℝ) * (Δ * hcomb) + (B.TMinus : ℝ) * hneg_phi
    -- Combine all five terms in `2 * ∫ L₀ F * f = 0`
    have hgen_split : (fun x ↦ B.unscaledGeneratorAt 0 F x * f x) = fun x ↦
        (vecFieldAct B.A₀ F x * f x + B.τExt 0 * (coordPartial B.iPlus F x * f x)) +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x * f x +
        (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TMinus F x * f x +
          coordOrnsteinUhlenbeck B.iPlus B.TPlus F x * f x) := funext fun x ↦ by
      have hdr : vecFieldAct (B.driftAt 0) F x =
          vecFieldAct B.A₀ F x + B.τExt 0 * coordPartial B.iPlus F x := by
        rw [vecFieldAct_eq_fderiv _ (hF_sm.differentiable (by simp) x),
          vecFieldAct_eq_fderiv _ (hF_sm.differentiable (by simp) x),
          B.driftAt_apply, coordPartial_apply,
          (hF_sm.differentiable (by simp) x).lineDeriv_eq_fderiv,
          map_add, map_smul, smul_eq_mul]
      rw [B.unscaledGeneratorAt_apply, hdr]
      conv_rhs => rw [← Finset.sum_mul]
      ring
    have hIA₀ : Integrable (fun x ↦ vecFieldAct B.A₀ F x * f x) νp :=
      ((contDiff_vecFieldAct B.contDiff_A₀ hF_sm).continuous.mul
        hf_sm.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_vecFieldAct' B.A₀ hF_supp).mul_right
    have hIτ : Integrable (fun x ↦ B.τExt 0 * (coordPartial B.iPlus F x * f x)) νp :=
      (((contDiff_coordPartial B.iPlus hF_sm).continuous.mul
        hf_sm.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordPartial B.iPlus hF_supp).mul_right).const_mul _
    have hIXk : ∀ k : κ, Integrable
        (fun x ↦ vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x * f x) νp := fun k ↦
      ((contDiff_vecFieldAct (B.contDiff_X k)
        (contDiff_vecFieldAct (B.contDiff_X k) hF_sm)).continuous.mul
        hf_sm.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_vecFieldAct' (B.X k)
          (hasCompactSupport_vecFieldAct' (B.X k) hF_supp)).mul_right
    have hIX : Integrable (fun x ↦ (B.γ / 2) *
        ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x * f x) νp :=
      (integrable_finsetSum _ fun k _ ↦ hIXk k).const_mul _
    have hIOU : ∀ (i : ι) (T : ℝ≥0),
        Integrable (fun x ↦ coordOrnsteinUhlenbeck i T F x * f x) νp := fun i T ↦ by
      let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have h1 : ContDiff ℝ ∞ (coordOrnsteinUhlenbeck i T F) :=
        (contDiff_const.mul (contDiff_coordPartial i (contDiff_coordPartial i hF_sm))).sub
          (pi.contDiff.mul (contDiff_coordPartial i hF_sm))
      have hs : HasCompactSupport (coordOrnsteinUhlenbeck i T F) :=
        ((hasCompactSupport_coordPartial i
          (hasCompactSupport_coordPartial i hF_supp)).mul_left).sub
          ((hasCompactSupport_coordPartial i hF_supp).mul_left)
      exact (h1.continuous.mul hf_sm.continuous).integrable_of_hasCompactSupport hs.mul_right
    have hIbdry : Integrable (fun x ↦ (B.γTilde / 2) *
        (coordOrnsteinUhlenbeck B.iMinus B.TMinus F x * f x +
          coordOrnsteinUhlenbeck B.iPlus B.TPlus F x * f x)) νp :=
      ((hIOU B.iMinus B.TMinus).fun_add (hIOU B.iPlus B.TPlus)).const_mul _
    have hIAτ : Integrable _ νp := hIA₀.fun_add hIτ
    have hIAτX : Integrable _ νp := hIAτ.fun_add hIX
    rw [hgen_split, integral_add hIAτX hIbdry, integral_add hIAτ hIX, integral_add hIA₀ hIτ,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hIXk k,
      integral_add (hIOU B.iMinus B.TMinus) (hIOU B.iPlus B.TPlus),
      hT1, hT2, hT4, hT5] at h0
    simp_rw [hT3, Finset.sum_neg_distrib] at h0
    have hD_split : ∫ x, χ R x * wReg ε (f x) * D_dens x ∂νp =
        B.γ * ∑ k : κ,
          ∫ x, χ R x * wReg ε (f x) * ((vecFieldAct (B.X k) f x) ^ 2 / f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) *
          ∫ x, χ R x * wReg ε (f x) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x) ∂νp +
        B.γTilde * (B.TPlus : ℝ) *
          ∫ x, χ R x * wReg ε (f x) * ((coordPartial B.iPlus f x) ^ 2 / f x) ∂νp := by
      have hDk : ∀ k : κ, Integrable
          (fun x ↦ χ R x * wReg ε (f x) *
            ((vecFieldAct (B.X k) f x) ^ 2 / f x)) νp := fun k ↦
        (((hχ_sm R).continuous.mul hw_cont).mul
          (((contDiff_vecFieldAct (B.contDiff_X k) hf_sm).continuous.pow 2).div
            hf_sm.continuous fun x ↦ (hf_pos x).ne')).integrable_of_hasCompactSupport
          ((hχ_supp hR).mul_right.mul_right)
      have heq : (fun x ↦ χ R x * wReg ε (f x) * D_dens x) = fun x ↦
          B.γ * (∑ k : κ, χ R x * wReg ε (f x) * ((vecFieldAct (B.X k) f x) ^ 2 / f x)) +
          B.γTilde * (B.TMinus : ℝ) *
            (χ R x * wReg ε (f x) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x)) +
          B.γTilde * (B.TPlus : ℝ) *
            (χ R x * wReg ε (f x) * ((coordPartial B.iPlus f x) ^ 2 / f x)) := funext fun x ↦ by
        dsimp only [D_dens]; rw [← Finset.mul_sum]; ring
      have hDk_sum : Integrable _ νp :=
        (integrable_finsetSum Finset.univ fun k _ ↦ hDk k).const_mul B.γ
      rw [heq, integral_add (hDk_sum.fun_add (hDm.const_mul _)) (hDp.const_mul _),
        integral_add hDk_sum (hDm.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun k _ ↦ hDk k]
    rw [hD_split]
    have hdiv : B.τExt 0 / (B.TPlus : ℝ) = B.τExt 0 * (B.TPlus : ℝ)⁻¹ := div_eq_mul_inv _ _
    rw [hdiv]
    linarith
  -- Limit 1: R_m = m + 1 → ∞ at fixed ε ∈ (0, 1)
  have hlim_R : ∀ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      Integrable (fun x ↦ wReg ε (f x) * D_dens x) νp ∧
      ∫ x, wReg ε (f x) * D_dens x ∂νp =
        2 * (B.τExt 0 / (B.TPlus : ℝ)) * ∫ x, x B.iPlus * HReg ε (f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) * Δ *
          ∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg ε (f x) ∂νp +
        B.γTilde * (B.TMinus : ℝ) * Δ ^ 2 *
          ∫ x, (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp := by
    intro ε hε0 hε1
    let Rseq : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)
    have hRpos : ∀ m : ℕ, 0 < Rseq m := fun m ↦ by dsimp only [Rseq]; positivity
    have hRge1 : ∀ m : ℕ, 1 ≤ Rseq m := fun m ↦ by dsimp only [Rseq]; linarith
    have hχ_tend : ∀ x : ι → ℝ,
        Tendsto (fun m : ℕ ↦ χ (Rseq m) x) atTop (𝓝 1) := fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (∑ i : ι, (x i) ^ 2))
      filter_upwards [eventually_ge_atTop M] with m hm
      have hsq : ∑ i : ι, (x i) ^ 2 ≤ (Rseq m) ^ 2 := by
        have hm' : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (show Real.sqrt (∑ i : ι, (x i) ^ 2) ≤ Rseq m by dsimp only [Rseq]; linarith) 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact (hχ_one (hRpos m) x hsq).symm
    have hχ_der_tend : ∀ (i : ι) (x : ι → ℝ),
        Tendsto (fun m : ℕ ↦ coordPartial i (χ (Rseq m)) x) atTop (𝓝 0) ∧
        Tendsto (fun m : ℕ ↦ coordPartial i (coordPartial i (χ (Rseq m))) x) atTop (𝓝 0) :=
      fun i x ↦ by
        obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (∑ j : ι, (x j) ^ 2))
        have hev : ∀ᶠ m in atTop,
            coordPartial i (χ (Rseq m)) x = 0 ∧
            coordPartial i (coordPartial i (χ (Rseq m))) x = 0 := by
          filter_upwards [eventually_ge_atTop M] with m hm
          have hlt : ∑ j : ι, (x j) ^ 2 < (Rseq m) ^ 2 := by
            have hm' : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
            have h1 := pow_lt_pow_left₀
              (show Real.sqrt (∑ j : ι, (x j) ^ 2) < Rseq m by dsimp only [Rseq]; linarith)
              (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
          exact hχ_d0 (hRpos m) i x hlt
        exact ⟨tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.1.symm),
          tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.2.symm)⟩
    have hlog_pos : 0 ≤ -Real.log ε := by linarith [Real.log_neg hε0 hε1]
    have hHf_cont := (contDiff_HReg_comp hf_sm hf_pos hε0).continuous
    have hPhif_cont := (contDiff_PhiReg_comp hf_sm hf_pos hε0).continuous
    have hψ_cont := (contDiff_phiReg_comp hf_sm hf_pos hε0).continuous
    have hw_cont := continuous_wReg_comp hf_sm.continuous hf_pos hε0
    have hH_abs : ∀ x, |HReg ε (f x)| ≤ f x := fun x ↦ by
      rw [abs_of_nonneg (HReg_bounds hε0 hε1 (hf_pos x).le).1]
      exact (HReg_bounds hε0 hε1 (hf_pos x).le).2
    have hphi_abs : ∀ x, |phiReg ε (f x) * f x| ≤ (-Real.log ε) * f x := fun x ↦ by
      rw [abs_mul, abs_of_pos (hf_pos x)]
      exact mul_le_mul_of_nonneg_right (abs_phiReg_le hε0 hε1 (hf_pos x).le) (hf_pos x).le
    -- Dominated convergence for RHS terms
    have hR1 : Tendsto (fun m : ℕ ↦ ∫ x, χ (Rseq m) x * x B.iPlus * HReg ε (f x) ∂νp)
        atTop (𝓝 (∫ x, x B.iPlus * HReg ε (f x) ∂νp)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |x B.iPlus| * f x)
        (fun m ↦ (((hχ_sm (Rseq m)).continuous.mul
          (continuous_apply B.iPlus)).mul hHf_cont).aestronglyMeasurable)
        habs_xiP_int
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_bnd (Rseq m) x).1,
            abs_of_nonneg (HReg_bounds hε0 hε1 (hf_pos x).le).1]
          exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hχ_bnd (Rseq m) x).2)
            (HReg_bounds hε0 hε1 (hf_pos x).le).2
            (HReg_bounds hε0 hε1 (hf_pos x).le).1 (abs_nonneg _))
        (ae_of_all _ fun x ↦ by
          simpa using ((hχ_tend x).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hR2 : Tendsto (fun m : ℕ ↦
          ∫ x, χ (Rseq m) x * (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg ε (f x) ∂νp)
        atTop (𝓝 (∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg ε (f x) ∂νp)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (1 + (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x)
        (fun m ↦ (((hχ_sm (Rseq m)).continuous.mul
          (continuous_const.sub (((continuous_apply B.iMinus).pow 2).div_const _))).mul
          hHf_cont).aestronglyMeasurable)
        hdom2_int
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_bnd (Rseq m) x).1,
            abs_of_nonneg (HReg_bounds hε0 hε1 (hf_pos x).le).1]
          have h1 := (mul_le_of_le_one_left (abs_nonneg _) (hχ_bnd (Rseq m) x).2).trans (habs2 x)
          exact mul_le_mul h1 (HReg_bounds hε0 hε1 (hf_pos x).le).2
            (HReg_bounds hε0 hε1 (hf_pos x).le).1 (by positivity))
        (ae_of_all _ fun x ↦ by
          simpa using ((hχ_tend x).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hR3 : Tendsto (fun m : ℕ ↦
          ∫ x, χ (Rseq m) x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp)
        atTop (𝓝 (∫ x, (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (x B.iMinus) ^ 2 * f x)
        (fun m ↦ ((((hχ_sm (Rseq m)).continuous.mul ((continuous_apply B.iMinus).pow 2)).mul
          hw_cont).mul hf_sm.continuous).aestronglyMeasurable)
        hxiM2_int
        (fun m ↦ ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ χ (Rseq m) x * (x B.iMinus) ^ 2 * wReg ε (f x) * f x :=
            mul_nonneg (mul_nonneg (mul_nonneg (hχ_bnd (Rseq m) x).1 (sq_nonneg _))
              (wReg_nonneg hε0 hε1 (hf_pos x).le)) (hf_pos x).le
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have h2 : χ (Rseq m) x * (x B.iMinus) ^ 2 * wReg ε (f x) ≤ (x B.iMinus) ^ 2 :=
            (mul_le_of_le_one_right (mul_nonneg (hχ_bnd (Rseq m) x).1 (sq_nonneg _))
              (wReg_le_one hε0 hε1 (hf_pos x).le)).trans
              (mul_le_of_le_one_left (sq_nonneg _) (hχ_bnd (Rseq m) x).2)
          exact mul_le_mul_of_nonneg_right h2 (hf_pos x).le)
        (ae_of_all _ fun x ↦ by
          simpa using (((hχ_tend x).mul tendsto_const_nhds).mul tendsto_const_nhds).mul
            tendsto_const_nhds)
    -- Dominated convergence for the 4 remainder integrals → 0
    have hRem1 : Tendsto (fun m : ℕ ↦
          ∫ x, coordPartial B.iPlus (χ (Rseq m)) x *
            (phiReg ε (f x) * f x - HReg ε (f x)) ∂νp)
        atTop (𝓝 0) := by
      rw [← integral_zero (ι → ℝ) ℝ (μ := νp)]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ C * ((-Real.log ε + 1) * f x))
        (fun m ↦ ((contDiff_coordPartial B.iPlus (hχ_sm (Rseq m))).continuous.mul
          ((hψ_cont.mul hf_sm.continuous).sub hHf_cont)).aestronglyMeasurable)
        ((hf_int.const_mul _).const_mul _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hd1 : |coordPartial B.iPlus (χ (Rseq m)) x| ≤ C :=
            (hχ_der (hRpos m) B.iPlus x).1.trans (div_le_self hC_nn (hRge1 m))
          have hd2 : |phiReg ε (f x) * f x - HReg ε (f x)| ≤ (-Real.log ε + 1) * f x := by
            have h1 := abs_sub (phiReg ε (f x) * f x) (HReg ε (f x))
            linarith [hphi_abs x, hH_abs x]
          exact mul_le_mul hd1 hd2 (abs_nonneg _) hC_nn)
        (ae_of_all _ fun x ↦ by
          simpa using (hχ_der_tend B.iPlus x).1.mul tendsto_const_nhds)
    have hRem2 : Tendsto (fun m : ℕ ↦
          ∫ x, ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
            x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x) * PhiReg ε (f x) ∂νp)
        atTop (𝓝 0) := by
      rw [← integral_zero (ι → ℝ) ℝ (μ := νp)]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (((B.TPlus : ℝ) + 1) * C * (-Real.log ε)) * f x)
        (fun m ↦ by
          have hc2 := (contDiff_coordPartial B.iPlus
            (contDiff_coordPartial B.iPlus (hχ_sm (Rseq m)))).continuous
          have hc1 := (contDiff_coordPartial B.iPlus (hχ_sm (Rseq m))).continuous
          exact (((continuous_const.mul hc2).sub
            ((continuous_apply B.iPlus).fun_mul hc1)).mul hPhif_cont).aestronglyMeasurable)
        (hf_int.const_mul _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x| ≤ C :=
            (hχ_der (hRpos m) B.iPlus x).2.2.trans
              (div_le_self hC_nn (by nlinarith [hRge1 m]))
          have h2 : |x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x| ≤ C :=
            (hχ_der (hRpos m) B.iPlus x).2.1
          have h3 : |(B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x -
              x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x| ≤ ((B.TPlus : ℝ) + 1) * C := by
            have hab := abs_sub ((B.TPlus : ℝ) *
                coordPartial B.iPlus (coordPartial B.iPlus (χ (Rseq m))) x)
              (x B.iPlus * coordPartial B.iPlus (χ (Rseq m)) x)
            rw [abs_mul, abs_of_pos hTp_pos] at hab; nlinarith
          calc _ ≤ (((B.TPlus : ℝ) + 1) * C) * ((-Real.log ε) * f x) :=
                mul_le_mul h3 (abs_PhiReg_le hε0 hε1 (hf_pos x).le) (abs_nonneg _) (by positivity)
            _ = (((B.TPlus : ℝ) + 1) * C * (-Real.log ε)) * f x := by ring)
        (ae_of_all _ fun x ↦ by
          simpa using ((tendsto_const_nhds.mul (hχ_der_tend B.iPlus x).2).sub
            (tendsto_const_nhds.mul (hχ_der_tend B.iPlus x).1)).mul tendsto_const_nhds)
    have hRem3 : Tendsto (fun m : ℕ ↦
          ∫ x, (x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x) *
            (HReg ε (f x) + phiReg ε (f x) * f x) ∂νp)
        atTop (𝓝 0) := by
      rw [← integral_zero (ι → ℝ) ℝ (μ := νp)]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (C * (1 + -Real.log ε)) * f x)
        (fun m ↦ (((continuous_apply B.iMinus).fun_mul
          (contDiff_coordPartial B.iMinus (hχ_sm (Rseq m))).continuous).mul
          (hHf_cont.add (hψ_cont.mul hf_sm.continuous))).aestronglyMeasurable)
        (hf_int.const_mul _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x| ≤ C :=
            (hχ_der (hRpos m) B.iMinus x).2.1
          have h2 : |HReg ε (f x) + phiReg ε (f x) * f x| ≤ (1 + -Real.log ε) * f x := by
            have hab := abs_add_le (HReg ε (f x)) (phiReg ε (f x) * f x)
            linarith [hH_abs x, hphi_abs x]
          calc _ ≤ C * ((1 + -Real.log ε) * f x) := mul_le_mul h1 h2 (abs_nonneg _) hC_nn
            _ = (C * (1 + -Real.log ε)) * f x := by ring)
        (ae_of_all _ fun x ↦ by
          simpa using (tendsto_const_nhds.mul (hχ_der_tend B.iMinus x).1).mul tendsto_const_nhds)
    have hRem4 : Tendsto (fun m : ℕ ↦
          ∫ x, (coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
            (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ (Rseq m)) x) *
              PhiReg ε (f x) ∂νp)
        atTop (𝓝 0) := by
      rw [← integral_zero (ι → ℝ) ℝ (μ := νp)]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ((1 + (B.TPlus : ℝ)⁻¹) * C * (-Real.log ε)) * f x)
        (fun m ↦ (((contDiff_coordPartial B.iMinus
          (contDiff_coordPartial B.iMinus (hχ_sm (Rseq m)))).continuous.sub
          (((continuous_apply B.iMinus).div_const _).mul
            (contDiff_coordPartial B.iMinus (hχ_sm (Rseq m))).continuous)).mul
          hPhif_cont).aestronglyMeasurable)
        (hf_int.const_mul _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x| ≤ C :=
            (hχ_der (hRpos m) B.iMinus x).2.2.trans
              (div_le_self hC_nn (by nlinarith [hRge1 m]))
          have h2 : |(x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ (Rseq m)) x| ≤
              (B.TPlus : ℝ)⁻¹ * C := by
            rw [show (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ (Rseq m)) x =
                (B.TPlus : ℝ)⁻¹ * (x B.iMinus * coordPartial B.iMinus (χ (Rseq m)) x) by ring,
              abs_mul, abs_of_pos (inv_pos.mpr hTp_pos)]
            exact mul_le_mul_of_nonneg_left (hχ_der (hRpos m) B.iMinus x).2.1
              (inv_pos.mpr hTp_pos).le
          have h3 : |coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x -
              (x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ (Rseq m)) x| ≤
              (1 + (B.TPlus : ℝ)⁻¹) * C := by
            have hab := abs_sub (coordPartial B.iMinus (coordPartial B.iMinus (χ (Rseq m))) x)
              ((x B.iMinus / (B.TPlus : ℝ)) * coordPartial B.iMinus (χ (Rseq m)) x)
            linarith
          calc _ ≤ ((1 + (B.TPlus : ℝ)⁻¹) * C) * ((-Real.log ε) * f x) :=
                mul_le_mul h3 (abs_PhiReg_le hε0 hε1 (hf_pos x).le) (abs_nonneg _) (by positivity)
            _ = ((1 + (B.TPlus : ℝ)⁻¹) * C * (-Real.log ε)) * f x := by ring)
        (ae_of_all _ fun x ↦ by
          simpa using ((hχ_der_tend B.iMinus x).2.sub
            (tendsto_const_nhds.mul (hχ_der_tend B.iMinus x).1)).mul tendsto_const_nhds)
    let Lε : ℝ :=
      2 * (B.τExt 0 / (B.TPlus : ℝ)) * ∫ x, x B.iPlus * HReg ε (f x) ∂νp +
      B.γTilde * (B.TMinus : ℝ) * Δ *
        ∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg ε (f x) ∂νp +
      B.γTilde * (B.TMinus : ℝ) * Δ ^ 2 *
        ∫ x, (x B.iMinus) ^ 2 * wReg ε (f x) * f x ∂νp
    have hLHS_tend : Tendsto
        (fun m : ℕ ↦ ∫ x, χ (Rseq m) x * wReg ε (f x) * D_dens x ∂νp)
        atTop (𝓝 Lε) := by
      have hmain := (((tendsto_const_nhds (x := 2 * (B.τExt 0 / (B.TPlus : ℝ)))).mul hR1).add
        ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ) * Δ)).mul hR2)).add
        ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ) * Δ ^ 2)).mul hR3)
      have hrem := ((((tendsto_const_nhds (x := 2 * B.τExt 0)).mul hRem1).add
        ((tendsto_const_nhds (x := B.γTilde)).mul hRem2)).add
        ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ) * Δ)).mul hRem3)).add
        ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ))).mul hRem4)
      have hRHS_tend := hmain.add hrem
      simp only [mul_zero, add_zero] at hRHS_tend
      exact hRHS_tend.congr fun m ↦ (hcut_id hε0 hε1 (hRpos m)).symm
    -- Fatou gives wReg ε (f) * D_dens ∈ L¹(νp)
    have hD_w_int : Integrable (fun x ↦ wReg ε (f x) * D_dens x) νp := by
      have hlin_le :
          ∫⁻ x, ENNReal.ofReal (wReg ε (f x) * D_dens x) ∂νp ≤ ENNReal.ofReal Lε := by
        have hfat := lintegral_liminf_le (μ := νp) (u := atTop)
          (f := fun m x ↦ ENNReal.ofReal (χ (Rseq m) x * wReg ε (f x) * D_dens x))
          (fun m ↦ (((hχ_sm (Rseq m)).continuous.mul hw_cont).mul
            hD_cont).measurable.ennreal_ofReal)
        have hpt : ∀ x,
            liminf (fun m ↦ ENNReal.ofReal (χ (Rseq m) x * wReg ε (f x) * D_dens x)) atTop =
              ENNReal.ofReal (wReg ε (f x) * D_dens x) := fun x ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp
            (by simpa using ((hχ_tend x).mul tendsto_const_nhds).mul tendsto_const_nhds)).liminf_eq
        simp_rw [hpt] at hfat
        have hlin_eq : ∀ m : ℕ,
            ∫⁻ x, ENNReal.ofReal (χ (Rseq m) x * wReg ε (f x) * D_dens x) ∂νp =
              ENNReal.ofReal
                (∫ x, χ (Rseq m) x * wReg ε (f x) * D_dens x ∂νp) := fun m ↦ by
          have hint_m : Integrable (fun x ↦ χ (Rseq m) x * wReg ε (f x) * D_dens x) νp :=
            (((hχ_sm (Rseq m)).continuous.mul hw_cont).mul
              hD_cont).integrable_of_hasCompactSupport ((hχ_supp (hRpos m)).mul_right.mul_right)
          exact (ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun x ↦
            mul_nonneg (mul_nonneg (hχ_bnd (Rseq m) x).1 (wReg_nonneg hε0 hε1 (hf_pos x).le))
              (hD_nn x))).symm
        simp_rw [hlin_eq] at hfat
        have hlim : liminf (fun m : ℕ ↦ ENNReal.ofReal
            (∫ x, χ (Rseq m) x * wReg ε (f x) * D_dens x ∂νp)) atTop = ENNReal.ofReal Lε :=
          ((ENNReal.continuous_ofReal.tendsto Lε).comp hLHS_tend).liminf_eq
        rwa [hlim] at hfat
      refine ⟨(hw_cont.mul hD_cont).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
        mul_nonneg (wReg_nonneg hε0 hε1 (hf_pos x).le) (hD_nn x))]
      exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
    have hLHS_dct : Tendsto (fun m : ℕ ↦ ∫ x, χ (Rseq m) x * wReg ε (f x) * D_dens x ∂νp)
        atTop (𝓝 (∫ x, wReg ε (f x) * D_dens x ∂νp)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ wReg ε (f x) * D_dens x)
        (fun m ↦ (((hχ_sm (Rseq m)).continuous.mul hw_cont).mul hD_cont).aestronglyMeasurable)
        hD_w_int
        (fun m ↦ ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ χ (Rseq m) x * wReg ε (f x) * D_dens x :=
            mul_nonneg (mul_nonneg (hχ_bnd (Rseq m) x).1 (wReg_nonneg hε0 hε1 (hf_pos x).le))
              (hD_nn x)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_assoc]
          exact mul_le_of_le_one_left
            (mul_nonneg (wReg_nonneg hε0 hε1 (hf_pos x).le) (hD_nn x)) (hχ_bnd (Rseq m) x).2)
        (ae_of_all _ fun x ↦ by
          simpa using ((hχ_tend x).mul tendsto_const_nhds).mul tendsto_const_nhds)
    exact ⟨hD_w_int, tendsto_nhds_unique hLHS_dct hLHS_tend⟩
  -- Limit 2: ε_n = (n + 2)⁻¹ → 0
  let εseq : ℕ → ℝ := fun n ↦ ((n + 2 : ℝ)⁻¹)
  have hε0 : ∀ n : ℕ, 0 < εseq n := fun n ↦ by dsimp only [εseq]; positivity
  have hε1 : ∀ n : ℕ, εseq n < 1 := fun n ↦ by
    dsimp only [εseq]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hE1 : Tendsto (fun n : ℕ ↦ ∫ x, x B.iPlus * HReg (εseq n) (f x) ∂νp)
      atTop (𝓝 (∫ x, x B.iPlus * f x ∂νp)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |x B.iPlus| * f x)
      (fun n ↦ ((continuous_apply B.iPlus).fun_mul
        (contDiff_HReg_comp hf_sm hf_pos (hε0 n)).continuous).aestronglyMeasurable)
      habs_xiP_int
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (HReg_bounds (hε0 n) (hε1 n) (hf_pos x).le).1]
        exact mul_le_mul_of_nonneg_left (HReg_bounds (hε0 n) (hε1 n) (hf_pos x).le).2
          (abs_nonneg _))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (tendsto_HReg (hf_pos x)))
  have hE2 : Tendsto (fun n : ℕ ↦
        ∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * HReg (εseq n) (f x) ∂νp)
      atTop (𝓝 (∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x ∂νp)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (1 + (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x)
      (fun n ↦ ((continuous_const.sub (((continuous_apply B.iMinus).pow 2).div_const _)).mul
        (contDiff_HReg_comp hf_sm hf_pos (hε0 n)).continuous).aestronglyMeasurable)
      hdom2_int
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (HReg_bounds (hε0 n) (hε1 n) (hf_pos x).le).1]
        exact mul_le_mul (habs2 x) (HReg_bounds (hε0 n) (hε1 n) (hf_pos x).le).2
          (HReg_bounds (hε0 n) (hε1 n) (hf_pos x).le).1 (by positivity))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (tendsto_HReg (hf_pos x)))
  have hE3 : Tendsto (fun n : ℕ ↦ ∫ x, (x B.iMinus) ^ 2 * wReg (εseq n) (f x) * f x ∂νp)
      atTop (𝓝 (∫ x, (x B.iMinus) ^ 2 * f x ∂νp)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (x B.iMinus) ^ 2 * f x)
      (fun n ↦ ((((continuous_apply B.iMinus).pow 2).mul
        (continuous_wReg_comp hf_sm.continuous hf_pos (hε0 n))).mul
        hf_sm.continuous).aestronglyMeasurable)
      hxiM2_int
      (fun n ↦ ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ (x B.iMinus) ^ 2 * wReg (εseq n) (f x) * f x :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (wReg_nonneg (hε0 n) (hε1 n) (hf_pos x).le))
            (hf_pos x).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) (wReg_le_one (hε0 n) (hε1 n) (hf_pos x).le))
          (hf_pos x).le)
      (ae_of_all _ fun x ↦ by
        simpa using (tendsto_const_nhds.mul (tendsto_wReg (hf_pos x))).mul tendsto_const_nhds)
  let RHS_final : ℝ :=
    2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_ss) +
      B.γTilde * Δ * ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_ss)
  have hRHS_lim_eq :
      2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus * f x ∂νp) +
        B.γTilde * (B.TMinus : ℝ) * Δ *
          (∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x ∂νp) +
        B.γTilde * (B.TMinus : ℝ) * Δ ^ 2 * (∫ x, (x B.iMinus) ^ 2 * f x ∂νp) =
      RHS_final := by
    have h1 : ∫ x, x B.iPlus ∂μ_ss = ∫ x, x B.iPlus * f x ∂νp :=
      (hpoly_all (continuous_apply B.iPlus)
        (isAdmissibleObservable_eval B.iPlus).hasPolynomialGrowth).2.2
    have h2 : ∫ x, (x B.iMinus) ^ 2 ∂μ_ss = ∫ x, (x B.iMinus) ^ 2 * f x ∂νp :=
      (hpoly_all ((continuous_apply B.iMinus).pow 2)
        (isAdmissibleObservable_eval_sq B.iMinus).hasPolynomialGrowth).2.2
    have h3 : ∫ x, (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x ∂νp =
        1 - (B.TPlus : ℝ)⁻¹ * (∫ x, (x B.iMinus) ^ 2 * f x ∂νp) := by
      have heq : (fun x ↦ (1 - (x B.iMinus) ^ 2 / (B.TPlus : ℝ)) * f x) =
          fun x ↦ f x - (B.TPlus : ℝ)⁻¹ * ((x B.iMinus) ^ 2 * f x) :=
        funext fun x ↦ by ring
      rw [heq, integral_sub hf_int (hxiM2_int.const_mul _), integral_const_mul, hf_mass]
    rw [h3]; dsimp only [RHS_final]; rw [h1, h2]
    have hΔ_id : (B.TMinus : ℝ) * Δ * (Δ - (B.TPlus : ℝ)⁻¹) = -Δ := by
      dsimp only [Δ]; field_simp [hTm_pos.ne', hTp_pos.ne']; ring
    linear_combination B.γTilde * (∫ x, (x B.iMinus) ^ 2 * f x ∂νp) * hΔ_id
  have hLHS2_tend : Tendsto (fun n : ℕ ↦ ∫ x, wReg (εseq n) (f x) * D_dens x ∂νp)
      atTop (𝓝 RHS_final) := by
    have h := (((tendsto_const_nhds (x := 2 * (B.τExt 0 / (B.TPlus : ℝ)))).mul hE1).add
      ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ) * Δ)).mul hE2)).add
      ((tendsto_const_nhds (x := B.γTilde * (B.TMinus : ℝ) * Δ ^ 2)).mul hE3)
    rw [hRHS_lim_eq] at h
    exact h.congr fun n ↦ (hlim_R (hε0 n) (hε1 n)).2.symm
  -- Fatou gives D_dens ∈ L¹(νp)
  have hD_int : Integrable D_dens νp := by
    have hlin_le : ∫⁻ x, ENNReal.ofReal (D_dens x) ∂νp ≤ ENNReal.ofReal RHS_final := by
      have hfat := lintegral_liminf_le (μ := νp) (u := atTop)
        (f := fun n x ↦ ENNReal.ofReal (wReg (εseq n) (f x) * D_dens x))
        (fun n ↦ ((continuous_wReg_comp hf_sm.continuous hf_pos (hε0 n)).mul
          hD_cont).measurable.ennreal_ofReal)
      have hpt : ∀ x, liminf (fun n ↦ ENNReal.ofReal (wReg (εseq n) (f x) * D_dens x))
          atTop = ENNReal.ofReal (D_dens x) := fun x ↦
        ((ENNReal.continuous_ofReal.tendsto _).comp
          (by simpa using (tendsto_wReg (hf_pos x)).mul tendsto_const_nhds)).liminf_eq
      simp_rw [hpt] at hfat
      have hlin_eq : ∀ n : ℕ,
          ∫⁻ x, ENNReal.ofReal (wReg (εseq n) (f x) * D_dens x) ∂νp =
            ENNReal.ofReal (∫ x, wReg (εseq n) (f x) * D_dens x ∂νp) := fun n ↦
        (ofReal_integral_eq_lintegral_ofReal (hlim_R (hε0 n) (hε1 n)).1
          (ae_of_all _ fun x ↦
            mul_nonneg (wReg_nonneg (hε0 n) (hε1 n) (hf_pos x).le) (hD_nn x))).symm
      simp_rw [hlin_eq] at hfat
      have hlim : liminf (fun n : ℕ ↦ ENNReal.ofReal
          (∫ x, wReg (εseq n) (f x) * D_dens x ∂νp)) atTop = ENNReal.ofReal RHS_final :=
        ((ENNReal.continuous_ofReal.tendsto RHS_final).comp hLHS2_tend).liminf_eq
      rwa [hlim] at hfat
    refine ⟨hD_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hD_nn)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  have hD_eq : ∫ x, D_dens x ∂νp = RHS_final := by
    have hdct : Tendsto (fun n : ℕ ↦ ∫ x, wReg (εseq n) (f x) * D_dens x ∂νp)
        atTop (𝓝 (∫ x, D_dens x ∂νp)) := by
      refine tendsto_integral_of_dominated_convergence D_dens
        (fun n ↦ (hlim_R (hε0 n) (hε1 n)).1.aestronglyMeasurable)
        hD_int
        (fun n ↦ ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ wReg (εseq n) (f x) * D_dens x :=
            mul_nonneg (wReg_nonneg (hε0 n) (hε1 n) (hf_pos x).le) (hD_nn x)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact mul_le_of_le_one_left (hD_nn x) (wReg_le_one (hε0 n) (hε1 n) (hf_pos x).le))
        (ae_of_all _ fun x ↦ by simpa using (tendsto_wReg (hf_pos x)).mul tendsto_const_nhds)
    exact tendsto_nhds_unique hdct hLHS2_tend
  -- Extract individual Fisher / Dirichlet integrabilities from D_dens ∈ L¹(νp)
  have hfish_p : Integrable (fun x ↦ (coordPartial B.iPlus f x) ^ 2 / f x) νp := by
    have hcoeff : 0 < B.γTilde * (B.TPlus : ℝ) := mul_pos B.γTilde_pos hTp_pos
    refine integrable_of_nonneg_le_integrable
      (((contDiff_coordPartial B.iPlus hf_sm).continuous.pow 2).div
        hf_sm.continuous fun x ↦ (hf_pos x).ne')
      (fun x ↦ div_nonneg (sq_nonneg _) (hf_pos x).le)
      (hD_int.const_mul (B.γTilde * (B.TPlus : ℝ))⁻¹) fun x ↦ ?_
    have hle : B.γTilde * (B.TPlus : ℝ) *
        ((coordPartial B.iPlus f x) ^ 2 / f x) ≤ D_dens x := by
      dsimp only [D_dens]; linarith [hD1_nn x, hD2_nn x]
    have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hcoeff).le
    rwa [inv_mul_cancel_left₀ hcoeff.ne'] at hm
  have hbulk_k : ∀ k : κ,
      Integrable (fun x ↦ (vecFieldAct (B.X k) f x) ^ 2 / f x) νp := fun k ↦ by
    refine integrable_of_nonneg_le_integrable
      (((contDiff_vecFieldAct (B.contDiff_X k) hf_sm).continuous.pow 2).div
        hf_sm.continuous fun x ↦ (hf_pos x).ne')
      (fun x ↦ div_nonneg (sq_nonneg _) (hf_pos x).le)
      (hD_int.const_mul B.γ⁻¹) fun x ↦ ?_
    have hle : B.γ * ((vecFieldAct (B.X k) f x) ^ 2 / f x) ≤ D_dens x := by
      have hsum : (vecFieldAct (B.X k) f x) ^ 2 / f x ≤
          ∑ k' : κ, (vecFieldAct (B.X k') f x) ^ 2 / f x :=
        Finset.single_le_sum (f := fun k' : κ ↦ (vecFieldAct (B.X k') f x) ^ 2 / f x)
          (fun k' _ ↦ div_nonneg (sq_nonneg _) (hf_pos x).le) (Finset.mem_univ k)
      have h1 := mul_le_mul_of_nonneg_left hsum hγ.le
      dsimp only [D_dens]; linarith [hD2_nn x, hD3_nn x]
    have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hγ).le
    rwa [inv_mul_cancel_left₀ hγ.ne'] at hm
  have hfish_m_p : Integrable (fun x ↦ (coordPartial B.iMinus h x) ^ 2 / h x * r x) νp := by
    have hcoeff : 0 < B.γTilde * (B.TMinus : ℝ) := mul_pos B.γTilde_pos hTm_pos
    refine integrable_of_nonneg_le_integrable
      ((((contDiff_coordPartial B.iMinus hh_sm).continuous.pow 2).div
        hh_sm.continuous fun x ↦ (hh_pos x).ne').mul hr_sm.continuous)
      (fun x ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hh_pos x).le) (hr_pos x).le)
      (hD_int.const_mul (B.γTilde * (B.TMinus : ℝ))⁻¹) fun x ↦ ?_
    have hle : B.γTilde * (B.TMinus : ℝ) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x) ≤
        D_dens x := by
      dsimp only [D_dens]; linarith [hD1_nn x, hD3_nn x]
    have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hcoeff).le
    rwa [inv_mul_cancel_left₀ hcoeff.ne'] at hm
  have hfish_m : Integrable (fun x ↦ (coordPartial B.iMinus h x) ^ 2 / h x) νm :=
    (integrable_gaussianRefMeasure_iff_mul_ratio B.TMinus_ne_zero B.TPlus_ne_zero _).mpr hfish_m_p
  -- Identify ∫ D_dens ∂νp = B.totalDissipation f
  have htot_eq : B.totalDissipation f = RHS_final := by
    rw [← hD_eq, B.totalDissipation_apply]
    have hbulk_int : Integrable
        (fun x ↦ B.γ * ∑ k : κ, (vecFieldAct (B.X k) f x) ^ 2 / f x) νp :=
      (integrable_finsetSum _ fun k _ ↦ hbulk_k k).const_mul _
    rw [show D_dens = fun x ↦
        (B.γ * ∑ k : κ, (vecFieldAct (B.X k) f x) ^ 2 / f x +
          B.γTilde * (B.TMinus : ℝ) * ((coordPartial B.iMinus h x) ^ 2 / h x * r x)) +
          B.γTilde * (B.TPlus : ℝ) * ((coordPartial B.iPlus f x) ^ 2 / f x) from rfl,
      integral_add (hbulk_int.fun_add (hfish_m_p.const_mul _)) (hfish_p.const_mul _),
      integral_add hbulk_int (hfish_m_p.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hbulk_k k]
    simp only [dirichletDissipation_apply, coordFisherInfo_apply, tiltedCoordFisherInfo_apply]
    rw [integral_gaussianRefMeasure_eq_integral_mul_ratio B.TMinus_ne_zero B.TPlus_ne_zero]
  exact ⟨⟨hstat.1, hf_sm, hf_pos, hf_mass, hμ_wd, hpoly_all, hfish_p, hbulk_k, hfish_m,
    fun hadm ↦ (hstat.2 hadm).2⟩, htot_eq⟩

end MainEntropyBalance

end ProbabilityTheory
