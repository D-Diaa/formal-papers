module

public import PaperLib.Analysis.RotationalWaterWaves.StripProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral-Gap Orthogonal Remainder $H^1$ Decay

Proves super-$\lambda_1$ unit-box $H^1$ exponential decay for the principal-mode remainder
$f(q, p) = h(q, p) - H(p; s) - a \varphi_1(p) e^{-\lambda_1 q}$ using the orthogonal flux-energy
identity, the principal Sturm–Liouville spectral gap, and the two-sided Gronwall bound.

## Main declarations

- `WaterWave.exists_principal_mode_H1_remainder`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section OrthogonalRemainder

private noncomputable def orthoN1 (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p

private noncomputable def orthoAlpha (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  (orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1,
    (h q p - laminarStripHeight (vorticityPrimitive ω) s q p) * φ p /
      laminarDerivProfile (vorticityPrimitive ω) s p

private noncomputable def orthoAlpha' (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  (orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1,
    stripDerivQ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p

private noncomputable def orthoRem (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (h q p - laminarStripHeight (vorticityPrimitive ω) s q p) - orthoAlpha ω s φ h q * φ p

private noncomputable def orthoRemQ (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  stripDerivQ h q p - orthoAlpha' ω s φ h q * φ p

private noncomputable def orthoRemP (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) -
    orthoAlpha ω s φ h q * derivWithin φ (Icc (0 : ℝ) 1) p

private noncomputable def orthoJP (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ p in (0 : ℝ)..1,
    orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
      laminarDerivProfile (vorticityPrimitive ω) s p) -
    (∫ p in (0 : ℝ)..1,
      orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p)

private noncomputable def orthoJP' (ω : ℝ → ℝ) (s : ℝ) (φ : ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ p in (0 : ℝ)..1,
    orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) +
    ((∫ p in (0 : ℝ)..1,
        orthoRemP ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) -
      orthoRem ω s φ h q 1 ^ 2) -
    (∫ p in (0 : ℝ)..1,
      (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
        orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p))

private lemma weighted_young_le {ε H M u v : ℝ} (hε : 0 < ε) (hH : 0 < H) (hHM : H ≤ M) :
    |u * v| ≤ ε * (u ^ 2 / H) + (M / (4 * ε)) * v ^ 2 := by
  rw [abs_mul]
  have hsq := sq_nonneg (2 * ε * |u| - H * |v|)
  have h1 : |u| * |v| ≤ ε * (u ^ 2 / H) + (H / (4 * ε)) * v ^ 2 := by
    have hmul : (4 * ε * H) * (|u| * |v|) ≤
        (4 * ε * H) * (ε * (u ^ 2 / H) + (H / (4 * ε)) * v ^ 2) := by
      have hid : (4 * ε * H) * (ε * (u ^ 2 / H) + (H / (4 * ε)) * v ^ 2) =
          4 * ε ^ 2 * u ^ 2 + H ^ 2 * v ^ 2 := by
        rw [mul_add,
          show (4 * ε * H) * (ε * (u ^ 2 / H)) = 4 * ε ^ 2 * u ^ 2 * (H / H) by ring,
          div_self hH.ne', mul_one,
          show (4 * ε * H) * (H / (4 * ε) * v ^ 2) =
            H ^ 2 * v ^ 2 * ((4 * ε) / (4 * ε)) by ring,
          div_self (by positivity : (4 * ε) ≠ 0), mul_one]
      rw [hid]; nlinarith [sq_abs u, sq_abs v]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hM : (H / (4 * ε)) * v ^ 2 ≤ (M / (4 * ε)) * v ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHM (by positivity)) (sq_nonneg _)
  linarith

private lemma abs_integral_weighted_le {f g H : ℝ → ℝ} {Mf Mg mH : ℝ}
    (hf_c : ContinuousOn f (Icc (0 : ℝ) 1)) (hg_c : ContinuousOn g (Icc (0 : ℝ) 1))
    (hH_c : ContinuousOn H (Icc (0 : ℝ) 1)) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hmH : 0 < mH)
    (hf_bd : ∀ p ∈ Icc (0 : ℝ) 1, |f p| ≤ Mf)
    (hg_bd : ∀ p ∈ Icc (0 : ℝ) 1, |g p| ≤ Mg)
    (hH_lb : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ H p) :
    |∫ p in (0 : ℝ)..1, f p * g p / H p| ≤ Mf * Mg / mH := by
  have hn : |∫ p in (0 : ℝ)..1, f p * g p / H p| ≤
      ∫ p in (0 : ℝ)..1, |f p * g p / H p| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun p ↦ f p * g p / H p) zero_le_one
  have hi : IntervalIntegrable (fun p ↦ |f p * g p / H p|) volume 0 1 :=
    (((hf_c.mul hg_c).div hH_c fun p hp ↦
      (hmH.trans_le (hH_lb p hp)).ne').abs).intervalIntegrable_of_Icc zero_le_one
  have hm := intervalIntegral.integral_mono_on zero_le_one hi
    (intervalIntegrable_const (c := Mf * Mg / mH)) fun p hp ↦ by
      rw [abs_div, abs_mul, abs_of_pos (hmH.trans_le (hH_lb p hp))]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (hf_bd p hp) (hg_bd p hp) (abs_nonneg _) hMf) hmH (hH_lb p hp)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hm
  exact hn.trans hm

/-- Exact orthogonal energy decomposition identities for
$w_\perp(q, p) = w(q, p) - \alpha(q) \varphi(p)$. -/
private lemma orthogonal_fluxEnergy_identities {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    (∀ q : ℝ, HasDerivAt (orthoJP ω s φ h) (orthoJP' ω s φ h q) q) ∧
    (∀ q : ℝ, ∫ p in (0 : ℝ)..1,
      orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p = 0) := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hN₁_pos : 0 < orthoN1 ω s φ := hpe.robin.pos_weighted_sq_integral hΩ hs
  have hcd_h := hh.memStripC2Holder.contDiffOn
  let w : ℝ → ℝ → ℝ :=
    fun q p ↦ h q p - laminarStripHeight (vorticityPrimitive ω) s q p
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hcw := hcd_w.continuousOn
  have hcwq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  have hcwp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 -
      laminarDerivProfile (vorticityPrimitive ω) s z.2) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one (hcd_h.of_le one_le_two)).sub
      (hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2)
  obtain ⟨hcF1, hcF2, _, _, hcA, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  let g₁ : ℝ → ℝ := fun q ↦
    (orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1, djFlux1 (vorticityPrimitive ω) s h q p * φ p
  let g₂ : ℝ → ℝ := fun q ↦
    (orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1,
      djFlux2 (vorticityPrimitive ω) s h q p * derivWithin φ (Icc (0 : ℝ) 1) p
  have hode : (∀ q : ℝ, HasDerivAt (orthoAlpha ω s φ h) (orthoAlpha' ω s φ h q) q) ∧
      (∀ q : ℝ, orthoAlpha' ω s φ h q - g₁ q =
        (orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p) ∧
      (∀ q : ℝ, HasDerivAt (fun q' ↦ orthoAlpha' ω s φ h q' - g₁ q')
        (lam ^ 2 * orthoAlpha ω s φ h q - g₂ q) q) :=
    principal_mode_ode hω hs hbern hpe hh
  obtain ⟨hα_d, hα'g₁, h2nd⟩ := hode
  have horth : ∀ q : ℝ, ∫ p in (0 : ℝ)..1,
      orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p = 0 := by
    intro q
    have hslice_w : ContinuousOn (fun p ↦ w q p) (Icc (0 : ℝ) 1) :=
      hcw.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hi1 : IntervalIntegrable
        (fun p ↦ w q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p) volume 0 1 :=
      ((hslice_w.mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ orthoAlpha ω s φ h q *
        (φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)) volume 0 1 :=
      (((hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
          (orthoAlpha ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hcongr : (∫ p in (0 : ℝ)..1,
        orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p) =
        (∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p) -
          orthoAlpha ω s φ h q * orthoN1 ω s φ := by
      rw [show orthoAlpha ω s φ h q * orthoN1 ω s φ =
          ∫ p in (0 : ℝ)..1, orthoAlpha ω s φ h q *
            (φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) by
          rw [intervalIntegral.integral_const_mul]; rfl,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      dsimp only [orthoRem, w]; ring
    rw [hcongr]
    have hNα : orthoAlpha ω s φ h q * orthoN1 ω s φ =
        ∫ p in (0 : ℝ)..1, w q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p := by
      dsimp only [orthoAlpha, w]
      rw [mul_comm ((orthoN1 ω s φ)⁻¹ * _), ← mul_assoc,
        mul_inv_cancel₀ hN₁_pos.ne', one_mul]
    rw [hNα, sub_self]
  let J : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, w q p * djDivA h q p
  have hJP_eq : ∀ q : ℝ, orthoJP ω s φ h q =
      J q - orthoN1 ω s φ * (orthoAlpha ω s φ h q * (orthoAlpha' ω s φ h q - g₁ q)) := by
    intro q
    have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry F) closedUnitStrip →
        ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
      hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hwP_c : ContinuousOn (fun p ↦ orthoRem ω s φ h q p) (Icc (0 : ℝ) 1) :=
      (hslice_c hcw).sub (continuousOn_const.mul hpe.robin.continuousOn_phi)
    have hwPq_c : ContinuousOn (fun p ↦ orthoRemQ ω s φ h q p) (Icc (0 : ℝ) 1) :=
      (hslice_c hcwq).sub (continuousOn_const.mul hpe.robin.continuousOn_phi)
    have hJ_split : (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * djDivA h q p) =
        J q - orthoN1 ω s φ * (orthoAlpha ω s φ h q * (orthoAlpha' ω s φ h q - g₁ q)) := by
      have hi1 : IntervalIntegrable (fun p ↦ w q p * djDivA h q p) volume 0 1 :=
        ((hslice_c hcw).mul (hslice_c hcA)).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable
          (fun p ↦ orthoAlpha ω s φ h q * (djDivA h q p * φ p)) volume 0 1 :=
        (((hslice_c hcA).mul hpe.robin.continuousOn_phi).const_mul
          (orthoAlpha ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
      have hsub : (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * djDivA h q p) =
          J q - orthoAlpha ω s φ h q * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p := by
        dsimp only [J]
        rw [← intervalIntegral.integral_const_mul (orthoAlpha ω s φ h q),
          ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun p _ ↦ ?_
        dsimp only [orthoRem, w]; ring
      rw [hsub, hα'g₁ q]
      have hcancel : orthoN1 ω s φ * (orthoAlpha ω s φ h q *
          ((orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p)) =
          orthoAlpha ω s φ h q * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p := by
        rw [show orthoN1 ω s φ * (orthoAlpha ω s φ h q *
              ((orthoN1 ω s φ)⁻¹ * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p)) =
            (orthoN1 ω s φ * (orthoN1 ω s φ)⁻¹) *
              (orthoAlpha ω s φ h q * ∫ p in (0 : ℝ)..1, djDivA h q p * φ p) by ring,
          mul_inv_cancel₀ hN₁_pos.ne', one_mul]
      rw [hcancel]
    rw [← hJ_split]
    have hi_a : IntervalIntegrable (fun p ↦ orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
        laminarDerivProfile (vorticityPrimitive ω) s p) volume 0 1 :=
      ((hwP_c.mul hwPq_c).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
    have hi_b : IntervalIntegrable (fun p ↦ orthoAlpha' ω s φ h q *
        (orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p))
        volume 0 1 :=
      (((hwP_c.mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
          (orthoAlpha' ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hi_c : IntervalIntegrable
        (fun p ↦ orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p) volume 0 1 :=
      (hwP_c.mul (hslice_c hcF1)).intervalIntegrable_of_Icc zero_le_one
    have horth_mul : (∫ p in (0 : ℝ)..1, orthoAlpha' ω s φ h q *
        (orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p)) = 0 := by
      rw [intervalIntegral.integral_const_mul (orthoAlpha' ω s φ h q), horth q, mul_zero]
    have heq : (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * djDivA h q p) =
        (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
          laminarDerivProfile (vorticityPrimitive ω) s p) +
          (∫ p in (0 : ℝ)..1, orthoAlpha' ω s φ h q *
            (orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p)) -
          (∫ p in (0 : ℝ)..1,
            orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p) := by
      rw [← intervalIntegral.integral_add hi_a hi_b,
        ← intervalIntegral.integral_sub (hi_a.add hi_b) hi_c]
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [uIcc_of_le zero_le_one] at hp
      rw [← djDivA_eq (hh.stripDerivP_ne_zero hp)
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne']
      dsimp only [orthoRemQ]; ring
    dsimp only [orthoJP]; linarith
  refine ⟨fun q ↦ ?_, horth⟩
  have hfun : orthoJP ω s φ h =
      fun q' ↦ J q' - orthoN1 ω s φ *
        (orthoAlpha ω s φ h q' * (orthoAlpha' ω s φ h q' - g₁ q')) :=
    funext hJP_eq
  rw [hfun]
  have hd_J : HasDerivAt J
      ((∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 /
          laminarDerivProfile (vorticityPrimitive ω) s p) +
        ((∫ p in (0 : ℝ)..1,
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) - w q 1 ^ 2) -
        (∫ p in (0 : ℝ)..1,
          (stripDerivQ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
              djFlux2 (vorticityPrimitive ω) s h q p))) q :=
    hasDerivAt_fluxEnergy hω hs hbern hh q
  have hd_prod := ((hα_d q).fun_mul (h2nd q)).const_mul (orthoN1 ω s φ)
  refine (hd_J.fun_sub hd_prod).congr_deriv ?_
  have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hwp_s : ContinuousOn
      (fun p ↦ stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p)
      (Icc (0 : ℝ) 1) :=
    hcwp.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hq_sq : (∫ p in (0 : ℝ)..1,
      orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) =
      (∫ p in (0 : ℝ)..1,
        stripDerivQ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) -
        orthoN1 ω s φ * orthoAlpha' ω s φ h q ^ 2 := by
    have hi1 : IntervalIntegrable (fun p ↦
        stripDerivQ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) volume 0 1 :=
      (((hslice_c hcwq).pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ (2 * orthoAlpha' ω s φ h q) *
        (stripDerivQ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p)) volume 0 1 :=
      ((((hslice_c hcwq).mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
          (2 * orthoAlpha' ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ (orthoAlpha' ω s φ h q ^ 2) *
        (φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)) volume 0 1 :=
      (((hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
          (orthoAlpha' ω s φ h q ^ 2)).intervalIntegrable_of_Icc zero_le_one
    have hsplit : (∫ p in (0 : ℝ)..1,
        orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) =
        (∫ p in (0 : ℝ)..1,
          stripDerivQ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) -
          (2 * orthoAlpha' ω s φ h q) *
            (∫ p in (0 : ℝ)..1,
              stripDerivQ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p) +
          orthoAlpha' ω s φ h q ^ 2 * orthoN1 ω s φ := by
      rw [show orthoAlpha' ω s φ h q ^ 2 * orthoN1 ω s φ =
          ∫ p in (0 : ℝ)..1, (orthoAlpha' ω s φ h q ^ 2) *
            (φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) by
          rw [intervalIntegral.integral_const_mul]; rfl,
        ← intervalIntegral.integral_const_mul (2 * orthoAlpha' ω s φ h q),
        ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_add (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      dsimp only [orthoRemQ]; ring
    have hNα' : ∫ p in (0 : ℝ)..1,
        stripDerivQ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p =
        orthoN1 ω s φ * orthoAlpha' ω s φ h q := by
      dsimp only [orthoAlpha']
      rw [← mul_assoc, mul_inv_cancel₀ hN₁_pos.ne', one_mul]
    rw [hsplit, hNα']; ring
  have hp_sq : (∫ p in (0 : ℝ)..1,
      orthoRemP ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) -
      orthoRem ω s φ h q 1 ^ 2 =
      ((∫ p in (0 : ℝ)..1,
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 /
            laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) - w q 1 ^ 2) -
        lam ^ 2 * orthoN1 ω s φ * orthoAlpha ω s φ h q ^ 2 := by
    have hi1 : IntervalIntegrable (fun p ↦
        (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) volume 0 1 :=
      ((hwp_s.pow 2).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ (2 * orthoAlpha ω s φ h q) *
        ((stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
          derivWithin φ (Icc (0 : ℝ) 1) p /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)) volume 0 1 :=
      (((hwp_s.mul hpe.robin.continuousOn_derivWithin).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').const_mul
          (2 * orthoAlpha ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ (orthoAlpha ω s φ h q ^ 2) *
        (derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)) volume 0 1 :=
      (((hpe.robin.continuousOn_derivWithin.pow 2).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').const_mul
          (orthoAlpha ω s φ h q ^ 2)).intervalIntegrable_of_Icc zero_le_one
    have hsplit : (∫ p in (0 : ℝ)..1,
        orthoRemP ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) =
        (∫ p in (0 : ℝ)..1,
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 /
            laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) -
          (2 * orthoAlpha ω s φ h q) * (∫ p in (0 : ℝ)..1,
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
              derivWithin φ (Icc (0 : ℝ) 1) p /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) +
          orthoAlpha ω s φ h q ^ 2 * (∫ p in (0 : ℝ)..1,
            derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) := by
      rw [← intervalIntegral.integral_const_mul (2 * orthoAlpha ω s φ h q),
        ← intervalIntegral.integral_const_mul (orthoAlpha ω s φ h q ^ 2),
        ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_add (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      dsimp only [orthoRemP]; ring
    have hcross : (∫ p in (0 : ℝ)..1,
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
            derivWithin φ (Icc (0 : ℝ) 1) p /
            laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) - w q 1 * φ 1 =
        lam ^ 2 * (orthoN1 ω s φ * orthoAlpha ω s φ h q) := by
      have h1 := integral_deriv_mul_phi_div_cube hΩ hs hpe
        (contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) q)
        (by dsimp only [w]; rw [hh.bot_zero q, laminarStripHeight_apply,
          laminarHeightProfile_zero, sub_self])
      have hcongr : (∫ p in (0 : ℝ)..1, derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p *
            derivWithin φ (Icc (0 : ℝ) 1) p /
            laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) =
          ∫ p in (0 : ℝ)..1,
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
              derivWithin φ (Icc (0 : ℝ) 1) p /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 3 :=
        intervalIntegral.integral_congr fun p hp ↦ by
          rw [uIcc_of_le zero_le_one] at hp
          rw [← stripDerivP_apply, (stripJet_sub_laminar hω hs hcd_h hp).2.1]
      rw [hcongr] at h1
      have hNα : ∫ p in (0 : ℝ)..1,
          w q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p =
          orthoN1 ω s φ * orthoAlpha ω s φ h q := by
        dsimp only [orthoAlpha, w]
        rw [← mul_assoc, mul_inv_cancel₀ hN₁_pos.ne', one_mul]
      rw [hNα] at h1; exact h1
    have hray : (∫ p in (0 : ℝ)..1, derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) - φ 1 ^ 2 =
        lam ^ 2 * orthoN1 ω s φ := by
      have h1 := hpe.robin.rayleigh_identity hΩ hs
      dsimp only [orthoN1]; linarith
    have hcross' : (∫ p in (0 : ℝ)..1,
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
            derivWithin φ (Icc (0 : ℝ) 1) p /
            laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) =
        lam ^ 2 * (orthoN1 ω s φ * orthoAlpha ω s φ h q) + w q 1 * φ 1 := by linarith
    have hray' : (∫ p in (0 : ℝ)..1, derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) =
        lam ^ 2 * orthoN1 ω s φ + φ 1 ^ 2 := by linarith
    rw [hsplit, hcross', hray']; dsimp only [orthoRem, w]; ring
  have hflux_eq : (∫ p in (0 : ℝ)..1,
      (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
        orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)) =
      (∫ p in (0 : ℝ)..1,
        (stripDerivQ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
            djFlux2 (vorticityPrimitive ω) s h q p)) -
        orthoN1 ω s φ * (orthoAlpha' ω s φ h q * g₁ q + orthoAlpha ω s φ h q * g₂ q) := by
    have hi1 : IntervalIntegrable (fun p ↦
        stripDerivQ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
            djFlux2 (vorticityPrimitive ω) s h q p) volume 0 1 :=
      (((hslice_c hcwq).mul (hslice_c hcF1)).add
        (hwp_s.mul (hslice_c hcF2))).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ orthoAlpha' ω s φ h q *
        (djFlux1 (vorticityPrimitive ω) s h q p * φ p)) volume 0 1 :=
      (((hslice_c hcF1).mul hpe.robin.continuousOn_phi).const_mul
        (orthoAlpha' ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ orthoAlpha ω s φ h q *
        (djFlux2 (vorticityPrimitive ω) s h q p * derivWithin φ (Icc (0 : ℝ) 1) p))
        volume 0 1 :=
      (((hslice_c hcF2).mul hpe.robin.continuousOn_derivWithin).const_mul
        (orthoAlpha ω s φ h q)).intervalIntegrable_of_Icc zero_le_one
    have hsplit : (∫ p in (0 : ℝ)..1,
          (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
            orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)) =
        (∫ p in (0 : ℝ)..1,
          (stripDerivQ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) *
              djFlux2 (vorticityPrimitive ω) s h q p)) -
          orthoAlpha' ω s φ h q *
            (∫ p in (0 : ℝ)..1, djFlux1 (vorticityPrimitive ω) s h q p * φ p) -
          orthoAlpha ω s φ h q * (∫ p in (0 : ℝ)..1,
            djFlux2 (vorticityPrimitive ω) s h q p * derivWithin φ (Icc (0 : ℝ) 1) p) := by
      rw [← intervalIntegral.integral_const_mul (orthoAlpha' ω s φ h q),
        ← intervalIntegral.integral_const_mul (orthoAlpha ω s φ h q),
        ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      dsimp only [orthoRemQ, orthoRemP]; ring
    have hNg1 : ∫ p in (0 : ℝ)..1, djFlux1 (vorticityPrimitive ω) s h q p * φ p =
        orthoN1 ω s φ * g₁ q := by
      dsimp only [g₁]; rw [← mul_assoc, mul_inv_cancel₀ hN₁_pos.ne', one_mul]
    have hNg2 : ∫ p in (0 : ℝ)..1,
        djFlux2 (vorticityPrimitive ω) s h q p * derivWithin φ (Icc (0 : ℝ) 1) p =
        orthoN1 ω s φ * g₂ q := by
      dsimp only [g₂]; rw [← mul_assoc, mul_inv_cancel₀ hN₁_pos.ne', one_mul]
    rw [hsplit, hNg1, hNg2]; ring
  dsimp only [orthoJP']
  rw [hq_sq, hp_sq, hflux_eq]; ring

private lemma continuous_ortho_fields {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ContinuousOn (Function.uncurry (orthoRem ω s φ h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (orthoRemQ ω s φ h)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (orthoRemP ω s φ h)) closedUnitStrip ∧
    Continuous (orthoJP' ω s φ h) := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2
      (Function.uncurry fun q p ↦ h q p - laminarStripHeight (vorticityPrimitive ω) s q p)
      closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hcw := hcd_w.continuousOn
  have hcwq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  have hcwp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 -
      laminarDerivProfile (vorticityPrimitive ω) s z.2) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one (hcd_h.of_le one_le_two)).sub
      (hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2)
  obtain ⟨hcF1, hcF2, _, _, _, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hφ_s : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.2) closedUnitStrip :=
    hpe.robin.continuousOn_phi.comp continuousOn_snd fun _ hz ↦ hz.2
  have hφ'_s :
      ContinuousOn (fun z : ℝ × ℝ ↦ derivWithin φ (Icc (0 : ℝ) 1) z.2) closedUnitStrip :=
    hpe.robin.continuousOn_derivWithin.comp continuousOn_snd fun _ hz ↦ hz.2
  have hHp_s : ContinuousOn
      (fun z : ℝ × ℝ ↦ laminarDerivProfile (vorticityPrimitive ω) s z.2) closedUnitStrip :=
    hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2
  have hHp_ne : ∀ z ∈ closedUnitStrip,
      laminarDerivProfile (vorticityPrimitive ω) s z.2 ≠ 0 :=
    fun _ hz ↦ (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne'
  have hα_cont : Continuous (orthoAlpha ω s φ h) := by
    rw [continuous_iff_continuousAt]; intro q₀
    have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc := (continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ (h q p - laminarStripHeight (vorticityPrimitive ω) s q p) * φ p /
        laminarDerivProfile (vorticityPrimitive ω) s p)
      (((hcw.mul hφ_s).div hHp_s hHp_ne).mono hsub)
      (fun _ _ ↦ rfl)).const_mul (orthoN1 ω s φ)⁻¹
    exact (hc q₀ ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hα'_cont : Continuous (orthoAlpha' ω s φ h) := by
    rw [continuous_iff_continuousAt]; intro q₀
    have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc := (continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ stripDerivQ h q p * φ p /
        laminarDerivProfile (vorticityPrimitive ω) s p)
      (((hcwq.mul hφ_s).div hHp_s hHp_ne).mono hsub)
      (fun _ _ ↦ rfl)).const_mul (orthoN1 ω s φ)⁻¹
    exact (hc q₀ ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hcwP : ContinuousOn (Function.uncurry (orthoRem ω s φ h)) closedUnitStrip :=
    hcw.sub ((hα_cont.comp_continuousOn continuousOn_fst).mul hφ_s)
  have hcwPq : ContinuousOn (Function.uncurry (orthoRemQ ω s φ h)) closedUnitStrip :=
    hcwq.sub ((hα'_cont.comp_continuousOn continuousOn_fst).mul hφ_s)
  have hcwPp : ContinuousOn (Function.uncurry (orthoRemP ω s φ h)) closedUnitStrip :=
    hcwp.sub ((hα_cont.comp_continuousOn continuousOn_fst).mul hφ'_s)
  refine ⟨hcwP, hcwPq, hcwPp, ?_⟩
  rw [continuous_iff_continuousAt]; intro q₀
  have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hc1 := continuousOn_intervalIntegral_p_of_eq
    (F := fun q p ↦ orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    (((hcwPq.pow 2).div hHp_s hHp_ne).mono hsub) (fun _ _ ↦ rfl)
  have hc2 := continuousOn_intervalIntegral_p_of_eq
    (F := fun q p ↦ orthoRemP ω s φ h q p ^ 2 /
      laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)
    (((hcwPp.pow 2).div (hHp_s.pow 3) fun z hz ↦ pow_ne_zero 3 (hHp_ne z hz)).mono hsub)
    (fun _ _ ↦ rfl)
  have hc3 : ContinuousOn (fun q ↦ orthoRem ω s φ h q 1 ^ 2) (Icc (q₀ - 1) (q₀ + 1)) :=
    (hcwP.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ _ ↦ ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩).pow 2
  have hc4 := continuousOn_intervalIntegral_p_of_eq
    (F := fun q p ↦ orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
      orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)
    (((hcwPq.mul hcF1).add (hcwPp.mul hcF2)).mono hsub) (fun _ _ ↦ rfl)
  exact (((hc1.add (hc2.sub hc3)).sub hc4) q₀ ⟨by linarith, by linarith⟩).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private lemma orthoJP_spectral_gap_slice {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {σ₀ σ MH C_F0 ν q : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt_σ₀ : σ < σ₀) (hMH_pos : 0 < MH)
    (hHp_le : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hgap : ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1) → v 0 = 0 →
      (∫ p in (0 : ℝ)..1, v p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p = 0) →
      σ₀ ^ 2 *
          (∫ p in (0 : ℝ)..1, v p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ≤
        (∫ p in (0 : ℝ)..1, derivWithin v (Icc (0 : ℝ) 1) p ^ 2 /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) - v 1 ^ 2)
    (horth_q : ∫ p in (0 : ℝ)..1,
      orthoRem ω s φ h q p * φ p / laminarDerivProfile (vorticityPrimitive ω) s p = 0)
    (hFsq_le : (∫ p in (0 : ℝ)..1,
      (djFlux1 (vorticityPrimitive ω) s h q p ^ 2 +
        djFlux2 (vorticityPrimitive ω) s h q p ^ 2)) ≤ 2 * C_F0 * Real.exp (-2 * ν * q)) :
    let θ := 1 - laminarDispersionIntegral (vorticityPrimitive ω) s
    let γ_gap := 1 - σ / σ₀
    let ε₂ := γ_gap / 4
    let ε₁ := γ_gap * σ₀ ^ 2 / (4 * σ)
    let K_F := (σ * MH / (2 * ε₁)) + (MH / (4 * ε₂)) + (MH ^ 3 / (4 * ε₂ * θ))
    let C_H := MH + MH ^ 3 / θ + MH / σ₀ ^ 2
    2 * σ * |orthoJP ω s φ h q| ≤
      orthoJP' ω s φ h q + K_F * (2 * C_F0) * Real.exp (-2 * ν * q) ∧
    (1 / (2 * C_H)) * (∫ p in (0 : ℝ)..1,
      (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
        orthoRemP ω s φ h q p ^ 2)) ≤
      orthoJP' ω s φ h q + K_F * (2 * C_F0) * Real.exp (-2 * ν * q) := by
  intro θ γ_gap ε₂ ε₁ K_F C_H
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hσ₀_pos : 0 < σ₀ := hσ_pos.trans hσ_lt_σ₀
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hγ_pos : 0 < γ_gap := by
    dsimp only [γ_gap]; rw [sub_pos, div_lt_one hσ₀_pos]; exact hσ_lt_σ₀
  have hγ_le1 : γ_gap ≤ 1 := by
    dsimp only [γ_gap]; linarith [div_nonneg hσ_pos.le hσ₀_pos.le]
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₂_le : ε₂ ≤ 1 / 4 := by dsimp only [ε₂]; linarith
  have hε₁_pos : 0 < ε₁ := by positivity
  have hKF_pos : 0 < K_F := by positivity
  have hCH_pos : 0 < C_H := by positivity
  obtain ⟨hcwP, hcwPq, hcwPp, _⟩ := continuous_ortho_fields hω hs hpe hh
  obtain ⟨hcF1, hcF2, _, _, _, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2
      (Function.uncurry fun q' p' ↦
        h q' p' - laminarStripHeight (vorticityPrimitive ω) s q' p') closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hwP_slice : ContDiffOn ℝ 1 (fun p ↦ orthoRem ω s φ h q p) (Icc (0 : ℝ) 1) :=
    (contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) q).sub
      (contDiffOn_const.mul hpe.robin.1)
  have hwP0 : orthoRem ω s φ h q 0 = 0 := by
    dsimp only [orthoRem]
    rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero,
      hpe.robin.2.2.1, mul_zero, sub_self, sub_zero]
  have hdwP_eq : ∀ p ∈ Icc (0 : ℝ) 1,
      derivWithin (fun p' ↦ orthoRem ω s φ h q p') (Icc (0 : ℝ) 1) p =
        orthoRemP ω s φ h q p := fun p hp ↦ by
    have h1 := hasDerivWithinAt_p_of_contDiffOn_one (hcd_w.of_le one_le_two) hp (q := q)
    rw [(stripJet_sub_laminar hω hs hcd_h hp).2.1] at h1
    have h2 := (hpe.robin.hasDerivWithinAt_phi hp).const_mul (orthoAlpha ω s φ h q)
    exact (h1.sub h2).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  set X := ∫ p in (0 : ℝ)..1,
    orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p
  set P := ∫ p in (0 : ℝ)..1,
    orthoRemP ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p ^ 3
  set Y := P - orthoRem ω s φ h q 1 ^ 2
  set Z := ∫ p in (0 : ℝ)..1,
    orthoRem ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p
  set Fsq := ∫ p in (0 : ℝ)..1,
    (djFlux1 (vorticityPrimitive ω) s h q p ^ 2 + djFlux2 (vorticityPrimitive ω) s h q p ^ 2)
  have hcongr_P : (∫ p in (0 : ℝ)..1,
      derivWithin (fun p' ↦ orthoRem ω s φ h q p') (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) = P :=
    intervalIntegral.integral_congr fun p hp ↦ by
      rw [uIcc_of_le zero_le_one] at hp; rw [hdwP_eq p hp]
  have hsg : σ₀ ^ 2 * Z ≤ Y := by
    have h1 := hgap (fun p ↦ orthoRem ω s φ h q p) hwP_slice hwP0 horth_q
    rw [hcongr_P] at h1; exact h1
  have htr : θ * P ≤ Y := by
    have h1 := sq_apply_one_le_dispersion_mul_energy hΩ hs hwP_slice hwP0
    rw [hcongr_P] at h1; dsimp only [θ, Y]; linarith
  have hX_nn : 0 ≤ X := intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos hp)).le
  have hZ_nn : 0 ≤ Z := intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos hp)).le
  have hY_nn : 0 ≤ Y := le_trans (mul_nonneg (sq_nonneg σ₀) hZ_nn) hsg
  have hi_f1 : IntervalIntegrable
      (fun p ↦ djFlux1 (vorticityPrimitive ω) s h q p ^ 2) volume 0 1 :=
    ((hslice_c hcF1).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_f2 : IntervalIntegrable
      (fun p ↦ djFlux2 (vorticityPrimitive ω) s h q p ^ 2) volume 0 1 :=
    ((hslice_c hcF2).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hF1_le : (∫ p in (0 : ℝ)..1, djFlux1 (vorticityPrimitive ω) s h q p ^ 2) ≤ Fsq :=
    intervalIntegral.integral_mono_on zero_le_one hi_f1 (hi_f1.add hi_f2) fun _ _ ↦
      le_add_of_nonneg_right (sq_nonneg _)
  have hF2_le : (∫ p in (0 : ℝ)..1, djFlux2 (vorticityPrimitive ω) s h q p ^ 2) ≤ Fsq :=
    intervalIntegral.integral_mono_on zero_le_one hi_f2 (hi_f1.add hi_f2) fun _ _ ↦
      le_add_of_nonneg_left (sq_nonneg _)
  have hi_X : IntervalIntegrable (fun p ↦
      orthoRemQ ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) volume 0 1 :=
    (((hslice_c hcwPq).pow 2).div hHp_cont fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
  have hi_Z : IntervalIntegrable (fun p ↦
      orthoRem ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) volume 0 1 :=
    (((hslice_c hcwP).pow 2).div hHp_cont fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
  have hi_P : IntervalIntegrable (fun p ↦
      orthoRemP ω s φ h q p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)
      volume 0 1 :=
    (((hslice_c hcwPp).pow 2).div (hHp_cont.pow 3) fun p hp ↦
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').intervalIntegrable_of_Icc
      zero_le_one
  -- Bound |orthoJP q|
  have hJ_le : |orthoJP ω s φ h q| ≤
      (1 / (2 * σ₀)) * (X + σ₀ ^ 2 * Z) + ε₁ * Z + (MH / (4 * ε₁)) * Fsq := by
    have htrJ := abs_sub
      (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
        laminarDerivProfile (vorticityPrimitive ω) s p)
      (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p)
    have hn1 : |∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
        laminarDerivProfile (vorticityPrimitive ω) s p| ≤
        ∫ p in (0 : ℝ)..1, |orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
          laminarDerivProfile (vorticityPrimitive ω) s p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
            laminarDerivProfile (vorticityPrimitive ω) s p) zero_le_one
    have hn2 : |∫ p in (0 : ℝ)..1,
        orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p| ≤
        ∫ p in (0 : ℝ)..1,
          |orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p)
          zero_le_one
    have hb1 : (∫ p in (0 : ℝ)..1, |orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
        laminarDerivProfile (vorticityPrimitive ω) s p|) ≤
        (1 / (2 * σ₀)) * (X + σ₀ ^ 2 * Z) := by
      have hi_l : IntervalIntegrable (fun p ↦ |orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
          laminarDerivProfile (vorticityPrimitive ω) s p|) volume 0 1 :=
        ((((hslice_c hcwP).mul (hslice_c hcwPq)).div hHp_cont fun p hp ↦
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').abs).intervalIntegrable_of_Icc
          zero_le_one
      have hm := intervalIntegral.integral_mono_on zero_le_one hi_l
        ((hi_X.add (hi_Z.const_mul (σ₀ ^ 2))).const_mul (1 / (2 * σ₀))) fun p hp ↦ by
          have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
          rw [abs_div, abs_mul, abs_of_pos hHp_p]
          have hsq := sq_nonneg (|orthoRemQ ω s φ h q p| - σ₀ * |orthoRem ω s φ h q p|)
          have ham : |orthoRem ω s φ h q p| * |orthoRemQ ω s φ h q p| ≤
              (1 / (2 * σ₀)) *
                (orthoRemQ ω s φ h q p ^ 2 + σ₀ ^ 2 * orthoRem ω s φ h q p ^ 2) := by
            rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * σ₀)]
            nlinarith [sq_abs (orthoRem ω s φ h q p), sq_abs (orthoRemQ ω s φ h q p)]
          have hd := div_le_div_of_nonneg_right ham hHp_p.le
          have halg : (1 / (2 * σ₀)) *
              (orthoRemQ ω s φ h q p ^ 2 + σ₀ ^ 2 * orthoRem ω s φ h q p ^ 2) /
                laminarDerivProfile (vorticityPrimitive ω) s p =
              (1 / (2 * σ₀)) * (orthoRemQ ω s φ h q p ^ 2 /
                laminarDerivProfile (vorticityPrimitive ω) s p +
                σ₀ ^ 2 * (orthoRem ω s φ h q p ^ 2 /
                  laminarDerivProfile (vorticityPrimitive ω) s p)) := by ring
          linarith
      rw [intervalIntegral.integral_const_mul (1 / (2 * σ₀)),
        intervalIntegral.integral_add hi_X (hi_Z.const_mul (σ₀ ^ 2)),
        intervalIntegral.integral_const_mul (σ₀ ^ 2)] at hm
      exact hm
    have hb2 : (∫ p in (0 : ℝ)..1,
        |orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p|) ≤
        ε₁ * Z + (MH / (4 * ε₁)) *
          (∫ p in (0 : ℝ)..1, djFlux1 (vorticityPrimitive ω) s h q p ^ 2) := by
      have hi_l : IntervalIntegrable (fun p ↦
          |orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p|) volume 0 1 :=
        (((hslice_c hcwP).mul (hslice_c hcF1)).abs).intervalIntegrable_of_Icc zero_le_one
      have hm := intervalIntegral.integral_mono_on zero_le_one hi_l
        ((hi_Z.const_mul ε₁).add (hi_f1.const_mul (MH / (4 * ε₁)))) fun p hp ↦
          weighted_young_le hε₁_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) (hHp_le p hp)
      rw [intervalIntegral.integral_add (hi_Z.const_mul ε₁) (hi_f1.const_mul (MH / (4 * ε₁))),
        intervalIntegral.integral_const_mul ε₁,
        intervalIntegral.integral_const_mul (MH / (4 * ε₁))] at hm
      exact hm
    have hF1_m := mul_le_mul_of_nonneg_left hF1_le (show 0 ≤ MH / (4 * ε₁) by positivity)
    dsimp only [orthoJP]; linarith
  -- Bound forcing in orthoJP' q
  have hRF_le : |∫ p in (0 : ℝ)..1,
      (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
        orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)| ≤
      ε₂ * (X + θ * P) + (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq := by
    have hnorm : |∫ p in (0 : ℝ)..1,
        (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
          orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)| ≤
        ∫ p in (0 : ℝ)..1,
          |orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
            orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
            orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p) zero_le_one
    have hi_l : IntervalIntegrable (fun p ↦
        |orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
          orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p|) volume 0 1 :=
      ((((hslice_c hcwPq).mul (hslice_c hcF1)).add
        ((hslice_c hcwPp).mul (hslice_c hcF2))).abs).intervalIntegrable_of_Icc zero_le_one
    have hm := intervalIntegral.integral_mono_on zero_le_one hi_l
      (((hi_X.const_mul ε₂).add (hi_P.const_mul (ε₂ * θ))).add
        ((hi_f1.const_mul (MH / (4 * ε₂))).add
          (hi_f2.const_mul (MH ^ 3 / (4 * ε₂ * θ))))) fun p hp ↦ by
        have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
        have hy1 := weighted_young_le hε₂_pos hHp_p (hHp_le p hp)
          (u := orthoRemQ ω s φ h q p) (v := djFlux1 (vorticityPrimitive ω) s h q p)
        have hy2 := weighted_young_le (mul_pos hε₂_pos hθ_pos) (pow_pos hHp_p 3)
          (pow_le_pow_left₀ hHp_p.le (hHp_le p hp) 3)
          (u := orthoRemP ω s φ h q p) (v := djFlux2 (vorticityPrimitive ω) s h q p)
        have htri := abs_add_le
          (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p)
          (orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)
        rw [show 4 * (ε₂ * θ) = 4 * ε₂ * θ by ring] at hy2
        linarith
    rw [intervalIntegral.integral_add
        ((hi_X.const_mul ε₂).add (hi_P.const_mul (ε₂ * θ)))
        ((hi_f1.const_mul (MH / (4 * ε₂))).add (hi_f2.const_mul (MH ^ 3 / (4 * ε₂ * θ)))),
      intervalIntegral.integral_add (hi_X.const_mul ε₂) (hi_P.const_mul (ε₂ * θ)),
      intervalIntegral.integral_add
        (hi_f1.const_mul (MH / (4 * ε₂))) (hi_f2.const_mul (MH ^ 3 / (4 * ε₂ * θ))),
      intervalIntegral.integral_const_mul ε₂,
      intervalIntegral.integral_const_mul (ε₂ * θ),
      intervalIntegral.integral_const_mul (MH / (4 * ε₂)),
      intervalIntegral.integral_const_mul (MH ^ 3 / (4 * ε₂ * θ))] at hm
    have hf1m := mul_le_mul_of_nonneg_left hF1_le (show 0 ≤ MH / (4 * ε₂) by positivity)
    have hf2m :=
      mul_le_mul_of_nonneg_left hF2_le (show 0 ≤ MH ^ 3 / (4 * ε₂ * θ) by positivity)
    linarith
  -- H¹ slice bound vs X + Y
  have hH1_le : (∫ p in (0 : ℝ)..1,
      (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
        orthoRemP ω s φ h q p ^ 2)) ≤ C_H * (X + Y) := by
    have hi1 : IntervalIntegrable (fun p ↦ orthoRem ω s φ h q p ^ 2) volume 0 1 :=
      ((hslice_c hcwP).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ orthoRemQ ω s φ h q p ^ 2) volume 0 1 :=
      ((hslice_c hcwPq).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ orthoRemP ω s φ h q p ^ 2) volume 0 1 :=
      ((hslice_c hcwPp).pow 2).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    have h1 : (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p ^ 2) ≤ MH * Z := by
      rw [← intervalIntegral.integral_const_mul MH]
      refine intervalIntegral.integral_mono_on zero_le_one hi1 (hi_Z.const_mul MH) fun p hp ↦ ?_
      rw [mul_div_assoc', le_div_iff₀ (laminarDerivProfile_pos (hs.radicand_pos hp)), mul_comm MH]
      exact mul_le_mul_of_nonneg_left (hHp_le p hp) (sq_nonneg _)
    have h2 : (∫ p in (0 : ℝ)..1, orthoRemQ ω s φ h q p ^ 2) ≤ MH * X := by
      rw [← intervalIntegral.integral_const_mul MH]
      refine intervalIntegral.integral_mono_on zero_le_one hi2 (hi_X.const_mul MH) fun p hp ↦ ?_
      rw [mul_div_assoc', le_div_iff₀ (laminarDerivProfile_pos (hs.radicand_pos hp)), mul_comm MH]
      exact mul_le_mul_of_nonneg_left (hHp_le p hp) (sq_nonneg _)
    have h3 : (∫ p in (0 : ℝ)..1, orthoRemP ω s φ h q p ^ 2) ≤ MH ^ 3 * P := by
      rw [← intervalIntegral.integral_const_mul (MH ^ 3)]
      refine intervalIntegral.integral_mono_on zero_le_one hi3
        (hi_P.const_mul (MH ^ 3)) fun p hp ↦ ?_
      rw [mul_div_assoc',
        le_div_iff₀ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3), mul_comm (MH ^ 3)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (laminarDerivProfile_pos (hs.radicand_pos hp)).le (hHp_le p hp) 3)
        (sq_nonneg _)
    have hZ_le : MH * Z ≤ (MH / σ₀ ^ 2) * Y := by
      have ha := (le_div_iff₀ (sq_pos_of_pos hσ₀_pos)).mpr (by linarith : Z * σ₀ ^ 2 ≤ Y)
      have hb := mul_le_mul_of_nonneg_left ha hMH_pos.le
      linarith [show MH * (Y / σ₀ ^ 2) = (MH / σ₀ ^ 2) * Y by ring]
    have hP_le : MH ^ 3 * P ≤ (MH ^ 3 / θ) * Y := by
      have ha := (le_div_iff₀ hθ_pos).mpr (by linarith : P * θ ≤ Y)
      have hb := mul_le_mul_of_nonneg_left ha (pow_pos hMH_pos 3).le
      linarith [show MH ^ 3 * (Y / θ) = (MH ^ 3 / θ) * Y by ring]
    have hX_extra : 0 ≤ (MH ^ 3 / θ + MH / σ₀ ^ 2) * X := mul_nonneg (by positivity) hX_nn
    have hY_extra : 0 ≤ MH * Y := mul_nonneg hMH_pos.le hY_nn
    have hid : C_H * (X + Y) =
        MH * X + (MH ^ 3 / θ + MH / σ₀ ^ 2) * X + MH * Y +
          (MH ^ 3 / θ) * Y + (MH / σ₀ ^ 2) * Y := by
      dsimp only [C_H]; ring
    linarith
  have hRF_XY : |∫ p in (0 : ℝ)..1,
      (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
        orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p)| ≤
      ε₂ * (X + Y) + (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left htr X) hε₂_pos.le
    linarith
  have hJ'_lb :
      (1 - ε₂) * (X + Y) - (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq ≤
        orthoJP' ω s φ h q := by
    have hab := le_abs_self (∫ p in (0 : ℝ)..1,
      (orthoRemQ ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p +
        orthoRemP ω s φ h q p * djFlux2 (vorticityPrimitive ω) s h q p))
    dsimp only [orthoJP']; linarith
  have h2σJ : 2 * σ * |orthoJP ω s φ h q| ≤
      (σ / σ₀ + γ_gap / 2) * (X + Y) + (σ * MH / (2 * ε₁)) * Fsq := by
    have hm1 := mul_le_mul_of_nonneg_left hJ_le (show 0 ≤ 2 * σ by positivity)
    have hZ_Y : 2 * σ * (ε₁ * Z) ≤ (γ_gap / 2) * Y := by
      have ha : 2 * σ * ε₁ = (γ_gap / 2) * σ₀ ^ 2 := by
        dsimp only [ε₁]; field_simp [hσ_pos.ne']; ring
      have hb := mul_le_mul_of_nonneg_left hsg (show 0 ≤ γ_gap / 2 by positivity)
      linarith [show 2 * σ * (ε₁ * Z) = (γ_gap / 2) * (σ₀ ^ 2 * Z) by
        rw [← mul_assoc, ha]; ring]
    have hXY_c : 2 * σ * ((1 / (2 * σ₀)) * (X + σ₀ ^ 2 * Z)) ≤ (σ / σ₀) * (X + Y) := by
      have ha : 2 * σ * (1 / (2 * σ₀)) = σ / σ₀ := by field_simp [hσ₀_pos.ne']
      have hb := mul_le_mul_of_nonneg_left (add_le_add_left hsg X)
        (div_nonneg hσ_pos.le hσ₀_pos.le)
      linarith [show 2 * σ * ((1 / (2 * σ₀)) * (X + σ₀ ^ 2 * Z)) =
        (σ / σ₀) * (X + σ₀ ^ 2 * Z) by rw [← mul_assoc, ha]]
    have hcF : 2 * σ * ((MH / (4 * ε₁)) * Fsq) = (σ * MH / (2 * ε₁)) * Fsq := by
      field_simp [hε₁_pos.ne']; ring
    have hX_g : 0 ≤ (γ_gap / 2) * X := mul_nonneg (by positivity) hX_nn
    linarith
  have hKF_Fsq : K_F * Fsq ≤ K_F * (2 * C_F0) * Real.exp (-2 * ν * q) := by
    have hm := mul_le_mul_of_nonneg_left hFsq_le hKF_pos.le
    linarith [show K_F * (2 * C_F0 * Real.exp (-2 * ν * q)) =
      K_F * (2 * C_F0) * Real.exp (-2 * ν * q) by ring]
  constructor
  · have hcoef : σ / σ₀ + γ_gap / 2 ≤ 1 - ε₂ := by dsimp only [γ_gap, ε₂]; linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef (add_nonneg hX_nn hY_nn)
    have h2 : (σ * MH / (2 * ε₁)) * Fsq +
        (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq = K_F * Fsq := by
      dsimp only [K_F]; ring
    linarith
  · have hhalf : (1 / 2 : ℝ) * (X + Y) ≤ (1 - ε₂) * (X + Y) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hX_nn hY_nn)
    have hdiv_H : (1 / (2 * C_H)) * (∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2)) ≤ (1 / 2) * (X + Y) := by
      have hm := mul_le_mul_of_nonneg_left hH1_le (show 0 ≤ 1 / (2 * C_H) by positivity)
      have hc : 1 / (2 * C_H) * (C_H * (X + Y)) = (1 / 2) * (X + Y) := by
        field_simp [hCH_pos.ne']
      linarith
    have hFsq_nn : 0 ≤ Fsq :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    have h2 : (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq ≤ K_F * Fsq := by
      have hx : 0 ≤ (σ * MH / (2 * ε₁)) * Fsq := mul_nonneg (by positivity) hFsq_nn
      have hid : K_F * Fsq =
          (σ * MH / (2 * ε₁)) * Fsq + (MH / (4 * ε₂) + MH ^ 3 / (4 * ε₂ * θ)) * Fsq := by
        dsimp only [K_F]; ring
      linarith
    linarith

private lemma orthoJP_tendsto_zero {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    Tendsto (orthoJP ω s φ h) atTop (𝓝 0) := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hN₁_pos : 0 < orthoN1 ω s φ := hpe.robin.pos_weighted_sq_integral hΩ hs
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let mH : ℝ := laminarDerivProfile (vorticityPrimitive ω) s pmin
  have hmH_pos : 0 < mH := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  obtain ⟨hcwP, hcwPq, _, _⟩ := continuous_ortho_fields hω hs hpe hh
  obtain ⟨hcF1, _, _, _, _, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcw : ContinuousOn
      (Function.uncurry fun q p ↦ h q p - laminarStripHeight (vorticityPrimitive ω) s q p)
      closedUnitStrip :=
    (hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn).continuousOn
  have hcwq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hpe.robin.continuousOn_phi
  let Mφ1 : ℝ := max Mφ 1
  have hMφ1_pos : 0 < Mφ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : ∀ p ∈ Icc (0 : ℝ) 1, |φ p| ≤ Mφ1 :=
    fun p hp ↦ (hMφ p hp).trans (le_max_left _ _)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let Kα : ℝ := 1 + (orthoN1 ω s φ)⁻¹ * Mφ1 ^ 2 / mH
  have hKα_pos : 0 < Kα := by positivity
  let cJ : ℝ := Kα ^ 2 / mH + Kα * 2 * C_F + 1
  have hcJ_pos : 0 < cJ := by positivity
  let η : ℝ := min 1 (Real.sqrt (ε / (2 * cJ)))
  have hη_pos : 0 < η := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨Qη, hQη⟩ :=
    tendsto_stripJet_laminar_atTop hω hs hdisp hbern hh htop_lim η hη_pos
  refine ⟨Qη, fun q hq ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hα_s : |orthoAlpha ω s φ h q| ≤ (orthoN1 ω s φ)⁻¹ * (η * Mφ1 / mH) := by
    dsimp only [orthoAlpha]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_weighted_le (hslice_c hcw) hpe.robin.continuousOn_phi hHp_cont
        hη_pos.le hMφ1_pos.le hmH_pos
        (fun p hp ↦ by
          simpa only [laminarStripHeight_apply] using (hQη q hq p hp).1)
        hM_le (fun p hp ↦ hpmin hp))
      (inv_pos.mpr hN₁_pos).le
  have hα'_s : |orthoAlpha' ω s φ h q| ≤ (orthoN1 ω s φ)⁻¹ * (η * Mφ1 / mH) := by
    dsimp only [orthoAlpha']
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN₁_pos)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_weighted_le (hslice_c hcwq) hpe.robin.continuousOn_phi hHp_cont
        hη_pos.le hMφ1_pos.le hmH_pos (fun p hp ↦ (hQη q hq p hp).2.1) hM_le
        (fun p hp ↦ hpmin hp))
      (inv_pos.mpr hN₁_pos).le
  have hwP_s : ∀ p ∈ Icc (0 : ℝ) 1,
      |orthoRem ω s φ h q p| ≤ Kα * η ∧ |orthoRemQ ω s φ h q p| ≤ Kα * η := by
    intro p hp
    have hc := hQη q hq p hp
    have hid : (orthoN1 ω s φ)⁻¹ * (η * Mφ1 / mH) * Mφ1 =
        (orthoN1 ω s φ)⁻¹ * Mφ1 ^ 2 / mH * η := by ring
    constructor
    · dsimp only [orthoRem]
      have h1 := abs_sub (h q p - laminarStripHeight (vorticityPrimitive ω) s q p)
        (orthoAlpha ω s φ h q * φ p)
      rw [abs_mul] at h1
      have h2 := mul_le_mul hα_s (hM_le p hp) (abs_nonneg _) (by positivity)
      have h0 : |h q p - laminarStripHeight (vorticityPrimitive ω) s q p| ≤ η := by
        simpa only [laminarStripHeight_apply] using hc.1
      dsimp only [Kα]; linarith
    · dsimp only [orthoRemQ]
      have h1 := abs_sub (stripDerivQ h q p) (orthoAlpha' ω s φ h q * φ p)
      rw [abs_mul] at h1
      have h2 := mul_le_mul hα'_s (hM_le p hp) (abs_nonneg _) (by positivity)
      dsimp only [Kα]; linarith
  have htrJ := abs_sub
    (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
      laminarDerivProfile (vorticityPrimitive ω) s p)
    (∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p)
  have ht1 : |∫ p in (0 : ℝ)..1, orthoRem ω s φ h q p * orthoRemQ ω s φ h q p /
      laminarDerivProfile (vorticityPrimitive ω) s p| ≤ Kα ^ 2 / mH * η ^ 2 := by
    have h1 := abs_integral_weighted_le (hslice_c hcwP) (hslice_c hcwPq) hHp_cont
      (by positivity) (by positivity) hmH_pos
      (fun p hp ↦ (hwP_s p hp).1) (fun p hp ↦ (hwP_s p hp).2) (fun p hp ↦ hpmin hp)
    linarith [show Kα * η * (Kα * η) / mH = Kα ^ 2 / mH * η ^ 2 by ring]
  have ht2 : |∫ p in (0 : ℝ)..1,
      orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p| ≤
      Kα * 2 * C_F * η ^ 2 := by
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have h1 : |∫ p in (0 : ℝ)..1,
        orthoRem ω s φ h q p * djFlux1 (vorticityPrimitive ω) s h q p / (1 : ℝ)| ≤
        (Kα * η) * (2 * C_F * η ^ 2) / 1 :=
      abs_integral_weighted_le (hslice_c hcwP) (hslice_c hcF1) continuousOn_const
        (by positivity) (by positivity) zero_lt_one
        (fun p hp ↦ (hwP_s p hp).1)
        (fun p hp ↦ by
          have hc := hQη q hq p hp
          have hq2 : stripDerivQ h q p ^ 2 ≤ η ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc.2.1 2
          have hp2 :
              (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 ≤
                η ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc.2.2.1 2
          have ha := mul_le_mul_of_nonneg_left (add_le_add hq2 hp2) hCF_pos.le
          have halg : C_F * (η ^ 2 + η ^ 2) = 2 * C_F * η ^ 2 := by ring
          linarith [(hCF q p hp).1])
        (fun _ _ ↦ le_rfl)
    simp only [div_one] at h1
    have hη3 : η ^ 3 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    have hb := mul_le_mul_of_nonneg_left hη3 (show 0 ≤ Kα * 2 * C_F by positivity)
    linarith [show Kα * η * (2 * C_F * η ^ 2) = Kα * 2 * C_F * η ^ 3 by ring]
  have hη_sq : η ^ 2 ≤ ε / (2 * cJ) :=
    (pow_le_pow_left₀ hη_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hbd : |orthoJP ω s φ h q| ≤ cJ * η ^ 2 := by
    dsimp only [orthoJP, cJ]; nlinarith [sq_nonneg η]
  have hmul := mul_le_mul_of_nonneg_left hη_sq hcJ_pos.le
  have hval : cJ * (ε / (2 * cJ)) = ε / 2 := by field_simp [hcJ_pos.ne']
  linarith

private lemma rem_H1_box_of_ortho_H1 {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {a σ ν C_perp C_α Qμ Q_α Mφ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt_ν : σ < ν) (hQμ_nn : 0 ≤ Qμ)
    (hCα_pos : 0 < C_α) (hMφ_pos : 0 < Mφ)
    (hφ_bd : ∀ p ∈ Icc (0 : ℝ) 1, |φ p| ≤ Mφ)
    (hφ'_bd : ∀ p ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ Mφ)
    (hα_asymp : ∀ q ≥ Q_α,
      |orthoAlpha ω s φ h q - a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q) ∧
      |orthoAlpha' ω s φ h q + lam * a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q))
    (hH1_perp : ∀ q₀ ≥ Qμ,
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2)) ≤ C_perp * Real.exp (-2 * σ * q₀))
    {q₀ : ℝ} (hq₀ : q₀ ≥ max Qμ Q_α) :
    let rem : ℝ → ℝ → ℝ := fun q p ↦
      h q p - laminarHeightProfile (vorticityPrimitive ω) s p - eigenmodeStrip lam a φ q p
    (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
      (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)) ≤
      (2 * C_perp + 6 * C_α ^ 2 * Mφ ^ 2) * Real.exp (-2 * σ * q₀) := by
  intro rem
  have hQ₁_nn : 0 ≤ max Qμ Q_α := le_trans hQμ_nn (le_max_left _ _)
  obtain ⟨hcwP, hcwPq, hcwPp, _⟩ := continuous_ortho_fields hω hs hpe hh
  have hcd_h := hh.memStripC2Holder.contDiffOn
  let w : ℝ → ℝ → ℝ :=
    fun q p ↦ h q p - laminarStripHeight (vorticityPrimitive ω) s q p
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hcd_e := contDiffOn_two_eigenmodeStrip hω.continuousOn hs hpe a
  have hcd_rem : ContDiffOn ℝ 2 (Function.uncurry rem) closedUnitStrip := by
    have hfun : Function.uncurry rem =
        fun z ↦ Function.uncurry w z - Function.uncurry (eigenmodeStrip lam a φ) z := by
      ext ⟨q, p⟩; rfl
    rw [hfun]; exact hcd_w.sub hcd_e
  have hc_rem := ((hcd_rem.continuousOn.pow 2).add
    ((continuousOn_stripDerivQ_of_contDiffOn_one (hcd_rem.of_le one_le_two)).pow 2)).add
    ((continuousOn_stripDerivP_of_contDiffOn_one (hcd_rem.of_le one_le_two)).pow 2)
  have hc_perp := ((hcwP.pow 2).add (hcwPq.pow 2)).add (hcwPp.pow 2)
  have hsub : Icc q₀ (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hc_rem_i := continuousOn_intervalIntegral_p_of_eq
    (F := fun q p ↦ rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)
    (hc_rem.mono hsub) (fun _ _ ↦ rfl)
  have hc_perp_i := continuousOn_intervalIntegral_p_of_eq
    (F := fun q p ↦ orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
      orthoRemP ω s φ h q p ^ 2)
    (hc_perp.mono hsub) (fun _ _ ↦ rfl)
  have hi_perp_q : IntervalIntegrable (fun q ↦ 2 * ∫ p in (0 : ℝ)..1,
      (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
        orthoRemP ω s φ h q p ^ 2)) volume q₀ (q₀ + 1) :=
    (hc_perp_i.const_mul 2).intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith : q₀ ≤ q₀ + 1)
    (hc_rem_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
    (hi_perp_q.add
      (intervalIntegrable_const (c := 6 * C_α ^ 2 * Mφ ^ 2 * Real.exp (-2 * σ * q₀))))
    fun q hq ↦ by
      have hi_rem_p : IntervalIntegrable (fun p ↦
          rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2) volume 0 1 :=
        (hc_rem.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ _, hp⟩).intervalIntegrable_of_Icc zero_le_one
      have hi_perp_p : IntervalIntegrable (fun p ↦ 2 * (orthoRem ω s φ h q p ^ 2 +
          orthoRemQ ω s φ h q p ^ 2 + orthoRemP ω s φ h q p ^ 2)) volume 0 1 :=
        ((hc_perp.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ _, hp⟩).const_mul 2).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_const_mul 2,
        show (6 * C_α ^ 2 * Mφ ^ 2 * Real.exp (-2 * σ * q₀)) =
          ∫ _p in (0 : ℝ)..1, (6 * C_α ^ 2 * Mφ ^ 2 * Real.exp (-2 * σ * q₀)) by
          rw [intervalIntegral.integral_const, sub_zero, one_smul],
        ← intervalIntegral.integral_add hi_perp_p intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on zero_le_one hi_rem_p
        (hi_perp_p.add intervalIntegrable_const) fun p hp ↦ ?_
      have hq_ge : Q_α ≤ q := ((le_max_right Qμ Q_α).trans hq₀).trans hq.1
      have hα_q := hα_asymp q hq_ge
      have hexp_le : Real.exp (-2 * ν * q) ≤ Real.exp (-2 * σ * q₀) :=
        Real.exp_le_exp.mpr (by nlinarith only [hq.1, hσ_pos, hσ_lt_ν, hQ₁_nn.trans hq₀])
      have hjw := stripJet_sub_laminar hω hs hcd_h (q := q) hp
      have hje := stripJet_eigenmodeStrip hω.continuousOn hs hpe a (q := q) hp
      have hrem_q : stripDerivQ rem q p = orthoRemQ ω s φ h q p +
          (orthoAlpha' ω s φ h q + lam * a * Real.exp (-lam * q)) * φ p := by
        have hd : HasDerivAt (fun q' ↦ rem q' p)
            (stripDerivQ w q p - stripDerivQ (eigenmodeStrip lam a φ) q p) q :=
          (hasDerivAt_q_of_contDiffOn_one (hcd_w.of_le one_le_two) hp).fun_sub
            (hasDerivAt_q_of_contDiffOn_one (hcd_e.of_le one_le_two) hp)
        rw [stripDerivQ_apply, hd.deriv, hjw.1, hje.1]
        dsimp only [orthoRemQ]; ring
      have hrem_p : stripDerivP rem q p = orthoRemP ω s φ h q p +
          (orthoAlpha ω s φ h q - a * Real.exp (-lam * q)) *
            derivWithin φ (Icc (0 : ℝ) 1) p := by
        have hd : HasDerivWithinAt (fun p' ↦ rem q p')
            (stripDerivP w q p - stripDerivP (eigenmodeStrip lam a φ) q p) (Icc (0 : ℝ) 1) p :=
          (hasDerivWithinAt_p_of_contDiffOn_one (hcd_w.of_le one_le_two) hp).fun_sub
            (hasDerivWithinAt_p_of_contDiffOn_one (hcd_e.of_le one_le_two) hp)
        rw [stripDerivP_apply, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp), hjw.2.1, hje.2.1]
        dsimp only [orthoRemP]; ring
      have hrem_v : rem q p = orthoRem ω s φ h q p +
          (orthoAlpha ω s φ h q - a * Real.exp (-lam * q)) * φ p := by
        dsimp only [rem, orthoRem]; rw [eigenmodeStrip_apply, laminarStripHeight_apply]; ring
      have hsq_bd : ∀ {x y : ℝ}, |x| ≤ C_α * Real.exp (-ν * q) → |y| ≤ Mφ →
          (x * y) ^ 2 ≤ C_α ^ 2 * Mφ ^ 2 * Real.exp (-2 * σ * q₀) := by
        intro x y hx hy
        rw [← sq_abs, abs_mul]
        have h1 := mul_le_mul hx hy (abs_nonneg _) (by positivity)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (C_α * Real.exp (-ν * q) * Mφ) ^ 2 =
            C_α ^ 2 * Mφ ^ 2 * Real.exp (-2 * ν * q) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * (-ν * q) = -2 * ν * q by push_cast; ring]
          ring
        have h4 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ C_α ^ 2 * Mφ ^ 2 by positivity)
        linarith
      have hs1 := hsq_bd hα_q.1 (hφ_bd p hp)
      have hs2 := hsq_bd hα_q.2 (hφ_bd p hp)
      have hs3 := hsq_bd hα_q.1 (hφ'_bd p hp)
      rw [hrem_v, hrem_q, hrem_p]
      nlinarith [sq_nonneg (orthoRem ω s φ h q p -
          (orthoAlpha ω s φ h q - a * Real.exp (-lam * q)) * φ p),
        sq_nonneg (orthoRemQ ω s φ h q p -
          (orthoAlpha' ω s φ h q + lam * a * Real.exp (-lam * q)) * φ p),
        sq_nonneg (orthoRemP ω s φ h q p -
          (orthoAlpha ω s φ h q - a * Real.exp (-lam * q)) *
            derivWithin φ (Icc (0 : ℝ) 1) p)]
  rw [intervalIntegral.integral_add hi_perp_q intervalIntegrable_const,
    intervalIntegral.integral_const_mul 2,
    intervalIntegral.integral_const, show q₀ + 1 - q₀ = 1 by ring, one_smul] at hmono
  have hp_bd := hH1_perp q₀ ((le_max_left Qμ Q_α).trans hq₀)
  linarith

/-- Step 6b: **Super-$\lambda_1$ unit-box $H^1$ decay of the principal-mode remainder**:
there exist $a \in \mathbb{R}$, $\sigma \in (\lambda_1, 2 \lambda_1)$, $C_1 > 0$, $Q_1 \ge 0$
such that the remainder $f(q, p) = h(q, p) - H(p; s) - a \varphi_1(p) e^{-\lambda_1 q}$ satisfies
$\|f\|_{H^1([q_0, q_0 + 1] \times [0, 1])}^2 \le C_1 e^{-2 \sigma q_0}$ for all $q_0 \ge Q_1$. -/
theorem exists_principal_mode_H1_remainder {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ a σ C₁ Q₁ : ℝ, lam < σ ∧ σ < 2 * lam ∧ 0 < C₁ ∧ 0 ≤ Q₁ ∧
      let Ω := vorticityPrimitive ω
      let rem : ℝ → ℝ → ℝ := fun q p ↦
        h q p - laminarHeightProfile Ω s p - eigenmodeStrip lam a φ q p
      ∀ q₀ ≥ Q₁,
        (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)) ≤
          C₁ * Real.exp (-2 * σ * q₀) := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hlam_pos : 0 < lam := hpe.lam_pos
  obtain ⟨δμ, hδμ_pos, hgap_raw⟩ :=
    exists_spectral_gap_of_isPrincipalDispersionEigenpair hΩ hs hpe
  let σ₀ : ℝ := Real.sqrt (lam ^ 2 + δμ)
  have hσ₀_sq : σ₀ ^ 2 = lam ^ 2 + δμ := Real.sq_sqrt (by positivity)
  have hlam_lt_σ₀ : lam < σ₀ := by
    have hsq : lam ^ 2 < σ₀ ^ 2 := by rw [hσ₀_sq]; linarith
    nlinarith [hlam_pos, Real.sqrt_nonneg (lam ^ 2 + δμ)]
  have hσ₀_pos : 0 < σ₀ := hlam_pos.trans hlam_lt_σ₀
  let σ : ℝ := (lam + min σ₀ (2 * lam)) / 2
  have hlam_lt_σ : lam < σ := by
    dsimp only [σ]; linarith [lt_min hlam_lt_σ₀ (by linarith : lam < 2 * lam)]
  have hσ_lt_σ₀ : σ < σ₀ := by dsimp only [σ]; linarith [min_le_left σ₀ (2 * lam)]
  have hσ_lt_2lam : σ < 2 * lam := by dsimp only [σ]; linarith [min_le_right σ₀ (2 * lam)]
  have hσ_pos : 0 < σ := hlam_pos.trans hlam_lt_σ
  let ν : ℝ := (σ + 2 * lam) / 2
  have hσ_lt_ν : σ < ν := by dsimp only [ν]; linarith
  have hν_lt_2lam : ν < 2 * lam := by dsimp only [ν]; linarith
  have hlam_lt_ν : lam < ν := hlam_lt_σ.trans hσ_lt_ν
  let μ : ℝ := ν / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  have hμ_lt_lam : μ < lam := by dsimp only [μ]; linarith
  have hα_ex : ∃ a C_α Q_α : ℝ, 0 < C_α ∧ 0 ≤ Q_α ∧
      ∀ q ≥ Q_α,
        |orthoAlpha ω s φ h q - a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q) ∧
        |orthoAlpha' ω s φ h q + lam * a * Real.exp (-lam * q)| ≤ C_α * Real.exp (-ν * q) :=
    exists_principal_mode_asymptotics hω hs hdisp hbern hpe hh htop_lim hlam_lt_ν hν_lt_2lam
  obtain ⟨a, C_α, Q_α, hCα_pos, hQα_nn, hα_asymp⟩ := hα_ex
  obtain ⟨Cμ, Qμ, hCμ_pos, hQμ_nn, hdec_c1, _⟩ :=
    exists_sub_lam_exp_decay hω hs hdisp hbern hpe hh htop_lim hμ_pos hμ_lt_lam
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let MH : ℝ := laminarDerivProfile (vorticityPrimitive ω) s pmax
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  obtain ⟨hJP_d, horth⟩ := orthogonal_fluxEnergy_identities hω hs hbern hpe hh
  obtain ⟨hcwP, hcwPq, hcwPp, hJP'_cont⟩ := continuous_ortho_fields hω hs hpe hh
  obtain ⟨hcF1, hcF2, _, _, _, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  let θ : ℝ := 1 - laminarDispersionIntegral (vorticityPrimitive ω) s
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  let γ_gap : ℝ := 1 - σ / σ₀
  have hγ_pos : 0 < γ_gap := by
    dsimp only [γ_gap]; rw [sub_pos, div_lt_one hσ₀_pos]; exact hσ_lt_σ₀
  let ε₂ : ℝ := γ_gap / 4
  let ε₁ : ℝ := γ_gap * σ₀ ^ 2 / (4 * σ)
  let K_F : ℝ := (σ * MH / (2 * ε₁)) + (MH / (4 * ε₂)) + (MH ^ 3 / (4 * ε₂ * θ))
  let C_F0 : ℝ := 4 * C_F ^ 2 * Cμ ^ 4
  let C_err : ℝ := K_F * (2 * C_F0)
  let C_H : ℝ := MH + MH ^ 3 / θ + MH / σ₀ ^ 2
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  have hKF_pos : 0 < K_F := by positivity
  have hCF0_pos : 0 < C_F0 := by positivity
  have hCerr_pos : 0 < C_err := by positivity
  have hCH_pos : 0 < C_H := by positivity
  have hFsq_bd : ∀ q ≥ Qμ,
      (∫ p in (0 : ℝ)..1,
        (djFlux1 (vorticityPrimitive ω) s h q p ^ 2 +
          djFlux2 (vorticityPrimitive ω) s h q p ^ 2)) ≤ 2 * C_F0 * Real.exp (-2 * ν * q) := by
    intro q hq
    have hexp_sq : (Cμ * Real.exp (-μ * q)) ^ 2 = Cμ ^ 2 * Real.exp (-ν * q) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; dsimp only [μ]; ring
    have hi_f : IntervalIntegrable (fun p ↦
        djFlux1 (vorticityPrimitive ω) s h q p ^ 2 +
          djFlux2 (vorticityPrimitive ω) s h q p ^ 2) volume 0 1 :=
      (((hcF1.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ _, hp⟩).pow 2).add
        ((hcF2.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ _, hp⟩).pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one hi_f
      (intervalIntegrable_const (c := 2 * C_F0 * Real.exp (-2 * ν * q))) fun p hp ↦ by
        have hd := hdec_c1 q hq p hp
        have hf := hCF q p hp
        have hwq2 : stripDerivQ h q p ^ 2 ≤ Cμ ^ 2 * Real.exp (-ν * q) := by
          rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.1 2
        have hwp2 :
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2 ≤
              Cμ ^ 2 * Real.exp (-ν * q) := by
          rw [← sq_abs, ← hexp_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd.2.2 2
        have hsum_bd : C_F * (stripDerivQ h q p ^ 2 +
            (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2) ≤
            2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := by
          have ha := mul_le_mul_of_nonneg_left (add_le_add hwq2 hwp2) hCF_pos.le
          have halg : C_F * (Cμ ^ 2 * Real.exp (-ν * q) + Cμ ^ 2 * Real.exp (-ν * q)) =
              2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := by ring
          linarith
        have h1 : |djFlux1 (vorticityPrimitive ω) s h q p| ≤
            2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := hf.1.trans hsum_bd
        have h2 : |djFlux2 (vorticityPrimitive ω) s h q p| ≤
            2 * C_F * Cμ ^ 2 * Real.exp (-ν * q) := hf.2.1.trans hsum_bd
        have hsq_id : (2 * C_F * Cμ ^ 2 * Real.exp (-ν * q)) ^ 2 =
            C_F0 * Real.exp (-2 * ν * q) := by
          rw [mul_pow, ← Real.exp_nat_mul]; dsimp only [C_F0]
          congr 1 <;> [ring; (congr 1; push_cast; ring)]
        have hs1 : djFlux1 (vorticityPrimitive ω) s h q p ^ 2 ≤
            C_F0 * Real.exp (-2 * ν * q) := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq hsq_id
        have hs2 : djFlux2 (vorticityPrimitive ω) s h q p ^ 2 ≤
            C_F0 * Real.exp (-2 * ν * q) := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq hsq_id
        linarith
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact hmono
  have hJP_ineq : ∀ q ≥ Qμ,
      2 * σ * |orthoJP ω s φ h q| ≤ orthoJP' ω s φ h q + C_err * Real.exp (-2 * ν * q) ∧
      (1 / (2 * C_H)) * (∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2)) ≤
        orthoJP' ω s φ h q + C_err * Real.exp (-2 * ν * q) := fun q hq ↦
    orthoJP_spectral_gap_slice hω hs hdisp hpe hh hσ_pos hσ_lt_σ₀ hMH_pos
      (fun p hp ↦ hpmax hp)
      (fun v hv hv0 hv_o ↦ by rw [hσ₀_sq]; exact hgap_raw v hv hv0 hv_o)
      (horth q) (hFsq_bd q hq)
  have hJP_tend := orthoJP_tendsto_zero hω hs hdisp hbern hpe hh htop_lim
  obtain ⟨C_J, hCJ_pos, hJP_exp⟩ := two_sided_gronwall_abs_le hJP_d hJP'_cont hJP_tend
    hQμ_nn hσ_pos hσ_lt_ν hCerr_pos.le (fun q hq ↦ (hJP_ineq q hq).1)
  let C_perp : ℝ := 2 * C_H * (2 * C_J + C_err)
  have hCperp_pos : 0 < C_perp := by positivity
  have hH1_perp : ∀ q₀ ≥ Qμ,
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2)) ≤ C_perp * Real.exp (-2 * σ * q₀) := by
    intro q₀ hq₀
    have hsub : Icc q₀ (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hcH1 := ((hcwP.pow 2).add (hcwPq.pow 2)).add (hcwPp.pow 2)
    have hcH1_i := continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
        orthoRemP ω s φ h q p ^ 2)
      (hcH1.mono hsub) (fun _ _ ↦ rfl)
    have hcexp : Continuous (fun q ↦ C_err * Real.exp (-2 * ν * q)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcrhs : Continuous (fun q ↦ orthoJP' ω s φ h q + C_err * Real.exp (-2 * ν * q)) :=
      hJP'_cont.add hcexp
    have hmono := intervalIntegral.integral_mono_on (by linarith : q₀ ≤ q₀ + 1)
      ((hcH1_i.const_mul (1 / (2 * C_H))).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hcrhs.intervalIntegrable q₀ (q₀ + 1)) fun q hq ↦ (hJP_ineq q (hq₀.trans hq.1)).2
    rw [intervalIntegral.integral_const_mul (1 / (2 * C_H)),
      intervalIntegral.integral_add (hJP'_cont.intervalIntegrable q₀ (q₀ + 1))
        (hcexp.intervalIntegrable q₀ (q₀ + 1)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hJP_d t)
        (hJP'_cont.intervalIntegrable q₀ (q₀ + 1))] at hmono
    have herr_int : (∫ q in q₀..(q₀ + 1), C_err * Real.exp (-2 * ν * q)) ≤
        C_err * Real.exp (-2 * σ * q₀) := by
      have hm := intervalIntegral.integral_mono_on (by linarith : q₀ ≤ q₀ + 1)
        (hcexp.intervalIntegrable (μ := volume) q₀ (q₀ + 1))
        (intervalIntegrable_const (c := C_err * Real.exp (-2 * σ * q₀))) fun q hq ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith only [hq.1, hσ_lt_ν, hσ_pos, hQμ_nn.trans hq₀]))
            hCerr_pos.le
      rw [intervalIntegral.integral_const, show q₀ + 1 - q₀ = 1 by ring, one_smul] at hm
      exact hm
    have hJdiff : orthoJP ω s φ h (q₀ + 1) - orthoJP ω s φ h q₀ ≤
        2 * C_J * Real.exp (-2 * σ * q₀) := by
      have h1 := (abs_le.mp (hJP_exp (q₀ + 1) (by linarith))).2
      have h2 := (abs_le.mp (hJP_exp q₀ hq₀)).1
      have he : Real.exp (-2 * σ * (q₀ + 1)) ≤ Real.exp (-2 * σ * q₀) :=
        Real.exp_le_exp.mpr (by nlinarith only [hσ_pos])
      nlinarith only [h1, h2, he, hCJ_pos]
    have hstep : (1 / (2 * C_H)) * (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2)) ≤
        (2 * C_J + C_err) * Real.exp (-2 * σ * q₀) := by
      have hdist : (2 * C_J + C_err) * Real.exp (-2 * σ * q₀) =
          2 * C_J * Real.exp (-2 * σ * q₀) + C_err * Real.exp (-2 * σ * q₀) := by ring
      linarith only [hmono, herr_int, hJdiff, hdist]
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * C_H by positivity)
    have hcancel : 2 * C_H * ((1 / (2 * C_H)) * (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
          orthoRemP ω s φ h q p ^ 2))) =
        ∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (orthoRem ω s φ h q p ^ 2 + orthoRemQ ω s φ h q p ^ 2 +
            orthoRemP ω s φ h q p ^ 2) := by
      field_simp [hCH_pos.ne']
    rw [← hcancel]; exact hmul.trans_eq (by dsimp only [C_perp]; ring)
  obtain ⟨Mφ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpe.robin.continuousOn_phi
  obtain ⟨Mφ1, hMφ1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hpe.robin.continuousOn_derivWithin
  let Mφ : ℝ := max 1 (max Mφ0 Mφ1)
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Q₁ : ℝ := max Qμ Q_α
  have hQ₁_nn : 0 ≤ Q₁ := le_trans hQμ_nn (le_max_left _ _)
  let C₁ : ℝ := 2 * C_perp + 6 * C_α ^ 2 * Mφ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨a, σ, C₁, Q₁, hlam_lt_σ, hσ_lt_2lam, hC₁_pos, hQ₁_nn, ?_⟩
  intro Ω rem q₀ hq₀
  exact rem_H1_box_of_ortho_H1 hω hs hpe hh hσ_pos hσ_lt_ν hQμ_nn hCα_pos hMφ_pos
    (fun p hp ↦ (hMφ0 p hp).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun p hp ↦ (hMφ1 p hp).trans ((le_max_right _ _).trans (le_max_right _ _)))
    hα_asymp hH1_perp hq₀

end OrthogonalRemainder

end WaterWave
