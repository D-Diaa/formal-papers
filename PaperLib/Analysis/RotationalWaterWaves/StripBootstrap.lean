module

public import PaperLib.Analysis.RotationalWaterWaves.StripFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sub-$\\lambda_1$ Exponential Decay Bootstrap on the Unit Strip

Proves sub-$\\lambda_1$ exponential decay in unit-box $H^1$, unit-box $H^2$, and uniform
$C^1(\\overline{S})$ norms for every rate $\\mu \\in (0, \\lambda_1)$:

1. Flux-energy monotonicity and exponential $H^1$ decay (`exists_sub_lam_H1_decay`) via the sharp
   Picone inequality `picone_laminar_le`.
2. Caccioppoli $H^1 \\to H^2$ upgrade and Sobolev–Lipschitz $C^1$ exponential bootstrap
   (`exists_sub_lam_exp_decay`).

## Main declarations

- `WaterWave.exists_sub_lam_H1_decay`, `WaterWave.exists_sub_lam_exp_decay`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Sub-$\\lambda_1$ flux-energy decay and $H^1 \\to H^2 \\to C^1$ bootstrap -/

section SubLamBootstrap

private lemma continuousOn_diff_laminar_jet {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
    ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip ∧
    ContinuousOn (Function.uncurry w) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (stripDerivQ h)) closedUnitStrip ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 -
      laminarDerivProfile Ω s z.2) closedUnitStrip := by
  intro Ω w
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  exact ⟨hcd_w, hcd_w.continuousOn,
    continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two),
    (continuousOn_stripDerivP_of_contDiffOn_one (hcd_h.of_le one_le_two)).sub
      ((continuousOn_laminarDerivProfile hΩ hs).comp continuousOn_snd fun _ hz ↦ hz.2)⟩

/-- Derivative of the horizontal flux energy $J(q) = \int_0^1 w(q, p) A(q, p)\,dp$. -/
theorem hasDerivAt_fluxEnergy {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q' p' ↦ h q' p' - laminarStripHeight Ω s q' p'
    HasDerivAt (fun q' ↦ ∫ p in (0 : ℝ)..1, w q' p * djDivA h q' p)
      ((∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p) +
        ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
            laminarDerivProfile Ω s p ^ 3) - w q 1 ^ 2) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
          (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))) q := by
  intro Ω w
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hcd_h := hh.memStripC2Holder.contDiffOn
  obtain ⟨hcd_w, hcw, hcwq, hcwp⟩ := continuousOn_diff_laminar_jet hω hs hh
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨hcF1, hcF2, _, _, hcA, hcB, hcAq, hcBp⟩ := continuousOn_djFluxes hω hs hh
  have hd_int := hasDerivAt_intervalIntegral_p
    (F := fun q' p' ↦ w q' p' * djDivA h q' p')
    (Fq := fun q' p' ↦ stripDerivQ h q' p' * djDivA h q' p' + w q' p' * djDivAQ h q' p')
    (hcw.mul hcA) ((hcwq.mul hcA).add (hcw.mul hcAq))
    (fun q' p' hp' ↦ by
      have hwq : HasDerivAt (fun t ↦ w t p') (stripDerivQ h q' p') q' := by
        have h1 := hasDerivAt_q_of_contDiffOn_one (hcd_w.of_le one_le_two) hp' (q := q')
        rw [(stripJet_sub_laminar hω hs hcd_h hp').1] at h1; exact h1
      exact hwq.fun_mul (hasDerivAt_djDivA_q hh hp' (q := q'))) q
  refine hd_int.congr_deriv ?_
  have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
    hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hibp_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ w q p' * djDivB Ω s h q p')
        ((stripDerivP h q p - laminarDerivProfile Ω s p) * djDivB Ω s h q p +
          w q p * djDivBP ω h q p) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hwp : HasDerivWithinAt (fun p' ↦ w q p')
        (stripDerivP h q p - laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) p := by
      have h1 := hasDerivWithinAt_p_of_contDiffOn_one (hcd_w.of_le one_le_two) hp (q := q)
      rw [(stripJet_sub_laminar hω hs hcd_h hp).2.1] at h1; exact h1
    exact hwp.fun_mul (hasDerivWithinAt_djDivB_p hω hs hh hp (q := q))
  have hc_wpB : ContinuousOn (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) *
      djDivB Ω s h q p) (Icc (0 : ℝ) 1) :=
    (hcwp.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩).mul
      (hslice_c hcB)
  have hc_wBp : ContinuousOn (fun p ↦ w q p * djDivBP ω h q p) (Icc (0 : ℝ) 1) :=
    (hslice_c hcw).mul (hslice_c hcBp)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hibp_deriv (hc_wpB.add hc_wBp)
  rw [show w q 0 = 0 by dsimp only [w]; rw [hh.bot_zero q, laminarStripHeight_apply,
    laminarHeightProfile_zero, sub_self], zero_mul, sub_zero, djDivB_top_eq hs hbern hh q,
    show h q 1 - laminarHeightProfile Ω s 1 = w q 1 from rfl, ← sq,
    intervalIntegral.integral_add (hc_wpB.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc_wBp.intervalIntegrable_of_Icc (μ := volume) zero_le_one)] at hftc
  have hAq_neg : (∫ p in (0 : ℝ)..1, w q p * djDivAQ h q p) =
      -(∫ p in (0 : ℝ)..1, w q p * djDivBP ω h q p) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    have h0 := djDivAQ_add_djDivBP_eq_zero hω hh (q := q) hp
    have h1 : djDivAQ h q p = -djDivBP ω h q p := by linarith
    rw [h1]; ring
  have hsplit1 : (∫ p in (0 : ℝ)..1,
        (stripDerivQ h q p * djDivA h q p + w q p * djDivAQ h q p)) =
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p * djDivA h q p) +
        (∫ p in (0 : ℝ)..1, w q p * djDivAQ h q p) :=
    intervalIntegral.integral_add
      (((hslice_c hcwq).mul (hslice_c hcA)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((hslice_c hcw).mul (hslice_c hcAq)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hwqA_eq : (∫ p in (0 : ℝ)..1, stripDerivQ h q p * djDivA h q p) =
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p) -
        (∫ p in (0 : ℝ)..1, stripDerivQ h q p * djFlux1 Ω s h q p) := by
    have hcongr : EqOn (fun p ↦ stripDerivQ h q p * djDivA h q p)
        (fun p ↦ stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p -
          stripDerivQ h q p * djFlux1 Ω s h q p) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp
      dsimp only
      rw [← djDivA_eq (hh.stripDerivP_ne_zero hp)
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne']
      ring
    have hi1 : IntervalIntegrable (fun p ↦ stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p)
        volume 0 1 :=
      (((hslice_c hcwq).pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ stripDerivQ h q p * djFlux1 Ω s h q p) volume 0 1 :=
      ((hslice_c hcwq).mul (hslice_c hcF1)).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2]
  have hwpB_eq : (∫ p in (0 : ℝ)..1,
        (stripDerivP h q p - laminarDerivProfile Ω s p) * djDivB Ω s h q p) =
      (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
          laminarDerivProfile Ω s p ^ 3) -
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) *
          djFlux2 Ω s h q p) := by
    have hcongr : EqOn
        (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) * djDivB Ω s h q p)
        (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
            laminarDerivProfile Ω s p ^ 3 -
          (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp
      dsimp only
      rw [← djDivB_eq (hh.stripDerivP_ne_zero hp)
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne']
      ring
    have hwp_s : ContinuousOn (fun p ↦ stripDerivP h q p - laminarDerivProfile Ω s p)
        (Icc (0 : ℝ) 1) :=
      hcwp.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩
    have hi1 : IntervalIntegrable (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
        laminarDerivProfile Ω s p ^ 3) volume 0 1 :=
      ((hwp_s.pow 2).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) *
        djFlux2 Ω s h q p) volume 0 1 :=
      (hwp_s.mul (hslice_c hcF2)).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2]
  have hF_add : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
        (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p)) =
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p * djFlux1 Ω s h q p) +
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) *
          djFlux2 Ω s h q p) :=
    intervalIntegral.integral_add
      (((hslice_c hcwq).mul (hslice_c hcF1)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((hcwp.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩).mul
        (hslice_c hcF2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  linarith

private lemma fluxEnergy_deriv_lower_bound {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {μ MH C_F η q : ℝ} (hμ_pos : 0 < μ) (hMH_pos : 0 < MH)
    (hpmax : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hCF_pos : 0 < C_F) (hη_pos : 0 < η)
    (hCF : ∀ p ∈ Icc (0 : ℝ) 1,
      |djFlux1 (vorticityPrimitive ω) s h q p| ≤
        C_F * (stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2) ∧
      |djFlux2 (vorticityPrimitive ω) s h q p| ≤
        C_F * (stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2))
    (hcl_all : ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarStripHeight (vorticityPrimitive ω) s q p| ≤ η ∧
      |stripDerivQ h q p| ≤ η ∧
      |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| ≤ η)
    (hη1 : 2 * C_F * η *
      (MH + MH ^ 3 / (1 - laminarDispersionIntegral (vorticityPrimitive ω) s) +
        MH / lam ^ 2) ≤ 1 / 2)
    (hη2 : 2 * C_F * η *
      (MH + MH ^ 3 / (1 - laminarDispersionIntegral (vorticityPrimitive ω) s) +
        MH / lam ^ 2) ≤ (1 - μ / lam) / 2)
    (hη3 : 2 * μ * C_F * η *
      (MH + MH ^ 3 / (1 - laminarDispersionIntegral (vorticityPrimitive ω) s) +
        MH / lam ^ 2) ≤ (1 - μ / lam) / 2) :
    let Ω := vorticityPrimitive ω
    let C_H := MH + MH ^ 3 / (1 - laminarDispersionIntegral Ω s) + MH / lam ^ 2
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
    let Jq := ∫ p in (0 : ℝ)..1, w q p * djDivA h q p
    let J'q :=
      (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p) +
        ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
            laminarDerivProfile Ω s p ^ 3) - w q 1 ^ 2) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
          (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))
    2 * μ * |Jq| ≤ J'q ∧
    (1 / (2 * C_H)) * (∫ p in (0 : ℝ)..1,
      (w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)) ≤ J'q := by
  intro Ω C_H w Jq J'q
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hθ_pos : 0 < 1 - laminarDispersionIntegral Ω s := sub_pos.mpr hdisp
  have hlam_pos : 0 < lam := hpe.lam_pos
  have hCH_pos : 0 < C_H := by dsimp only [C_H]; positivity
  have hcd_h := hh.memStripC2Holder.contDiffOn
  obtain ⟨hcd_w, hcw, hcwq, hcwp⟩ := continuousOn_diff_laminar_jet hω hs hh
  obtain ⟨hcF1, hcF2, _, _, hcA, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hslice_c : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) closedUnitStrip →
      ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) := fun hF ↦
    hF.comp ((continuousOn_const (c := q)).prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hwp_s : ContinuousOn (fun p ↦ stripDerivP h q p - laminarDerivProfile Ω s p)
      (Icc (0 : ℝ) 1) :=
    hcwp.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
      fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hw_slice : ContDiffOn ℝ 1 (fun p ↦ w q p) (Icc (0 : ℝ) 1) :=
    contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) q
  have hw0 : w q 0 = 0 := by
    dsimp only [w]
    rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero, sub_self]
  have hdw_eq : ∀ p ∈ Icc (0 : ℝ) 1, derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p =
      stripDerivP h q p - laminarDerivProfile Ω s p := fun p hp ↦ by
    rw [← stripDerivP_apply]; exact (stripJet_sub_laminar hω hs hcd_h hp).2.1
  set X := ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p
  set P := ∫ p in (0 : ℝ)..1,
    (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 / laminarDerivProfile Ω s p ^ 3
  set Y := P - w q 1 ^ 2
  set Z := ∫ p in (0 : ℝ)..1, w q p ^ 2 / laminarDerivProfile Ω s p
  set H1 := ∫ p in (0 : ℝ)..1,
    (w q p ^ 2 + stripDerivQ h q p ^ 2 + (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)
  have hpic : lam ^ 2 * Z ≤ Y := by
    have h1 := picone_laminar_le hΩ hs hpe hw_slice hw0
    have hcongr : (∫ p in (0 : ℝ)..1, derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile Ω s p ^ 3) = P :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp; rw [hdw_eq p hp]
    rw [hcongr] at h1; exact h1
  have htrace : (1 - laminarDispersionIntegral Ω s) * P ≤ Y := by
    have h1 := sq_apply_one_le_dispersion_mul_energy hΩ hs hw_slice hw0
    have hcongr : (∫ p in (0 : ℝ)..1, derivWithin (fun p' ↦ w q p') (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile Ω s p ^ 3) = P :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp; rw [hdw_eq p hp]
    rw [hcongr] at h1; dsimp only [Y]; linarith only [h1]
  have hX_nn : 0 ≤ X := intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos hp)).le
  have hZ_nn : 0 ≤ Z := intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos hp)).le
  have hY_nn : 0 ≤ Y := le_trans (mul_nonneg (sq_nonneg lam) hZ_nn) hpic
  have hc1 : ContinuousOn (fun p ↦ w q p ^ 2) (Icc 0 1) := (hslice_c hcw).pow 2
  have hc2 : ContinuousOn (fun p ↦ stripDerivQ h q p ^ 2) (Icc 0 1) := (hslice_c hcwq).pow 2
  have hc3 : ContinuousOn (fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)
      (Icc 0 1) := hwp_s.pow 2
  have hH1_le : H1 ≤ C_H * (X + Y) := by
    have hsplit : H1 = (∫ p in (0 : ℝ)..1, w q p ^ 2) +
        (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) +
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) := by
      dsimp only [H1]
      rw [intervalIntegral.integral_add
        ((hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).add
          (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one))
        (hc3.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
        intervalIntegral.integral_add
          (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    have hbd_w : (∫ p in (0 : ℝ)..1, w q p ^ 2) ≤ MH * Z := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (((hc1.div hHp_cont fun p hp ↦
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
            MH).intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun p hp ↦ ?_
      have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
      have hle : laminarDerivProfile Ω s p ≤ MH := hpmax p hp
      rw [mul_div_assoc', le_div_iff₀ hHp_p]
      nlinarith only [hle, sq_nonneg (w q p)]
    have hbd_wq : (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤ MH * X := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (((hc2.div hHp_cont fun p hp ↦
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne').const_mul
            MH).intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun p hp ↦ ?_
      have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
      have hle : laminarDerivProfile Ω s p ≤ MH := hpmax p hp
      rw [mul_div_assoc', le_div_iff₀ hHp_p]
      nlinarith only [hle, sq_nonneg (stripDerivQ h q p)]
    have hbd_wp : (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
        MH ^ 3 * P := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc3.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((hc3.div (hHp_cont.pow 3) fun p hp ↦
          (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne').const_mul (MH ^ 3)
          |>.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun p hp ↦ ?_
      have hHp3 := pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3
      rw [mul_div_assoc', le_div_iff₀ hHp3]
      have hpow : laminarDerivProfile Ω s p ^ 3 ≤ MH ^ 3 :=
        pow_le_pow_left₀ (laminarDerivProfile_pos (hs.radicand_pos hp)).le (hpmax p hp) 3
      nlinarith only [hpow, sq_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)]
    have hZ_le : MH * Z ≤ (MH / lam ^ 2) * Y := by
      have h1 := (le_div_iff₀ (sq_pos_of_pos hlam_pos)).mpr
        (by linarith only [hpic] : Z * lam ^ 2 ≤ Y)
      have h2 := mul_le_mul_of_nonneg_left h1 hMH_pos.le
      have h3 : MH * (Y / lam ^ 2) = (MH / lam ^ 2) * Y := by ring
      linarith only [h2, h3]
    have hP_le : MH ^ 3 * P ≤ (MH ^ 3 / (1 - laminarDispersionIntegral Ω s)) * Y := by
      have h1 := (le_div_iff₀ hθ_pos).mpr
        (by linarith only [htrace] : P * (1 - laminarDispersionIntegral Ω s) ≤ Y)
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hMH_pos 3).le
      have h3 : MH ^ 3 * (Y / (1 - laminarDispersionIntegral Ω s)) =
          (MH ^ 3 / (1 - laminarDispersionIntegral Ω s)) * Y := by ring
      linarith only [h2, h3]
    dsimp only [C_H]
    nlinarith only [hsplit, hbd_w, hbd_wq, hbd_wp, hZ_le, hP_le, hX_nn, hY_nn, hMH_pos,
      show 0 ≤ MH ^ 3 / (1 - laminarDispersionIntegral Ω s) by positivity,
      show 0 ≤ MH / lam ^ 2 by positivity]
  have hRF_le : |(∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
      (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))| ≤
      (2 * C_F * η) * H1 := by
    have hnorm : |∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
          (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p)| ≤
        ∫ p in (0 : ℝ)..1, |stripDerivQ h q p * djFlux1 Ω s h q p +
          (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ stripDerivQ h q p * djFlux1 Ω s h q p +
            (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p) zero_le_one
    have hc_l : ContinuousOn (fun p ↦ |stripDerivQ h q p * djFlux1 Ω s h q p +
        (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p|) (Icc (0 : ℝ) 1) :=
      (((hslice_c hcwq).mul (hslice_c hcF1)).add (hwp_s.mul (hslice_c hcF2))).abs
    have hc_r : ContinuousOn (fun p ↦ w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) (Icc (0 : ℝ) 1) :=
      (hc1.add hc2).add hc3
    refine hnorm.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc_l.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((hc_r.const_mul (2 * C_F * η)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      fun p hp ↦ ?_
    have hcl := hcl_all p hp
    have hfb := hCF p hp
    have h1 : |stripDerivQ h q p * djFlux1 Ω s h q p| ≤
        C_F * η * (stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) := by
      rw [abs_mul]
      have hmul := mul_le_mul hcl.2.1 hfb.1 (abs_nonneg _) hη_pos.le
      linarith only [hmul]
    have h2 : |(stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p| ≤
        C_F * η * (stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) := by
      rw [abs_mul]
      have hmul := mul_le_mul hcl.2.2 hfb.2 (abs_nonneg _) hη_pos.le
      linarith only [hmul]
    have htri := abs_add_le (stripDerivQ h q p * djFlux1 Ω s h q p)
      ((stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p)
    nlinarith only [h1, h2, htri, sq_nonneg (w q p), show 0 ≤ C_F * η by positivity]
  have hJ_le : |Jq| ≤ (1 / (2 * lam)) * (X + Y) + (C_F * η) * H1 := by
    have hnorm : |Jq| ≤ ∫ p in (0 : ℝ)..1, |w q p * djDivA h q p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ w q p * djDivA h q p) zero_le_one
    have hc_l : ContinuousOn (fun p ↦ |w q p * djDivA h q p|) (Icc (0 : ℝ) 1) :=
      ((hslice_c hcw).mul (hslice_c hcA)).abs
    have hc_x : ContinuousOn (fun p ↦ stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p)
        (Icc (0 : ℝ) 1) :=
      hc2.div hHp_cont fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    have hc_z : ContinuousOn (fun p ↦ w q p ^ 2 / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      hc1.div hHp_cont fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    have hc_h : ContinuousOn (fun p ↦ w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) (Icc (0 : ℝ) 1) :=
      (hc1.add hc2).add hc3
    have hi_x := hc_x.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_z := (hc_z.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (lam ^ 2)
    have hi_h := (hc_h.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (C_F * η)
    have hi_xz := (hi_x.add hi_z).const_mul (1 / (2 * lam))
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hc_l.intervalIntegrable_of_Icc (μ := volume) zero_le_one) (hi_xz.add hi_h) fun p hp ↦ ?_
    · rw [intervalIntegral.integral_add hi_xz hi_h,
        intervalIntegral.integral_const_mul (1 / (2 * lam)),
        intervalIntegral.integral_add hi_x hi_z,
        intervalIntegral.integral_const_mul (lam ^ 2),
        intervalIntegral.integral_const_mul (C_F * η)] at hmono
      have hlamZ := mul_le_mul_of_nonneg_left
        (show X + lam ^ 2 * Z ≤ X + Y by linarith only [hpic])
        (show 0 ≤ 1 / (2 * lam) by positivity)
      linarith only [hnorm, hmono, hlamZ]
    · have hcl := hcl_all p hp
      have hfb := hCF p hp
      have hHp_p := laminarDerivProfile_pos (hs.radicand_pos hp)
      rw [← djDivA_eq (hh.stripDerivP_ne_zero hp) hHp_p.ne', mul_sub]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos hHp_p, ← mul_div_assoc]
        have hamgm : 2 * lam * (|w q p| * |stripDerivQ h q p|) ≤
            stripDerivQ h q p ^ 2 + lam ^ 2 * w q p ^ 2 := by
          have hsq := sq_nonneg (|stripDerivQ h q p| - lam * |w q p|)
          nlinarith only [hsq, sq_abs (stripDerivQ h q p), sq_abs (w q p)]
        have hdiv := div_le_div_of_nonneg_right hamgm hHp_p.le
        have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1 / (2 * lam) by positivity)
        have hlhs : 1 / (2 * lam) * (2 * lam * (|w q p| * |stripDerivQ h q p|) /
            laminarDerivProfile Ω s p) =
            |w q p| * |stripDerivQ h q p| / laminarDerivProfile Ω s p := by
          field_simp [hlam_pos.ne', hHp_p.ne']
        have hrhs : 1 / (2 * lam) * ((stripDerivQ h q p ^ 2 + lam ^ 2 * w q p ^ 2) /
            laminarDerivProfile Ω s p) =
            1 / (2 * lam) * (stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p +
              lam ^ 2 * (w q p ^ 2 / laminarDerivProfile Ω s p)) := by
          field_simp [hlam_pos.ne', hHp_p.ne']
        linarith only [hmul, hlhs, hrhs]
      · rw [abs_mul]
        have h1 := mul_le_mul hcl.1 hfb.1 (abs_nonneg _) hη_pos.le
        nlinarith only [h1, sq_nonneg (w q p), show 0 ≤ C_F * η by positivity]
  have hRF_XY : |(∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
      (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))| ≤
      (2 * C_F * η * C_H) * (X + Y) := by
    have hmul := mul_le_mul_of_nonneg_left hH1_le (show 0 ≤ 2 * C_F * η by positivity)
    linarith only [hRF_le, hmul]
  have hJ_XY : |Jq| ≤ (1 / (2 * lam) + C_F * η * C_H) * (X + Y) := by
    have hmul := mul_le_mul_of_nonneg_left hH1_le (show 0 ≤ C_F * η by positivity)
    linarith only [hJ_le, hmul]
  have hJ'_ge : (1 - 2 * C_F * η * C_H) * (X + Y) ≤ J'q := by
    have habs := le_abs_self (∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
      (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))
    have hJ'eq : J'q = X + Y - ∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
      (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p) := rfl
    linarith only [hJ'eq, habs, hRF_XY]
  constructor
  · have hcoef : 2 * μ * (1 / (2 * lam) + C_F * η * C_H) ≤ 1 - 2 * C_F * η * C_H := by
      have h1 : 2 * μ * (1 / (2 * lam)) = μ / lam := by field_simp [hlam_pos.ne']
      linarith only [h1, hη2, hη3]
    have h1 := mul_le_mul_of_nonneg_left hJ_XY (show 0 ≤ 2 * μ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef (add_nonneg hX_nn hY_nn)
    linarith only [h1, h2, hJ'_ge]
  · have hhalf : (1 / 2) * (X + Y) ≤ J'q := by
      have h1 := mul_le_mul_of_nonneg_right
        (show 1 / 2 ≤ 1 - 2 * C_F * η * C_H by linarith only [hη1]) (add_nonneg hX_nn hY_nn)
      linarith only [h1, hJ'_ge]
    have hdiv := mul_le_mul_of_nonneg_left hH1_le (show 0 ≤ 1 / (2 * C_H) by positivity)
    have hlhs : 1 / (2 * C_H) * (C_H * (X + Y)) = (1 / 2) * (X + Y) := by
      field_simp [hCH_pos.ne']
    linarith only [hdiv, hlhs, hhalf]

/-- Step 5a: Sub-$\lambda_1$ unit-box $H^1$ exponential decay for every rate
$\mu \in (0, \lambda_1)$. -/
theorem exists_sub_lam_H1_decay {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < lam) :
    ∃ C₁ Q₁ : ℝ, 0 < C₁ ∧ 0 ≤ Q₁ ∧ ∀ a ≥ Q₁,
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        ((h q p - laminarHeightProfile (vorticityPrimitive ω) s p) ^ 2 +
          stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2)) ≤
        C₁ * Real.exp (-2 * μ * a) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  have hθ_pos : 0 < 1 - laminarDispersionIntegral Ω s := sub_pos.mpr hdisp
  have hlam_pos : 0 < lam := hpe.lam_pos
  let C_H : ℝ := MH + MH ^ 3 / (1 - laminarDispersionIntegral Ω s) + MH / lam ^ 2
  have hCH_pos : 0 < C_H := by positivity
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  let gap : ℝ := 1 - μ / lam
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; rw [sub_pos, div_lt_one hlam_pos]; exact hμ_lt
  let η : ℝ := min (1 / (4 * C_F * C_H))
    (min (gap / (4 * C_F * C_H)) (gap / (4 * μ * C_F * C_H)))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη1 : 2 * C_F * η * C_H ≤ 1 / 2 := by
    have hle : η ≤ 1 / (4 * C_F * C_H) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * C_F * C_H by positivity)
    have hval : 2 * C_F * C_H * (1 / (4 * C_F * C_H)) = 1 / 2 := by
      field_simp [hCF_pos.ne', hCH_pos.ne']; ring
    linarith only [hmul, hval]
  have hη2 : 2 * C_F * η * C_H ≤ gap / 2 := by
    have hle : η ≤ gap / (4 * C_F * C_H) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * C_F * C_H by positivity)
    have hval : 2 * C_F * C_H * (gap / (4 * C_F * C_H)) = gap / 2 := by
      field_simp [hCF_pos.ne', hCH_pos.ne']; ring
    linarith only [hmul, hval]
  have hη3 : 2 * μ * C_F * η * C_H ≤ gap / 2 := by
    have hle : η ≤ gap / (4 * μ * C_F * C_H) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * μ * C_F * C_H by positivity)
    have hval : 2 * μ * C_F * C_H * (gap / (4 * μ * C_F * C_H)) = gap / 2 := by
      field_simp [hμ_pos.ne', hCF_pos.ne', hCH_pos.ne']; ring
    linarith only [hmul, hval]
  obtain ⟨Qraw, hQraw⟩ :=
    tendsto_stripJet_laminar_atTop hω hs hdisp hbern hh htop_lim η hη_pos
  let Q₁ : ℝ := max Qraw 0
  have hQ₁_nn : 0 ≤ Q₁ := le_max_right _ _
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  let J : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, w q p * djDivA h q p
  let J' : ℝ → ℝ := fun q ↦
    (∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p) +
      ((∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
          laminarDerivProfile Ω s p ^ 3) - w q 1 ^ 2) -
      (∫ p in (0 : ℝ)..1, (stripDerivQ h q p * djFlux1 Ω s h q p +
        (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p))
  have hJ_deriv : ∀ q : ℝ, HasDerivAt J (J' q) q := fun q ↦
    hasDerivAt_fluxEnergy hω hs hbern hh q
  obtain ⟨_, hcw, hcwq, hcwp⟩ := continuousOn_diff_laminar_jet hω hs hh
  obtain ⟨hcF1, hcF2, _, _, hcA, _, _, _⟩ := continuousOn_djFluxes hω hs hh
  have hJ'_ineq : ∀ q ≥ Q₁,
      2 * μ * |J q| ≤ J' q ∧
      (1 / (2 * C_H)) * (∫ p in (0 : ℝ)..1,
        (w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)) ≤ J' q := fun q hq ↦
    fluxEnergy_deriv_lower_bound hω hs hdisp hpe hh hμ_pos hMH_pos (fun p hp ↦ hpmax hp)
      hCF_pos hη_pos
      (fun p hp ↦ ⟨(hCF q p hp).1, (hCF q p hp).2.1⟩)
      (fun p hp ↦ by
        have hcl := hQraw q ((le_max_left Qraw 0).trans hq) p hp
        exact ⟨hcl.1, hcl.2.1, hcl.2.2.1⟩)
      hη1 hη2 hη3
  have hJ_tend : Tendsto J atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Qε, hQε⟩ := tendsto_stripJet_laminar_atTop hω hs hdisp hbern hh htop_lim
      (Real.sqrt (ε * δ / 2)) (Real.sqrt_pos.mpr (by positivity))
    refine ⟨Qε, fun q hq ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnorm : |J q| ≤ ∫ p in (0 : ℝ)..1, |w q p * djDivA h q p| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun p ↦ w q p * djDivA h q p) zero_le_one
    have hc_abs : ContinuousOn (fun p ↦ |w q p * djDivA h q p|) (Icc (0 : ℝ) 1) :=
      ((hcw.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
        fun _ hp ↦ ⟨mem_univ _, hp⟩).mul
        (hcA.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
          fun _ hp ↦ ⟨mem_univ _, hp⟩)).abs
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      intervalIntegrable_const (g := fun _ ↦ ε / 2) fun p hp ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
      linarith only [hnorm, hmono, hε]
    · have hcl := hQε q hq p hp
      have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
      have hhp_pos : 0 < stripDerivP h q p := hδ.trans_le hhp_ge
      rw [djDivA_apply, abs_mul, abs_div, abs_of_pos hhp_pos]
      have hprod : |w q p| * |stripDerivQ h q p| ≤ ε * δ / 2 := by
        have h1 := mul_le_mul hcl.1 hcl.2.1 (abs_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt (by positivity)] at h1
      have hdiv : |w q p| * (|stripDerivQ h q p| / stripDerivP h q p) ≤ (ε * δ / 2) / δ := by
        rw [← mul_div_assoc]
        exact div_le_div₀ (by positivity) hprod hδ hhp_ge
      have hsimp : (ε * δ / 2) / δ = ε / 2 := by field_simp [hδ.ne']
      linarith only [hdiv, hsimp]
  have hJ_mono : MonotoneOn J (Ici Q₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici Q₁)
      (fun q _ ↦ (hJ_deriv q).continuousAt.continuousWithinAt)
      (fun q _ ↦ (hJ_deriv q).differentiableAt.differentiableWithinAt)
      fun q hq ↦ by
        rw [(hJ_deriv q).deriv]
        have h1 := (hJ'_ineq q (interior_subset hq)).1
        have h2 : 0 ≤ 2 * μ * |J q| := mul_nonneg (by positivity) (abs_nonneg _)
        linarith only [h1, h2]
  have hJ_nonpos : ∀ q ≥ Q₁, J q ≤ 0 := by
    intro q hq
    exact ge_of_tendsto hJ_tend
      (eventually_atTop.mpr ⟨q, fun t ht ↦ hJ_mono hq (hq.trans ht) ht⟩)
  let G : ℝ → ℝ := fun q ↦ Real.exp (2 * μ * q) * J q
  have hG_deriv : ∀ q : ℝ, HasDerivAt G (Real.exp (2 * μ * q) * (2 * μ * J q + J' q)) q :=
    fun q ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * μ * t))
          (Real.exp (2 * μ * q) * (2 * μ)) q := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * μ * t) (2 * μ) q := by
          refine ((hasDerivAt_id' q).const_mul (2 * μ)).congr_deriv ?_; ring
        refine ((Real.hasDerivAt_exp (2 * μ * q)).scomp q hlin).congr_deriv ?_
        rw [smul_eq_mul]; ring
      exact (hexp.fun_mul (hJ_deriv q)).congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Ici Q₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici Q₁)
      (fun q _ ↦ (hG_deriv q).continuousAt.continuousWithinAt)
      (fun q _ ↦ (hG_deriv q).differentiableAt.differentiableWithinAt)
      fun q hq ↦ by
        rw [(hG_deriv q).deriv]
        have hq' : Q₁ ≤ q := interior_subset hq
        have h1 := (hJ'_ineq q hq').1
        rw [abs_of_nonpos (hJ_nonpos q hq')] at h1
        exact mul_nonneg (Real.exp_pos _).le (by linarith only [h1])
  let C₁ : ℝ := 2 * C_H * ((-J Q₁ + 1) * Real.exp (2 * μ * Q₁))
  have hC₁_pos : 0 < C₁ := by
    have hJ0 : 0 ≤ -J Q₁ := neg_nonneg.mpr (hJ_nonpos Q₁ le_rfl)
    positivity
  refine ⟨C₁, Q₁, hC₁_pos, hQ₁_nn, fun a ha ↦ ?_⟩
  have hcont_J' : ContinuousOn J' (Icc a (a + 1)) := by
    have hsub : Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hHp_s :
        ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
      hHp_cont.comp continuousOn_snd fun _ hz ↦ hz.2
    have h1 := continuousOn_intervalIntegral_p_of_eq (a := a) (b := a + 1)
      (F := fun q p ↦ stripDerivQ h q p ^ 2 / laminarDerivProfile Ω s p)
      (((hcwq.pow 2).div hHp_s fun _ hz ↦
        (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne').mono hsub)
      (fun _ _ ↦ by simp only [Pi.div_apply, Pi.pow_apply, Function.uncurry_apply_pair])
    have h2 := continuousOn_intervalIntegral_p_of_eq (a := a) (b := a + 1)
      (F := fun q p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 /
        laminarDerivProfile Ω s p ^ 3)
      (((hcwp.pow 2).div (hHp_s.pow 3) fun _ hz ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hz.2)) 3).ne').mono hsub)
      (fun _ _ ↦ by simp only [Pi.div_apply, Pi.pow_apply]; rfl)
    have h3 : ContinuousOn (fun q ↦ w q 1 ^ 2) (Icc a (a + 1)) :=
      ((hcw.comp (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℝ))))
        fun _ _ ↦ ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩).pow 2)
    have h4 := continuousOn_intervalIntegral_p_of_eq (a := a) (b := a + 1)
      (F := fun q p ↦ stripDerivQ h q p * djFlux1 Ω s h q p +
        (stripDerivP h q p - laminarDerivProfile Ω s p) * djFlux2 Ω s h q p)
      ((((hcwq.mul hcF1).add (hcwp.mul hcF2)).mono hsub))
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.mul_apply, Function.uncurry_apply_pair]; rfl)
    exact (h1.add (h2.sub h3)).sub h4
  have hcont_H1 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1,
      (w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)) (Icc a (a + 1)) :=
    continuousOn_intervalIntegral_p_of_eq
      ((((hcw.pow 2).add (hcwq.pow 2)).add (hcwp.pow 2)).mono fun _ hz ↦ ⟨mem_univ _, hz.2⟩)
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
  have hmono := intervalIntegral.integral_mono_on (by linarith only : a ≤ a + 1)
    ((hcont_H1.const_mul (1 / (2 * C_H))).intervalIntegrable_of_Icc
      (μ := volume) (by linarith only))
    (hcont_J'.intervalIntegrable_of_Icc (μ := volume) (by linarith only))
    fun q hq ↦ (hJ'_ineq q (ha.trans hq.1)).2
  rw [intervalIntegral.integral_const_mul] at hmono
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + 1)
    (fun q _ ↦ hJ_deriv q) (hcont_J'.intervalIntegrable_of_Icc (μ := volume) (by linarith only))
  have hG_ge : G Q₁ ≤ G a := hG_mono le_rfl ha ha
  have hnegJ : -J a ≤ (-J Q₁ + 1) * Real.exp (2 * μ * Q₁) * Real.exp (-2 * μ * a) := by
    dsimp only [G] at hG_ge
    have h1 : -J a * Real.exp (2 * μ * a) ≤ -J Q₁ * Real.exp (2 * μ * Q₁) := by
      linarith only [hG_ge]
    have h2 : -J a * Real.exp (2 * μ * a) ≤ (-J Q₁ + 1) * Real.exp (2 * μ * Q₁) := by
      linarith only [h1, Real.exp_pos (2 * μ * Q₁)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * μ * a)).le
    have hcancel : -J a * Real.exp (2 * μ * a) * Real.exp (-2 * μ * a) = -J a := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    linarith only [h3, hcancel]
  have hJa1 : J (a + 1) ≤ 0 := hJ_nonpos (a + 1) (by linarith only [ha])
  have hstep : (1 / (2 * C_H)) * (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
      (w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)) ≤
      (-J Q₁ + 1) * Real.exp (2 * μ * Q₁) * Real.exp (-2 * μ * a) := by
    linarith only [hmono, hftc, hJa1, hnegJ]
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * C_H by positivity)
  have hcancel : 2 * C_H * (1 / (2 * C_H) * (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
      (w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2))) =
      ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        (w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) := by
    field_simp [hCH_pos.ne']
  have hfin : 2 * C_H * ((-J Q₁ + 1) * Real.exp (2 * μ * Q₁) * Real.exp (-2 * μ * a)) =
      C₁ * Real.exp (-2 * μ * a) := by dsimp only [C₁]; ring
  have hfinal : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
      (w q p ^ 2 + stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2)) ≤
      C₁ * Real.exp (-2 * μ * a) := by
    linarith only [hmul, hcancel, hfin]
  dsimp only [w] at hfinal
  simpa only [laminarStripHeight_apply] using hfinal

private lemma exists_sub_lam_H2_qq_qp {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    {μ_hi C₁ Q₁ : ℝ} (hμ_hi_pos : 0 < μ_hi) (hC₁_pos : 0 < C₁)
    (hH1 : ∀ a ≥ Q₁, (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
      ((h q p - laminarHeightProfile (vorticityPrimitive ω) s p) ^ 2 +
        stripDerivQ h q p ^ 2 +
        (stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 2)) ≤
      C₁ * Real.exp (-2 * μ_hi * a)) :
    ∃ C_cacc Q₂ : ℝ, 0 < C_cacc ∧ Q₁ + 1 ≤ Q₂ ∧
      ∀ q₀ ≥ Q₂,
        (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) ≤
          C_cacc * Real.exp (-2 * μ_hi * q₀) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨C₀, hC₀_pos, hcacc⟩ := caccioppoli_divergence_strip hΩ hs hdisp
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  let η : ℝ := 1 / (8 * C_F * Real.sqrt (C₀ + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨Qη, hQη⟩ := tendsto_stripJet_laminar_atTop hω hs hdisp hbern hh htop_lim η hη_pos
  let Q₂ : ℝ := max (Q₁ + 1) (Qη + 1)
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  obtain ⟨hcF1, hcF2, hcF1q, hcF2q, _, _, hcAq, hcBp⟩ := continuousOn_djFluxes hω hs hh
  have hc_wqq :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_h)
  have hc_wqp :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_h)
  have hc_wq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  have hc_wp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 -
      laminarDerivProfile Ω s z.2) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one (hcd_h.of_le one_le_two)).sub
      ((continuousOn_laminarDerivProfile hΩ hs).comp continuousOn_snd fun _ hz ↦ hz.2)
  have hslice_int : ∀ {F : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ},
      ContinuousOn g closedUnitStrip → (∀ q p, g (q, p) = F q p) →
      ∀ q, IntervalIntegrable (fun p ↦ F q p) volume 0 1 := fun hg hge q ↦
    ((hg.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
      fun _ hp ↦ ⟨mem_univ _, hp⟩).congr fun p _ ↦ (hge q p).symm).intervalIntegrable_of_Icc
      zero_le_one
  let C_cacc : ℝ := 6 * C₀ * C₁ * Real.exp (2 * μ_hi)
  refine ⟨C_cacc, Q₂, by positivity, le_max_left _ _, fun q₀ hq₀ ↦ ?_⟩
  have hc_est := hcacc w (djFlux1 Ω s h) (djFlux2 Ω s h) (djFlux1Q Ω s h) (djFlux2Q Ω s h)
    (djDivAQ h) (djDivBP ω h) hcd_w hcF1 hcF2 hcF1q hcF2q hcAq hcBp
    (fun q p hp ↦ hasDerivAt_djFlux1_q hs hh hp)
    (fun q p hp ↦ hasDerivAt_djFlux2_q hs hh hp)
    (fun q p hp ↦ by
      have hfun : (fun q' ↦ stripDerivQ w q' p / laminarDerivProfile Ω s p -
          djFlux1 Ω s h q' p) = fun q' ↦ djDivA h q' p := by
        ext q'
        rw [(stripJet_sub_laminar hω hs hcd_h hp).1]
        exact djDivA_eq (hh.stripDerivP_ne_zero hp)
          (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
      rw [hfun]; exact hasDerivAt_djDivA_q hh hp)
    (fun q p hp ↦ by
      have hcongr : EqOn (fun p' ↦ stripDerivP w q p' / laminarDerivProfile Ω s p' ^ 3 -
          djFlux2 Ω s h q p') (fun p' ↦ djDivB Ω s h q p') (Icc (0 : ℝ) 1) := by
        intro p' hp'; dsimp only
        rw [(stripJet_sub_laminar hω hs hcd_h hp').2.1]
        exact djDivB_eq (hh.stripDerivP_ne_zero hp')
          (laminarDerivProfile_pos (hs.radicand_pos hp')).ne'
      exact (hasDerivWithinAt_djDivB_p hω hs hh hp).congr hcongr (hcongr hp))
    (fun q p hp ↦ djDivAQ_add_djDivBP_eq_zero hω hh hp)
    (fun q ↦ by
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      rw [(stripJet_sub_laminar hω hs hcd_h hp1).2.1,
        djDivB_eq (hh.stripDerivP_ne_zero hp1)
          (laminarDerivProfile_pos (hs.radicand_pos hp1)).ne',
        djDivB_top_eq hs hbern hh q]; rfl)
    (fun q ↦ by
      dsimp only [w]; rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero,
        sub_self])
    q₀
  set a := q₀ - 1
  set b := q₀ + 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hsubR : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hχ2_c : ContinuousOn (fun z : ℝ × ℝ ↦ stripCutoff (z.1 - q₀) ^ 2)
      closedUnitStrip :=
    ((continuous_stripCutoff.comp (continuous_id.sub continuous_const)).pow 2).comp_continuousOn
      continuousOn_fst
  have hcongr_lhs : (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ w q p ^ 2 + stripDerivQP w q p ^ 2)) =
      ∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) :=
    intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
      rw [uIcc_of_le zero_le_one] at hp
      have hj := stripJet_sub_laminar hω hs hcd_h (q := q) hp
      rw [hj.2.2.1, hj.2.2.2.1]
  have hcongr_wq : (∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ w q p ^ 2) =
      ∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2 :=
    intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
      rw [uIcc_of_le zero_le_one] at hp; rw [(stripJet_sub_laminar hω hs hcd_h (q := q) hp).1]
  rw [hcongr_lhs, hcongr_wq] at hc_est
  have hc1_s := hχ2_c.mul ((hcF1q.pow 2).add (hcF2q.pow 2))
  have hc2_s := hχ2_c.mul ((hc_wqq.pow 2).add (hc_wqp.pow 2))
  have heq1 : ∀ q p, ((fun z : ℝ × ℝ ↦ stripCutoff (z.1 - q₀) ^ 2) *
      (Function.uncurry (djFlux1Q (vorticityPrimitive ω) s h) ^ 2 +
        Function.uncurry (djFlux2Q (vorticityPrimitive ω) s h) ^ 2)) (q, p) =
      stripCutoff (q - q₀) ^ 2 * (djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2) :=
    fun _ _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
  have heq2 : ∀ q p, ((fun z : ℝ × ℝ ↦ stripCutoff (z.1 - q₀) ^ 2) *
      (Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
        Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2)) (q, p) =
      stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) :=
    fun _ _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
  have hc1_int := continuousOn_intervalIntegral_p_of_eq (hc1_s.mono hsubR) heq1
  have hc2_int := continuousOn_intervalIntegral_p_of_eq (hc2_s.mono hsubR) heq2
  have hflux_absorb : C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2)) ≤
      (1 / 2) * (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((hc1_int.const_mul C₀).intervalIntegrable_of_Icc (μ := volume) hab)
      ((hc2_int.const_mul (1 / 2)).intervalIntegrable_of_Icc (μ := volume) hab) fun q hq ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hslice_int hc1_s heq1 q).const_mul C₀)
      ((hslice_int hc2_s heq2 q).const_mul (1 / 2)) fun p hp ↦ ?_
    have hq_eta : Qη ≤ q := by
      have h1 : Qη + 1 ≤ Q₂ := le_max_right _ _
      dsimp only [a] at hq; linarith [hq.1]
    have hcl := hQη q hq_eta p hp
    have hfb := hCF q p hp
    have hsum_eta : |stripDerivQ h q p| + |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
        2 * η := by linarith [hcl.2.1, hcl.2.2.1]
    have hcoef : C₀ * (4 * (C_F * (2 * η)) ^ 2) ≤ 1 / 2 := by
      have hsq : (C_F * (2 * η)) ^ 2 = 1 / (16 * (C₀ + 1)) := by
        dsimp only [η]
        have hne1 : C₀ + 1 ≠ 0 := by positivity
        have hrt : Real.sqrt (C₀ + 1) ^ 2 = C₀ + 1 := Real.sq_sqrt (by positivity)
        rw [mul_pow, mul_pow, one_div, inv_pow, mul_pow, mul_pow, hrt]
        field_simp [hCF_pos.ne', hne1]; ring
      rw [hsq]
      have h1 : C₀ * (4 * (1 / (16 * (C₀ + 1)))) = C₀ / (4 * (C₀ + 1)) := by
        field_simp [(by positivity : C₀ + 1 ≠ 0)]; ring
      rw [h1, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have hpt : djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2 ≤
        4 * (C_F * (2 * η)) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
      have h1 : |djFlux1Q Ω s h q p| ≤
          C_F * (2 * η) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) :=
        hfb.2.2.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_eta hCF_pos.le) (by positivity))
      have h2 : |djFlux2Q Ω s h q p| ≤
          C_F * (2 * η) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) :=
        hfb.2.2.2.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_eta hCF_pos.le) (by positivity))
      have h1s : djFlux1Q Ω s h q p ^ 2 ≤
          (C_F * (2 * η) * (|stripDerivQQ h q p| + |stripDerivQP h q p|)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2s : djFlux2Q Ω s h q p ^ 2 ≤
          (C_F * (2 * η) * (|stripDerivQQ h q p| + |stripDerivQP h q p|)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hab2 : (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 ≤
          2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
        nlinarith [sq_nonneg (|stripDerivQQ h q p| - |stripDerivQP h q p|),
          sq_abs (stripDerivQQ h q p), sq_abs (stripDerivQP h q p)]
      rw [mul_pow] at h1s h2s
      nlinarith [mul_le_mul_of_nonneg_left hab2 (sq_nonneg (C_F * (2 * η)))]
    have hmul1 := mul_le_mul_of_nonneg_left hpt (sq_nonneg (stripCutoff (q - q₀)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 hC₀_pos.le
    have hmul3 := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) by
        positivity)
    linarith
  have hhalf_le : (∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) ≤
      2 * C₀ * (∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) := by linarith
  have hbox_le_cut : (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) ≤
      ∫ q in a..b, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
    have hnn : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        0 ≤ ∫ q in t₁..t₂, ∫ p in (0 : ℝ)..1,
          stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) :=
      fun t₁ t₂ ht ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc2_int.mono (Icc_subset_Icc_right (by dsimp only [b]; linarith : q₀ ≤ b)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [a]; linarith))
      ((hc2_int.mono (Icc_subset_Icc (by dsimp only [a]; linarith) (by dsimp only [b]; linarith)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : q₀ ≤ q₀ + 1))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hc2_int.mono (Icc_subset_Icc_right (by dsimp only [b]; linarith : q₀ + 1 ≤ b)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [a]; linarith))
      ((hc2_int.mono (Icc_subset_Icc_left (by dsimp only [a]; linarith : a ≤ q₀ + 1)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [b]; linarith))
    have hmid : (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          stripCutoff (q - q₀) ^ 2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) =
        ∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) :=
      intervalIntegral.integral_congr fun q hq ↦ by
        rw [uIcc_of_le (by linarith : q₀ ≤ q₀ + 1)] at hq
        have hχ1 : stripCutoff (q - q₀) = 1 :=
          stripCutoff_eq_one ⟨by linarith [hq.1], by linarith [hq.2]⟩
        simp_rw [hχ1, one_pow, one_mul]
    linarith [hnn a q₀ (by dsimp only [a]; linarith),
      hnn (q₀ + 1) b (by dsimp only [b]; linarith)]
  have hwq_box : ∀ t ≥ Q₁,
      (∫ q in t..(t + 1), ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤
      C₁ * Real.exp (-2 * μ_hi * t) := fun t ht ↦ by
    have hsubT : Icc t (t + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc_l := hc_wq.pow 2
    have hc_r := ((hcd_w.continuousOn.pow 2).add (hc_wq.pow 2)).add (hc_wp.pow 2)
    have hel : ∀ q p, (Function.uncurry (stripDerivQ h) ^ 2) (q, p) = stripDerivQ h q p ^ 2 :=
      fun _ _ ↦ by simp only [Pi.pow_apply, Function.uncurry_apply_pair]
    have her : ∀ q p,
        ((Function.uncurry w ^ 2 + Function.uncurry (stripDerivQ h) ^ 2) +
          (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2)
          (q, p) =
        w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
    have hle := intervalIntegral.integral_mono_on (by linarith : t ≤ t + 1)
      ((continuousOn_intervalIntegral_p_of_eq (hc_l.mono hsubT) hel).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
      ((continuousOn_intervalIntegral_p_of_eq (hc_r.mono hsubT) her).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
      fun q _ ↦ intervalIntegral.integral_mono_on zero_le_one
        (hslice_int hc_l hel q) (hslice_int hc_r her q) fun p _ ↦ by
          nlinarith [sq_nonneg (w q p),
            sq_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)]
    have hH1_t := hH1 t ht
    dsimp only [w] at hle; simp only [laminarStripHeight_apply] at hle
    exact hle.trans hH1_t
  have hc_wq_int := continuousOn_intervalIntegral_p_of_eq (F := fun q p ↦ stripDerivQ h q p ^ 2)
    ((hc_wq.pow 2).mono hsubR)
    (fun _ _ ↦ by simp only [Pi.pow_apply, Function.uncurry_apply_pair])
  have hsplit_a : (∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) =
      (∫ q in (q₀ - 1)..q₀, ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) +
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) +
      (∫ q in (q₀ + 1)..(q₀ + 2), ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) := by
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_wq_int.mono (Icc_subset_Icc_right (by dsimp only [b]; linarith : q₀ ≤ b)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [a]; linarith))
      ((hc_wq_int.mono (Icc_subset_Icc (by dsimp only [a]; linarith)
        (by dsimp only [b]; linarith)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : q₀ ≤ q₀ + 1))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_wq_int.mono (Icc_subset_Icc_right (by dsimp only [b]; linarith : q₀ + 1 ≤ b)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [a]; linarith))
      ((hc_wq_int.mono (Icc_subset_Icc_left (by dsimp only [a]; linarith : a ≤ q₀ + 1)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [b]; linarith))
    dsimp only [a, b] at hadj1 hadj2 ⊢; linarith
  have hq0_ge1 : Q₁ ≤ q₀ - 1 := by linarith [le_max_left (Q₁ + 1) (Qη + 1)]
  have hb1 := hwq_box (q₀ - 1) hq0_ge1
  have hb2 := hwq_box q₀ (by linarith)
  have hb3 := hwq_box (q₀ + 1) (by linarith)
  rw [sub_add_cancel] at hb1
  rw [show q₀ + 1 + 1 = q₀ + 2 by ring] at hb3
  have he1 :
      Real.exp (-2 * μ_hi * (q₀ - 1)) = Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 :
      Real.exp (-2 * μ_hi * q₀) ≤ Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
    have h1 : 1 ≤ Real.exp (2 * μ_hi) := Real.one_le_exp (by positivity)
    nlinarith only [h1, Real.exp_pos (-2 * μ_hi * q₀)]
  have he3 :
      Real.exp (-2 * μ_hi * (q₀ + 1)) ≤
        Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
    have h1 : Real.exp (-2 * μ_hi * (q₀ + 1)) ≤ Real.exp (-2 * μ_hi * q₀) :=
      Real.exp_le_exp.mpr (by linarith only [hμ_hi_pos])
    linarith only [h1, he2]
  have hsum3 : (∫ q in a..b, ∫ p in (0 : ℝ)..1, stripDerivQ h q p ^ 2) ≤
      3 * C₁ * Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
    have h1 : C₁ * Real.exp (-2 * μ_hi * (q₀ - 1)) =
        C₁ * Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by rw [he1]; ring
    have h2 : C₁ * Real.exp (-2 * μ_hi * q₀) ≤
        C₁ * Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
      nlinarith only [he2, hC₁_pos]
    have h3 : C₁ * Real.exp (-2 * μ_hi * (q₀ + 1)) ≤
        C₁ * Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀) := by
      nlinarith only [he3, hC₁_pos]
    linarith only [hsplit_a, hb1, hb2, hb3, h1, h2, h3]
  have hmul_c := mul_le_mul_of_nonneg_left hsum3 (show 0 ≤ 2 * C₀ by positivity)
  have hCeq : 2 * C₀ * (3 * C₁ * Real.exp (2 * μ_hi) * Real.exp (-2 * μ_hi * q₀)) =
      C_cacc * Real.exp (-2 * μ_hi * q₀) := by dsimp only [C_cacc]; ring
  linarith only [hbox_le_cut, hhalf_le, hmul_c, hCeq]

/-- Step 5b: **Sub-$\lambda_1$ exponential $C^1$ and unit-box $H^2$ decay** for every rate
$\mu \in (0, \lambda_1)$. -/
theorem exists_sub_lam_exp_decay {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < lam) :
    ∃ C Q : ℝ, 0 < C ∧ 0 ≤ Q ∧
      (∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
        |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| ≤ C * Real.exp (-μ * q) ∧
        |stripDerivQ h q p| ≤ C * Real.exp (-μ * q) ∧
        |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| ≤
          C * Real.exp (-μ * q)) ∧
      (∀ q₀ ≥ Q,
        (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
            (stripDerivPP h q p -
              ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) ^ 2)) ≤
          C * Real.exp (-2 * μ * q₀)) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  let μ_hi : ℝ := (μ + lam) / 2
  have hμ_hi_pos : 0 < μ_hi := by dsimp only [μ_hi]; linarith
  have hμ_lt_hi : μ < μ_hi := by dsimp only [μ_hi]; linarith
  have hμ_hi_lt : μ_hi < lam := by dsimp only [μ_hi]; linarith
  obtain ⟨C₁, Q₁, hC₁_pos, hQ₁_nn, hH1⟩ :=
    exists_sub_lam_H1_decay hω hs hdisp hbern hpe hh htop_lim hμ_hi_pos hμ_hi_lt
  obtain ⟨C_cacc, Q₂, hCcacc_pos, hQ1_le_Q2, hH2_qq_qp⟩ :=
    exists_sub_lam_H2_qq_qp hω hs hdisp hbern hh htop_lim hμ_hi_pos hC₁_pos hH1
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := box_wpp_sq_le hω hs hh
  have hQ₂_nn : 0 ≤ Q₂ := by linarith
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hc_wqq :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_h)
  have hc_wqp :=
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_h)
  have hc_wq := continuousOn_stripDerivQ_of_contDiffOn_one (hcd_h.of_le one_le_two)
  have hc_wp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 -
      laminarDerivProfile Ω s z.2) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one (hcd_h.of_le one_le_two)).sub
      ((continuousOn_laminarDerivProfile hΩ hs).comp continuousOn_snd fun _ hz ↦ hz.2)
  have hc_wpp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivPP h z.1 z.2 -
      ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) closedUnitStrip :=
    (continuousOn_stripDerivP_of_contDiffOn_one
      (contDiffOn_stripDerivP_of_contDiffOn_two hcd_h)).sub
      ((hω.continuousOn.comp (continuousOn_snd (s := closedUnitStrip)) fun _ hz ↦ hz.2).mul
        (((continuousOn_laminarDerivProfile hΩ hs).comp (continuousOn_snd (s := closedUnitStrip))
          fun _ hz ↦ hz.2).pow 3))
  have hslice_int : ∀ {F : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ},
      ContinuousOn g closedUnitStrip → (∀ q p, g (q, p) = F q p) →
      ∀ q, IntervalIntegrable (fun p ↦ F q p) volume 0 1 := fun hg hge q ↦
    ((hg.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
      fun _ hp ↦ ⟨mem_univ _, hp⟩).congr fun p _ ↦ (hge q p).symm).intervalIntegrable_of_Icc
      zero_le_one
  -- Combined unit-box H² bound at rate 2 * μ_hi
  let C_box2 : ℝ := (1 + C_pp) * (C₁ + C_cacc)
  have hCbox2_pos : 0 < C_box2 := by positivity
  have hH2_full : ∀ q₀ ≥ Q₂,
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
          (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2)) ≤
        C_box2 * Real.exp (-2 * μ_hi * q₀) := by
    intro q₀ hq₀
    have hsubQ : Icc q₀ (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hcL := ((hc_wqq.pow 2).add (hc_wqp.pow 2)).add (hc_wpp.pow 2)
    have hcR1 := ((hcd_w.continuousOn.pow 2).add (hc_wq.pow 2)).add (hc_wp.pow 2)
    have hcR2 := (hc_wqq.pow 2).add (hc_wqp.pow 2)
    have heL : ∀ q p,
        ((Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
          Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) +
          (fun z : ℝ × ℝ ↦
            stripDerivPP h z.1 z.2 - ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) ^ 2)
          (q, p) =
        stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
          (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have heR1 : ∀ q p,
        ((Function.uncurry w ^ 2 + Function.uncurry (stripDerivQ h) ^ 2) +
          (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2)
          (q, p) =
        w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
    have heR2 : ∀ q p,
        (Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
          Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) (q, p) =
        stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have hcL_i := continuousOn_intervalIntegral_p_of_eq (hcL.mono hsubQ) heL
    have hcR1_i := continuousOn_intervalIntegral_p_of_eq (hcR1.mono hsubQ) heR1
    have hcR2_i := continuousOn_intervalIntegral_p_of_eq (hcR2.mono hsubQ) heR2
    have hmono := intervalIntegral.integral_mono_on (by linarith : q₀ ≤ q₀ + 1)
      (hcL_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (((hcR1_i.const_mul C_pp).intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
        ((hcR2_i.const_mul (1 + C_pp)).intervalIntegrable_of_Icc (μ := volume) (by linarith)))
      fun q _ ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            ((hslice_int hcR1 heR1 q).const_mul C_pp)
            ((hslice_int hcR2 heR2 q).const_mul (1 + C_pp))]
        refine intervalIntegral.integral_mono_on zero_le_one
          (hslice_int hcL heL q)
          (((hslice_int hcR1 heR1 q).const_mul C_pp).add
            ((hslice_int hcR2 heR2 q).const_mul (1 + C_pp))) fun p hp ↦ by
          have hpp_le := hCpp q p hp
          nlinarith [sq_nonneg (w q p), sq_nonneg (stripDerivQQ h q p),
            sq_nonneg (stripDerivQP h q p)]
    rw [intervalIntegral.integral_add
      ((hcR1_i.const_mul C_pp).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hcR2_i.const_mul (1 + C_pp)).intervalIntegrable_of_Icc (μ := volume) (by linarith)),
      intervalIntegral.integral_const_mul C_pp,
      intervalIntegral.integral_const_mul (1 + C_pp)] at hmono
    have h1 := hH1 q₀ (by linarith)
    have h2 := hH2_qq_qp q₀ hq₀
    dsimp only [w] at hmono; simp only [laminarStripHeight_apply] at hmono
    dsimp only [C_box2]
    nlinarith [hCpp_pos, Real.exp_pos (-2 * μ_hi * q₀)]
  -- Sobolev-Lipschitz C¹ upgrade
  let m : ℕ := Nat.ceil (μ / (μ_hi - μ)) + 1
  have hm_ge1 : 1 ≤ m := by omega
  have hrate_ge : μ ≤ ((m : ℝ) / ((m : ℝ) + 1)) * μ_hi := by
    have hm_ge : μ / (μ_hi - μ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [m]; push_cast; linarith)
    have hmul := (div_le_iff₀ (sub_pos.mpr hμ_lt_hi)).mp hm_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    nlinarith
  obtain ⟨Bh, _, hBh_nn, _, hBh, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨BH, _, hBH_nn, _, hBH, _⟩ :=
    (memStripC2Holder_laminarStripHeight hω hs).exists_common_bounds
  let L : ℝ := Bh + BH + 1
  have hL_pos : 0 < L := by positivity
  have hlip_w : ∀ q₁ q₂ p₁ p₂ : ℝ, Q₂ ≤ q₁ → Q₂ ≤ q₂ →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |w q₁ p₁ - w q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (hcd_w.of_le one_le_two)
      (fun q _ p hp ↦ by
        rw [(stripJet_sub_laminar hω hs hcd_h hp).1]
        exact (hBh (q, p) ⟨mem_univ _, hp⟩).2.1.trans (by dsimp only [L]; linarith))
      (fun q _ p hp ↦ by
        rw [(stripJet_sub_laminar hω hs hcd_h hp).2.1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.1
        have h2 := (hBH (q, p) ⟨mem_univ _, hp⟩).2.2.1
        rw [stripDerivP_laminarStripHeight hΩ hs q hp] at h2
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
  have hlip_wq : ∀ q₁ q₂ p₁ p₂ : ℝ, Q₂ ≤ q₁ → Q₂ ≤ q₂ →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |stripDerivQ w q₁ p₁ - stripDerivQ w q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_w)
      (fun q _ p hp ↦ by
        change |stripDerivQQ w q p| ≤ L
        rw [(stripJet_sub_laminar hω hs hcd_h hp).2.2.1]
        exact (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.1.trans (by dsimp only [L]; linarith))
      (fun q _ p hp ↦ by
        rw [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd_w hp,
          (stripJet_sub_laminar hω hs hcd_h hp).2.2.2.1]
        exact (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1.trans (by dsimp only [L]; linarith))
  have hlip_wp : ∀ q₁ q₂ p₁ p₂ : ℝ, Q₂ ≤ q₁ → Q₂ ≤ q₂ →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |stripDerivP w q₁ p₁ - stripDerivP w q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_w)
      (fun q _ p hp ↦ by
        change |stripDerivQP w q p| ≤ L
        rw [(stripJet_sub_laminar hω hs hcd_h hp).2.2.2.1]
        exact (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1.trans (by dsimp only [L]; linarith))
      (fun q _ p hp ↦ by
        change |stripDerivPP w q p| ≤ L
        rw [(stripJet_sub_laminar hω hs hcd_h hp).2.2.2.2]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.2
        have h2 := (hBH (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.2
        rw [stripDerivPP_laminarStripHeight hω.continuousOn hs q hp] at h2
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
  let C_E : ℝ := C₁ + C_box2
  have hCE_pos : 0 < C_E := by positivity
  have hH1_w : ∀ a ≥ Q₂,
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        (w q p ^ 2 + stripDerivQ w q p ^ 2 + stripDerivP w q p ^ 2)) ≤
        C_E * Real.exp (-2 * μ_hi * a) := fun a ha ↦ by
    have hcongr : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          (w q p ^ 2 + stripDerivQ w q p ^ 2 + stripDerivP w q p ^ 2)) =
        ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          ((h q p - laminarHeightProfile Ω s p) ^ 2 + stripDerivQ h q p ^ 2 +
            (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) :=
      intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp
        have hj := stripJet_sub_laminar hω hs hcd_h (q := q) hp
        dsimp only [w]; rw [laminarStripHeight_apply, hj.1, hj.2.1]
    rw [hcongr]
    exact (hH1 a (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C_E]; linarith) (Real.exp_pos _).le)
  have hbox_le_CE : ∀ (F : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ),
      ContinuousOn g closedUnitStrip → (∀ q p, g (q, p) = F q p) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        F q p ≤ (w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) +
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
            (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2)) →
      ∀ a ≥ Q₂, (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, F q p) ≤
        C_E * Real.exp (-2 * μ_hi * a) := by
    intro F g hg hge hpt a ha
    have hsubA : Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc2 := ((hcd_w.continuousOn.pow 2).add (hc_wq.pow 2)).add (hc_wp.pow 2)
    have hc3 := ((hc_wqq.pow 2).add (hc_wqp.pow 2)).add (hc_wpp.pow 2)
    have he2 : ∀ q p,
        ((Function.uncurry w ^ 2 + Function.uncurry (stripDerivQ h) ^ 2) +
          (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2)
          (q, p) =
        w q p ^ 2 + stripDerivQ h q p ^ 2 +
          (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
    have he3 : ∀ q p,
        ((Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
          Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) +
          (fun z : ℝ × ℝ ↦
            stripDerivPP h z.1 z.2 - ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) ^ 2)
          (q, p) =
        stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
          (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have hc1_i := continuousOn_intervalIntegral_p_of_eq (F := F) (hg.mono hsubA) hge
    have hc2_i := continuousOn_intervalIntegral_p_of_eq (hc2.mono hsubA) he2
    have hc3_i := continuousOn_intervalIntegral_p_of_eq (hc3.mono hsubA) he3
    have hmono := intervalIntegral.integral_mono_on (by linarith : a ≤ a + 1)
      (hc1_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hc2_i.intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
        (hc3_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))) fun q _ ↦ by
      rw [← intervalIntegral.integral_add (hslice_int hc2 he2 q) (hslice_int hc3 he3 q)]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hslice_int hg hge q)
        ((hslice_int hc2 he2 q).add (hslice_int hc3 he3 q))
        fun p hp ↦ hpt q p hp
    rw [intervalIntegral.integral_add
      (hc2_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hc3_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))] at hmono
    dsimp only [w] at hmono; simp only [laminarStripHeight_apply] at hmono
    have h1 := hH1 a (by linarith)
    have h2 := hH2_full a ha
    dsimp only [C_E]; linarith
  have hH1_wq : ∀ a ≥ Q₂,
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQ w q p ^ 2 + stripDerivQ (stripDerivQ w) q p ^ 2 +
          stripDerivP (stripDerivQ w) q p ^ 2)) ≤
        C_E * Real.exp (-2 * μ_hi * a) := fun a ha ↦ by
    have hcongr : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQ w q p ^ 2 + stripDerivQ (stripDerivQ w) q p ^ 2 +
            stripDerivP (stripDerivQ w) q p ^ 2)) =
        ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQ h q p ^ 2 + stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) :=
      intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp
        have hj := stripJet_sub_laminar hω hs hcd_h (q := q) hp
        change stripDerivQ w q p ^ 2 + stripDerivQQ w q p ^ 2 +
          stripDerivP (stripDerivQ w) q p ^ 2 = _
        rw [hj.1, hj.2.2.1, stripDerivP_apply,
          derivWithin_stripDerivQ_eq_stripDerivQP hcd_w hp, hj.2.2.2.1]
    rw [hcongr]
    exact hbox_le_CE _ _ (((hc_wq.pow 2).add (hc_wqq.pow 2)).add (hc_wqp.pow 2))
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
      (fun q p _ ↦ by
        nlinarith [sq_nonneg (w q p),
          sq_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p),
          sq_nonneg (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3)]) a ha
  have hH1_wp : ∀ a ≥ Q₂,
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivP w q p ^ 2 + stripDerivQ (stripDerivP w) q p ^ 2 +
          stripDerivP (stripDerivP w) q p ^ 2)) ≤
        C_E * Real.exp (-2 * μ_hi * a) := fun a ha ↦ by
    have hcongr : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivP w q p ^ 2 + stripDerivQ (stripDerivP w) q p ^ 2 +
            stripDerivP (stripDerivP w) q p ^ 2)) =
        ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
          ((stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 + stripDerivQP h q p ^ 2 +
            (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2) :=
      intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp
        have hj := stripJet_sub_laminar hω hs hcd_h (q := q) hp
        change stripDerivP w q p ^ 2 + stripDerivQP w q p ^ 2 + stripDerivPP w q p ^ 2 = _
        rw [hj.2.1, hj.2.2.2.1, hj.2.2.2.2]
    rw [hcongr]
    exact hbox_le_CE _ _ (((hc_wp.pow 2).add (hc_wqp.pow 2)).add (hc_wpp.pow 2))
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
      (fun q p _ ↦ by
        nlinarith [sq_nonneg (w q p), sq_nonneg (stripDerivQ h q p),
          sq_nonneg (stripDerivQQ h q p)]) a ha
  obtain ⟨K0, hK0_pos, hK0⟩ := sup_exp_of_H1_exp_and_lipschitz (hcd_w.of_le one_le_two)
    hQ₂_nn hL_pos hμ_hi_pos hCE_pos hlip_w hH1_w hm_ge1
  obtain ⟨K1, hK1_pos, hK1⟩ := sup_exp_of_H1_exp_and_lipschitz
    (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_w) hQ₂_nn hL_pos hμ_hi_pos hCE_pos hlip_wq
    hH1_wq hm_ge1
  obtain ⟨K2, hK2_pos, hK2⟩ := sup_exp_of_H1_exp_and_lipschitz
    (contDiffOn_stripDerivP_of_contDiffOn_two hcd_w) hQ₂_nn hL_pos hμ_hi_pos hCE_pos hlip_wp
    hH1_wp hm_ge1
  let C : ℝ := max (max K0 (max K1 K2)) C_box2
  have hC_pos : 0 < C := lt_of_lt_of_le hCbox2_pos (le_max_right _ _)
  refine ⟨C, Q₂, hC_pos, hQ₂_nn, fun q hq p hp ↦ ?_, fun q₀ hq₀ ↦ ?_⟩
  · have hq_nn : 0 ≤ q := hQ₂_nn.trans hq
    have hexp_le : Real.exp (-(((m : ℝ) / ((m : ℝ) + 1)) * μ_hi) * q) ≤ Real.exp (-μ * q) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hj := stripJet_sub_laminar hω hs hcd_h (q := q) hp
    refine ⟨?_, ?_, ?_⟩
    · have h0 := (hK0 q hq p hp).trans (mul_le_mul_of_nonneg_left hexp_le hK0_pos.le)
      have hK0_le : K0 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      dsimp only [w] at h0; rw [laminarStripHeight_apply] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hK0_le (Real.exp_pos _).le)
    · have h1 := (hK1 q hq p hp).trans (mul_le_mul_of_nonneg_left hexp_le hK1_pos.le)
      have hK1_le : K1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      rw [hj.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hK1_le (Real.exp_pos _).le)
    · have h2 := (hK2 q hq p hp).trans (mul_le_mul_of_nonneg_left hexp_le hK2_pos.le)
      have hK2_le : K2 ≤ C :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      rw [hj.2.1] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hK2_le (Real.exp_pos _).le)
  · have hq0_nn : 0 ≤ q₀ := hQ₂_nn.trans hq₀
    have hexp_le : Real.exp (-2 * μ_hi * q₀) ≤ Real.exp (-2 * μ * q₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (hH2_full q₀ hq₀).trans
      ((mul_le_mul_of_nonneg_left hexp_le hCbox2_pos.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

end SubLamBootstrap

end WaterWave
