/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoExtension.Basic

/-!
# Fractional Sobolev Cutoff Multiplication and Positive-Gap Zero Extension

This module establishes the localization estimates needed for fractional Sobolev extension on
Lipschitz domains (`1 ≤ p < ∞`, `0 < s < 1`):

1. **Lipschitz-cutoff multiplication (`FractionalSobolev.gagliardoEnergy_mul_lipschitz_le`,
   `FractionalSobolev.memWsp_mul_lipschitz`)**: multiplying `u ∈ W^{s,p}(Ω)` by a bounded
   `L_ψ`-Lipschitz cutoff `ψ` preserves `MemWsp p s Ω` with explicit dependence on `M = sup_Ω |ψ|`
   and `L_ψ`.
2. **Positive-gap zero extension
   (`FractionalSobolev.gagliardoEnergy_indicator_le_of_subset_of_dist_pos`,
   `FractionalSobolev.gagliardoEnergy_indicator_le_of_dist_pos`)**: if `K ⊆ Ω₁ ⊆ Ω₂` are measurable,
   `u` vanishes on `Ω₁ \ K`, and `dist(K, Ω₂ \ Ω₁) ≥ δ > 0`, extending `u` by zero from `Ω₁` to
   `Ω₂` (in particular `Ω₂ = Set.univ`) preserves `W^{s,p}` with explicit `δ`-dependent bound.

## Main declarations

* `FractionalSobolev.gagliardoEnergy_mul_lipschitz_le`, `FractionalSobolev.memWsp_mul_lipschitz`
* `FractionalSobolev.gagliardoEnergy_indicator_le_of_subset_of_dist_pos`,
  `FractionalSobolev.memWsp_indicator_of_subset_of_dist_pos`
* `FractionalSobolev.gagliardoEnergy_indicator_le_of_dist_pos`,
  `FractionalSobolev.memWsp_indicator_of_dist_pos`
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private theorem enorm_add_rpow_le' {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have htri : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (two_mul _).symm)
  calc ‖a + b‖ₑ ^ p
      ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lipschitz-cutoff multiplication in `W^{s,p}(Ω)`**: for `[Nontrivial E]`, `1 ≤ p`,
`0 < s < 1`, `0 < R`, measurable `Ω`, and a function `ψ : E → ℝ` bounded by `M` and
`Lψ`-Lipschitz on `Ω`, `gagliardoEnergy p s Ω (ψ * u)` is bounded explicitly by
`gagliardoEnergy p s Ω u` and `∫⁻ x in Ω, ‖u x‖ₑ ^ p`. -/
theorem gagliardoEnergy_mul_lipschitz_le [Nontrivial E] {p s R : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set E} (hΩ : MeasurableSet Ω)
    {ψ : E → ℝ} {M : ℝ} (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    {Lψ : ℝ≥0} (hψLip : LipschitzOnWith Lψ ψ Ω)
    {u : E → ℝ} (hu : AEMeasurable u (volume.restrict Ω)) :
    let I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
    let I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
    I₁ < ⊤ ∧ I₂ < ⊤ ∧
      gagliardoEnergy p s Ω (fun x ↦ ψ x * u x) ≤
        (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u +
          ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * M) ^ p * I₂) *
            ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hI₁ : ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ :=
    setLIntegral_closedBall_enorm_rpow_lt_top hp0 hs1 hR.le
  have hI₂ : ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs0) hR
  refine ⟨hI₁, hI₂, ?_⟩
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  have hψu_eq : (fun x ↦ ψ x * u x) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * hu.mk u x :=
    hu_eq.mono fun x hx ↦ by dsimp only; rw [hx]
  have hu_lp_eq : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume = ∫⁻ x in Ω, ‖hu.mk u x‖ₑ ^ p ∂volume :=
    lintegral_congr_ae (hu_eq.mono fun x hx ↦ congrArg (fun t : ℝ ↦ ‖t‖ₑ ^ p) hx)
  rw [gagliardoEnergy_congr_ae hψu_eq, gagliardoEnergy_congr_ae hu_eq, hu_lp_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hpt : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖ψ x * u' x - ψ y * u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ≤
        (2 : ℝ≥0∞) ^ p *
          (ENNReal.ofReal M ^ p *
              (‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) +
            ((Lψ : ℝ≥0∞) ^ p * (if x - y ∈ closedBall (0 : E) R then
                ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) +
              ENNReal.ofReal (2 * M) ^ p * (if x - y ∈ (closedBall (0 : E) R)ᶜ then
                ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0)) *
              ‖u' y‖ₑ ^ p) := fun x hx y hy ↦ by
    have hsplit_val : ψ x * u' x - ψ y * u' y = ψ x * (u' x - u' y) + (ψ x - ψ y) * u' y := by
      ring
    have h1 : ‖ψ x * u' x - ψ y * u' y‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p * ‖u' x - u' y‖ₑ ^ p +
          ‖ψ x - ψ y‖ₑ ^ p * ‖u' y‖ₑ ^ p) := by
      rw [hsplit_val]
      refine (enorm_add_rpow_le' hp0.le _ _).trans ?_
      gcongr
      · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hψM x hx)
      · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have h2 : ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ≤
        (Lψ : ℝ≥0∞) ^ p * (if x - y ∈ closedBall (0 : E) R then
            ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) +
          ENNReal.ofReal (2 * M) ^ p * (if x - y ∈ (closedBall (0 : E) R)ᶜ then
            ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) := by
      by_cases hxy : x - y ∈ closedBall (0 : E) R
      · have hnot : x - y ∉ (closedBall (0 : E) R)ᶜ := not_not_intro hxy
        simp only [hxy, hnot, ↓reduceIte, mul_zero, add_zero]
        by_cases heq : x = y
        · subst heq; simp [ENNReal.zero_rpow_of_pos hp0]
        · have hne0 : ‖x - y‖ₑ ≠ 0 := eNorm_ne_zero.mpr (sub_ne_zero.mpr heq)
          have hlip : ‖ψ x - ψ y‖ₑ ≤ (Lψ : ℝ≥0∞) * ‖x - y‖ₑ := by
            simpa [eDist_eq_eNorm_sub] using hψLip hx hy
          have hpow : ‖ψ x - ψ y‖ₑ ^ p ≤ (Lψ : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ p :=
            (ENNReal.rpow_le_rpow hlip hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
          calc ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
              ≤ ((Lψ : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ p) /
                  ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) := ENNReal.div_le_div_right hpow _
            _ = (Lψ : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) := by
                rw [mul_div_assoc, div_eq_mul_inv, ← ENNReal.rpow_neg,
                  ← ENNReal.rpow_add _ _ hne0 eNorm_lt_top.ne, ← sub_eq_add_neg]
      · have hmem : x - y ∈ (closedBall (0 : E) R)ᶜ := hxy
        simp only [hxy, hmem, ↓reduceIte, mul_zero, zero_add]
        have hbd : ‖ψ x - ψ y‖ₑ ≤ ENNReal.ofReal (2 * M) := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((abs_sub (ψ x) (ψ y)).trans (by
            linarith [hψM x hx, hψM y hy]))
        calc ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
            ≤ ENNReal.ofReal (2 * M) ^ p /
                ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
              ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hbd hp0.le) _
          _ = ENNReal.ofReal (2 * M) ^ p * ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) := by
              rw [div_eq_mul_inv, ENNReal.rpow_neg]
    calc ‖ψ x * u' x - ψ y * u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
        ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p * ‖u' x - u' y‖ₑ ^ p +
            ‖ψ x - ψ y‖ₑ ^ p * ‖u' y‖ₑ ^ p) /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) := ENNReal.div_le_div_right h1 _
      _ = (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p *
            (‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) +
            (‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) *
              ‖u' y‖ₑ ^ p) := by
          simp only [div_eq_mul_inv]
          ring
      _ ≤ _ := by gcongr
  let F₁ : E × E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal M ^ p * (‖u' z.1 - u' z.2‖ₑ ^ p /
      ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
  let kBall : E × E → ℝ≥0∞ := fun z ↦
    (if z.1 - z.2 ∈ closedBall (0 : E) R then
      ‖z.1 - z.2‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' z.2‖ₑ ^ p
  let kCompl : E × E → ℝ≥0∞ := fun z ↦
    (if z.1 - z.2 ∈ (closedBall (0 : E) R)ᶜ then
      ‖z.1 - z.2‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' z.2‖ₑ ^ p
  have hmF₁ : Measurable F₁ :=
    measurable_const.mul
      (((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _))
  have hm_sub_cb : MeasurableSet {z : E × E | z.1 - z.2 ∈ closedBall (0 : E) R} :=
    isClosed_closedBall.measurableSet.preimage (measurable_fst.sub measurable_snd)
  have hm_sub_cbc : MeasurableSet {z : E × E | z.1 - z.2 ∈ (closedBall (0 : E) R)ᶜ} :=
    isClosed_closedBall.measurableSet.compl.preimage (measurable_fst.sub measurable_snd)
  have hmkBall : Measurable kBall := by
    refine Measurable.mul ?_ ((hu'_m.comp measurable_snd).eNorm.pow_const p)
    exact Measurable.ite hm_sub_cb (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      measurable_const
  have hmkCompl : Measurable kCompl := by
    refine Measurable.mul ?_ ((hu'_m.comp measurable_snd).eNorm.pow_const p)
    exact Measurable.ite hm_sub_cbc (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      measurable_const
  let I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) R,
    ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  let I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) R)ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  have hkBall_bd : (∫⁻ x in Ω, ∫⁻ y in Ω, kBall (x, y) ∂volume ∂volume) ≤
      I₁ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume := by
    rw [lintegral_lintegral_swap hmkBall.aemeasurable]
    calc ∫⁻ y in Ω, ∫⁻ x in Ω, kBall (x, y) ∂volume ∂volume
        ≤ ∫⁻ y in Ω, ∫⁻ x : E, kBall (x, y) ∂volume ∂volume :=
          lintegral_mono fun y ↦ lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ y in Ω, I₁ * ‖u' y‖ₑ ^ p ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          have hm_y : Measurable (fun x : E ↦
              if x - y ∈ closedBall (0 : E) R then
                ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) :=
            Measurable.ite
              (isClosed_closedBall.measurableSet.preimage (measurable_id.sub measurable_const))
              (((measurable_id.sub measurable_const).eNorm).pow_const _) measurable_const
          rw [show (fun x ↦ kBall (x, y)) = fun x ↦
              (if x - y ∈ closedBall (0 : E) R then
                ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' y‖ₑ ^ p
              from rfl, lintegral_mul_const _ hm_y]
          congr 1
          rw [← lintegral_add_right_eq_self (μ := (volume : Measure E))
            (fun x ↦ if x - y ∈ closedBall (0 : E) R then
              ‖x - y‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) y]
          simp_rw [add_sub_cancel_right]
          rw [show (fun x : E ↦ if x ∈ closedBall (0 : E) R then
                ‖x‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) else 0) =
              (closedBall (0 : E) R).indicator
                (fun x ↦ ‖x‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s))) from
              funext fun x ↦ by simp [Set.indicator_apply]]
          exact lintegral_indicator isClosed_closedBall.measurableSet _
      _ = I₁ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume :=
          lintegral_const_mul _ (hu'_m.eNorm.pow_const p)
  have hkCompl_bd : (∫⁻ x in Ω, ∫⁻ y in Ω, kCompl (x, y) ∂volume ∂volume) ≤
      I₂ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume := by
    rw [lintegral_lintegral_swap hmkCompl.aemeasurable]
    calc ∫⁻ y in Ω, ∫⁻ x in Ω, kCompl (x, y) ∂volume ∂volume
        ≤ ∫⁻ y in Ω, ∫⁻ x : E, kCompl (x, y) ∂volume ∂volume :=
          lintegral_mono fun y ↦ lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ y in Ω, I₂ * ‖u' y‖ₑ ^ p ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          have hm_y : Measurable (fun x : E ↦
              if x - y ∈ (closedBall (0 : E) R)ᶜ then
                ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) :=
            Measurable.ite
              (isClosed_closedBall.measurableSet.compl.preimage
                (measurable_id.sub measurable_const))
              (((measurable_id.sub measurable_const).eNorm).pow_const _) measurable_const
          rw [show (fun x ↦ kCompl (x, y)) = fun x ↦
              (if x - y ∈ (closedBall (0 : E) R)ᶜ then
                ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' y‖ₑ ^ p
              from rfl, lintegral_mul_const _ hm_y]
          congr 1
          rw [← lintegral_add_right_eq_self (μ := (volume : Measure E))
            (fun x ↦ if x - y ∈ (closedBall (0 : E) R)ᶜ then
              ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) y]
          simp_rw [add_sub_cancel_right]
          rw [show (fun x : E ↦ if x ∈ (closedBall (0 : E) R)ᶜ then
                ‖x‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) =
              (closedBall (0 : E) R)ᶜ.indicator
                (fun x ↦ ‖x‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s))) from
              funext fun x ↦ by simp [Set.indicator_apply]]
          exact lintegral_indicator isClosed_closedBall.measurableSet.compl _
      _ = I₂ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume :=
          lintegral_const_mul _ (hu'_m.eNorm.pow_const p)
  have hmF₁_y : ∀ x : E, Measurable fun y ↦ F₁ (x, y) := fun x ↦ hmF₁.comp measurable_prodMk_left
  have hmkB_y : ∀ x : E, Measurable fun y ↦ kBall (x, y) :=
    fun x ↦ hmkBall.comp measurable_prodMk_left
  have hmkC_y : ∀ x : E, Measurable fun y ↦ kCompl (x, y) :=
    fun x ↦ hmkCompl.comp measurable_prodMk_left
  have hmF₁_x : Measurable fun x ↦ ∫⁻ y in Ω, F₁ (x, y) ∂volume :=
    hmF₁.lintegral_prod_right' (ν := volume.restrict Ω)
  have hmkB_x : Measurable fun x ↦ ∫⁻ y in Ω, kBall (x, y) ∂volume :=
    hmkBall.lintegral_prod_right' (ν := volume.restrict Ω)
  have hmkC_x : Measurable fun x ↦ ∫⁻ y in Ω, kCompl (x, y) ∂volume :=
    hmkCompl.lintegral_prod_right' (ν := volume.restrict Ω)
  have hc2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hcL : (Lψ : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  have hc2M : ENNReal.ofReal (2 * M) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hcM : ENNReal.ofReal M ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  rw [gagliardoEnergy_def]
  calc ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖ψ x * u' x - ψ y * u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
        ∂volume ∂volume
      ≤ ∫⁻ x in Ω, ∫⁻ y in Ω,
          (2 : ℝ≥0∞) ^ p * (F₁ (x, y) +
            ((Lψ : ℝ≥0∞) ^ p * kBall (x, y) + ENNReal.ofReal (2 * M) ^ p * kCompl (x, y)))
          ∂volume ∂volume :=
        setLIntegral_mono_ae' hΩ (.of_forall fun x hx ↦
          setLIntegral_mono_ae' hΩ (.of_forall fun y hy ↦
            (hpt x hx y hy).trans_eq (by dsimp only [F₁, kBall, kCompl]; ring)))
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ x in Ω, ∫⁻ y in Ω, F₁ (x, y) ∂volume ∂volume) +
            ((Lψ : ℝ≥0∞) ^ p * (∫⁻ x in Ω, ∫⁻ y in Ω, kBall (x, y) ∂volume ∂volume) +
              ENNReal.ofReal (2 * M) ^ p *
                (∫⁻ x in Ω, ∫⁻ y in Ω, kCompl (x, y) ∂volume ∂volume))) := by
        have hinner : ∀ x : E,
            ∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p * (F₁ (x, y) +
              ((Lψ : ℝ≥0∞) ^ p * kBall (x, y) + ENNReal.ofReal (2 * M) ^ p * kCompl (x, y)))
              ∂volume =
            (2 : ℝ≥0∞) ^ p * ((∫⁻ y in Ω, F₁ (x, y) ∂volume) +
              ((Lψ : ℝ≥0∞) ^ p * (∫⁻ y in Ω, kBall (x, y) ∂volume) +
                ENNReal.ofReal (2 * M) ^ p * (∫⁻ y in Ω, kCompl (x, y) ∂volume))) := fun x ↦ by
          rw [lintegral_const_mul' _ _ hc2,
            lintegral_add_left (hmF₁_y x),
            lintegral_add_left ((hmkB_y x).const_mul _),
            lintegral_const_mul' _ _ hcL,
            lintegral_const_mul' _ _ hc2M]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ hc2,
          lintegral_add_left hmF₁_x,
          lintegral_add_left (hmkB_x.const_mul _),
          lintegral_const_mul' _ _ hcL,
          lintegral_const_mul' _ _ hc2M]
    _ ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u' +
          ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * M) ^ p * I₂) *
            ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume) := by
        have hF₁_eq : (∫⁻ x in Ω, ∫⁻ y in Ω, F₁ (x, y) ∂volume ∂volume) =
            ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u' := by
          rw [gagliardoEnergy_def]
          simp_rw [F₁]
          rw [lintegral_congr fun x ↦ lintegral_const_mul' _ _ hcM,
            lintegral_const_mul' _ _ hcM]
        rw [hF₁_eq]
        calc (2 : ℝ≥0∞) ^ p *
              (ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u' +
                ((Lψ : ℝ≥0∞) ^ p * (∫⁻ x in Ω, ∫⁻ y in Ω, kBall (x, y) ∂volume ∂volume) +
                  ENNReal.ofReal (2 * M) ^ p *
                    (∫⁻ x in Ω, ∫⁻ y in Ω, kCompl (x, y) ∂volume ∂volume)))
            ≤ (2 : ℝ≥0∞) ^ p *
                (ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u' +
                  ((Lψ : ℝ≥0∞) ^ p * (I₁ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume) +
                    ENNReal.ofReal (2 * M) ^ p * (I₂ * ∫⁻ y in Ω, ‖u' y‖ₑ ^ p ∂volume))) := by
              gcongr
          _ = (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal M ^ p * gagliardoEnergy p s Ω u' +
                ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * M) ^ p * I₂) *
                  ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume) := by
              ring

/-- Lipschitz-cutoff multiplication preserves `MemWsp p s Ω` when `[Nontrivial E]`, `1 ≤ p`,
`0 < s < 1`, and `Ω` is measurable. -/
theorem memWsp_mul_lipschitz [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : MeasurableSet Ω) {ψ : E → ℝ} {M : ℝ}
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) {Lψ : ℝ≥0} (hψLip : LipschitzOnWith Lψ ψ Ω)
    {u : E → ℝ} (hu : MemWsp p s Ω u) :
    MemWsp p s Ω (fun x ↦ ψ x * u x) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hI₁, hI₂, hE⟩ :=
    gagliardoEnergy_mul_lipschitz_le hp hs0 hs1 zero_lt_one hΩ hψM hψLip
      hu.memLp.aestronglyMeasurable.aemeasurable
  refine (memWsp_iff ..).mpr ⟨?_, ?_⟩
  · have hmψu : AEStronglyMeasurable (fun x ↦ ψ x * u x) (volume.restrict Ω) :=
      (hψLip.continuousOn.aestronglyMeasurable hΩ).mul hu.memLp.aestronglyMeasurable
    refine hu.memLp.of_le_mul (c := M) hmψu ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (hψM x hx) (abs_nonneg (u x))
  · refine ne_top_of_le_ne_top ?_ hE
    have hc2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
    have hcM : ENNReal.ofReal M ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have hcL : (Lψ : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
    have hc2M : ENNReal.ofReal (2 * M) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have hu_lp : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume ≠ ⊤ :=
      lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp
    exact ENNReal.mul_ne_top hc2 (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hcM hu.gagliardoEnergy_ne_top,
        ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top hcL hI₁.ne, ENNReal.mul_ne_top hc2M hI₂.ne⟩) hu_lp⟩)

/-- **Positive-gap zero extension inside an ambient measurable set**: if `Ω₁ ⊆ Ω₂` are
measurable subsets of `E`, `K ⊆ Ω₁` is measurable, `u` vanishes on `Ω₁ \ K`, and `K` is
separated from `Ω₂ \ Ω₁` by distance at least `δ > 0`, then extending `u` by zero from `Ω₁` to
`Ω₂` satisfies `gagliardoEnergy p s Ω₂ (Ω₁.indicator u) ≤
gagliardoEnergy p s Ω₁ u + 2 * I_δ * ∫⁻ x in Ω₁, ‖u x‖ₑ ^ p`. -/
theorem gagliardoEnergy_indicator_le_of_subset_of_dist_pos [Nontrivial E] {p s δ : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    {Ω₁ Ω₂ K : Set E} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hK : MeasurableSet K)
    (hΩ₁₂ : Ω₁ ⊆ Ω₂)
    (hdist : ∀ x ∈ K, ∀ y ∈ Ω₂ \ Ω₁, δ ≤ dist x y)
    {u : E → ℝ} (hu : AEMeasurable u (volume.restrict Ω₁))
    (huK : ∀ x ∈ Ω₁, x ∉ K → u x = 0) :
    let Iδ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) (δ / 2))ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
    Iδ < ⊤ ∧
      gagliardoEnergy p s Ω₂ (Ω₁.indicator u) ≤
        gagliardoEnergy p s Ω₁ u + 2 * Iδ * ∫⁻ x in Ω₁, ‖u x‖ₑ ^ p ∂volume := by
  classical
  have hIδ : ∫⁻ h in (closedBall (0 : E) (δ / 2))ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp hs) (half_pos hδ)
  refine ⟨hIδ, ?_⟩
  let u' : E → ℝ := K.indicator (hu.mk u)
  have hu_eq : u =ᵐ[volume.restrict Ω₁] u' := by
    filter_upwards [hu.ae_eq_mk, ae_restrict_mem hΩ₁] with x hx_eq hxΩ₁
    by_cases hxK : x ∈ K
    · simp [u', indicator_of_mem hxK, hx_eq]
    · simp [u', indicator_of_notMem hxK, huK x hxΩ₁ hxK]
  have hind_eq : Ω₁.indicator u =ᵐ[volume.restrict Ω₂] Ω₁.indicator u' :=
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hΩ₁).mp hu_eq)
  have hu_lp_eq : ∫⁻ x in Ω₁, ‖u x‖ₑ ^ p ∂volume = ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume :=
    lintegral_congr_ae (hu_eq.mono fun x hx ↦ congrArg (fun t : ℝ ↦ ‖t‖ₑ ^ p) hx)
  rw [gagliardoEnergy_congr_ae hind_eq, gagliardoEnergy_congr_ae hu_eq, hu_lp_eq]
  have hu'_m : Measurable u' := hu.measurable_mk.indicator hK
  let v' : E → ℝ := Ω₁.indicator u'
  have hv'_m : Measurable v' := hu'_m.indicator hΩ₁
  let F : E × E → ℝ≥0∞ := fun z ↦
    ‖v' z.1 - v' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  have hmF : Measurable F :=
    ((((hv'_m.comp measurable_fst).sub (hv'_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hm_int_1 : Measurable fun x : E ↦ ∫⁻ y in Ω₁, F (x, y) ∂volume :=
    hmF.lintegral_prod_right' (ν := volume.restrict Ω₁)
  have hdiff_m : MeasurableSet (Ω₂ \ Ω₁) := hΩ₂.diff hΩ₁
  have hunion : Ω₁ ∪ (Ω₂ \ Ω₁) = Ω₂ := union_sdiff_cancel hΩ₁₂
  have hdisj : Disjoint Ω₁ (Ω₂ \ Ω₁) := disjoint_sdiff_self_right
  let Iδ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) (δ / 2))ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  have h11 : (∫⁻ x in Ω₁, ∫⁻ y in Ω₁, F (x, y) ∂volume ∂volume) = gagliardoEnergy p s Ω₁ u' := by
    rw [gagliardoEnergy_def]
    refine setLIntegral_congr_fun hΩ₁ fun x hx ↦ setLIntegral_congr_fun hΩ₁ fun y hy ↦ ?_
    simp [F, v', indicator_of_mem hx, indicator_of_mem hy]
  have h22 : (∫⁻ x in Ω₂ \ Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume) = 0 := by
    refine (setLIntegral_congr_fun hdiff_m fun x hx ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun hdiff_m fun y hy ↦ ?_).trans lintegral_zero
    simp [F, v', indicator_of_notMem hx.2, indicator_of_notMem hy.2, ENNReal.zero_rpow_of_pos hp]
  have h12 : (∫⁻ x in Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume) ≤
      Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume := by
    have hker : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂ \ Ω₁,
        F (x, y) ≤ (if x - y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
          ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' x‖ₑ ^ p := by
      intro x hx y hy
      simp only [F, v', indicator_of_mem hx, indicator_of_notMem hy.2, sub_zero]
      by_cases hxK : x ∈ K
      · have hd : δ ≤ dist x y := hdist x hxK y hy
        have hmem : x - y ∈ (closedBall (0 : E) (δ / 2))ᶜ := by
          rw [mem_compl_iff, mem_closedBall_zero_iff, ← dist_zero_right, dist_eq_norm, sub_zero,
            ← dist_eq_norm]
          linarith
        simp only [hmem, ↓reduceIte]
        rw [div_eq_mul_inv, ENNReal.rpow_neg, mul_comm]
      · simp [u', indicator_of_notMem hxK, ENNReal.zero_rpow_of_pos hp]
    calc ∫⁻ x in Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume
        ≤ ∫⁻ x in Ω₁, ∫⁻ y in Ω₂ \ Ω₁,
            (if x - y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
              ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' x‖ₑ ^ p
            ∂volume ∂volume :=
          setLIntegral_mono_ae' hΩ₁ (.of_forall fun x hx ↦
            setLIntegral_mono_ae' hdiff_m (.of_forall fun y hy ↦ hker x hx y hy))
      _ ≤ ∫⁻ x in Ω₁, ∫⁻ y : E,
            (if x - y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
              ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) * ‖u' x‖ₑ ^ p
            ∂volume ∂volume :=
          lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x in Ω₁, Iδ * ‖u' x‖ₑ ^ p ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          have hm_x : Measurable (fun y : E ↦
              if x - y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
                ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) :=
            Measurable.ite
              (isClosed_closedBall.measurableSet.compl.preimage
                (measurable_const.sub measurable_id))
              (((measurable_const.sub measurable_id).eNorm).pow_const _) measurable_const
          rw [lintegral_mul_const _ hm_x]
          congr 1
          rw [lintegral_sub_left_eq_self (μ := (volume : Measure E))
            (fun y ↦ if y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
              ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) x]
          rw [show (fun y : E ↦ if y ∈ (closedBall (0 : E) (δ / 2))ᶜ then
                ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) else 0) =
              (closedBall (0 : E) (δ / 2))ᶜ.indicator
                (fun y ↦ ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s))) from
              funext fun y ↦ by simp [Set.indicator_apply]]
          exact lintegral_indicator
            (isClosed_closedBall (x := (0 : E)) (ε := δ / 2)).measurableSet.compl _
      _ = Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume :=
          lintegral_const_mul _ (hu'_m.eNorm.pow_const p)
  have h21 : (∫⁻ x in Ω₂ \ Ω₁, ∫⁻ y in Ω₁, F (x, y) ∂volume ∂volume) ≤
      Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume := by
    rw [lintegral_lintegral_swap hmF.aemeasurable]
    have hsymm : (∫⁻ y in Ω₁, ∫⁻ x in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume) =
        ∫⁻ x in Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      simp only [F, eNorm_sub_rev (v' y) (v' x), eNorm_sub_rev y x]
    rw [hsymm]
    exact h12
  rw [gagliardoEnergy_def, ← hunion]
  have hsplit_inner : ∀ x : E,
      ∫⁻ y in Ω₁ ∪ (Ω₂ \ Ω₁), F (x, y) ∂volume =
        (∫⁻ y in Ω₁, F (x, y) ∂volume) + ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume := fun x ↦ by
    rw [← lintegral_union hdiff_m hdisj]
  calc ∫⁻ x in Ω₁ ∪ (Ω₂ \ Ω₁), ∫⁻ y in Ω₁ ∪ (Ω₂ \ Ω₁), F (x, y) ∂volume ∂volume
      = ∫⁻ x in Ω₁ ∪ (Ω₂ \ Ω₁),
          ((∫⁻ y in Ω₁, F (x, y) ∂volume) + ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume) ∂volume :=
        lintegral_congr hsplit_inner
    _ = (∫⁻ x in Ω₁ ∪ (Ω₂ \ Ω₁), ∫⁻ y in Ω₁, F (x, y) ∂volume ∂volume) +
          ∫⁻ x in Ω₁ ∪ (Ω₂ \ Ω₁), ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume :=
        lintegral_add_left hm_int_1 _
    _ = ((∫⁻ x in Ω₁, ∫⁻ y in Ω₁, F (x, y) ∂volume ∂volume) +
          ∫⁻ x in Ω₂ \ Ω₁, ∫⁻ y in Ω₁, F (x, y) ∂volume ∂volume) +
        ((∫⁻ x in Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume) +
          ∫⁻ x in Ω₂ \ Ω₁, ∫⁻ y in Ω₂ \ Ω₁, F (x, y) ∂volume ∂volume) := by
        rw [lintegral_union hdiff_m hdisj, lintegral_union hdiff_m hdisj]
    _ ≤ (gagliardoEnergy p s Ω₁ u' + Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume) +
          (Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume + 0) := by
        rw [h11, h22]
        exact add_le_add (add_le_add le_rfl h21) (add_le_add h12 le_rfl)
    _ = gagliardoEnergy p s Ω₁ u' + 2 * Iδ * ∫⁻ x in Ω₁, ‖u' x‖ₑ ^ p ∂volume := by ring

/-- Positive-gap zero extension preserves `MemWsp` from `Ω₁` to `Ω₂`. -/
theorem memWsp_indicator_of_subset_of_dist_pos [Nontrivial E] {p s δ : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    {Ω₁ Ω₂ K : Set E} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hK : MeasurableSet K)
    (hΩ₁₂ : Ω₁ ⊆ Ω₂)
    (hdist : ∀ x ∈ K, ∀ y ∈ Ω₂ \ Ω₁, δ ≤ dist x y)
    {u : E → ℝ} (hu : MemWsp p s Ω₁ u)
    (huK : ∀ x ∈ Ω₁, x ∉ K → u x = 0) :
    MemWsp p s Ω₂ (Ω₁.indicator u) := by
  obtain ⟨hIδ, hE⟩ := gagliardoEnergy_indicator_le_of_subset_of_dist_pos hp hs hδ hΩ₁ hΩ₂ hK
    hΩ₁₂ hdist hu.memLp.aestronglyMeasurable.aemeasurable huK
  have hmeas : AEStronglyMeasurable (Ω₁.indicator u) (volume.restrict Ω₂) := by
    rw [aestronglyMeasurable_indicator_iff hΩ₁, Measure.restrict_restrict hΩ₁,
      inter_eq_self_of_subset_left hΩ₁₂]
    exact hu.memLp.aestronglyMeasurable
  have hlp : ∫⁻ x in Ω₂, ‖Ω₁.indicator u x‖ₑ ^ p ∂volume < ⊤ := by
    have heq : (fun x ↦ ‖Ω₁.indicator u x‖ₑ ^ p) = Ω₁.indicator (fun x ↦ ‖u x‖ₑ ^ p) :=
      funext fun x ↦ by
        by_cases hx : x ∈ Ω₁ <;> simp [indicator, hx, ENNReal.zero_rpow_of_pos hp]
    rw [heq, lintegral_indicator hΩ₁, Measure.restrict_restrict hΩ₁,
      inter_eq_self_of_subset_left hΩ₁₂]
    exact (lintegral_enorm_rpow_ne_top_of_memLp hp hu.memLp).lt_top
  refine (memWsp_iff ..).mpr ⟨memLp_of_lintegral_enorm_rpow_lt_top hp hmeas hlp, ?_⟩
  refine ne_top_of_le_ne_top ?_ hE
  exact ENNReal.add_ne_top.mpr ⟨hu.gagliardoEnergy_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne hIδ.ne)
      (lintegral_enorm_rpow_ne_top_of_memLp hp hu.memLp)⟩

/-- **Positive-gap zero extension to `E`**: if `K ⊆ Ω` are measurable, `u` vanishes on `Ω \ K`,
and `K` is at distance at least `δ > 0` from `Ωᶜ`, then `Ω.indicator u` extends `u` to `E` with
`gagliardoEnergy p s univ (Ω.indicator u) ≤`
`gagliardoEnergy p s Ω u + 2 * I_δ * ∫⁻ x in Ω, ‖u x‖ₑ ^ p`. -/
theorem gagliardoEnergy_indicator_le_of_dist_pos [Nontrivial E] {p s δ : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hdist : ∀ x ∈ K, ∀ y ∈ Ωᶜ, δ ≤ dist x y)
    {u : E → ℝ} (hu : AEMeasurable u (volume.restrict Ω))
    (huK : ∀ x ∈ Ω, x ∉ K → u x = 0) :
    let Iδ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) (δ / 2))ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
    Iδ < ⊤ ∧
      gagliardoEnergy p s Set.univ (Ω.indicator u) ≤
        gagliardoEnergy p s Ω u + 2 * Iδ * ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume :=
  gagliardoEnergy_indicator_le_of_subset_of_dist_pos hp hs hδ hΩ MeasurableSet.univ hK
    (subset_univ Ω) (fun x hx y hy ↦ hdist x hx y (by simpa using hy)) hu huK

/-- Positive-gap zero extension maps `W^{s,p}(Ω)` into `W^{s,p}(E)`. -/
theorem memWsp_indicator_of_dist_pos [Nontrivial E] {p s δ : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hdist : ∀ x ∈ K, ∀ y ∈ Ωᶜ, δ ≤ dist x y)
    {u : E → ℝ} (hu : MemWsp p s Ω u)
    (huK : ∀ x ∈ Ω, x ∉ K → u x = 0) :
    MemWsp p s Set.univ (Ω.indicator u) :=
  memWsp_indicator_of_subset_of_dist_pos hp hs hδ hΩ MeasurableSet.univ hK (subset_univ Ω)
    (fun x hx y hy ↦ hdist x hx y (by simpa using hy)) hu huK

end FractionalSobolev
