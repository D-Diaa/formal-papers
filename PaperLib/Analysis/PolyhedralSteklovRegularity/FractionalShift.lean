/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Shift-to-Slobodeckij Conversion, `W^{2,2} \hookrightarrow H^{1+s}`, and Strip Trace

This module provides shared fractional-Sobolev estimates on bounded Lipschitz domains
`\Omega \subset \mathbb{R} \times E`:

1. `TauCeti.slobodeckij_lintegral_le_of_shift_bound`: converts a uniform `L^2` translation modulus
   on `\Omega \cap (\Omega - h)` into a finite `H^s` Slobodeckij seminorm bound.
2. `TauCeti.exists_domainHsScaleNorm_le_of_w22`: continuous embedding
   `W^{2,2}(\Omega) \hookrightarrow H^{1+s}(\Omega)` for every `0 < s < 1`.
3. `TauCeti.setIntegral_strip_sq_le`: vertical-strip `L^2` trace inequality
   `\int_{\{\varphi(y) < t \le \varphi(y) + \delta\}} |f(t, y)|^2 \le \delta \|f\|_{H^1}^2`
   for `f \in H^1(\mathbb{R} \times E)`.
4. `TauCeti.abs_setIntegral_inner_sub_translate_le`: coordinatewise translation-difference inner
   product bound used in Savaré's difference-quotient argument.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

open PaperLib

namespace TauCeti

/-! ### Dyadic radial `lintegral` bounds and shift-to-Slobodeckij conversion -/

section RadialAndSlobodeckij

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Near-origin radial `lintegral` bound: for `t < \dim X` and `R > 0`,
`\int_{B(0, R)} \|h\|^{-t}\,dh < \infty`. -/
theorem setLIntegral_ofReal_norm_rpow_ball_lt_top [Nontrivial X]
    {t R : ℝ} (ht : t < (finrank ℝ X : ℝ)) (hR : 0 < R) :
    ∫⁻ h in ball (0 : X) R, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume < ⊤ := by
  set d : ℕ := finrank ℝ X
  set α : ℝ := (d : ℝ) - t
  have hα : 0 < α := sub_pos.2 ht
  set q : ℝ := 2 ^ (-α)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set T : ℕ → Set X := fun k ↦ {h : X | R / 2 ^ (k + 1) < ‖h‖ ∧ ‖h‖ ≤ R / 2 ^ k}
  have hcoverT : ball (0 : X) R \ {(0 : X)} ⊆ ⋃ k : ℕ, T k := by
    intro h hh
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 (by simpa using hh.2)
    have hnorm_lt : ‖h‖ < R := by simpa [mem_ball, dist_zero_right] using hh.1
    have hdiv_gt : 1 < R / ‖h‖ := (one_lt_div hnorm_pos).2 hnorm_lt
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hdiv_gt.le one_lt_two
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hnorm_pos).1 hk2
      linarith
    · rw [le_div_iff₀ (by positivity)]
      have h1 := (le_div_iff₀ hnorm_pos).1 hk1
      linarith
  have hdiff : ∫⁻ h in ball (0 : X) R, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume =
      ∫⁻ h in ball (0 : X) R \ {(0 : X)}, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume :=
    setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton (0 : X))).symm
  have hshell (k : ℕ) : ∫⁻ h in T k, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume ≤
      volume (ball (0 : X) 1) * ENNReal.ofReal (R ^ α * 2 ^ (max t 0) * q ^ k) := by
    set u : ℝ := R / 2 ^ k
    have hu : 0 < u := div_pos hR (by positivity)
    have hpt : ∀ h ∈ T k, ‖h‖ ^ (-t) ≤ u ^ (-t) * 2 ^ (max t 0) := by
      intro h hh
      have hpos : 0 < ‖h‖ := lt_trans (by positivity) hh.1
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [max_eq_left ht0]
        have hlow : u / 2 < ‖h‖ := by simpa [u, div_div, pow_succ] using hh.1
        calc ‖h‖ ^ (-t) ≤ (u / 2) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (neg_nonpos.2 ht0)
          _ = u ^ (-t) * 2 ^ t := by
              rw [div_eq_mul_inv, Real.mul_rpow hu.le (by positivity),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
      · rw [max_eq_right ht0.le, Real.rpow_zero, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg h) hh.2 (neg_nonneg.2 ht0.le)
    have hvol : volume (T k) ≤ ENNReal.ofReal (u ^ (d : ℝ)) * volume (ball (0 : X) 1) := by
      have hsub : T k ⊆ closedBall (0 : X) u := fun h hh ↦ by
        simpa [mem_closedBall, dist_zero_right] using hh.2
      calc volume (T k) ≤ volume (closedBall (0 : X) u) := measure_mono hsub
        _ = volume (ball (0 : X) u) := Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : X) u
        _ = ENNReal.ofReal (u ^ d) * volume (ball (0 : X) 1) :=
            Measure.addHaar_ball_of_pos (volume : Measure X) (0 : X) hu
        _ = ENNReal.ofReal (u ^ (d : ℝ)) * volume (ball (0 : X) 1) := by
            rw [Real.rpow_natCast]
    have hpow : u ^ (-t) * 2 ^ (max t 0) * u ^ (d : ℝ) = R ^ α * 2 ^ (max t 0) * q ^ k := by
      have hu_comb : u ^ (-t) * u ^ (d : ℝ) = u ^ α := by
        rw [← Real.rpow_add hu]; congr 1; ring
      have hu_exp : u ^ α = R ^ α * q ^ k := by
        rw [show u = R * (2 ^ k)⁻¹ by simp [u, div_eq_mul_inv],
          Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_pow_comm zero_le_two]
      calc u ^ (-t) * 2 ^ (max t 0) * u ^ (d : ℝ)
          = (u ^ (-t) * u ^ (d : ℝ)) * 2 ^ (max t 0) := by ring
        _ = u ^ α * 2 ^ (max t 0) := by rw [hu_comb]
        _ = R ^ α * 2 ^ (max t 0) * q ^ k := by rw [hu_exp]; ring
    calc ∫⁻ h in T k, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume
        ≤ ∫⁻ _ in T k, ENNReal.ofReal (u ^ (-t) * 2 ^ (max t 0)) ∂volume :=
          setLIntegral_mono measurable_const fun h hh ↦ ENNReal.ofReal_le_ofReal (hpt h hh)
      _ = ENNReal.ofReal (u ^ (-t) * 2 ^ (max t 0)) * volume (T k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (u ^ (-t) * 2 ^ (max t 0)) *
            (ENNReal.ofReal (u ^ (d : ℝ)) * volume (ball (0 : X) 1)) := by gcongr
      _ = volume (ball (0 : X) 1) * ENNReal.ofReal (R ^ α * 2 ^ (max t 0) * q ^ k) := by
          rw [← mul_assoc, mul_comm _ (volume (ball (0 : X) 1)),
            ← ENNReal.ofReal_mul (by positivity), hpow]
  have hsum : Summable fun k : ℕ ↦ R ^ α * 2 ^ (max t 0) * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hle : ∫⁻ h in ball (0 : X) R, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume ≤
      volume (ball (0 : X) 1) * ENNReal.ofReal (∑' k : ℕ, R ^ α * 2 ^ (max t 0) * q ^ k) := by
    rw [hdiff]
    calc ∫⁻ h in ball (0 : X) R \ {(0 : X)}, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume
        ≤ ∫⁻ h in ⋃ k, T k, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume := lintegral_mono_set hcoverT
      _ ≤ ∑' k, ∫⁻ h in T k, ENNReal.ofReal (‖h‖ ^ (-t)) ∂volume := lintegral_iUnion_le _ _
      _ ≤ ∑' k, volume (ball (0 : X) 1) * ENNReal.ofReal (R ^ α * 2 ^ (max t 0) * q ^ k) :=
          tsum_le_tsum hshell
      _ = volume (ball (0 : X) 1) * ENNReal.ofReal (∑' k : ℕ, R ^ α * 2 ^ (max t 0) * q ^ k) := by
          rw [ENNReal.tsum_mul_left,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact hle.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)

/-- Far-field radial `lintegral` bound on `(ball 0 R)ᶜ`: for `\dim X < s` and `R > 0`,
`\int_{B(0, R)^c} \|h\|^{-s}\,dh < \infty`. -/
theorem setLIntegral_ofReal_norm_rpow_compl_ball_lt_top
    {s R : ℝ} (hs : (finrank ℝ X : ℝ) < s) (hR : 0 < R) :
    ∫⁻ h in (ball (0 : X) R)ᶜ, ENNReal.ofReal (‖h‖ ^ (-s)) ∂volume < ⊤ := by
  have hsub : (ball (0 : X) R)ᶜ ⊆ {h : X | R / 2 < ‖h‖} := by
    intro h hh
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hh
    change R / 2 < ‖h‖
    linarith
  have hle := (lintegral_mono_set hsub).trans
    (Measure.setLIntegral_ofReal_norm_rpow_neg_le volume hs (half_pos hR))
  exact hle.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)

/-- General shift-to-Slobodeckij conversion lemma: if `G \in L^2(\Omega; X)` satisfies a uniform
translation modulus `\int_{\Omega \cap (\Omega - h)} \|G(x+h) - G(x)\|^2 \le A \|h\|^\alpha`
for all `\|h\| < r`, then the fractional `H^s` Slobodeckij seminorm of `G` is bounded for every
`0 < s < \alpha / 2` by `C_1 A + 4 C_2 B` where `B = \|G\|_{L^2(\Omega)}^2`. -/
theorem slobodeckij_lintegral_le_of_shift_bound [Nontrivial X]
    {Ω : Opens X} {G : X → X} (hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set X)))
    {r α s A B : ℝ} (hr : 0 < r) (hs0 : 0 < s) (hsα : 2 * s < α)
    (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG_L2 : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖G x‖ ^ 2) ∂volume ≤ ENNReal.ofReal B)
    (hshift : ∀ h ∈ ball (0 : X) r,
      ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖G (x + h) - G x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (A * ‖h‖ ^ α)) :
    let d : ℝ := (finrank ℝ X : ℝ)
    let C₁ : ℝ≥0∞ := ∫⁻ h in ball (0 : X) r, ENNReal.ofReal (‖h‖ ^ (α - d - 2 * s)) ∂volume
    let C₂ : ℝ≥0∞ := ∫⁻ h in (ball (0 : X) r)ᶜ, ENNReal.ofReal (‖h‖ ^ (-d - 2 * s)) ∂volume
    C₁ < ⊤ ∧ C₂ < ⊤ ∧
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖G x - G y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s))
        ∂volume.restrict (Ω : Set X)) ∂volume.restrict (Ω : Set X) ≤
        C₁ * ENNReal.ofReal A + C₂ * ENNReal.ofReal (4 * B) := by
  intro d C₁ C₂
  have hC₁ : C₁ < ⊤ := by
    have heq : α - d - 2 * s = -(d + 2 * s - α) := by ring
    simp only [C₁, heq]
    exact setLIntegral_ofReal_norm_rpow_ball_lt_top (by dsimp only [d]; linarith) hr
  have hC₂ : C₂ < ⊤ := by
    have heq : -d - 2 * s = -(d + 2 * s) := by ring
    simp only [C₂, heq]
    exact setLIntegral_ofReal_norm_rpow_compl_ball_lt_top (by dsimp only [d]; linarith) hr
  refine ⟨hC₁, hC₂, ?_⟩
  let G₀ : X → X := (Ω : Set X).indicator (hGm.mk G)
  have hG₀_meas : Measurable G₀ :=
    hGm.stronglyMeasurable_mk.measurable.indicator Ω.isOpen.measurableSet
  have hG₀_ae : G =ᵐ[volume.restrict (Ω : Set X)] G₀ := by
    filter_upwards [hGm.ae_eq_mk, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    simp [G₀, indicator_of_mem hxΩ, hx]
  have hdouble_eq :
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖G x - G y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s))
        ∂volume.restrict (Ω : Set X)) ∂volume.restrict (Ω : Set X) =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s))
        ∂volume.restrict (Ω : Set X)) ∂volume.restrict (Ω : Set X) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG₀_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hG₀_ae] with y hy
    rw [hx, hy]
  rw [hdouble_eq]
  let Dset : Set (X × X) :=
    (Prod.fst ⁻¹' (Ω : Set X)) ∩ ((fun p : X × X ↦ p.1 + p.2) ⁻¹' (Ω : Set X))
  have hDset_meas : MeasurableSet Dset :=
    (Ω.isOpen.measurableSet.preimage measurable_fst).inter
      (Ω.isOpen.measurableSet.preimage (measurable_fst.add measurable_snd))
  let F : X × X → ℝ≥0∞ :=
    Dset.indicator fun p ↦ ENNReal.ofReal (‖G₀ (p.1 + p.2) - G₀ p.1‖ ^ 2 / ‖p.2‖ ^ (d + 2 * s))
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ hDset_meas
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (((hG₀_meas.comp (measurable_fst.add measurable_snd)).sub
        (hG₀_meas.comp measurable_fst)).norm).pow_const 2
    · exact (measurable_snd.norm).pow_const (d + 2 * s)
  have hinner_eq (x : X) :
      ∫⁻ y in (Ω : Set X), ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s)) ∂volume =
      ∫⁻ h : X,
        ((x + ·) ⁻¹' (Ω : Set X)).indicator
          (fun h ↦ ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2 / ‖h‖ ^ (d + 2 * s))) h ∂volume := by
    rw [← lintegral_indicator Ω.isOpen.measurableSet]
    have hmp := measurePreserving_add_left (volume : Measure X) x
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding]
    refine lintegral_congr fun h ↦ ?_
    by_cases hh : x + h ∈ (Ω : Set X)
    · have hh' : h ∈ (x + ·) ⁻¹' (Ω : Set X) := hh
      rw [indicator_of_mem hh, indicator_of_mem hh',
        norm_sub_rev (G₀ x) (G₀ (x + h)), show x - (x + h) = -h by abel, norm_neg]
    · have hh' : h ∉ (x + ·) ⁻¹' (Ω : Set X) := hh
      rw [indicator_of_notMem hh, indicator_of_notMem hh']
  have htonelli :
      ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X), ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s)) ∂volume)
          ∂volume =
      ∫⁻ h : X,
        (∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
          ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2 / ‖h‖ ^ (d + 2 * s)) ∂volume) ∂volume := by
    calc ∫⁻ x in (Ω : Set X),
          (∫⁻ y in (Ω : Set X), ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 / ‖x - y‖ ^ (d + 2 * s)) ∂volume)
            ∂volume
        = ∫⁻ x : X, ∫⁻ h : X, F (x, h) ∂volume ∂volume := by
          rw [← lintegral_indicator Ω.isOpen.measurableSet]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ (Ω : Set X)
          · rw [indicator_of_mem hx, hinner_eq x]
            refine lintegral_congr fun h ↦ ?_
            by_cases hh : x + h ∈ (Ω : Set X)
            · have hh' : h ∈ (x + ·) ⁻¹' (Ω : Set X) := hh
              have hD : (x, h) ∈ Dset := ⟨hx, hh⟩
              simp only [F, indicator_of_mem hh', indicator_of_mem hD]
            · have hh' : h ∉ (x + ·) ⁻¹' (Ω : Set X) := hh
              have hD : (x, h) ∉ Dset := fun hmem ↦ hh hmem.2
              simp only [F, indicator_of_notMem hh', indicator_of_notMem hD]
          · rw [indicator_of_notMem hx]
            symm
            refine (lintegral_congr fun h ↦ ?_).trans lintegral_zero
            have hD : (x, h) ∉ Dset := fun hmem ↦ hx hmem.1
            exact indicator_of_notMem hD _
      _ = ∫⁻ h : X, ∫⁻ x : X, F (x, h) ∂volume ∂volume :=
          lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ h : X,
            (∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2 / ‖h‖ ^ (d + 2 * s)) ∂volume) ∂volume := by
          refine lintegral_congr fun h ↦ ?_
          have hm : MeasurableSet ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))) :=
            Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage (measurable_add_const h))
          rw [← lintegral_indicator hm]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ (Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))
          · have hD : (x, h) ∈ Dset := ⟨hx.1, hx.2⟩
            simp only [F, indicator_of_mem hD, indicator_of_mem hx]
          · have hD : (x, h) ∉ Dset := fun hmem ↦ hx ⟨hmem.1, hmem.2⟩
            simp only [F, indicator_of_notMem hD, indicator_of_notMem hx]
  rw [htonelli]
  have hinner_eq_G (h : X) :
      ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume =
      ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖G (x + h) - G x‖ ^ 2) ∂volume := by
    have h1 : ∀ᵐ x ∂volume.restrict ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))), G₀ x = G x :=
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hG₀_ae.symm
    have h2 : ∀ᵐ x ∂volume.restrict ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        G₀ (x + h) = G (x + h) := by
      have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
        Ω.isOpen.measurableSet).quasiMeasurePreserving
      have hmono : volume.restrict ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))) ≤
          volume.restrict ((· + h) ⁻¹' (Ω : Set X)) :=
        Measure.restrict_mono inter_subset_right le_rfl
      exact (ae_mono hmono) (hqmp.ae_eq_comp hG₀_ae.symm)
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hinner_factor (h : X) :
      ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2 / ‖h‖ ^ (d + 2 * s)) ∂volume =
      ENNReal.ofReal (‖h‖ ^ (-(d + 2 * s))) *
        ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
          ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume := by
    have hfactor : ∀ x : X,
        ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2 / ‖h‖ ^ (d + 2 * s)) =
        ENNReal.ofReal (‖h‖ ^ (-(d + 2 * s))) * ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg h), mul_comm]
    simp_rw [hfactor]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (((hG₀_meas.comp (measurable_add_const h)).sub hG₀_meas).norm.pow_const 2))
  simp_rw [hinner_factor]
  rw [← lintegral_add_compl _ (isOpen_ball.measurableSet (s := ball (0 : X) r))]
  refine add_le_add ?_ ?_
  · calc ∫⁻ h in ball (0 : X) r,
          ENNReal.ofReal (‖h‖ ^ (-(d + 2 * s))) *
            ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ h in ball (0 : X) r,
            ENNReal.ofReal (‖h‖ ^ (-(d + 2 * s))) * ENNReal.ofReal (A * ‖h‖ ^ α) ∂volume := by
          refine setLIntegral_mono_ae' isOpen_ball.measurableSet ?_
          exact Eventually.of_forall fun h hh ↦ by
            rw [hinner_eq_G h]
            exact mul_le_mul_right (hshift h hh) _
      _ ≤ ∫⁻ h in ball (0 : X) r,
            ENNReal.ofReal (‖h‖ ^ (α - d - 2 * s)) * ENNReal.ofReal A ∂volume := by
          refine setLIntegral_mono_ae' isOpen_ball.measurableSet ?_
          have hne0 : ∀ᵐ h ∂volume, h ≠ (0 : X) := by
            rw [ae_iff]; simp
          filter_upwards [hne0] with h hh _
          have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hexp : ‖h‖ ^ (-(d + 2 * s)) * ‖h‖ ^ α = ‖h‖ ^ (α - d - 2 * s) := by
            rw [← Real.rpow_add hpos]; congr 1; ring
          calc ‖h‖ ^ (-(d + 2 * s)) * (A * ‖h‖ ^ α)
              = (‖h‖ ^ (-(d + 2 * s)) * ‖h‖ ^ α) * A := by ring
            _ = ‖h‖ ^ (α - d - 2 * s) * A := by rw [hexp]
      _ = C₁ * ENNReal.ofReal A :=
          lintegral_mul_const (ENNReal.ofReal A)
            (show Measurable fun h : X ↦ ENNReal.ofReal (‖h‖ ^ (α - d - 2 * s)) from
              ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _))
  · have hG₀_L2 : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖G₀ x‖ ^ 2) ∂volume ≤ ENNReal.ofReal B := by
      refine (lintegral_congr_ae ?_).le.trans hG_L2
      filter_upwards [hG₀_ae.symm] with x hx; rw [hx]
    have hfar (h : X) :
        ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
          ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume ≤ ENNReal.ofReal (4 * B) := by
      have hpt : ∀ x, ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ≤
          ENNReal.ofReal (2 * ‖G₀ (x + h)‖ ^ 2) + ENNReal.ofReal (2 * ‖G₀ x‖ ^ 2) := fun x ↦ by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : ‖G₀ (x + h) - G₀ x‖ ≤ ‖G₀ (x + h)‖ + ‖G₀ x‖ := norm_sub_le _ _
        nlinarith [sq_nonneg (‖G₀ (x + h)‖ - ‖G₀ x‖), norm_nonneg (G₀ (x + h) - G₀ x)]
      have hm1 : Measurable fun x : X ↦ ENNReal.ofReal (2 * ‖G₀ (x + h)‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((hG₀_meas.comp (measurable_add_const h)).norm.pow_const 2))
      have h1 : ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
          ENNReal.ofReal (2 * ‖G₀ (x + h)‖ ^ 2) ∂volume ≤ ENNReal.ofReal (2 * B) := by
        refine (lintegral_mono_set inter_subset_right).trans ?_
        have hmp := measurePreserving_add_right (volume : Measure X) h
        rw [hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight h).measurableEmbedding
          (fun y ↦ ENNReal.ofReal (2 * ‖G₀ y‖ ^ 2)) (Ω : Set X)]
        simp_rw [ENNReal.ofReal_mul zero_le_two]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hG₀_L2 _
      have h2 : ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
          ENNReal.ofReal (2 * ‖G₀ x‖ ^ 2) ∂volume ≤ ENNReal.ofReal (2 * B) := by
        refine (lintegral_mono_set inter_subset_left).trans ?_
        simp_rw [ENNReal.ofReal_mul zero_le_two]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hG₀_L2 _
      calc ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
            ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume
          ≤ ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              (ENNReal.ofReal (2 * ‖G₀ (x + h)‖ ^ 2) + ENNReal.ofReal (2 * ‖G₀ x‖ ^ 2)) ∂volume :=
            lintegral_mono hpt
        _ = (∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              ENNReal.ofReal (2 * ‖G₀ (x + h)‖ ^ 2) ∂volume) +
            (∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              ENNReal.ofReal (2 * ‖G₀ x‖ ^ 2) ∂volume) := lintegral_add_left hm1 _
        _ ≤ ENNReal.ofReal (2 * B) + ENNReal.ofReal (2 * B) := add_le_add h1 h2
        _ = ENNReal.ofReal (4 * B) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    calc ∫⁻ h in (ball (0 : X) r)ᶜ,
          ENNReal.ofReal (‖h‖ ^ (-(d + 2 * s))) *
            ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
              ENNReal.ofReal (‖G₀ (x + h) - G₀ x‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ h in (ball (0 : X) r)ᶜ,
            ENNReal.ofReal (‖h‖ ^ (-d - 2 * s)) * ENNReal.ofReal (4 * B) ∂volume := by
          refine setLIntegral_mono_ae' isOpen_ball.measurableSet.compl ?_
          exact Eventually.of_forall fun h _ ↦ by
            rw [show -(d + 2 * s) = -d - 2 * s by ring]
            exact mul_le_mul_right (hfar h) _
      _ = C₂ * ENNReal.ofReal (4 * B) :=
          lintegral_mul_const (ENNReal.ofReal (4 * B))
            (show Measurable fun h : X ↦ ENNReal.ofReal (‖h‖ ^ (-d - 2 * s)) from
              ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _))

end RadialAndSlobodeckij

/-! ### Pillar 2b: `W^{2,2}(\Omega) \hookrightarrow H^{1+s}(\Omega)` for `0 < s < 1` -/

section W22ToHs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_gradient_coord_w1p
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {u : W1p volume Ω 2} {w : Wkp volume Ω 2 2}
    (hw : Wkp.firstOrder 1 w = u) {v : X} (hv : ‖v‖ = 1) :
    ∃ g : W1p volume Ω 2,
      W1p.value g =ᵐ[volume.restrict (Ω : Set X)] (fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ) ∧
      ‖g‖ ≤ ‖w‖ := by
  have hwd0 : HasWeakFDerivOn volume Ω (W1p.gradient u) (Wkp.iteratedGradient 1 w) := by
    have := Wkp.hasWeakFDerivOn_iteratedGradient 0 w
    rwa [← Wkp.gradient_firstOrder_one w, hw] at this
  have hwd : HasWeakFDerivOn volume Ω
      (fun x ↦ innerSL ℝ v (W1p.gradient u x))
      (fun x ↦ (innerSL ℝ v).comp (Wkp.iteratedGradient 1 w x)) :=
    hwd0.clm_comp (innerSL ℝ v)
  have hL_norm : ‖innerSL ℝ v‖ ≤ 1 := by
    rw [innerSL_apply_norm]; exact hv.le
  have hval_mem : MemLp (fun x ↦ innerSL ℝ v (W1p.gradient u x)) 2
      (volume.restrict (Ω : Set X)) :=
    (Lp.memLp (W1p.gradient u)).of_le
      ((innerSL ℝ v).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, one_mul] using
          ((innerSL ℝ v).le_opNorm (W1p.gradient u x)).trans
            (mul_le_of_le_one_left (norm_nonneg _) hL_norm))
  have hD_mem : MemLp (fun x ↦ (innerSL ℝ v).comp (Wkp.iteratedGradient 1 w x)) 2
      (volume.restrict (Ω : Set X)) :=
    (Lp.memLp (Wkp.iteratedGradient 1 w)).of_le
      (((ContinuousLinearMap.compL ℝ X X ℝ (innerSL ℝ v)).continuous).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦
        ((innerSL ℝ v).opNorm_comp_le _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hL_norm))
  obtain ⟨g, hgv, hgg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval_mem hD_mem hwd
  refine ⟨g, hgv.mono fun x hx ↦ by simpa [innerSL_apply_apply] using hx, ?_⟩
  have hval_le : ‖W1p.value g‖ ≤ ‖W1p.gradient u‖ := by
    simpa only [one_mul, zero_mul, add_zero] using
      Lp.norm_le_add_of_ae_norm_le (f := W1p.value g) (g := W1p.gradient u) (h := W1p.gradient u)
        zero_le_one le_rfl (hgv.mono fun x hx ↦ by
          rw [hx, one_mul, zero_mul, add_zero]
          exact ((innerSL ℝ v).le_opNorm (W1p.gradient u x)).trans
            (mul_le_of_le_one_left (norm_nonneg _) hL_norm))
  have hgrad_le : ‖W1p.gradient g‖ ≤ ‖Wkp.iteratedGradient 1 w‖ := by
    simpa only [one_mul, zero_mul, add_zero] using
      Lp.norm_le_add_of_ae_norm_le (f := W1p.gradient g)
        (g := Wkp.iteratedGradient 1 w) (h := Wkp.iteratedGradient 1 w)
        zero_le_one le_rfl (hgg.mono fun x hx ↦ by
          rw [hx, LinearIsometryEquiv.norm_map, one_mul, zero_mul, add_zero]
          exact ((innerSL ℝ v).opNorm_comp_le _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hL_norm))
  have hsq : ‖g‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq g,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 w,
      ← Wkp.firstOrder_one w, hw]
    have h1 : ‖W1p.value g‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hval_le.trans (W1p.norm_gradient_le u))
    have h2 : ‖W1p.gradient g‖ ^ 2 ≤ ‖Wkp.iteratedGradient 1 w‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hgrad_le
    exact add_le_add h1 h2
  exact (sq_le_sq₀ (norm_nonneg g) (norm_nonneg w)).1 hsq

private lemma w22_gradient_coord_shift_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {u : W1p volume Ω 2} {w : Wkp volume Ω 2 2}
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens X) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω 2))
    {v : X} {g : W1p volume Ω 2}
    (hg_val : W1p.value g =ᵐ[volume.restrict (Ω : Set X)] (fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ))
    (hg_norm : ‖g‖ ≤ ‖w‖) (h : X) :
    ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
      ENNReal.ofReal (|⟪v, W1p.gradient u (x + h)⟫_ℝ - ⟪v, W1p.gradient u x⟫_ℝ| ^ 2) ∂volume ≤
        ENNReal.ofReal (‖T‖ ^ 2 * ‖w‖ ^ 2 * ‖h‖ ^ (2 : ℝ)) := by
  let S : Set X := (Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))
  let Gi : W1p volume (⊤ : Opens X) 2 := T g
  have hres : W1p.restrictL le_top Gi = g := by
    simpa [Gi] using congrArg (fun f : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 ↦ f g) hT
  have hGi_ae : W1p.value Gi =ᵐ[volume.restrict (Ω : Set X)]
      (fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ) :=
    (W1p.value_restrictL_ae le_top Gi).symm.trans (hres.symm ▸ hg_val)
  have h1 : ∀ᵐ x ∂volume.restrict S, W1p.value Gi x = ⟪v, W1p.gradient u x⟫_ℝ :=
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hGi_ae
  have h2 : ∀ᵐ x ∂volume.restrict S, W1p.value Gi (x + h) = ⟪v, W1p.gradient u (x + h)⟫_ℝ := by
    have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
      Ω.isOpen.measurableSet).quasiMeasurePreserving
    exact (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) (hqmp.ae_eq_comp hGi_ae)
  have hcong :
      ∫⁻ x in S, ENNReal.ofReal
        (|⟪v, W1p.gradient u (x + h)⟫_ℝ - ⟪v, W1p.gradient u x⟫_ℝ| ^ 2) ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (|W1p.value Gi (x + h) - W1p.value Gi x| ^ 2) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  rw [hcong]
  let q := W1p.differenceQuotient le_rfl h 1 (mapsTo_univ (· + (1 : ℝ) • h) _) Gi
  have hq_ae : W1p.value q =ᵐ[volume] fun x ↦ W1p.value Gi (x + h) - W1p.value Gi x := by
    simpa only [Opens.coe_top, Measure.restrict_univ, inv_one, one_mul, one_smul] using
      W1p.value_differenceQuotient_ae le_rfl h 1 (mapsTo_univ (· + (1 : ℝ) • h) _) Gi
  have hq_bound : ‖W1p.value q‖ ≤ ‖h‖ * ‖W1p.gradient Gi‖ :=
    W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top h 1 Gi
  have hq_lint : ∫⁻ x : X, ENNReal.ofReal (|W1p.value Gi (x + h) - W1p.value Gi x| ^ 2) ∂volume =
      ENNReal.ofReal (‖W1p.value q‖ ^ 2) := by
    have hsq : ∫ x : X, (W1p.value q x) ^ 2 ∂volume = ‖W1p.value q‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_value_sq_eq_norm_value_sq q
    rw [← hsq, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr_ae ?_
      filter_upwards [hq_ae] with x hx
      rw [hx, sq_abs]
    · have hint := (Lp.memLp (W1p.value q)).integrable_sq
      simpa only [Opens.coe_top, Measure.restrict_univ] using hint
    · exact Eventually.of_forall fun _ ↦ sq_nonneg _
  calc ∫⁻ x in S, ENNReal.ofReal (|W1p.value Gi (x + h) - W1p.value Gi x| ^ 2) ∂volume
      ≤ ∫⁻ x : X, ENNReal.ofReal (|W1p.value Gi (x + h) - W1p.value Gi x| ^ 2) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (‖W1p.value q‖ ^ 2) := hq_lint
    _ ≤ ENNReal.ofReal (‖T‖ ^ 2 * ‖w‖ ^ 2 * ‖h‖ ^ (2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hGi_norm : ‖W1p.gradient Gi‖ ≤ ‖T‖ * ‖w‖ :=
          (W1p.norm_gradient_le Gi).trans
            ((T.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg T)))
        have hq_le : ‖W1p.value q‖ ≤ ‖h‖ * (‖T‖ * ‖w‖) :=
          hq_bound.trans (mul_le_mul_of_nonneg_left hGi_norm (norm_nonneg h))
        rw [Real.rpow_two]
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hq_le
        exact hsq.trans_eq (by ring)

private lemma w22_gradient_shift_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {u : W1p volume Ω 2} {w : Wkp volume Ω 2 2}
    (hw : Wkp.firstOrder 1 w = u)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens X) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω 2))
    (h : X) :
    ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
      ENNReal.ofReal (‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (((finrank ℝ X : ℝ) * ‖T‖ ^ 2 * ‖w‖ ^ 2) * ‖h‖ ^ (2 : ℝ)) := by
  let b := stdOrthonormalBasis ℝ X
  let S : Set X := (Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))
  have hcoord : ∀ i : Fin (finrank ℝ X), ∃ g : W1p volume Ω 2,
      W1p.value g =ᵐ[volume.restrict (Ω : Set X)] (fun x ↦ ⟪b i, W1p.gradient u x⟫_ℝ) ∧
      ‖g‖ ≤ ‖w‖ := fun i ↦ exists_gradient_coord_w1p hw (b.orthonormal.1 i)
  choose g hg_val hg_norm using hcoord
  have hdecomp : ∀ x : X,
      ENNReal.ofReal (‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) =
        ∑ i : Fin (finrank ℝ X), ENNReal.ofReal
          (|⟪b i, W1p.gradient u (x + h)⟫_ℝ - ⟪b i, W1p.gradient u x⟫_ℝ| ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    congr 1
    rw [← b.sum_sq_inner_right (W1p.gradient u (x + h) - W1p.gradient u x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, sq_abs]
  simp_rw [hdecomp]
  rw [lintegral_finsetSum' _ (fun i _ ↦ ?_)]
  swap
  · have h1 : AEStronglyMeasurable (fun x : X ↦ W1p.gradient u x) (volume.restrict S) :=
      (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    have h2 : AEStronglyMeasurable (fun x : X ↦ W1p.gradient u (x + h))
        (volume.restrict S) := by
      have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
        Ω.isOpen.measurableSet).quasiMeasurePreserving
      exact ((Lp.aestronglyMeasurable (W1p.gradient u)).comp_quasiMeasurePreserving
        hqmp).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    have hsub_m : AEStronglyMeasurable
        (fun x : X ↦ ⟪b i, W1p.gradient u (x + h)⟫_ℝ - ⟪b i, W1p.gradient u x⟫_ℝ)
        (volume.restrict S) :=
      ((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable h2).sub
        ((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable h1)
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hsub_m.norm.pow 2).aemeasurable)
  calc ∑ i : Fin (finrank ℝ X), ∫⁻ x in S, ENNReal.ofReal
          (|⟪b i, W1p.gradient u (x + h)⟫_ℝ - ⟪b i, W1p.gradient u x⟫_ℝ| ^ 2) ∂volume
      ≤ ∑ _i : Fin (finrank ℝ X), ENNReal.ofReal (‖T‖ ^ 2 * ‖w‖ ^ 2 * ‖h‖ ^ (2 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ w22_gradient_coord_shift_bound T hT (hg_val i) (hg_norm i) h
    _ = (finrank ℝ X : ℝ≥0∞) * ENNReal.ofReal (‖T‖ ^ 2 * ‖w‖ ^ 2 * ‖h‖ ^ (2 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (((finrank ℝ X : ℝ) * ‖T‖ ^ 2 * ‖w‖ ^ 2) * ‖h‖ ^ (2 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-- On any bounded Lipschitz domain `\Omega \subset \mathbb{R} \times E` and for every `0 < s < 1`,
every `u \in H^1(\Omega)` admitting a `W^{2,2}(\Omega)` lift `w` lies in `H^{1+s}(\Omega)` with
`\|u\|_{H^{1+s}(\Omega)} \le C_s \|w\|_{W^{2,2}(\Omega)}`, where `C_s > 0` depends only on
`\Omega` and `s`. -/
theorem exists_domainHsScaleNorm_le_of_w22
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (u : W1p volume Ω 2) (w : Wkp volume Ω 2 2),
        Wkp.firstOrder 1 w = u →
          MemDomainHsScale Ω s hs0.le hs1.le u ∧
            domainHsScaleNorm Ω s hs0.le hs1.le u ≤ Cs * ‖w‖ := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω) (p := 2) hΩ hb
  set d : ℕ := finrank ℝ X
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ≥0∞,
      C₁ = ∫⁻ h in ball (0 : X) 1, ENNReal.ofReal (‖h‖ ^ (2 - (d : ℝ) - 2 * s)) ∂volume := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ≥0∞,
      C₂ = ∫⁻ h in (ball (0 : X) 1)ᶜ, ENNReal.ofReal (‖h‖ ^ (-(d : ℝ) - 2 * s)) ∂volume := ⟨_, rfl⟩
  have hC₁_lt : C₁ < ⊤ := by
    have heq : (2 : ℝ) - (d : ℝ) - 2 * s = -((d : ℝ) + 2 * s - 2) := by ring
    rw [hC₁_def, heq]
    exact setLIntegral_ofReal_norm_rpow_ball_lt_top (by linarith) zero_lt_one
  have hC₂_lt : C₂ < ⊤ := by
    have heq : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
    rw [hC₂_def, heq]
    exact setLIntegral_ofReal_norm_rpow_compl_ball_lt_top (by linarith) zero_lt_one
  obtain ⟨Cs, hCs_def⟩ : ∃ Cs : ℝ,
      Cs = Real.sqrt (1 + C₁.toReal * ((d : ℝ) * ‖T‖ ^ 2) + C₂.toReal * 4) := ⟨_, rfl⟩
  have hCs_rad_pos : 0 < 1 + C₁.toReal * ((d : ℝ) * ‖T‖ ^ 2) + C₂.toReal * 4 := by
    have h1 : 0 ≤ C₁.toReal * ((d : ℝ) * ‖T‖ ^ 2) :=
      mul_nonneg ENNReal.toReal_nonneg (by positivity)
    have h2 : 0 ≤ C₂.toReal * 4 := mul_nonneg ENNReal.toReal_nonneg (by positivity)
    linarith
  have hCs_pos : 0 < Cs := by rw [hCs_def]; exact Real.sqrt_pos.2 hCs_rad_pos
  have hCs_sq : Cs ^ 2 = 1 + C₁.toReal * ((d : ℝ) * ‖T‖ ^ 2) + C₂.toReal * 4 := by
    rw [hCs_def]; exact Real.sq_sqrt hCs_rad_pos.le
  refine ⟨Cs, hCs_pos, fun u w hw ↦ ?_⟩
  have hshift : ∀ h ∈ ball (0 : X) 1,
      ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (((d : ℝ) * ‖T‖ ^ 2 * ‖w‖ ^ 2) * ‖h‖ ^ (2 : ℝ)) :=
    fun h _ ↦ w22_gradient_shift_bound hw T hT.1 h
  have hG_L2 : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖W1p.gradient u x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (‖w‖ ^ 2) := by
    have hsq : ∫ x in (Ω : Set X), ‖W1p.gradient u x‖ ^ 2 ∂volume = ‖W1p.gradient u‖ ^ 2 :=
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
    have hint : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (Ω : Set X) volume :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _), hsq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ‖W1p.gradient u‖ ≤ ‖w‖ :=
      (W1p.norm_gradient_le u).trans <| by
        rw [← hw, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hle
  obtain ⟨_, _, hslob⟩ := slobodeckij_lintegral_le_of_shift_bound
    (Ω := Ω) (G := W1p.gradient u) (Lp.aestronglyMeasurable _)
    zero_lt_one hs0 (by linarith) (by positivity) (sq_nonneg ‖w‖) hG_L2 hshift
  rw [← hC₁_def, ← hC₂_def] at hslob
  have hu_le_w : ‖u‖ ≤ ‖w‖ := by
    rw [← hw, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 w
  have henergy_le :
      domainH1PlusSEnergy Ω s hs0 hs1 u ≤ ENNReal.ofReal (Cs ^ 2 * ‖w‖ ^ 2) := by
    rw [domainH1PlusSEnergy_def]
    have h1 : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal (‖w‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg u) (norm_nonneg w)).2 hu_le_w)
    have hC₁_eq : C₁ = ENNReal.ofReal C₁.toReal := (ENNReal.ofReal_toReal hC₁_lt.ne).symm
    have hC₂_eq : C₂ = ENNReal.ofReal C₂.toReal := (ENNReal.ofReal_toReal hC₂_lt.ne).symm
    calc ENNReal.ofReal (‖u‖ ^ 2) +
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
            ‖x - y‖ ^ ((finrank ℝ X : ℝ) + 2 * s)) ∂volume.restrict (Ω : Set X))
            ∂volume.restrict (Ω : Set X)
        ≤ ENNReal.ofReal (‖w‖ ^ 2) +
            (C₁ * ENNReal.ofReal ((d : ℝ) * ‖T‖ ^ 2 * ‖w‖ ^ 2) +
              C₂ * ENNReal.ofReal (4 * ‖w‖ ^ 2)) := add_le_add h1 hslob
      _ = ENNReal.ofReal (Cs ^ 2 * ‖w‖ ^ 2) := by
          rw [hC₁_eq, hC₂_eq,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (sq_nonneg ‖w‖) (by positivity)]
          congr 1
          rw [hCs_sq]; ring
  have hfin : domainH1PlusSEnergy Ω s hs0 hs1 u ≠ ⊤ :=
    (henergy_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(memDomainHsScale_iff_of_pos_of_lt_one hs0 hs1 u).2 hfin, ?_⟩
  rw [domainHsScaleNorm_of_pos_of_lt_one hs0 hs1 u]
  have htoReal : (domainH1PlusSEnergy Ω s hs0 hs1 u).toReal ≤ Cs ^ 2 * ‖w‖ ^ 2 := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Cs ^ 2 * ‖w‖ ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy_le
  calc Real.sqrt (domainH1PlusSEnergy Ω s hs0 hs1 u).toReal
      ≤ Real.sqrt (Cs ^ 2 * ‖w‖ ^ 2) := Real.sqrt_le_sqrt htoReal
    _ = Cs * ‖w‖ := by
        rw [Real.sqrt_mul (sq_nonneg Cs), Real.sqrt_sq hCs_pos.le, Real.sqrt_sq (norm_nonneg w)]

end W22ToHs

/-! ### Shared vertical-strip `L^2` bound and coordinatewise translation-inner-product helper -/

section SharedShiftHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Vertical-strip `L^2` trace inequality on `W^{1,2}(\mathbb{R} \times E)`**: for any
continuous graph `\varphi : E \to \mathbb{R}`, strip height `\delta > 0`, and
`f \in W^{1,2}(\mathbb{R} \times E)`,
`\int_{\{\varphi(y) < t \le \varphi(y) + \delta\}} |f(t, y)|^2 \le \delta \|f\|_{H^1}^2`. -/
theorem setIntegral_strip_sq_le
    {φ : E → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ)
    (f : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    ∫ z in {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst ∧ z.fst ≤ φ z.snd + δ},
      (W1p.value f z) ^ 2 ∂volume ≤ δ * ‖f‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  set S : Set X := {z : X | φ z.snd < z.fst ∧ z.fst ≤ φ z.snd + δ}
  have hS_meas : MeasurableSet S := by
    have h1 : Measurable fun z : X ↦ z.fst := (WithLp.fstL 2 ℝ ℝ E).continuous.measurable
    have h2 : Measurable fun z : X ↦ φ z.snd :=
      hφ.measurable.comp (WithLp.sndL 2 ℝ ℝ E).continuous.measurable
    exact (measurableSet_lt h2 h1).inter (measurableSet_le h1 (h2.add measurable_const))
  have hsmooth : ∀ g : 𝓓((⊤ : Opens X), ℝ),
      ∫ z in S, (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 g) z) ^ 2 ∂volume ≤
        δ * ‖W1p.ofTestFunctionₗ volume ⊤ 2 g‖ ^ 2 := by
    intro g
    let u : X → ℝ := g
    have hu : ContDiff ℝ 1 u := g.contDiff.of_le (by simp)
    have hsupp : HasCompactSupport u := g.hasCompactSupport
    set F : X → ℝ := fun x ↦ (u x) ^ 2 + ‖fderiv ℝ u x‖ ^ 2
    have hFc : Continuous F :=
      (hu.continuous.pow 2).add ((hu.continuous_fderiv one_ne_zero).norm.pow 2)
    have hFs : HasCompactSupport F :=
      (hsupp.comp_left (zero_pow two_ne_zero)).add
        ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero))
    have hF_int : Integrable F volume := hFc.integrable_of_hasCompactSupport hFs
    have hF_prod : Integrable (fun p : ℝ × E ↦ F (WithLp.toLp 2 p)) (volume.prod volume) :=
      (WithLp.volume_preserving_toLp ℝ E).integrable_comp hF_int.aestronglyMeasurable |>.mpr hF_int
    have hu2_int : Integrable (fun z : X ↦ (u z) ^ 2) volume :=
      (hu.continuous.pow 2).integrable_of_hasCompactSupport (hsupp.comp_left (zero_pow two_ne_zero))
    have hu2_prod : Integrable (fun p : ℝ × E ↦ (u (WithLp.toLp 2 p)) ^ 2)
        (volume.prod volume) :=
      (WithLp.volume_preserving_toLp ℝ E).integrable_comp
        hu2_int.aestronglyMeasurable |>.mpr hu2_int
    have hpt (y : E) (t : ℝ) : (u (WithLp.toLp 2 (t, y))) ^ 2 ≤
        ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) := by
      have he : IsClosedEmbedding (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
          (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
      have hpath : ContDiff ℝ 1 (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
          (contDiff_id.prodMk contDiff_const)
      set k : ℝ → ℝ := fun r ↦ u (WithLp.toLp 2 (r, y))
      have hk1 : ContDiff ℝ 1 k := hu.comp hpath
      have hk2 : ContDiff ℝ 1 (fun r ↦ (k r) ^ 2) := hk1.pow 2
      have hk2s : HasCompactSupport (fun r ↦ (k r) ^ 2) :=
        (hsupp.comp_isClosedEmbedding he).comp_left (zero_pow two_ne_zero)
      have hdk2 : Integrable (fun r ↦ deriv (fun s ↦ (k s) ^ 2) r) volume :=
        (hk2.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk2s.deriv
      have hFy_int : Integrable (fun r ↦ F (WithLp.toLp 2 (r, y))) volume :=
        (hFc.comp he.continuous).integrable_of_hasCompactSupport (hFs.comp_isClosedEmbedding he)
      have hd_chain (r : ℝ) : deriv k r =
          fderiv ℝ u (WithLp.toLp 2 (r, y)) (WithLp.toLp 2 (1, (0 : E))) := by
        have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, (0 : E))) r :=
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt r
            ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
        exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hp).deriv
      have hd_sq (r : ℝ) : deriv (fun s ↦ (k s) ^ 2) r = 2 * k r * deriv k r := by
        have hdt : HasDerivAt (fun s ↦ (k s) ^ 2) ((2 : ℕ) * (k r) ^ (2 - 1) * deriv k r) r :=
          HasDerivAt.pow ((hk1.differentiable one_ne_zero r).hasDerivAt) 2
        simpa [mul_assoc] using hdt.deriv
      calc (k t) ^ 2 = ∫ r in Ioi t, -deriv (fun s ↦ (k s) ^ 2) r := by
            rw [integral_neg, hk2s.integral_Ioi_deriv_eq hk2 t, neg_neg]
        _ ≤ ∫ r in Ioi t, F (WithLp.toLp 2 (r, y)) := by
            refine integral_mono hdk2.neg.integrableOn hFy_int.integrableOn fun r ↦ ?_
            rw [hd_sq r]
            have hnorm1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
              rw [WithLp.prod_norm_eq_of_L2]; simp
            have hb := (fderiv ℝ u (WithLp.toLp 2 (r, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
            rw [hnorm1, mul_one, Real.norm_eq_abs, ← hd_chain r] at hb
            have habs : -(2 * k r * deriv k r) ≤ 2 * |k r| * ‖fderiv ℝ u (WithLp.toLp 2 (r, y))‖ :=
              (neg_le_abs _).trans <| by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; gcongr
            have hsq : |k r| ^ 2 = (k r) ^ 2 := sq_abs _
            exact habs.trans <| by
              nlinarith [sq_nonneg (|k r| - ‖fderiv ℝ u (WithLp.toLp 2 (r, y))‖), hsq]
        _ ≤ ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) :=
            setIntegral_le_integral hFy_int (Eventually.of_forall fun _ ↦ by positivity)
    let stripInd : ℝ × E → ℝ :=
      (WithLp.toLp 2 ⁻¹' S).indicator (fun p ↦ (u (WithLp.toLp 2 p)) ^ 2)
    have hstripInd_int : Integrable stripInd (volume.prod volume) :=
      hu2_prod.indicator (hS_meas.preimage (WithLp.homeomorphProd 2 ℝ E).symm.continuous.measurable)
    have hline (y : E) : ∫ t : ℝ, stripInd (t, y) ≤ δ * ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) := by
      have heq : (fun t : ℝ ↦ stripInd (t, y)) =
          (Ioc (φ y) (φ y + δ)).indicator (fun t ↦ (u (WithLp.toLp 2 (t, y))) ^ 2) := by
        ext t
        by_cases ht : t ∈ Ioc (φ y) (φ y + δ)
        · have hmem : (t, y) ∈ WithLp.toLp 2 ⁻¹' S := ⟨ht.1, ht.2⟩
          simp [stripInd, indicator_of_mem ht, indicator_of_mem hmem]
        · have hnmem : (t, y) ∉ WithLp.toLp 2 ⁻¹' S := fun h ↦ ht ⟨h.1, h.2⟩
          simp [stripInd, indicator_of_notMem ht, indicator_of_notMem hnmem]
      rw [heq, integral_indicator measurableSet_Ioc]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ∫ r : ℝ, F (WithLp.toLp 2 (r, y)))
          (Ioc (φ y) (φ y + δ)) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      have he : IsClosedEmbedding (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
          (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
      have hu2y_int : IntegrableOn (fun t : ℝ ↦ (u (WithLp.toLp 2 (t, y))) ^ 2)
          (Ioc (φ y) (φ y + δ)) volume :=
        (((hu.continuous.pow 2).comp he.continuous).integrable_of_hasCompactSupport
          ((hsupp.comp_left (zero_pow two_ne_zero)).comp_isClosedEmbedding he)).integrableOn
      calc ∫ t in Ioc (φ y) (φ y + δ), (u (WithLp.toLp 2 (t, y))) ^ 2
          ≤ ∫ _t in Ioc (φ y) (φ y + δ), ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) :=
            setIntegral_mono_on hu2y_int hconst_int measurableSet_Ioc fun t _ ↦ hpt y t
        _ = δ * ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, add_sub_cancel_left,
              ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    have hstrip_le : ∫ z in S, (u z) ^ 2 ∂volume ≤ δ * ∫ z : X, F z ∂volume := by
      have hlhs : ∫ z in S, (u z) ^ 2 ∂volume = ∫ y : E, ∫ t : ℝ, stripInd (t, y) := by
        rw [← integral_prod_symm _ hstripInd_int, ← integral_indicator hS_meas]
        have := (WithLp.volume_preserving_toLp ℝ E).integral_comp
          (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding
          (S.indicator (fun z ↦ (u z) ^ 2))
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : WithLp.toLp 2 p ∈ S
        · have hp' : p ∈ WithLp.toLp 2 ⁻¹' S := hp
          simp only [stripInd, indicator_of_mem hp, indicator_of_mem hp']
        · have hp' : p ∉ WithLp.toLp 2 ⁻¹' S := hp
          simp only [stripInd, indicator_of_notMem hp, indicator_of_notMem hp']
      have hrhs : ∫ z : X, F z ∂volume = ∫ y : E, ∫ r : ℝ, F (WithLp.toLp 2 (r, y)) := by
        rw [← integral_prod_symm _ hF_prod]
        exact ((WithLp.volume_preserving_toLp ℝ E).integral_comp
          (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F).symm
      rw [hlhs, hrhs, ← integral_const_mul]
      exact integral_mono hstripInd_int.integral_prod_right
        (hF_prod.integral_prod_right.const_mul δ) hline
    let w := W1p.ofTestFunctionₗ volume ⊤ 2 g
    have hval_ae : ∀ᵐ z ∂volume, W1p.value w z = u z := by
      have h := testFunctionLp_apply_ae (mu := (volume : Measure X)) (Omega := (⊤ : Opens X)) 2 g
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      simpa only [w, W1p.value_ofTestFunctionₗ] using h
    have hgrad_ae : ∀ᵐ z ∂volume, W1p.gradient w z = ∇ u z := by
      have h := gradientTestFunctionLp_apply_ae (mu := (volume : Measure X))
        (Omega := (⊤ : Opens X)) 2 g
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      simpa only [w, W1p.gradient_ofTestFunctionₗ] using h
    have hlhs_eq : ∫ z in S, (W1p.value w z) ^ 2 ∂volume = ∫ z in S, (u z) ^ 2 ∂volume :=
      setIntegral_congr_ae hS_meas (hval_ae.mono fun z hz _ ↦ by rw [hz])
    have hnorm_eq : ∫ z : X, F z ∂volume = ‖w‖ ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]
      have h1 : ∫ z : X, (u z) ^ 2 ∂volume = ‖W1p.value w‖ ^ 2 := by
        have hsq : ∫ z : X, (W1p.value w z) ^ 2 ∂volume = ‖W1p.value w‖ ^ 2 := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.integral_value_sq_eq_norm_value_sq w
        rw [← hsq]
        exact integral_congr_ae (hval_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
      have h2 : ∫ z : X, ‖fderiv ℝ u z‖ ^ 2 ∂volume = ‖W1p.gradient w‖ ^ 2 := by
        have hsq : ∫ z : X, ‖W1p.gradient w z‖ ^ 2 ∂volume = ‖W1p.gradient w‖ ^ 2 := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w
        rw [← hsq]
        exact integral_congr_ae (hgrad_ae.mono fun _ hz ↦ by
          dsimp only; rw [hz, norm_gradient_eq_norm_fderiv])
      have hint2 : Integrable (fun z : X ↦ ‖fderiv ℝ u z‖ ^ 2) volume :=
        ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
          ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero))
      rw [integral_add hu2_int hint2, h1, h2]
    rw [hlhs_eq, ← hnorm_eq]; exact hstrip_le
  -- Pass from dense test functions to all `f ∈ W^{1,2}(⊤)` via continuity of both sides.
  have hval_cont : Continuous fun v : W1p volume (⊤ : Opens X) 2 ↦ W1p.value v := by
    have h := (W1p.valueL (mu := (volume : Measure X)) (Omega := ⊤) (p := 2)).continuous
    rwa [show ⇑(W1p.valueL (mu := (volume : Measure X)) (Omega := ⊤) (p := 2)) = W1p.value from
      funext W1p.valueL_apply] at h
  have hgrad_cont : Continuous fun v : W1p volume (⊤ : Opens X) 2 ↦ W1p.gradient v := by
    have h := (W1p.gradientL (mu := (volume : Measure X)) (Omega := ⊤) (p := 2)).continuous
    rwa [show ⇑(W1p.gradientL (mu := (volume : Measure X)) (Omega := ⊤) (p := 2)) =
      W1p.gradient from funext W1p.gradientL_apply] at h
  have hcont_lhs : Continuous fun v : W1p volume (⊤ : Opens X) 2 ↦
      ∫ z in S, (W1p.value v z) ^ 2 ∂volume := by
    have hcont_Lp : Continuous fun u : Lp ℝ 2 (volume.restrict ((⊤ : Opens X) : Set X)) ↦
        ∫ z in S, (u z) ^ 2 ∂volume := by
      refine Metric.continuous_iff.2 fun u ε hε ↦ ?_
      let δ₀ : ℝ := min 1 (ε / (2 * ‖u‖ + 2))
      refine ⟨δ₀, lt_min zero_lt_one (div_pos hε (by positivity)), fun w hdist ↦ ?_⟩
      rw [Real.dist_eq]
      have hm_w : MemLp w 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp w
      have hm_u : MemLp u 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp u
      have h1 : (∫ z in S, (w z) ^ 2 ∂volume) - (∫ z in S, (u z) ^ 2 ∂volume) =
          ∫ z in S, ((w z) ^ 2 - (u z) ^ 2) ∂volume :=
        (integral_sub (hm_w.integrable_sq.mono_measure Measure.restrict_le_self)
          (hm_u.integrable_sq.mono_measure Measure.restrict_le_self)).symm
      rw [h1]
      have hmem_add : MemLp (fun z : X ↦ |w z + u z|) 2 volume := (hm_w.add hm_u).norm
      have hmem_sub : MemLp (fun z : X ↦ |w z - u z|) 2 volume := (hm_w.sub hm_u).norm
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by simpa only [ENNReal.ofReal_ofNat] using hmem_add)
        (by simpa only [ENNReal.ofReal_ofNat] using hmem_sub)
      have hL2_add : (∫ z : X, |w z + u z| ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = ‖w + u‖ := by
        have hsq : ∫ z : X, |w z + u z| ^ (2 : ℝ) ∂volume = ‖w + u‖ ^ 2 := by
          have hnorm := Lp.integral_norm_sq_eq_norm_sq (w + u)
          simp only [Opens.coe_top, Measure.restrict_univ] at hnorm
          rw [← hnorm]
          refine integral_congr_ae ?_
          have hadd := Lp.coeFn_add w u
          simp only [Opens.coe_top, Measure.restrict_univ] at hadd
          filter_upwards [hadd] with z hz
          rw [hz, Pi.add_apply, Real.rpow_two, Real.norm_eq_abs]
        rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      have hL2_sub : (∫ z : X, |w z - u z| ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = ‖w - u‖ := by
        have hsq : ∫ z : X, |w z - u z| ^ (2 : ℝ) ∂volume = ‖w - u‖ ^ 2 := by
          have hnorm := Lp.integral_norm_sq_eq_norm_sq (w - u)
          simp only [Opens.coe_top, Measure.restrict_univ] at hnorm
          rw [← hnorm]
          refine integral_congr_ae ?_
          have hsub := Lp.coeFn_sub w u
          simp only [Opens.coe_top, Measure.restrict_univ] at hsub
          filter_upwards [hsub] with z hz
          rw [hz, Pi.sub_apply, Real.rpow_two, Real.norm_eq_abs]
        rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rw [hL2_add, hL2_sub] at hcs
      have hbd : |∫ z in S, ((w z) ^ 2 - (u z) ^ 2) ∂volume| ≤ ‖w + u‖ * ‖w - u‖ := by
        calc |∫ z in S, ((w z) ^ 2 - (u z) ^ 2) ∂volume|
            ≤ ∫ z in S, |(w z) ^ 2 - (u z) ^ 2| ∂volume := abs_integral_le_integral_abs
          _ = ∫ z in S, |w z + u z| * |w z - u z| ∂volume := by
              refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z _ ↦ ?_)
              rw [← abs_mul]; ring_nf
          _ ≤ ∫ z : X, |w z + u z| * |w z - u z| ∂volume :=
              setIntegral_le_integral (hmem_add.integrable_mul hmem_sub)
                (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ ‖w + u‖ * ‖w - u‖ := hcs
      have hdw : ‖w - u‖ < δ₀ := by rwa [dist_eq_norm] at hdist
      have hadd_le : ‖w + u‖ ≤ 2 * ‖u‖ + 1 := by
        have hw_le : ‖w‖ ≤ ‖u‖ + 1 := by
          have := norm_sub_norm_le w u
          have h1' : ‖w - u‖ ≤ 1 := hdw.le.trans (min_le_left _ _)
          linarith
        calc ‖w + u‖ ≤ ‖w‖ + ‖u‖ := norm_add_le _ _
          _ ≤ 2 * ‖u‖ + 1 := by linarith
      have hsub_le : ‖w - u‖ < ε / (2 * ‖u‖ + 2) := hdw.trans_le (min_le_right _ _)
      calc |∫ z in S, ((w z) ^ 2 - (u z) ^ 2) ∂volume|
          ≤ ‖w + u‖ * ‖w - u‖ := hbd
        _ ≤ (2 * ‖u‖ + 1) * ‖w - u‖ := mul_le_mul_of_nonneg_right hadd_le (norm_nonneg _)
        _ < (2 * ‖u‖ + 2) * (ε / (2 * ‖u‖ + 2)) := by
            have hpos2 : 0 < 2 * ‖u‖ + 2 := by positivity
            nlinarith [norm_nonneg (w - u)]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact hcont_Lp.comp hval_cont
  have hcont_rhs : Continuous fun v : W1p volume (⊤ : Opens X) 2 ↦ δ * ‖v‖ ^ 2 := by
    have heq : (fun v : W1p volume (⊤ : Opens X) 2 ↦ δ * ‖v‖ ^ 2) =
        fun v ↦ δ * (‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2) :=
      funext fun v ↦ congrArg (δ * ·) (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v)
    rw [heq]
    exact continuous_const.mul ((hval_cont.norm.pow 2).add (hgrad_cont.norm.pow 2))
  exact (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure X)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_le hcont_lhs hcont_rhs) hsmooth

/-- Reusable `L^2` Cauchy–Schwarz inequality for `∫_A ‖F x‖ * ‖G x‖`. -/
theorem setIntegral_norm_mul_norm_le
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {A : Set X} {F : X → Y} {G : X → Z}
    (hF : MemLp F 2 (volume.restrict A)) (hG : MemLp G 2 (volume.restrict A)) :
    ∫ x in A, ‖F x‖ * ‖G x‖ ∂volume ≤
      Real.sqrt (∫ x in A, ‖F x‖ ^ 2 ∂volume) * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hF.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hG.norm)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- Reusable coordinatewise translation-difference bound: if `F : X → X` has coordinate
`W^{1,2}(\mathbb{R}^d)` lifts `fi i` in an orthonormal basis `b`, then for any measurable
`A \subseteq X`, any `h \in X`, and any `G \in L^2(A; X)`, the inner product integral of
`F(x - h) - F(x)` against `G(x)` over `A` is bounded by
`‖h‖ * (∑ i, ‖∇(fi i)‖) * ‖G‖_{L^2(A)}`. -/
theorem abs_setIntegral_inner_sub_translate_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    {A : Set X} {F G : X → X} (hF : MemLp F 2 volume) (hG : MemLp G 2 (volume.restrict A))
    (fi : ι → W1p volume (⊤ : Opens X) 2)
    (hfi : ∀ i, W1p.value (fi i) =ᵐ[volume] fun x ↦ ⟪b i, F x⟫_ℝ) (h : X) :
    |∫ x in A, ⟪F (x - h) - F x, G x⟫_ℝ ∂volume| ≤
      ‖h‖ * (∑ i : ι, ‖W1p.gradient (fi i)‖) * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) := by
  have hexpand : ∀ x : X, ⟪F (x - h) - F x, G x⟫_ℝ =
      ∑ i : ι, (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ := fun x ↦ by
    rw [← b.sum_inner_mul_inner (F (x - h) - F x) (G x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (b i) (F (x - h) - F x), inner_sub_right]
  simp_rw [hexpand]
  have hF_sub : MemLp (fun x ↦ F (x - h)) 2 volume :=
    hF.comp_measurePreserving (measurePreserving_sub_right volume h)
  have hi_coord (i : ι) :
      IntegrableOn (fun x : X ↦ (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ) A volume := by
    have ha : MemLp (fun x ↦ ⟪b i, F (x - h)⟫_ℝ) 2 (volume.restrict A) :=
      (hF_sub.mono_measure Measure.restrict_le_self).of_le
        (aestronglyMeasurable_const.inner
          (hF_sub.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (F (x - h)))
    have hb' : MemLp (fun x ↦ ⟪b i, F x⟫_ℝ) 2 (volume.restrict A) :=
      (hF.mono_measure Measure.restrict_le_self).of_le
        (aestronglyMeasurable_const.inner
          (hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (F x))
    have hg : MemLp (fun x ↦ ⟪b i, G x⟫_ℝ) 2 (volume.restrict A) :=
      hG.of_le (aestronglyMeasurable_const.inner hG.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (G x))
    exact (ha.sub hb').integrable_mul hg
  rw [integral_finsetSum _ fun i _ ↦ hi_coord i]
  have hterm (i : ι) :
      |∫ x in A, (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ ∂volume| ≤
        ‖h‖ * ‖W1p.gradient (fi i)‖ * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) := by
    let qi := W1p.differenceQuotient le_rfl (-h) 1 (mapsTo_univ (· + (1 : ℝ) • (-h)) _) (fi i)
    have hqi_ae : W1p.value qi =ᵐ[volume] fun x ↦ ⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ := by
      have h1 := W1p.value_differenceQuotient_ae le_rfl (-h) 1
        (mapsTo_univ (· + (1 : ℝ) • (-h)) _) (fi i)
      simp only [Opens.coe_top, Measure.restrict_univ, inv_one, one_mul, one_smul,
        ← sub_eq_add_neg] at h1
      have hqmp := (measurePreserving_sub_right (volume : Measure X) h).quasiMeasurePreserving
      have h2 := hqmp.ae_eq_comp (hfi i)
      filter_upwards [h1, hfi i, h2] with x hx1 hx2 hx3
      rw [hx1, hx2]; exact congrArg (· - ⟪b i, F x⟫_ℝ) hx3
    have hqi_norm : ‖W1p.value qi‖ ≤ ‖h‖ * ‖W1p.gradient (fi i)‖ := by
      simpa only [norm_neg] using
        W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top (-h) 1 (fi i)
    have hqi_memA : MemLp (W1p.value qi) 2 (volume.restrict A) :=
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value qi) :
        MemLp (W1p.value qi) 2 volume).mono_measure Measure.restrict_le_self
    have hqi_sqrt : Real.sqrt (∫ x in A, ‖W1p.value qi x‖ ^ 2 ∂volume) ≤ ‖W1p.value qi‖ := by
      have hle : ∫ x in A, ‖W1p.value qi x‖ ^ 2 ∂volume ≤ ‖W1p.value qi‖ ^ 2 := by
        have hq_sq : ∫ x : X, (W1p.value qi x) ^ 2 ∂volume = ‖W1p.value qi‖ ^ 2 := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.integral_value_sq_eq_norm_value_sq qi
        rw [← hq_sq]
        have hsq_eq : ∫ x in A, ‖W1p.value qi x‖ ^ 2 ∂volume =
            ∫ x in A, (W1p.value qi x) ^ 2 ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, sq_abs]
        rw [hsq_eq]
        exact setIntegral_le_integral
          (by simpa only [Opens.coe_top, Measure.restrict_univ] using
            (Lp.memLp (W1p.value qi)).integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      calc Real.sqrt (∫ x in A, ‖W1p.value qi x‖ ^ 2 ∂volume)
          ≤ Real.sqrt (‖W1p.value qi‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = ‖W1p.value qi‖ := Real.sqrt_sq (norm_nonneg _)
    calc |∫ x in A, (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ ∂volume|
        ≤ ∫ x in A, |(⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in A, ‖W1p.value qi x‖ * ‖G x‖ ∂volume := by
          refine integral_mono_ae (hi_coord i).abs (hqi_memA.norm.integrable_mul hG.norm) ?_
          filter_upwards [ae_restrict_of_ae hqi_ae] with x hx
          rw [abs_mul, hx, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (G x)
      _ ≤ Real.sqrt (∫ x in A, ‖W1p.value qi x‖ ^ 2 ∂volume) *
            Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) := setIntegral_norm_mul_norm_le hqi_memA hG
      _ ≤ (‖h‖ * ‖W1p.gradient (fi i)‖) * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_right (hqi_sqrt.trans hqi_norm) (Real.sqrt_nonneg _)
  calc |∑ i : ι, ∫ x in A, (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ ∂volume|
      ≤ ∑ i : ι, |∫ x in A, (⟪b i, F (x - h)⟫_ℝ - ⟪b i, F x⟫_ℝ) * ⟪b i, G x⟫_ℝ ∂volume| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ‖h‖ * ‖W1p.gradient (fi i)‖ * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖h‖ * (∑ i : ι, ‖W1p.gradient (fi i)‖) * Real.sqrt (∫ x in A, ‖G x‖ ^ 2 ∂volume) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

end SharedShiftHelpers

end TauCeti
