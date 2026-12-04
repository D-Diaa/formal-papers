/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.Plancherel

import PaperLib.Analysis.Fourier.BesselHankel.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Representation, Inversion, and Symmetric Parseval Identity for the 1D Dunkl Transform

Establishes the pointwise `L¹(μ_k)` Lebesgue integral representation of the unitary one-dimensional
Dunkl transform `MeasureTheory.dunklTransform1D` and its inverse on `L¹(μ_k) ∩ L²(μ_k)` for all
`-1 / 2 ≤ k`, proves the pointwise inversion formula for continuous `L¹ ∩ L²` functions whose Dunkl
transform is integrable, and proves the symmetric Parseval identity on `L²(μ_k)`.

## Main declarations

* `PaperLib.MeasureTheory.dunklTransform1D_eq_integral`,
  `PaperLib.MeasureTheory.dunklTransform1D_symm_eq_integral`:
  almost-everywhere agreement of `dunklTransform1D k hk f` and `(dunklTransform1D k hk).symm g` with
  `dunklIntegral1D k f` and its inverse kernel integral on `L¹(μ_k) ∩ L²(μ_k)`.
* `PaperLib.MeasureTheory.dunklIntegral1D_inv_of_integrable`: pointwise inversion formula
  `f x = ∫ ξ, dunklIntegral1D k f ξ * Complex.dunklKernel1D k (Complex.I * x) ξ ∂(dunklMeasure1D k)`
  for continuous `f ∈ L¹(μ_k) ∩ L²(μ_k)` with `dunklIntegral1D k f ∈ L¹(μ_k)`.
* `PaperLib.MeasureTheory.integral_dunklIntegral1D_mul`,
  `PaperLib.MeasureTheory.integral_dunklTransform1D_mul`:
  symmetric Fubini identity on `L¹(μ_k)` and symmetric Parseval identity
  `∫ ξ, dunklTransform1D k hk f ξ * g ξ ∂(dunklMeasure1D k) =
    ∫ x, f x * dunklTransform1D k hk g x ∂(dunklMeasure1D k)` on `L²(μ_k)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal NNReal Nat Real

namespace PaperLib.MeasureTheory

private lemma integrable_besselMeasure1DSub_of_Ioi_bound {α : ℝ}
    (g : Lp ℂ 2 (besselMeasure1DSub α)) {bound : ℝ → ℝ}
    (hbd : IntegrableOn bound (Set.Ioi 0) volume)
    (hle : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ hx : x ∈ Set.Ioi (0 : ℝ),
      x ^ α * ‖g ⟨x, hx⟩‖ ≤ bound x) :
    Integrable (g : PosHalfLine → ℂ) (besselMeasure1DSub α) := by
  set g₀ : PosHalfLine → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_m : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  let ext_g : ℝ → ℂ := fun x ↦ if hx : x ∈ Set.Ioi (0 : ℝ) then g₀ ⟨x, hx⟩ else 0
  have hm_ext : Measurable ext_g := hg₀_m.dite measurable_const measurableSet_Ioi
  have hae_g : ∀ᵐ x : ℝ ∂volume, ∀ hx : x ∈ Set.Ioi (0 : ℝ), g ⟨x, hx⟩ = g₀ ⟨x, hx⟩ :=
    ae_Ioi_of_ae_besselMeasure1DSub α (Lp.aestronglyMeasurable g).ae_eq_mk
  have hw_m : Measurable fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0 :=
    Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)) measurable_const
  have hint_b : Integrable ext_g (besselMeasure1D α) := by
    rw [besselMeasure1D_def, integrable_withDensity_iff_integrable_smul' hw_m
      (ae_of_all _ fun x ↦ by split_ifs <;> simp [ENNReal.ofReal_lt_top])]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ ?_) measurableSet_Iic
      have hx0 : ¬ (0 < x) := not_lt.mpr (mem_Iic.mp hx)
      dsimp only [ext_g]
      split_ifs with h
      · exact absurd h (by simpa using hx0)
      · simp
    · refine hbd.mono' ?_ ?_
      · exact ((measurable_id.pow_const α).smul hm_ext).aestronglyMeasurable.restrict.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              have hx0 : 0 < x := mem_Ioi.mp hx
              simp [hx0, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0.le _)])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hle,
          ae_restrict_of_ae (μ := volume) (s := Set.Ioi 0) hae_g] with x hx hxle hxg
        have hx0 : 0 < x := mem_Ioi.mp hx
        dsimp only [ext_g]
        rw [ite_eq_left hx0, dite_eq_left hx, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0.le _),
          ← hxg hx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
        exact hxle hx
  rw [← map_coe_besselMeasure1DSub α] at hint_b
  refine ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff.mp
    hint_b).congr ?_
  filter_upwards [(Lp.aestronglyMeasurable g).ae_eq_mk] with y hy
  dsimp only [Function.comp_apply, ext_g]
  rw [dite_eq_left y.prop, hy]

private lemma integrableOn_Ioi_dunklWeight1D_norm {k : ℝ} (hk : -1 / 2 ≤ k)
    {f : ℝ → ℂ} (hf1 : Integrable f (dunklMeasure1D k)) :
    IntegrableOn (fun x : ℝ ↦ dunklWeight1D k x • (‖f x‖ + ‖f (-x)‖))
      (Set.Ioi 0) volume := by
  have hf_neg : Integrable (fun x ↦ f (-x)) (dunklMeasure1D k) :=
    (measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hf1
  have hint_wd : Integrable (fun x : ℝ ↦ ‖f x‖ + ‖f (-x)‖)
      ((dunklMeasure1D k).restrict (Set.Ioi 0)) := (hf1.norm.add hf_neg.norm).integrableOn
  rw [dunklMeasure1D_def, restrict_withDensity measurableSet_Ioi] at hint_wd
  have hint_wd' : IntegrableOn
      (fun x : ℝ ↦ (ENNReal.ofReal (dunklWeight1D k x)).toReal • (‖f x‖ + ‖f (-x)‖))
      (Set.Ioi 0) volume :=
    (integrable_withDensity_iff_integrable_smul'
      (measurable_dunklWeight1D k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_wd
  refine hint_wd'.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x)]

private lemma dunklKernel1D_hankel_recon {k x ξ : ℝ} (hk : -1 / 2 < k) (hx : 0 < x)
    (hξ : ξ ≠ 0) :
    (2 ^ k * Real.Gamma (k + 1) * hankelKernel1D (2 * k + 1) (x * |ξ|) : ℝ) * (1 : ℂ) =
        (Complex.dunklKernel1D k (-Complex.I * ξ) x +
          Complex.dunklKernel1D k (-Complex.I * ξ) (-x)) / 2 ∧
      -Complex.I * ((2 ^ k * Real.Gamma (k + 1) * (x * ξ) *
          hankelKernel1D (2 * k + 3) (x * |ξ|) : ℝ) : ℂ) =
        (Complex.dunklKernel1D k (-Complex.I * ξ) x -
          Complex.dunklKernel1D k (-Complex.I * ξ) (-x)) / 2 := by
  have habs : 0 < |ξ| := abs_pos.mpr hξ
  have he := Complex.dunklKernel1D_evenPart_eq_hankelKernel1D hk hx.le habs.le
  have ho := Complex.dunklKernel1D_oddPart_eq_hankelKernel1D hk hx.le habs.le
  rcases le_total 0 ξ with hnn | hnp
  · rw [abs_of_nonneg hnn] at he ho ⊢
    exact ⟨by simpa using he.symm, ho.symm⟩
  · rw [abs_of_nonpos hnp, mul_neg] at he ho ⊢
    have hneg1 : (-Complex.I * ((-ξ : ℝ) : ℂ)) = -(-Complex.I * (ξ : ℂ)) := by push_cast; ring
    rw [hneg1, Complex.dunklKernel1D_neg, Complex.dunklKernel1D_neg] at he ho
    push_cast at he ho ⊢
    rw [neg_neg] at he ho
    refine ⟨?_, ?_⟩
    · linear_combination -he
    · linear_combination ho

private lemma dunkl_integrand_identity {s x ξ c2kΓ x2k1 J0 J1 a b : ℂ}
    (hs : s ≠ 0) (hc : c2kΓ ≠ 0) :
    s⁻¹ * (s * ((a + b) / 2) * J0 * x2k1) +
      s⁻¹ * ξ * (-Complex.I * (s * ((a - b) / (2 * x)) * J1 * (x2k1 * x ^ 2))) =
    (x2k1 / (2 * c2kΓ)) *
      (a * (c2kΓ * J0 + -Complex.I * (c2kΓ * (x * ξ) * J1)) +
       b * (c2kΓ * J0 - -Complex.I * (c2kΓ * (x * ξ) * J1))) := by
  field_simp [hs, hc]; ring

private lemma dunklTransform1D_eq_integral_of_boundedSupport {k : ℝ} (hk : -1 / 2 < k)
    (f : Lp ℂ 2 (dunklMeasure1D k)) (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure1D k))
    {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(dunklMeasure1D k), R < |x| → f x = 0) :
    ⇑(dunklTransform1D k hk.le f) =ᵐ[dunklMeasure1D k] dunklIntegral1D k f := by
  have hne : k ≠ -1 / 2 := ne_of_gt hk
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hck : 0 < (2 ^ k * Real.Gamma (k + 1))⁻¹ := by positivity
  set s : ℝ := Real.sqrt (2 ^ k * Real.Gamma (k + 1))⁻¹
  have hs_eq : dunklScale k = (s : ℂ) := dunklScale_def k
  set g₀ := (dunklParityEquiv k hk f).fst
  set g₁ := (dunklParityEquiv k hk f).snd
  set f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfae : (f : ℝ → ℂ) =ᵐ[volume] f₀ :=
    (ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.aestronglyMeasurable f).ae_eq_mk
  have hfae_neg : (fun x ↦ f (-x)) =ᵐ[volume] fun x ↦ f₀ (-x) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hfae
  have hIoi_int := integrableOn_Ioi_dunklWeight1D_norm hk.le hf1
  have hg₀_Ioi := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 1) (coeFn_dunklParityEquiv_fst hk f)
  have hg₁_Ioi := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 3) (coeFn_dunklParityEquiv_snd hk f)
  have hsupp_vol := (ae_dunklMeasure1D_iff_ae_volume hk.le).mp hsupp
  have hsupp_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hsupp_vol
  have hg₀_int : Integrable (g₀ : PosHalfLine → ℂ) (besselMeasure1DSub (2 * k + 1)) := by
    refine integrable_besselMeasure1DSub_of_Ioi_bound g₀
      (hIoi_int.const_mul (s * (2 ^ k * Real.Gamma (k + 1)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hg₀_Ioi]
      with x _ hx1 hx_mem
    have hx0 : 0 < x := mem_Ioi.mp hx_mem
    rw [hx1 hx0, dunklEvenPart_apply, hs_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, RCLike.norm_ofNat,
      dunklWeight1D_of_pos hx0, smul_eq_mul]
    have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
    calc x ^ (2 * k + 1) * (s * (‖f x + f (-x)‖ / 2))
        ≤ x ^ (2 * k + 1) * (s * ((‖f x‖ + ‖f (-x)‖) / 2)) := by gcongr; exact norm_add_le _ _
      _ = _ := by field_simp [h2k, hΓ.ne']
  have hg₁_int : Integrable (g₁ : PosHalfLine → ℂ) (besselMeasure1DSub (2 * k + 3)) := by
    refine integrable_besselMeasure1DSub_of_Ioi_bound g₁
      (hIoi_int.const_mul (R * s * (2 ^ k * Real.Gamma (k + 1)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hg₁_Ioi,
      ae_restrict_of_ae hsupp_vol, ae_restrict_of_ae hsupp_neg] with x _ hx1 hsx hsnx hx_mem
    have hx0 : 0 < x := mem_Ioi.mp hx_mem
    rw [hx1 hx0, dunklOddPart_apply, hs_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_mul, RCLike.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hx0.le, smul_eq_mul]
    by_cases hxR : R < x
    · rw [hsx (by rwa [abs_of_pos hx0]), hsnx (by rwa [abs_neg, abs_of_pos hx0])]
      have hw_nn := dunklWeight1D_nonneg hk.le x
      simp only [sub_zero, norm_zero, zero_div, mul_zero, add_zero]; positivity
    · push Not at hxR
      have hx3 : x ^ (2 * k + 3) = x ^ (2 * k + 1) * x * x := by
        rw [show 2 * k + 3 = (2 * k + 1) + (1 : ℝ) + (1 : ℝ) by ring,
          Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
      rw [dunklWeight1D_of_pos hx0, hx3]
      have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
      calc x ^ (2 * k + 1) * x * x * (s * (‖f x - f (-x)‖ / (2 * x)))
          = x * (x ^ (2 * k + 1) * s * (‖f x - f (-x)‖ / 2)) := by field_simp [hx0.ne']
        _ ≤ R * (x ^ (2 * k + 1) * s * ((‖f x‖ + ‖f (-x)‖) / 2)) := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by field_simp [h2k, hΓ.ne']
  have hg₀_supp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub (2 * k + 1)), R < x.val → g₀ x = 0 := by
    filter_upwards [coeFn_dunklParityEquiv_fst hk f,
      (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae hsupp_vol,
      (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae hsupp_neg]
      with x hx1 hx2 hx3 hxR
    have hx0 : 0 < x.val := mem_Ioi.mp x.prop
    rw [hx1, dunklEvenPart_apply, hx2 (by rwa [abs_of_pos hx0]),
      hx3 (by rwa [abs_neg, abs_of_pos hx0])]
    simp
  have hg₁_supp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub (2 * k + 3)), R < x.val → g₁ x = 0 := by
    filter_upwards [coeFn_dunklParityEquiv_snd hk f,
      (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae hsupp_vol,
      (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae hsupp_neg]
      with x hx1 hx2 hx3 hxR
    have hx0 : 0 < x.val := mem_Ioi.mp x.prop
    rw [hx1, dunklOddPart_apply, hx2 (by rwa [abs_of_pos hx0]),
      hx3 (by rwa [abs_neg, abs_of_pos hx0])]
    simp
  set h₀ := hankelTransform1D (2 * k + 1) (by linarith) g₀
  set h₁ := hankelTransform1D (2 * k + 3) (by linarith) g₁
  have hh₀_Ioi := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 1)
    (hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport (by linarith) g₀ hg₀_int hg₀_supp)
  have hh₁_Ioi := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 3)
    (hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport (by linarith) g₁ hg₁_int hg₁_supp)
  have hh₀_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hh₀_Ioi
  have hh₁_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hh₁_Ioi
  have hsymm_ae : ⇑(dunklTransform1D k hk.le f) =ᵐ[dunklMeasure1D k]
      dunklParityRecon k h₀ ((-Complex.I) • h₁) := by
    have h1 := coeFn_dunklParityEquiv_symm hk (WithLp.toLp 2 (h₀, (-Complex.I) • h₁))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1
    rw [dunklTransform1D_of_gt hk f]
    exact h1.trans (dunklParityRecon_ae_eq hk (ae_eq_refl _) (Lp.coeFn_smul (-Complex.I) h₁))
  have hrecon_ae : dunklParityRecon k h₀ ((-Complex.I) • h₁) =ᵐ[dunklMeasure1D k]
      dunklIntegral1D k f := by
    simp only [Filter.EventuallyEq, ae_dunklMeasure1D_iff_ae_volume hk.le]
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton, hh₀_Ioi, hh₁_Ioi, hh₀_neg, hh₁_neg]
      with ξ hξ_ne hξ_h0 hξ_h1 hξ_h0_neg hξ_h1_neg
    have habs_pos : 0 < |ξ| := abs_pos.mpr hξ_ne
    have hpos_eval : ∀ {α : ℝ} (h : PosHalfLine → ℂ) (F : ℝ → ℂ),
        (∀ hx : 0 < ξ, h ⟨ξ, hx⟩ = F ξ) → (∀ hx : 0 < -ξ, h ⟨-ξ, hx⟩ = F (-ξ)) →
        h ⟨|ξ|, habs_pos⟩ = F |ξ| := by
      intro α h F hp hn
      rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
      · have hsub : (⟨|ξ|, habs_pos⟩ : PosHalfLine) = ⟨-ξ, neg_pos.mpr hlt⟩ :=
          Subtype.ext (abs_of_neg hlt)
        rw [hsub, hn (neg_pos.mpr hlt), abs_of_neg hlt]
      · have hsub : (⟨|ξ|, habs_pos⟩ : PosHalfLine) = ⟨ξ, hgt⟩ :=
          Subtype.ext (abs_of_pos hgt)
        rw [hsub, hp hgt, abs_of_pos hgt]
    have hrecon_val : dunklParityRecon k h₀ ((-Complex.I) • h₁) ξ =
        (s : ℂ)⁻¹ * (h₀ ⟨|ξ|, habs_pos⟩ + (ξ : ℂ) * (-Complex.I * h₁ ⟨|ξ|, habs_pos⟩)) := by
      rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
      · rw [dunklParityRecon_of_neg _ _ hlt, hs_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (⟨|ξ|, habs_pos⟩ : PosHalfLine) = ⟨-ξ, neg_pos.mpr hlt⟩ from
          Subtype.ext (abs_of_neg hlt)]
      · rw [dunklParityRecon_of_pos _ _ hgt, hs_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (⟨|ξ|, habs_pos⟩ : PosHalfLine) = ⟨ξ, hgt⟩ from Subtype.ext (abs_of_pos hgt)]
    rw [hrecon_val, hpos_eval (α := 2 * k + 1) h₀ _ hξ_h0 hξ_h0_neg,
      hpos_eval (α := 2 * k + 3) h₁ _ hξ_h1 hξ_h1_neg, hankelIntegral1D_def, hankelIntegral1D_def]
    have hcongr0 : ∫ x in Set.Ioi (0 : ℝ),
        (if hx : 0 < x then g₀ ⟨x, hx⟩ else 0) *
          (hankelKernel1D (2 * k + 1) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 1) : ℝ) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((s : ℂ) * ((f₀ x + f₀ (-x)) / 2)) *
            (hankelKernel1D (2 * k + 1) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 1) : ℝ) : ℂ) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hg₀_Ioi, hfae, hfae_neg] with x hx1 hf1x hf1nx hx_mem
      have hx0 : 0 < x := mem_Ioi.mp hx_mem
      simp only [dite_eq_left hx0]
      rw [hx1 hx0, dunklEvenPart_apply, hs_eq, hf1x, hf1nx]
    have hcongr1 : ∫ x in Set.Ioi (0 : ℝ),
        (if hx : 0 < x then g₁ ⟨x, hx⟩ else 0) *
          (hankelKernel1D (2 * k + 3) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 3) : ℝ) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((s : ℂ) * ((f₀ x - f₀ (-x)) / (2 * (x : ℂ)))) *
            (hankelKernel1D (2 * k + 3) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 3) : ℝ) : ℂ) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hg₁_Ioi, hfae, hfae_neg] with x hx1 hf1x hf1nx hx_mem
      have hx0 : 0 < x := mem_Ioi.mp hx_mem
      simp only [dite_eq_left hx0]
      rw [hx1 hx0, dunklOddPart_apply, hs_eq, hf1x, hf1nx]
    rw [hcongr0, hcongr1]
    set C0 : ℝ := (2 ^ ((2 * k + 1 - 1) / 2) * Real.Gamma ((2 * k + 1 + 1) / 2))⁻¹
    set C1 : ℝ := (2 ^ ((2 * k + 3 - 1) / 2) * Real.Gamma ((2 * k + 3 + 1) / 2))⁻¹
    have hint0 : IntegrableOn (fun x : ℝ ↦
        (s : ℂ)⁻¹ * (((s : ℂ) * ((f₀ x + f₀ (-x)) / 2)) *
          (hankelKernel1D (2 * k + 1) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 1) : ℝ) : ℂ)))
        (Set.Ioi 0) volume := by
      refine (hIoi_int.const_mul (‖(s : ℂ)⁻¹‖ * s * C0 * (2 ^ k * Real.Gamma (k + 1)))).mono'
        ((measurable_const.mul (((measurable_const.mul ((hf₀_m.add
          (hf₀_m.comp measurable_neg)).div_const 2)).mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_hankelKernel1D (2 * k + 1)).comp (measurable_id.mul_const |ξ|)))).mul
          (Complex.continuous_ofReal.measurable.comp
          (measurable_id.pow_const (2 * k + 1))))).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hfae,
        ae_restrict_of_ae (μ := volume) (s := Set.Ioi 0) hfae_neg] with x hx hf1x hf1nx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hker := abs_hankelKernel1D_le_const (by linarith : 0 ≤ 2 * k + 1)
        (mul_nonneg hx0.le habs_pos.le)
      rw [← hf1x, ← hf1nx, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, RCLike.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), dunklWeight1D_of_pos hx0, smul_eq_mul]
      have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
      calc ‖(s : ℂ)⁻¹‖ * (s * (‖f x + f (-x)‖ / 2) *
            |hankelKernel1D (2 * k + 1) (x * |ξ|)| * x ^ (2 * k + 1))
          ≤ ‖(s : ℂ)⁻¹‖ * (s * ((‖f x‖ + ‖f (-x)‖) / 2) * C0 * x ^ (2 * k + 1)) := by
            gcongr; exact norm_add_le _ _
        _ = _ := by field_simp [h2k, hΓ.ne']
    have hint1 : IntegrableOn (fun x : ℝ ↦
        (s : ℂ)⁻¹ * (ξ : ℂ) * (-Complex.I *
          (((s : ℂ) * ((f₀ x - f₀ (-x)) / (2 * (x : ℂ)))) *
            (hankelKernel1D (2 * k + 3) (x * |ξ|) : ℂ) * ((x ^ (2 * k + 3) : ℝ) : ℂ))))
        (Set.Ioi 0) volume := by
      refine (hIoi_int.const_mul
        (‖(s : ℂ)⁻¹‖ * |ξ| * s * R * C1 * (2 ^ k * Real.Gamma (k + 1)))).mono'
        (((measurable_const.mul measurable_const).mul (measurable_const.mul
          (((measurable_const.mul ((hf₀_m.sub (hf₀_m.comp measurable_neg)).div
          (measurable_const.mul Complex.continuous_ofReal.measurable))).mul
          (Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D (2 * k + 3)).comp
          (measurable_id.mul_const |ξ|)))).mul (Complex.continuous_ofReal.measurable.comp
          (measurable_id.pow_const (2 * k + 3)))))).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hsupp_vol,
        ae_restrict_of_ae hsupp_neg, ae_restrict_of_ae hfae,
        ae_restrict_of_ae (μ := volume) (s := Set.Ioi 0) hfae_neg]
        with x hx hsx hsnx hf1x hf1nx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hker := abs_hankelKernel1D_le_const (by linarith : 0 ≤ 2 * k + 3)
        (mul_nonneg hx0.le habs_pos.le)
      rw [← hf1x, ← hf1nx, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_mul, RCLike.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      by_cases hxR : R < x
      · rw [hsx (by rwa [abs_of_pos hx0]), hsnx (by rwa [abs_neg, abs_of_pos hx0])]
        simp
      · push Not at hxR
        have hx3 : x ^ (2 * k + 3) = x ^ (2 * k + 1) * x * x := by
          rw [show 2 * k + 3 = (2 * k + 1) + (1 : ℝ) + (1 : ℝ) by ring,
            Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        rw [dunklWeight1D_of_pos hx0, hx3, smul_eq_mul]
        have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
        have hC1_nn : 0 ≤ C1 :=
          inv_nonneg.mpr (mul_nonneg (by positivity) (Real.Gamma_nonneg_of_nonneg (by linarith)))
        calc ‖(s : ℂ)⁻¹‖ * |ξ| * (s * (‖f x - f (-x)‖ / (2 * x)) *
              |hankelKernel1D (2 * k + 3) (x * |ξ|)| * (x ^ (2 * k + 1) * x * x))
            = ‖(s : ℂ)⁻¹‖ * |ξ| * s * x * |hankelKernel1D (2 * k + 3) (x * |ξ|)| *
                x ^ (2 * k + 1) * (‖f x - f (-x)‖ / 2) := by field_simp [hx0.ne']
          _ ≤ ‖(s : ℂ)⁻¹‖ * |ξ| * s * R * C1 * x ^ (2 * k + 1) *
                ((‖f x‖ + ‖f (-x)‖) / 2) := by
              gcongr
              · exact norm_sub_le _ _
          _ = _ := by field_simp [h2k, hΓ.ne']
    have hf₀1 : Integrable f₀ (dunklMeasure1D k) :=
      hf1.congr ((ae_dunklMeasure1D_iff_ae_volume hk.le).mpr hfae)
    have hprod_int : Integrable (fun x : ℝ ↦
        f₀ x * Complex.dunklKernel1D k (-Complex.I * ξ) x) (dunklMeasure1D k) := by
      refine hf₀1.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (hf₀_m.aestronglyMeasurable.mul
          ((Complex.continuous_dunklKernel1D_right k (-Complex.I * ξ)).comp
            Complex.continuous_ofReal).aestronglyMeasurable)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk.le ξ x)
    have hDf : dunklIntegral1D k f ξ = dunklIntegral1D k f₀ ξ :=
      integral_congr_ae (((ae_dunklMeasure1D_iff_ae_volume hk.le).mpr hfae).mono
        fun x hx ↦ by dsimp only; rw [hx])
    rw [mul_add, ← mul_assoc ((s : ℂ)⁻¹), ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add hint0 hint1,
      hDf, dunklIntegral1D_def, integral_dunklMeasure1D_eq_setIntegral_Ioi hk.le hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    obtain ⟨hker_e, hker_o⟩ := dunklKernel1D_hankel_recon hk hx0 hξ_ne
    have hx3 : x ^ (2 * k + 3) = x ^ (2 * k + 1) * x ^ 2 := by
      rw [show 2 * k + 3 = (2 * k + 1) + (2 : ℝ) by ring, Real.rpow_add hx0, Real.rpow_two]
    have hw_eq : ((dunklWeight1D k x : ℝ) : ℂ) =
        ((x ^ (2 * k + 1) : ℝ) : ℂ) / (2 * ((2 ^ k * Real.Gamma (k + 1) : ℝ) : ℂ)) := by
      rw [dunklWeight1D_of_pos hx0]; push_cast; rfl
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hck).ne'
    have hc2kΓ : ((2 ^ k * Real.Gamma (k + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (Real.rpow_pos_of_pos two_pos k) hΓ).ne'
    have hEx : Complex.dunklKernel1D k (-Complex.I * ξ) x =
        ((2 ^ k * Real.Gamma (k + 1) * hankelKernel1D (2 * k + 1) (x * |ξ|) : ℝ) : ℂ) +
        -Complex.I * ((2 ^ k * Real.Gamma (k + 1) * (x * ξ) *
          hankelKernel1D (2 * k + 3) (x * |ξ|) : ℝ) : ℂ) := by
      linear_combination -hker_e - hker_o
    have hEnx : Complex.dunklKernel1D k (-Complex.I * ξ) (-x) =
        ((2 ^ k * Real.Gamma (k + 1) * hankelKernel1D (2 * k + 1) (x * |ξ|) : ℝ) : ℂ) -
        -Complex.I * ((2 ^ k * Real.Gamma (k + 1) * (x * ξ) *
          hankelKernel1D (2 * k + 3) (x * |ξ|) : ℝ) : ℂ) := by
      linear_combination -hker_e + hker_o
    rw [Complex.real_smul, hw_eq, hx3]
    simp_rw [Complex.ofReal_neg]
    rw [hEx, hEnx]
    push_cast at hc2kΓ ⊢
    exact dunkl_integrand_identity hsc hc2kΓ
  exact hsymm_ae.trans hrecon_ae

private noncomputable def indicatorIccLp (μ : Measure ℝ) (n : ℕ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).toLp
    ((Set.Icc (-n : ℝ) n).indicator f)

private lemma coeFn_indicatorIccLp (μ : Measure ℝ) (n : ℕ) (f : Lp ℂ 2 μ) :
    ⇑(indicatorIccLp μ n f) =ᵐ[μ] (Set.Icc (-n : ℝ) n).indicator f :=
  ((Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp

private lemma tendsto_indicatorIccLp {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ ↦ indicatorIccLp μ n f) atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  set f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfae : (f : ℝ → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  set fn_fun : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-n : ℝ) n).indicator f₀
  have heLp_eq (n : ℕ) :
      eLpNorm (⇑(indicatorIccLp μ n f) - ⇑f) 2 μ =
        (∫⁻ x, ‖fn_fun n x - f₀ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    have hae : ⇑(indicatorIccLp μ n f) - ⇑f =ᵐ[μ] fun x ↦ fn_fun n x - f₀ x := by
      filter_upwards [coeFn_indicatorIccLp μ n f, hfae] with x hx1 hx2
      dsimp only [Pi.sub_apply, fn_fun]
      rw [hx1, Set.indicator_apply, Set.indicator_apply, hx2]
    rw [eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := fun x ↦ fn_fun n x - f₀ x)
        (by norm_num) ENNReal.ofNat_ne_top
        ((hf₀_m.indicator measurableSet_Icc).sub hf₀_m).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat]
  simp_rw [heLp_eq]
  have hlint : Tendsto (fun n : ℕ ↦ ∫⁻ x, ‖fn_fun n x - f₀ x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖f₀ x‖ₑ ^ (2 : ℝ))
      (fun n ↦ ((hf₀_m.indicator measurableSet_Icc).sub hf₀_m).eNorm.pow_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_ (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ Set.Icc (-n : ℝ) n <;> simp [fn_fun, hx]
    · have hf₀_mem : MemLp f₀ 2 μ := (Lp.memLp f).ae_eq hfae
      simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num)
        ENNReal.ofNat_ne_top hf₀_mem.eLpNorm_lt_top).ne
    · obtain ⟨N, hN⟩ := exists_nat_ge |x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      simp [fn_fun, abs_le.mp (hN.trans (Nat.cast_le.mpr hn))]
  simpa using hlint.ennrpow_const (1 / (2 : ℝ))

/-- **Integral representation on `L¹(μ_k) ∩ L²(μ_k)`**: for every `-1 / 2 ≤ k` and
`f : Lp ℂ 2 (dunklMeasure1D k)` with `Integrable (f : ℝ → ℂ) (dunklMeasure1D k)`,
`dunklTransform1D k hk f` agrees `dunklMeasure1D k`-almost everywhere with `dunklIntegral1D k f`. -/
theorem dunklTransform1D_eq_integral {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : Lp ℂ 2 (dunklMeasure1D k))
    (hf1 : Integrable (f : ℝ → ℂ) (dunklMeasure1D k)) :
    ⇑(dunklTransform1D k hk f) =ᵐ[dunklMeasure1D k] dunklIntegral1D k f := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · rw [dunklTransform1D_neg_one_half hk]
    set c : ℝ := (Real.sqrt (2 * π))⁻¹
    have hc_pos : 0 < c := by positivity
    have hsmul_vol : Integrable (f : ℝ → ℂ) volume := by
      refine (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc_pos).ne'
        ENNReal.ofReal_ne_top).mp ?_
      rwa [← dunklMeasure1D_neg_one_half]
    have hg_int : Integrable (fun x : ℝ ↦ ((Real.sqrt c : ℝ) : ℂ) * f x) volume :=
      hsmul_vol.const_mul _
    have hg_mem : MemLp (fun x : ℝ ↦ ((Real.sqrt c : ℝ) : ℂ) * f x) 2 volume :=
      (Lp.memLp (dunklNegOneHalfEquiv f)).ae_eq (coeFn_dunklNegOneHalfEquiv f)
    have heq_toLp : dunklNegOneHalfEquiv f =
        hg_mem.toLp (fun x : ℝ ↦ ((Real.sqrt c : ℝ) : ℂ) * f x) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_dunklNegOneHalfEquiv f, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hfour : ⇑(angularFourierLIE (E := ℝ) (dunklNegOneHalfEquiv f)) =ᵐ[volume]
        bochnerFourier (fun x : ℝ ↦ ((Real.sqrt c : ℝ) : ℂ) * f x) := by
      rw [angularFourierLIE_eq_bochnerPlancherelEquiv, heq_toLp]
      exact hg_int.coeFn_bochnerPlancherelEquiv_toLp hg_mem
    have hsymm : ⇑(dunklNegOneHalfEquiv.symm
        (angularFourierLIE (E := ℝ) (dunklNegOneHalfEquiv f))) =ᵐ[volume]
        dunklIntegral1D (-1 / 2) f := by
      filter_upwards [coeFn_dunklNegOneHalfEquiv_symm
        (angularFourierLIE (E := ℝ) (dunklNegOneHalfEquiv f)), hfour] with ξ h1 h2
      rw [h1, h2, bochnerFourier_def, dunklIntegral1D_def]
      have hint_eq : ∫ x : ℝ, f x * Complex.dunklKernel1D (-1 / 2) (-Complex.I * ξ) x
            ∂(dunklMeasure1D (-1 / 2)) =
          c • ∫ x : ℝ, f x * Complex.dunklKernel1D (-1 / 2) (-Complex.I * ξ) x ∂volume := by
        have hc_eq : c = (ENNReal.ofReal c).toReal := (ENNReal.toReal_ofReal hc_pos.le).symm
        conv_rhs => rw [hc_eq, ← integral_smul_measure]
        congr 1; exact dunklMeasure1D_neg_one_half
      have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      have hinn : ∀ a b : ℝ, inner ℝ a b = a * b := fun _ _ ↦ by
        simp [RCLike.inner_apply, mul_comm]
      rw [hint_eq]
      simp only [Complex.real_smul, hfin, Nat.cast_one, hinn, smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Complex.dunklKernel1D_neg_one_half]
      have hsc_ne : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hc_pos).ne'
      have h2pi : ((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) = c := by
        dsimp [c]
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π), ← Real.sqrt_eq_rpow]
      rw [h2pi]
      change (((Real.sqrt c : ℝ)⁻¹ : ℝ) : ℂ) * ((c : ℂ) *
        (Complex.exp (-((x * ξ : ℝ) : ℂ) * Complex.I) * (((Real.sqrt c : ℝ) : ℂ) * f x))) =
        (c : ℂ) * (f x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)))
      rw [Complex.ofReal_inv]
      have hexp : Complex.exp (-((x * ξ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; field_simp [hsc_ne]
    exact (ae_dunklMeasure1D_iff_ae_volume hk).mpr hsymm
  · set fn_fun : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-n : ℝ) n).indicator f
    set fn : ℕ → Lp ℂ 2 (dunklMeasure1D k) := fun n ↦ indicatorIccLp (dunklMeasure1D k) n f
    have hfn_mem (n : ℕ) : MemLp (fn_fun n) 2 (dunklMeasure1D k) :=
      (Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet
    have hfn_coe (n : ℕ) : ⇑(fn n) =ᵐ[dunklMeasure1D k] fn_fun n :=
      coeFn_indicatorIccLp (dunklMeasure1D k) n f
    have hfn_int (n : ℕ) : Integrable (fn n : ℝ → ℂ) (dunklMeasure1D k) :=
      (hf1.indicator measurableSet_Icc).congr (hfn_coe n).symm
    have hfn_supp (n : ℕ) : ∀ᵐ x ∂(dunklMeasure1D k), (n : ℝ) < |x| → (fn n) x = 0 := by
      filter_upwards [hfn_coe n] with x hx hnx
      rw [hx]
      exact Set.indicator_of_notMem (fun h ↦ not_le.mpr hnx (abs_le.mpr h)) _
    have hfn_eq (n : ℕ) : ⇑(dunklTransform1D k hk_lt.le (fn n)) =ᵐ[dunklMeasure1D k]
        dunklIntegral1D k (fn_fun n) :=
      (dunklTransform1D_eq_integral_of_boundedSupport hk_lt (fn n) (hfn_int n)
        (Nat.cast_nonneg n) (hfn_supp n)).trans (ae_of_all _ fun ξ ↦
          integral_congr_ae ((hfn_coe n).mono fun x hx ↦ by dsimp only; rw [hx]))
    have hpt_lim (x : ℝ) : Tendsto (fun n : ℕ ↦ fn_fun n x) atTop (𝓝 (f x)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      simp [fn_fun, abs_le.mp (hN.trans (Nat.cast_le.mpr hn))]
    have hLp_tendsto : Tendsto fn atTop (𝓝 f) := tendsto_indicatorIccLp f
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((dunklTransform1D k hk_lt.le).continuous.tendsto f |>.comp
        hLp_tendsto)).exists_seq_tendsto_ae
    have hint_tendsto (ξ : ℝ) : Tendsto (fun n : ℕ ↦ dunklIntegral1D k (fn_fun n) ξ) atTop
        (𝓝 (dunklIntegral1D k f ξ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖f x‖)
        (fun n ↦ (hfn_mem n).aestronglyMeasurable.mul
          ((Complex.continuous_dunklKernel1D_right k (-Complex.I * ξ)).comp
            Complex.continuous_ofReal).aestronglyMeasurable)
        hf1.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (hpt_lim x).mul_const _)
      rw [norm_mul]
      calc ‖fn_fun n x‖ * ‖Complex.dunklKernel1D k (-Complex.I * ξ) x‖
          ≤ ‖f x‖ * 1 := mul_le_mul
              (by by_cases hx : x ∈ Set.Icc (-n : ℝ) n <;> simp [fn_fun, hx])
              (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk_lt.le ξ x)
              (norm_nonneg _) (norm_nonneg _)
        _ = ‖f x‖ := mul_one _
    filter_upwards [hψ_ae, ae_all_iff.mpr fun m ↦ hfn_eq (ψ m)] with ξ hξ_lp hξ_eq
    exact tendsto_nhds_unique (hξ_lp.congr fun m ↦ hξ_eq m)
      ((hint_tendsto ξ).comp hψ_mono.tendsto_atTop)

/-- **Inverse integral representation on `L¹(μ_k) ∩ L²(μ_k)`**: for every `-1 / 2 ≤ k` and
`g : Lp ℂ 2 (dunklMeasure1D k)` with `Integrable (g : ℝ → ℂ) (dunklMeasure1D k)`,
`(dunklTransform1D k hk).symm g` agrees `dunklMeasure1D k`-almost everywhere with
`x ↦ ∫ ξ, g ξ * Complex.dunklKernel1D k (Complex.I * x) ξ ∂(dunklMeasure1D k)`. -/
theorem dunklTransform1D_symm_eq_integral {k : ℝ} (hk : -1 / 2 ≤ k)
    (g : Lp ℂ 2 (dunklMeasure1D k))
    (hg1 : Integrable (g : ℝ → ℂ) (dunklMeasure1D k)) :
    ⇑((dunklTransform1D k hk).symm g) =ᵐ[dunklMeasure1D k]
      fun x ↦ ∫ ξ, g ξ * Complex.dunklKernel1D k (Complex.I * x) ξ ∂(dunklMeasure1D k) := by
  rw [dunklTransform1D_symm_eq_reflect hk g]
  have hqmp := (measurePreserving_neg_dunklMeasure1D k).quasiMeasurePreserving
  have h1 := coeFn_lpReflect (dunklMeasure1D k) (dunklTransform1D k hk g)
  have h2 := hqmp.ae_eq_comp (dunklTransform1D_eq_integral hk g hg1)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, dunklIntegral1D_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  push_cast
  ring_nf

/-- **Pointwise inversion for continuous `L¹ ∩ L²` functions**: for `-1 / 2 ≤ k`, if
`f : ℝ → ℂ` is continuous with `f ∈ L¹(μ_k) ∩ L²(μ_k)` and `dunklIntegral1D k f ∈ L¹(μ_k)`, then
`f x = ∫ ξ, dunklIntegral1D k f ξ * Complex.dunklKernel1D k (Complex.I * x) ξ ∂(dunklMeasure1D k)`
for every `x : ℝ`. -/
theorem dunklIntegral1D_inv_of_integrable {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hfc : Continuous f) (hf1 : Integrable f (dunklMeasure1D k))
    (hf2 : MemLp f 2 (dunklMeasure1D k))
    (hDf1 : Integrable (dunklIntegral1D k f) (dunklMeasure1D k)) (x : ℝ) :
    f x = ∫ ξ, dunklIntegral1D k f ξ * Complex.dunklKernel1D k (Complex.I * x) ξ
      ∂(dunklMeasure1D k) := by
  set F : Lp ℂ 2 (dunklMeasure1D k) := hf2.toLp f
  have hF1 : Integrable (F : ℝ → ℂ) (dunklMeasure1D k) := hf1.congr hf2.coeFn_toLp.symm
  have hDF_eq : dunklIntegral1D k F = dunklIntegral1D k f := by
    ext ξ
    rw [dunklIntegral1D_def, dunklIntegral1D_def]
    exact integral_congr_ae (hf2.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  set G : Lp ℂ 2 (dunklMeasure1D k) := dunklTransform1D k hk F
  have hG_ae : (G : ℝ → ℂ) =ᵐ[dunklMeasure1D k] dunklIntegral1D k f :=
    (dunklTransform1D_eq_integral hk F hF1).trans (ae_of_all _ fun ξ ↦ congrFun hDF_eq ξ)
  have hG1 : Integrable (G : ℝ → ℂ) (dunklMeasure1D k) := hDf1.congr hG_ae.symm
  have hinv := dunklTransform1D_symm_eq_integral hk G hG1
  have hsymm_F : (dunklTransform1D k hk).symm G = F :=
    (dunklTransform1D k hk).symm_apply_apply F
  rw [hsymm_F] at hinv
  let rhs : ℝ → ℂ := fun y ↦
    ∫ ξ, dunklIntegral1D k f ξ * Complex.dunklKernel1D k (Complex.I * y) ξ ∂(dunklMeasure1D k)
  have hrhs_eq : rhs = fun y ↦ dunklIntegral1D k (dunklIntegral1D k f) (-y) := by
    ext y
    dsimp only [rhs]
    rw [dunklIntegral1D_def]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    push_cast
    ring_nf
  have hrhs_cont : Continuous rhs := by
    rw [hrhs_eq]
    exact (continuous_dunklIntegral1D hk hDf1).comp continuous_neg
  have hae_eq : f =ᵐ[dunklMeasure1D k] rhs := by
    filter_upwards [hf2.coeFn_toLp, hinv] with y hy1 hy2
    rw [← hy1, hy2]
    exact integral_congr_ae (hG_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  let _ : (dunklMeasure1D k).IsOpenPosMeasure := isOpenPosMeasure_dunklMeasure1D hk
  exact congrFun ((Continuous.ae_eq_iff_eq (dunklMeasure1D k) hfc hrhs_cont).mp hae_eq) x

/-- **Symmetric Fubini identity for `dunklIntegral1D`**: for `-1 / 2 ≤ k` and
`f, g : ℝ → ℂ` integrable against `dunklMeasure1D k`,
`∫ ξ, dunklIntegral1D k f ξ * g ξ ∂(dunklMeasure1D k) =
  ∫ x, f x * dunklIntegral1D k g x ∂(dunklMeasure1D k)`. -/
theorem integral_dunklIntegral1D_mul {k : ℝ} (hk : -1 / 2 ≤ k) {f g : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure1D k)) (hg : Integrable g (dunklMeasure1D k)) :
    ∫ ξ, dunklIntegral1D k f ξ * g ξ ∂(dunklMeasure1D k) =
      ∫ x, f x * dunklIntegral1D k g x ∂(dunklMeasure1D k) := by
  let μ := dunklMeasure1D k
  let _ : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
  let G : ℝ × ℝ → ℂ :=
    fun p ↦ f p.1 * g p.2 * Complex.dunklKernel1D k (-Complex.I * p.2) p.1
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
      ((Complex.continuous_dunklKernel1D k).comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).prodMk
          (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
  have hG_int : Integrable G (μ.prod μ) := by
    refine (hf.norm.mul_prod hg.norm).mono' hG_meas (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk p.2 p.1)
  have hswap := (integral_integral_swap (f := Function.curry G)
    (by simpa [Function.curry] using hG_int)).symm
  dsimp only [G, Function.curry] at hswap
  calc ∫ ξ, dunklIntegral1D k f ξ * g ξ ∂μ
      = ∫ ξ, ∫ x, f x * g ξ * Complex.dunklKernel1D k (-Complex.I * ξ) x ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [dunklIntegral1D_def, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        ring
    _ = ∫ x, ∫ ξ, f x * g ξ * Complex.dunklKernel1D k (-Complex.I * ξ) x ∂μ ∂μ := hswap
    _ = ∫ x, f x * dunklIntegral1D k g x ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [dunklIntegral1D_def, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        have hker : Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) (x : ℂ) =
            Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (ξ : ℂ) := by
          rw [Complex.dunklKernel1D_scale, Complex.dunklKernel1D_comm]
        rw [hker]
        ring

private lemma integral_mul_eq_inner_star {μ : Measure ℝ} (u v : Lp ℂ 2 μ) :
    ∫ x, u x * v x ∂μ = ⟪star u, v⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((Lp.coeFn_star u).mono fun x hx ↦ ?_)
  dsimp only
  simp [hx, mul_comm]

private lemma integrable_indicatorIccLp {k : ℝ} (hk : -1 / 2 ≤ k) (n : ℕ)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    Integrable (indicatorIccLp (dunklMeasure1D k) n f : ℝ → ℂ) (dunklMeasure1D k) := by
  let μ := dunklMeasure1D k
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_dunklMeasure1D hk
  have h1 : Integrable (fun x : ℝ ↦ (Set.Icc (-n : ℝ) n).indicator (fun _ : ℝ ↦ (1 : ℝ)) x) μ :=
    (integrableOn_const (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have h2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
  refine (h1.add h2).mono' (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_indicatorIccLp μ n f] with x hx
  rw [hx]
  by_cases hxI : x ∈ Set.Icc (-n : ℝ) n
  · simp only [Set.indicator_of_mem hxI, Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - 1)]
  · simp only [Set.indicator_of_notMem hxI, norm_zero, Pi.add_apply, zero_add]
    positivity

private lemma tendsto_star_lp {μ : Measure ℝ} {ι : Type*} {l : Filter ι}
    {u : ι → Lp ℂ 2 μ} {u₀ : Lp ℂ 2 μ} (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i ↦ star (u i)) l (𝓝 (star u₀)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi
  rw [dist_eq_norm, Lp.norm_def] at hi ⊢
  have hae : ⇑(star (u i) - star u₀) =ᵐ[μ] star ⇑(u i - u₀) := by
    filter_upwards [Lp.coeFn_sub (star (u i)) (star u₀), Lp.coeFn_star (u i),
      Lp.coeFn_star u₀, Lp.coeFn_sub (u i) u₀] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.star_apply, Pi.star_apply, ← star_sub, Pi.star_apply,
      ← Pi.sub_apply, ← h4]
  rwa [eLpNorm_congr_ae hae, eLpNorm_star]

/-- **Symmetric Parseval identity**: for every `-1 / 2 ≤ k` and
`f, g : Lp ℂ 2 (dunklMeasure1D k)`,
`∫ ξ, dunklTransform1D k hk f ξ * g ξ ∂(dunklMeasure1D k) =
  ∫ x, f x * dunklTransform1D k hk g x ∂(dunklMeasure1D k)`. -/
theorem integral_dunklTransform1D_mul {k : ℝ} (hk : -1 / 2 ≤ k)
    (f g : Lp ℂ 2 (dunklMeasure1D k)) :
    ∫ ξ, dunklTransform1D k hk f ξ * g ξ ∂(dunklMeasure1D k) =
      ∫ x, f x * dunklTransform1D k hk g x ∂(dunklMeasure1D k) := by
  let μ := dunklMeasure1D k
  let T := dunklTransform1D k hk
  let fn : ℕ → Lp ℂ 2 μ := fun n ↦ indicatorIccLp μ n f
  let gn : ℕ → Lp ℂ 2 μ := fun m ↦ indicatorIccLp μ m g
  have hfn_int : ∀ n : ℕ, Integrable (fn n : ℝ → ℂ) μ := fun n ↦
    integrable_indicatorIccLp hk n f
  have hgn_int : ∀ m : ℕ, Integrable (gn m : ℝ → ℂ) μ := fun m ↦
    integrable_indicatorIccLp hk m g
  have hnm : ∀ n m : ℕ, ⟪star (T (fn n)), gn m⟫ = ⟪star (fn n), T (gn m)⟫ := by
    intro n m
    rw [← integral_mul_eq_inner_star, ← integral_mul_eq_inner_star]
    have h1 := dunklTransform1D_eq_integral hk (fn n) (hfn_int n)
    have h2 := dunklTransform1D_eq_integral hk (gn m) (hgn_int m)
    calc ∫ ξ, T (fn n) ξ * (gn m) ξ ∂μ
        = ∫ ξ, dunklIntegral1D k (fn n) ξ * (gn m) ξ ∂μ :=
          integral_congr_ae (h1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      _ = ∫ x, (fn n) x * dunklIntegral1D k (gn m) x ∂μ :=
          integral_dunklIntegral1D_mul hk (hfn_int n) (hgn_int m)
      _ = ∫ x, (fn n) x * T (gn m) x ∂μ :=
          integral_congr_ae (h2.mono fun x hx ↦ by dsimp only; rw [hx])
  have hfn_lim : Tendsto fn atTop (𝓝 f) := tendsto_indicatorIccLp f
  have hgn_lim : Tendsto gn atTop (𝓝 g) := tendsto_indicatorIccLp g
  have hn_fix : ∀ n : ℕ, ⟪star (T (fn n)), g⟫ = ⟪star (fn n), T g⟫ := fun n ↦
    tendsto_nhds_unique ((tendsto_const_nhds.inner hgn_lim).congr fun m ↦ hnm n m)
      (tendsto_const_nhds.inner ((T.continuous.tendsto g).comp hgn_lim))
  rw [integral_mul_eq_inner_star, integral_mul_eq_inner_star]
  exact tendsto_nhds_unique
    (((tendsto_star_lp ((T.continuous.tendsto f).comp hfn_lim)).inner
      tendsto_const_nhds).congr hn_fix)
    ((tendsto_star_lp hfn_lim).inner tendsto_const_nhds)

end PaperLib.MeasureTheory
