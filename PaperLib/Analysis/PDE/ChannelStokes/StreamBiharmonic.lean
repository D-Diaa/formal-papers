module

public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokesSystem

import PaperLib.Analysis.PDE.ChannelStokes.FourierStrip
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-in-Frequency Clamped Biharmonic `H³` Estimate

This module builds on `PaperLib.Analysis.PDE.ChannelStokes.ModeStokesSystem` to prove
`clamped_biharmonic_h3_apriori`: a uniform-in-frequency `ξ : ℝ` third-order `H³ ∩ H₀²`
a priori estimate for the 1D clamped biharmonic equation `φ'''' - 2ξ² φ'' + ξ⁴ φ = iξ F₂ + F₁'`
on `(-1, 1)`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE.ChannelStokes

/-! ### Private Sobolev, Conjugation, and Integral Helpers -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev μY : Measure ℝ := volume.restrict O1

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[μY] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma derivWithin_I1_eq_deriv_ae (u : ℝ → ℂ) :
    derivWithin u I1 =ᵐ[μY] deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    deriv (derivWithin u I1) =ᵐ[μY] deriv (deriv u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma deriv2Within_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    derivWithin (derivWithin u I1) I1 =ᵐ[μY] deriv (deriv u) :=
  (derivWithin_I1_eq_deriv_ae _).trans (deriv_derivWithin_I1_eq_deriv2_ae u)

private lemma deriv_deriv2Within_I1_eq_deriv3_ae (u : ℝ → ℂ) :
    deriv (derivWithin (derivWithin u I1) I1) =ᵐ[μY] deriv (deriv (deriv u)) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
      rw [derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self)

private lemma eqOn_I1_of_ae {f g : ℝ → ℂ} (hf : ContinuousOn f I1) (hg : ContinuousOn g I1)
    (hae : f =ᵐ[μY] g) : EqOn f g I1 := by
  have h := hae
  dsimp only [μY, O1] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) h hf hg

private lemma deriv_eq_ae_of_h1_ae {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v)
    (hae : u =ᵐ[μY] v) : deriv u =ᵐ[μY] deriv v := by
  have hOn := eqOn_I1_of_ae (TauCeti.isInH1Interval_iff.1 hu).1
    (TauCeti.isInH1Interval_iff.1 hv).1 hae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      hOn (Ioo_subset_Icc_self ht)

private lemma deriv3_l2_of_h3 {u : ℝ → ℂ} (hu : IsInH3ZeroInterval u) :
    TauCeti.IsInL2Interval (-1) 1 (deriv (deriv (deriv u))) :=
  (TauCeti.isInL2Interval_iff.2 hu.1.2.memLp_deriv).congr_ae
    (deriv_deriv2Within_I1_eq_deriv3_ae u)

private lemma deriv_ofReal_id (y : ℝ) : deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
  exact hd.deriv

private lemma deriv_affine_complex (c₀ c₁ : ℂ) (y : ℝ) :
    deriv (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ)) y = c₁ := by
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ)) (c₁ * 1) y := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id y).ofReal_comp.const_mul c₁).const_add c₀
  simpa only [mul_one] using hd.deriv

/-! ### Uniform-in-Frequency Clamped Biharmonic `H³` Estimate -/

section BiharmonicH3Estimate

private lemma clamped_biharmonic_h3_ne_zero {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ (ξ : ℝ) {F₁ F₂ h v₁ v₂ q : ℝ → ℂ},
      TauCeti.IsInL2Interval (-1) 1 F₁ → TauCeti.IsInL2Interval (-1) 1 F₂ →
      TauCeti.IsInH1ZeroInterval (-1) 1 h → ∫ y in (-1 : ℝ)..1, h y = 0 →
      IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q →
      ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv v₁) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₁ y‖ ^ 2 + ξ ^ 4 * ‖v₁ y‖ ^ 2 +
            ‖deriv (deriv v₂) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₂ y‖ ^ 2 + ξ ^ 4 * ‖v₂ y‖ ^ 2 +
            ξ ^ 2 * ‖q y‖ ^ 2 + ‖deriv q y‖ ^ 2) ≤
        C₀ * ∫ y in (-1 : ℝ)..1,
          (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2 + ‖deriv h y‖ ^ 2 + ξ ^ 2 * ‖h y‖ ^ 2))
    {ξ : ℝ} (hξ : ξ ≠ 0) {F₁ F₂ : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    {φ : H2ZeroComplex}
    (hsol : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        ∫ y in (-1 : ℝ)..1, (F₁ y * deriv v.1 y + Complex.I * (ξ : ℂ) * F₂ y * v.1 y)) :
    IsInH3ZeroInterval φ.1 ∧
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
        (1 + ξ ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
        (ξ ^ 4 + ξ ^ 6) * ‖φ.1 y‖ ^ 2) ≤
      (2 * C₀ + 100) * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
  let ℓ : HMinusOneComplex :=
    l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y) (hF₂.const_smul _) -
      derivL2ToHMinusOne F₁ hF₁
  have hℓ_eq : ∀ v : H2ZeroComplex, ℓ (h2ZeroToH1ZeroL v) =
      ∫ y in (-1 : ℝ)..1, (F₁ y * deriv v.1 y + Complex.I * (ξ : ℂ) * F₂ y * v.1 y) := by
    intro v
    change l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y) _ (h2ZeroToH1ZeroL v) -
      derivL2ToHMinusOne F₁ hF₁ (h2ZeroToH1ZeroL v) = _
    have i1 := intervalIntegrable_mul_of_isInL2 hF₁
      (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv)
    have i2 : IntervalIntegrable (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y * v.1 y) volume (-1) 1 := by
      simpa only [mul_assoc] using
        (intervalIntegrable_mul_of_isInL2 hF₂ v.2.isInH2Interval.1.isInL2Interval).const_mul
          (Complex.I * (ξ : ℂ))
    rw [l2ToHMinusOne_apply, derivL2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val, sub_neg_eq_add,
      ← intervalIntegral.integral_add i2 i1]
    exact intervalIntegral_congr_Ioo fun y _ ↦ by ring
  obtain ⟨ψ, ⟨hψ_h3, hψ_sol⟩, _⟩ := existsUnique_clamped_biharmonic ξ ℓ
  have hφ_eq_ψ : φ = ψ :=
    clamped_biharmonic_unique ξ ℓ (fun v ↦ (hsol v).trans (hℓ_eq v).symm) hψ_sol
  have hφ_h3 : IsInH3ZeroInterval φ.1 := hφ_eq_ψ ▸ hψ_h3
  refine ⟨hφ_h3, ?_⟩
  obtain ⟨v₁, v₂, q, hms, hsupp, _⟩ :=
    PaperLib.Analysis.PDE.ChannelStokes.existsUnique_modeStokesSol_ne_zero
      hξ hF₁ hF₂ (TauCeti.isInH1Interval_zero (-1) 1) (by simp)
  obtain ⟨hv₁, hv₁0, hv₁1, hv₂, hv₂0, hv₂1, hq, heq1, heq2, hdiv⟩ := hms
  have hξR : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  have hξC : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hξR
  let c : ℂ := -(Complex.I * (ξ : ℂ))⁻¹
  let w₀ : ℝ → ℂ := c • v₂
  have hw₀_h2 : IsInH2Interval w₀ := hv₂.const_smul c
  have hdw₀_ae : deriv w₀ =ᵐ[μY] v₁ := by
    have h1 := deriv_smul_ae_on_Ioo c hv₂.1
    filter_upwards [h1, hdiv] with y hy1 hy2
    change deriv (c • v₂) y = v₁ y
    rw [hy1, Pi.smul_apply, smul_eq_mul]
    have hy2' : deriv v₂ y = -(Complex.I * (ξ : ℂ)) * v₁ y := by
      dsimp only [Pi.zero_apply] at hy2; linear_combination hy2
    rw [hy2']; dsimp only [c]; field_simp [hξR, Complex.I_ne_zero]
  have hdw₀_I1 : EqOn (derivWithin w₀ I1) v₁ I1 :=
    eqOn_I1_of_ae (TauCeti.isInH1Interval_iff.1 hw₀_h2.2).1
      (TauCeti.isInH1Interval_iff.1 hv₁.1).1
      ((derivWithin_I1_eq_deriv_ae w₀).trans hdw₀_ae)
  have hw₀_h2z : IsInH2ZeroInterval w₀ :=
    ⟨hw₀_h2, by simp [w₀, hv₂0], by simp [w₀, hv₂1],
      (hdw₀_I1 ⟨le_rfl, neg_one_le_one⟩).trans hv₁0,
      (hdw₀_I1 ⟨neg_one_le_one, le_rfl⟩).trans hv₁1⟩
  let w : H2ZeroComplex := ⟨w₀, hw₀_h2z, fun y hy ↦ by simp [w₀, (hsupp y hy).2.1]⟩
  have hdw_ae : deriv w.1 =ᵐ[μY] v₁ := hdw₀_ae
  have hddw_ae : deriv (deriv w.1) =ᵐ[μY] deriv v₁ :=
    (deriv_derivWithin_I1_eq_deriv2_ae w.1).symm.trans
      (deriv_eq_ae_of_h1_ae hw₀_h2.isInH1Interval_derivWithin hv₁.1
        ((derivWithin_I1_eq_deriv_ae w.1).trans hdw_ae))
  have hddv2_ae : deriv (deriv v₂) =ᵐ[μY] fun y ↦ -(Complex.I * (ξ : ℂ)) * deriv v₁ y := by
    have h1 : derivWithin v₂ I1 =ᵐ[μY] (-(Complex.I * (ξ : ℂ))) • v₁ := by
      filter_upwards [derivWithin_I1_eq_deriv_ae v₂, hdiv] with y ha hb
      dsimp only [Pi.zero_apply] at hb
      rw [ha, Pi.smul_apply, smul_eq_mul]; linear_combination hb
    have h2 := deriv_eq_ae_of_h1_ae hv₂.isInH1Interval_derivWithin
      (hv₁.1.const_smul (-(Complex.I * (ξ : ℂ)))) h1
    filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae v₂, h2,
      deriv_smul_ae_on_Ioo (-(Complex.I * (ξ : ℂ))) hv₁.1] with y ha hb hc
    rw [← ha, hb, hc, Pi.smul_apply, smul_eq_mul]
  have hw_sol : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv w.1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * (w.1 y * v.1 y)) =
        ℓ (h2ZeroToH1ZeroL v) := by
    intro v
    rw [hℓ_eq]
    have hiv2 := TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv
    have hiv1 := v.2.isInH2Interval.1.isInL2Interval
    have hiw2 := w.2.isInH2Interval.isInL2Interval_deriv2
    have hiw1 := TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv
    have hiw0 := w.2.isInH2Interval.1.isInL2Interval
    have hivd2 := TauCeti.isInL2Interval_iff.2
      v.2.isInH2Interval.isInH1Interval_derivWithin.memLp_deriv
    have hL1 : ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv v.1) y =
        -∫ y in (-1 : ℝ)..1, deriv (deriv v₁) y * deriv v.1 y := by
      have hibp := integral_deriv2_mul_of_h1Zero hv₁ v.2.isInH1ZeroInterval_derivWithin
      have h1 : ∫ y in (-1 : ℝ)..1, deriv (deriv v₁) y * derivWithin v.1 I1 y =
          ∫ y in (-1 : ℝ)..1, deriv (deriv v₁) y * deriv v.1 y :=
        intervalIntegral_congr_ae_Ioo <| by
          filter_upwards [derivWithin_I1_eq_deriv_ae v.1] with y hy; rw [hy]
      have h2 : ∫ y in (-1 : ℝ)..1, deriv v₁ y * deriv (derivWithin v.1 I1) y =
          ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv v.1) y :=
        intervalIntegral_congr_ae_Ioo <| by
          filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae v.1, hddw_ae] with y ha hb
          rw [ha, hb]
      rw [h1, h2] at hibp
      linear_combination hibp
    have hL1' : ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv v.1) y =
        (∫ y in (-1 : ℝ)..1, F₁ y * deriv v.1 y) -
          (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv v.1 y) -
          ∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * q y * deriv v.1 y := by
      have hsub1 : ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * deriv (deriv v.1) y =
          ∫ y in (-1 : ℝ)..1,
            (F₁ y - (ξ : ℂ) ^ 2 * v₁ y - Complex.I * (ξ : ℂ) * q y) * deriv v.1 y := by
        rw [hL1, ← intervalIntegral.integral_neg]
        refine intervalIntegral_congr_ae_Ioo ?_
        filter_upwards [heq1] with y hy
        linear_combination (deriv v.1 y) * hy
      have h_eq2 : ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * v₁ y * deriv v.1 y =
          (ξ : ℂ) ^ 2 * ∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv v.1 y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral_congr_ae_Ioo ?_
        filter_upwards [hdw_ae] with y hy; rw [hy]; ring
      have iF := intervalIntegrable_mul_of_isInL2 hF₁ hiv2
      have iV : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 2 * v₁ y * deriv v.1 y) volume (-1) 1 := by
        simpa only [mul_assoc] using
          (intervalIntegrable_mul_of_isInL2 hv₁.1.isInL2Interval hiv2).const_mul ((ξ : ℂ) ^ 2)
      have iQ : IntervalIntegrable
          (fun y ↦ Complex.I * (ξ : ℂ) * q y * deriv v.1 y) volume (-1) 1 := by
        simpa only [mul_assoc] using
          (intervalIntegrable_mul_of_isInL2 hq.isInL2Interval hiv2).const_mul
            (Complex.I * (ξ : ℂ))
      have hsplit : (fun y ↦ (F₁ y - (ξ : ℂ) ^ 2 * v₁ y - Complex.I * (ξ : ℂ) * q y) *
            deriv v.1 y) =
          fun y ↦ F₁ y * deriv v.1 y - (ξ : ℂ) ^ 2 * v₁ y * deriv v.1 y -
            Complex.I * (ξ : ℂ) * q y * deriv v.1 y := funext fun _ ↦ by ring
      rw [hsub1, hsplit, intervalIntegral.integral_sub (iF.sub iV) iQ,
        intervalIntegral.integral_sub iF iV, h_eq2]
    have hq_ibp : ∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * q y * deriv v.1 y =
        -∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * deriv q y * v.1 y := by
      have hibp := integral_deriv_mul_of_h1Zero hq v.2.isInH1ZeroInterval
      have hl : ∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * deriv q y * v.1 y =
          (Complex.I * (ξ : ℂ)) * ∫ y in (-1 : ℝ)..1, deriv q y * v.1 y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_Ioo fun _ _ ↦ by ring
      have hr : ∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * q y * deriv v.1 y =
          (Complex.I * (ξ : ℂ)) * ∫ y in (-1 : ℝ)..1, q y * deriv v.1 y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_Ioo fun _ _ ↦ by ring
      rw [hl, hr, hibp]; ring
    have hw_ibp : ∫ y in (-1 : ℝ)..1, deriv (deriv w.1) y * v.1 y =
        -∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv v.1 y :=
      integral_deriv2_mul_of_h1Zero w.2.isInH2Interval v.2.isInH1ZeroInterval
    have hq_sub : ∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * deriv q y * v.1 y =
        (∫ y in (-1 : ℝ)..1, Complex.I * (ξ : ℂ) * F₂ y * v.1 y) -
          (ξ : ℂ) ^ 2 * (∫ y in (-1 : ℝ)..1, deriv w.1 y * deriv v.1 y) -
          (ξ : ℂ) ^ 4 * (∫ y in (-1 : ℝ)..1, w.1 y * v.1 y) := by
      have hI2 : (Complex.I * (ξ : ℂ)) ^ 2 = -((ξ : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      have h_ae : (fun y ↦ Complex.I * (ξ : ℂ) * deriv q y * v.1 y) =ᵐ[μY]
          fun y ↦ Complex.I * (ξ : ℂ) * F₂ y * v.1 y +
            (ξ : ℂ) ^ 2 * (deriv (deriv w.1) y * v.1 y) -
            (ξ : ℂ) ^ 4 * (w.1 y * v.1 y) := by
        filter_upwards [heq2, hddv2_ae, hddw_ae] with y hy2 hdd2 hddw
        have hv2_eq : v₂ y = -(Complex.I * (ξ : ℂ)) * w.1 y := by
          change v₂ y = -(Complex.I * (ξ : ℂ)) * (c * v₂ y)
          dsimp only [c]; field_simp [hξR, Complex.I_ne_zero]
        have hdd_eq : deriv (deriv v₂) y = -(Complex.I * (ξ : ℂ)) * deriv (deriv w.1) y := by
          rw [hdd2, hddw]
        have hq_eq : deriv q y = F₂ y + deriv (deriv v₂) y - (ξ : ℂ) ^ 2 * v₂ y := by
          linear_combination hy2
        rw [hq_eq, hdd_eq, hv2_eq]
        linear_combination -(v.1 y * deriv (deriv w.1) y) * hI2 +
          (v.1 y * (ξ : ℂ) ^ 2 * w.1 y) * hI2
      have iF2 : IntervalIntegrable
          (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y * v.1 y) volume (-1) 1 := by
        simpa only [mul_assoc] using
          (intervalIntegrable_mul_of_isInL2 hF₂ hiv1).const_mul (Complex.I * (ξ : ℂ))
      have iW2 : IntervalIntegrable
          (fun y ↦ (ξ : ℂ) ^ 2 * (deriv (deriv w.1) y * v.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hiw2 hiv1).const_mul ((ξ : ℂ) ^ 2)
      have iW0 : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 4 * (w.1 y * v.1 y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hiw0 hiv1).const_mul ((ξ : ℂ) ^ 4)
      rw [intervalIntegral_congr_ae_Ioo h_ae, intervalIntegral.integral_sub (iF2.add iW2) iW0,
        intervalIntegral.integral_add iF2 iW2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hw_ibp]
      ring
    have iA :
        IntervalIntegrable (fun y ↦ deriv (deriv w.1) y * deriv (deriv v.1) y) volume (-1) 1 := by
      have heq : (fun y ↦ deriv (deriv w.1) y * deriv (deriv v.1) y) =ᵐ[μY]
          fun y ↦ deriv (deriv w.1) y * deriv (derivWithin v.1 I1) y := by
        filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae v.1] with y hy; rw [hy]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).1
          (intervalIntegrable_mul_of_isInL2 hiw2 hivd2)).congr_fun_ae heq.symm)
    have iB : IntervalIntegrable (fun y ↦ 2 * (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv v.1 y))
        volume (-1) 1 := (intervalIntegrable_mul_of_isInL2 hiw1 hiv2).const_mul _
    have iC : IntervalIntegrable (fun y ↦ (ξ : ℂ) ^ 4 * (w.1 y * v.1 y)) volume (-1) 1 :=
      (intervalIntegrable_mul_of_isInL2 hiw0 hiv1).const_mul _
    have iF2' : IntervalIntegrable (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y * v.1 y) volume (-1) 1 := by
      simpa only [mul_assoc] using
        (intervalIntegrable_mul_of_isInL2 hF₂ hiv1).const_mul (Complex.I * (ξ : ℂ))
    rw [intervalIntegral.integral_add (iA.add iB) iC, intervalIntegral.integral_add iA iB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hL1', hq_ibp, hq_sub,
      intervalIntegral.integral_add (intervalIntegrable_mul_of_isInL2 hF₁ hiv2) iF2']
    ring
  have hφ_eq_w : φ = w :=
    clamped_biharmonic_unique ξ ℓ (fun v ↦ (hsol v).trans (hℓ_eq v).symm) hw_sol
  subst hφ_eq_w
  have hmode := hC₀ ξ hF₁ hF₂ (TauCeti.isInH1ZeroInterval_zero (-1) 1) (by simp)
    ⟨hv₁, hv₁0, hv₁1, hv₂, hv₂0, hv₂1, hq, heq1, heq2, hdiv⟩
  have h_w3_ae : deriv (deriv (deriv w.1)) =ᵐ[μY] deriv (deriv v₁) := by
    have hOn := eqOn_I1_of_ae (TauCeti.isInH1Interval_iff.1 hφ_h3.1.2).1
      (TauCeti.isInH1Interval_iff.1 hv₁.2).1
      ((deriv2Within_I1_eq_deriv2_ae w.1).trans (hddw_ae.trans
        (derivWithin_I1_eq_deriv_ae v₁).symm))
    have hd : deriv (derivWithin (derivWithin w.1 I1) I1) =ᵐ[μY] deriv (derivWithin v₁ I1) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          hOn (Ioo_subset_Icc_self ht)
    filter_upwards [deriv_deriv2Within_I1_eq_deriv3_ae w.1, hd,
      deriv_derivWithin_I1_eq_deriv2_ae v₁] with y ha hb hc
    rw [← ha, hb, hc]
  have h_w_le : ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv w.1)) y‖ ^ 2 +
          ξ ^ 2 * ‖deriv (deriv w.1) y‖ ^ 2 +
          ξ ^ 4 * ‖deriv w.1 y‖ ^ 2 +
          ξ ^ 6 * ‖w.1 y‖ ^ 2) ≤
      C₀ * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
    have hLHS_le : ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv (deriv w.1)) y‖ ^ 2 +
            ξ ^ 2 * ‖deriv (deriv w.1) y‖ ^ 2 +
            ξ ^ 4 * ‖deriv w.1 y‖ ^ 2 +
            ξ ^ 6 * ‖w.1 y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv v₁) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₁ y‖ ^ 2 + ξ ^ 4 * ‖v₁ y‖ ^ 2 +
            ‖deriv (deriv v₂) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₂ y‖ ^ 2 + ξ ^ 4 * ‖v₂ y‖ ^ 2 +
            ξ ^ 2 * ‖q y‖ ^ 2 + ‖deriv q y‖ ^ 2) := by
      have hae : (fun y ↦ ‖deriv (deriv (deriv w.1)) y‖ ^ 2 +
            ξ ^ 2 * ‖deriv (deriv w.1) y‖ ^ 2 + ξ ^ 4 * ‖deriv w.1 y‖ ^ 2 +
            ξ ^ 6 * ‖w.1 y‖ ^ 2) =ᵐ[μY]
          fun y ↦ ‖deriv (deriv v₁) y‖ ^ 2 + ξ ^ 2 * ‖deriv v₁ y‖ ^ 2 +
            ξ ^ 4 * ‖v₁ y‖ ^ 2 + ξ ^ 4 * ‖v₂ y‖ ^ 2 := by
        filter_upwards [h_w3_ae, hddw_ae, hdw_ae] with y h3 h2 h1
        have hv2_eq : v₂ y = -(Complex.I * (ξ : ℂ)) * w.1 y := by
          change v₂ y = -(Complex.I * (ξ : ℂ)) * (c * v₂ y)
          dsimp only [c]; field_simp [hξR, Complex.I_ne_zero]
        have hn2 : ‖v₂ y‖ ^ 2 = ξ ^ 2 * ‖w.1 y‖ ^ 2 := by
          rw [hv2_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h3, h2, h1, hn2]; ring
      rw [intervalIntegral_congr_ae_Ioo hae]
      have iA := (((integrable_norm_sq_of_isInL2 hv₁.isInL2Interval_deriv2).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv)).const_mul (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 hv₁.1.isInL2Interval).const_mul (ξ ^ 4))).add
        ((integrable_norm_sq_of_isInL2 hv₂.1.isInL2Interval).const_mul (ξ ^ 4))
      have iB := ((((((((integrable_norm_sq_of_isInL2 hv₁.isInL2Interval_deriv2).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 hv₁.1.memLp_deriv)).const_mul (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 hv₁.1.isInL2Interval).const_mul (ξ ^ 4))).add
        (integrable_norm_sq_of_isInL2 hv₂.isInL2Interval_deriv2)).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 hv₂.1.memLp_deriv)).const_mul (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 hv₂.1.isInL2Interval).const_mul (ξ ^ 4))).add
        ((integrable_norm_sq_of_isInL2 hq.isInL2Interval).const_mul (ξ ^ 2))).add
        (integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hq.memLp_deriv)))
      refine intervalIntegral.integral_mono_on neg_one_le_one iA iB fun y _ ↦ ?_
      have hnn1 : 0 ≤ ‖deriv (deriv v₂) y‖ ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ξ ^ 2 * ‖deriv v₂ y‖ ^ 2 := by positivity
      have hnn3 : 0 ≤ ξ ^ 2 * ‖q y‖ ^ 2 := by positivity
      have hnn4 : 0 ≤ ‖deriv q y‖ ^ 2 := sq_nonneg _
      linarith only [hnn1, hnn2, hnn3, hnn4]
    have hRHS_eq : ∫ y in (-1 : ℝ)..1,
          (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2 + ‖deriv (0 : ℝ → ℂ) y‖ ^ 2 + ξ ^ 2 * ‖(0 : ℝ → ℂ) y‖ ^ 2) =
        ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) :=
      intervalIntegral_congr_Ioo fun y _ ↦ by simp
    rw [hRHS_eq] at hmode
    exact hLHS_le.trans hmode
  have h_low_le : ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv w.1) y‖ ^ 2 + ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 4 * ‖w.1 y‖ ^ 2) ≤
      (C₀ + 10) * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
    by_cases hbig : 1 ≤ ξ ^ 2
    · have iL := ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv)).const_mul (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 4))
      have iR := (((integrable_norm_sq_of_isInL2 (deriv3_l2_of_h3 hφ_h3)).add
        ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2).const_mul
          (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv)).const_mul (ξ ^ 4))).add
        ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 6))
      have h1 : ∫ y in (-1 : ℝ)..1,
            (‖deriv (deriv w.1) y‖ ^ 2 + ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 4 * ‖w.1 y‖ ^ 2) ≤
          ∫ y in (-1 : ℝ)..1,
            (‖deriv (deriv (deriv w.1)) y‖ ^ 2 + ξ ^ 2 * ‖deriv (deriv w.1) y‖ ^ 2 +
              ξ ^ 4 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 6 * ‖w.1 y‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on neg_one_le_one iL iR fun y _ ↦ ?_
        have n3 : 0 ≤ ‖deriv (deriv (deriv w.1)) y‖ ^ 2 := sq_nonneg _
        have n2 : 0 ≤ ‖deriv (deriv w.1) y‖ ^ 2 := sq_nonneg _
        have h2' := mul_le_mul_of_nonneg_right hbig n2
        have h1' := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ ξ ^ 2 * ‖deriv w.1 y‖ ^ 2)
        have h0' := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ ξ ^ 4 * ‖w.1 y‖ ^ 2)
        linarith only [n3, h2', h1', h0']
      have hnnF : 0 ≤ ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
      linarith only [h1, h_w_le, hnnF]
    · have hsmall : ξ ^ 2 ≤ 1 := le_of_not_ge hbig
      have hbih := biharmonic_apriori_estimate ξ ℓ hw_sol
      have iL := ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv)).const_mul (ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 4))
      have iR := ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2).add
        ((integrable_norm_sq_of_isInL2
          (TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv)).const_mul
          (2 * ξ ^ 2))).add
        ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 4))
      have h_low1 : ∫ y in (-1 : ℝ)..1,
            (‖deriv (deriv w.1) y‖ ^ 2 + ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 4 * ‖w.1 y‖ ^ 2) ≤
          ∫ y in (-1 : ℝ)..1,
            (‖deriv (deriv w.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 4 * ‖w.1 y‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on neg_one_le_one iL iR fun y _ ↦ ?_
        have n1 : 0 ≤ ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 := by positivity
        linarith only [n1]
      have hnℓ : ‖ℓ‖ ≤ 2 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) +
          Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) := by
        have h1 : ‖l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y) (hF₂.const_smul _)‖ ≤
            2 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2) := by
          refine (norm_l2ToHMinusOne_le _ _).trans ?_
          have heq : ∫ y in (-1 : ℝ)..1, ‖Complex.I * (ξ : ℂ) * F₂ y‖ ^ 2 =
              ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 := by
            have ha : (fun y ↦ ‖Complex.I * (ξ : ℂ) * F₂ y‖ ^ 2) =
                fun y ↦ ξ ^ 2 * ‖F₂ y‖ ^ 2 := funext fun y ↦ by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
            rw [ha, intervalIntegral.integral_const_mul]
          rw [heq]
          gcongr
          have n2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 :=
            intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
          nlinarith only [hsmall, n2]
        have h2 : ‖derivL2ToHMinusOne F₁ hF₁‖ ≤ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) :=
          norm_derivL2ToHMinusOne_le F₁ hF₁
        have htri : ‖ℓ‖ ≤
            ‖l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * F₂ y) (hF₂.const_smul _)‖ +
              ‖derivL2ToHMinusOne F₁ hF₁‖ :=
          norm_sub_le _ _
        linarith only [htri, h1, h2]
      have hℓ_sq : ‖ℓ‖ ^ 2 ≤ 10 * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
        set a := Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2)
        set b := Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2)
        have ha0 : 0 ≤ a := Real.sqrt_nonneg _
        have hb0 : 0 ≤ b := Real.sqrt_nonneg _
        have ha2 : a ^ 2 = ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 :=
          Real.sq_sqrt (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
        have hb2 : b ^ 2 = ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 :=
          Real.sq_sqrt (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
        have hsq : ‖ℓ‖ ^ 2 ≤ (2 * a + b) ^ 2 := by
          nlinarith only [hnℓ, norm_nonneg ℓ, ha0, hb0]
        have hadd : ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) = b ^ 2 + a ^ 2 := by
          rw [intervalIntegral.integral_add (integrable_norm_sq_of_isInL2 hF₁)
            (integrable_norm_sq_of_isInL2 hF₂), hb2, ha2]
        rw [hadd]
        nlinarith only [hsq, sq_nonneg (a - 2 * b), ha0, hb0]
      have hnnF : 0 ≤ ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
      nlinarith only [h_low1, hbih, hℓ_sq, hC₀_pos, hnnF]
  have hsum : ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv w.1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv w.1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv w.1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖w.1 y‖ ^ 2) =
      (∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv w.1)) y‖ ^ 2 +
          ξ ^ 2 * ‖deriv (deriv w.1) y‖ ^ 2 +
          ξ ^ 4 * ‖deriv w.1 y‖ ^ 2 +
          ξ ^ 6 * ‖w.1 y‖ ^ 2)) +
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv w.1) y‖ ^ 2 + ξ ^ 2 * ‖deriv w.1 y‖ ^ 2 + ξ ^ 4 * ‖w.1 y‖ ^ 2) := by
    have iA := (((integrable_norm_sq_of_isInL2 (deriv3_l2_of_h3 hφ_h3)).add
      ((integrable_norm_sq_of_isInL2
        w.2.isInH2Interval.isInL2Interval_deriv2).const_mul (ξ ^ 2))).add
      ((integrable_norm_sq_of_isInL2
        (TauCeti.isInL2Interval_iff.2
          w.2.isInH2Interval.1.memLp_deriv)).const_mul (ξ ^ 4))).add
      ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 6))
    have iB := ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2).add
      ((integrable_norm_sq_of_isInL2
        (TauCeti.isInL2Interval_iff.2
          w.2.isInH2Interval.1.memLp_deriv)).const_mul (ξ ^ 2))).add
      ((integrable_norm_sq_of_isInL2 w.2.isInH2Interval.1.isInL2Interval).const_mul (ξ ^ 4))
    rw [← intervalIntegral.integral_add iA iB]
    exact intervalIntegral_congr_Ioo fun y _ ↦ by ring
  have hnnF : 0 ≤ ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
  linarith only [hsum, h_w_le, h_low_le, hnnF]

private lemma clamped_biharmonic_h3_zero {F₁ F₂ : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂)
    {φ : H2ZeroComplex}
    (hsol : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * ((0 : ℝ) : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            ((0 : ℝ) : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        ∫ y in (-1 : ℝ)..1,
          (F₁ y * deriv v.1 y + Complex.I * ((0 : ℝ) : ℂ) * F₂ y * v.1 y)) :
    IsInH3ZeroInterval φ.1 ∧
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
        (1 + (0 : ℝ) ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
        ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
        ((0 : ℝ) ^ 4 + (0 : ℝ) ^ 6) * ‖φ.1 y‖ ^ 2) ≤
      100 * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
  let ℓ : HMinusOneComplex := -derivL2ToHMinusOne F₁ hF₁
  have hℓ_eq : ∀ v : H2ZeroComplex, ℓ (h2ZeroToH1ZeroL v) =
      ∫ y in (-1 : ℝ)..1, F₁ y * deriv v.1 y := fun v ↦ by
    change -derivL2ToHMinusOne F₁ hF₁ (h2ZeroToH1ZeroL v) = _
    rw [derivL2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val, neg_neg]
  have hsol₀ : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv φ.1) y * deriv (deriv v.1) y +
            2 * ((0 : ℝ) : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
            ((0 : ℝ) : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
        ℓ (h2ZeroToH1ZeroL v) := fun v ↦ by
    have hv := hsol v
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero] at hv ⊢
    exact hv.trans (hℓ_eq v).symm
  obtain ⟨ψ, ⟨hψ_h3, hψ_sol⟩, _⟩ := existsUnique_clamped_biharmonic 0 ℓ
  have hφ_eq_ψ : φ = ψ := clamped_biharmonic_unique 0 ℓ hsol₀ hψ_sol
  have hφ_h3 : IsInH3ZeroInterval φ.1 := hφ_eq_ψ ▸ hψ_h3
  refine ⟨hφ_h3, ?_⟩
  have hbih := biharmonic_apriori_estimate 0 ℓ hsol₀
  have hℓ_le : ‖ℓ‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
    have hn0 : ‖-derivL2ToHMinusOne F₁ hF₁‖ = ‖derivL2ToHMinusOne F₁ hF₁‖ := norm_neg _
    have hn1 : ‖derivL2ToHMinusOne F₁ hF₁‖ ≤ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) :=
      norm_derivL2ToHMinusOne_le F₁ hF₁
    have hn : ‖ℓ‖ ≤ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2) := by
      change ‖-derivL2ToHMinusOne F₁ hF₁‖ ≤ _; rw [hn0]; exact hn1
    have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    have hsq : ‖ℓ‖ ^ 2 ≤ (Real.sqrt (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2)) ^ 2 := by
      nlinarith only [hn, norm_nonneg ℓ, Real.sqrt_nonneg (∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2)]
    rwa [Real.sq_sqrt hnn] at hsq
  have hd2_le : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv φ.1) y‖ ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
    have hbih' : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv φ.1) y‖ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        add_zero] using hbih
    exact hbih'.trans hℓ_le
  obtain ⟨hP_h1, hP_deriv⟩ := isInH1Interval_integral_left hF₁
  let P : ℝ → ℂ := fun y ↦ ∫ s in (-1 : ℝ)..y, F₁ s
  have hP_ibp : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1, P y * deriv (deriv v.1) y = -∫ y in (-1 : ℝ)..1, F₁ y * deriv v.1 y := by
    intro v
    have hibp := integral_deriv_mul_of_h1Zero hP_h1 v.2.isInH1ZeroInterval_derivWithin
    have h1 : ∫ y in (-1 : ℝ)..1, deriv P y * derivWithin v.1 I1 y =
        ∫ y in (-1 : ℝ)..1, F₁ y * deriv v.1 y :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [hP_deriv, derivWithin_I1_eq_deriv_ae v.1] with y ha hb
        rw [ha, hb]
    have h2 : ∫ y in (-1 : ℝ)..1, P y * deriv (derivWithin v.1 I1) y =
        ∫ y in (-1 : ℝ)..1, P y * deriv (deriv v.1) y :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae v.1] with y hy; rw [hy]
    rw [h1, h2] at hibp
    linear_combination hibp
  have horth : ∀ v : H2ZeroComplex,
      ∫ y in (-1 : ℝ)..1, (deriv (deriv φ.1) y + P y) * deriv (deriv v.1) y = 0 := by
    intro v
    have i1 := intervalIntegrable_mul_of_isInL2 φ.2.isInH2Interval.isInL2Interval_deriv2
      v.2.isInH2Interval.isInL2Interval_deriv2
    have i2 := intervalIntegrable_mul_of_isInL2 hP_h1.isInL2Interval
      v.2.isInH2Interval.isInL2Interval_deriv2
    have heq : (fun y ↦ (deriv (deriv φ.1) y + P y) * deriv (deriv v.1) y) =
        fun y ↦ deriv (deriv φ.1) y * deriv (deriv v.1) y + P y * deriv (deriv v.1) y :=
      funext fun _ ↦ by ring
    have hv₀ := hsol₀ v
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero] at hv₀
    rw [heq, intervalIntegral.integral_add i1 i2, hv₀, hℓ_eq v, hP_ibp v, add_neg_cancel]
  obtain ⟨c₀, c₁, hc_ae⟩ := ae_eq_affine_of_orthogonal_h2Zero
    (φ.2.isInH2Interval.isInL2Interval_deriv2.add hP_h1.isInL2Interval) horth
  have h_aff_h1 : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ c₀ + c₁ * (y : ℂ)) :=
    TauCeti.isInH1Interval_of_contDiff
      (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hd3_ae : deriv (deriv (deriv φ.1)) =ᵐ[μY] fun y ↦ c₁ - F₁ y := by
    let d2φ : ℝ → ℂ := derivWithin (derivWithin φ.1 I1) I1
    have hd_sum_ae : d2φ + P =ᵐ[μY] fun y : ℝ ↦ c₀ + c₁ * (y : ℂ) := by
      filter_upwards [deriv2Within_I1_eq_deriv2_ae φ.1, hc_ae] with y h1 h2
      change d2φ y + P y = _; dsimp only [d2φ]; rw [h1]; exact h2
    have hd_eq := deriv_eq_ae_of_h1_ae (hφ_h3.1.2.add hP_h1) h_aff_h1 hd_sum_ae
    filter_upwards [deriv_add_ae_on_Ioo hφ_h3.1.2 hP_h1,
      deriv_deriv2Within_I1_eq_deriv3_ae φ.1, hP_deriv, hd_eq] with y ha hb hc hd
    have hd1 : deriv d2φ y + deriv P y = c₁ := by
      dsimp only [d2φ]
      rw [← deriv_affine_complex c₀ c₁ y, ← hd]
      exact ha.symm
    rw [hb, hc] at hd1
    linear_combination hd1
  have h_int_y_d2 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv (deriv φ.1) y = 0 := by
    have hcoord : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
      TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
    have hibp := integral_deriv_mul_of_h1Zero hcoord φ.2.isInH1ZeroInterval_derivWithin
    have h1 : ∫ y in (-1 : ℝ)..1, deriv (fun t : ℝ ↦ (t : ℂ)) y * derivWithin φ.1 I1 y =
        ∫ y in (-1 : ℝ)..1, deriv φ.1 y :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [derivWithin_I1_eq_deriv_ae φ.1] with y hy
        rw [deriv_ofReal_id y, one_mul, hy]
    have h2 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv (derivWithin φ.1 I1) y =
        ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv (deriv φ.1) y :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae φ.1] with y hy; rw [hy]
    have h0 : ∫ y in (-1 : ℝ)..1, deriv φ.1 y = 0 := by
      rw [φ.2.isInH2Interval.1.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩
          ⟨neg_one_le_one, le_rfl⟩,
        φ.2.isInH1ZeroInterval.right_eq_zero, φ.2.isInH1ZeroInterval.left_eq_zero, sub_self]
    rw [h1, h2, h0] at hibp
    linear_combination hibp
  have hc1_eq : (2 / 3 : ℂ) * c₁ = ∫ y in (-1 : ℝ)..1, (y : ℂ) * P y := by
    have hl2_y : TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
      TauCeti.isInL2Interval_of_continuousOn Complex.continuous_ofReal.continuousOn
    have hadd_eq : ∫ y in (-1 : ℝ)..1, (y : ℂ) * (deriv (deriv φ.1) y + P y) =
        ∫ y in (-1 : ℝ)..1, (y : ℂ) * P y := by
      have hae : (fun y : ℝ ↦ (y : ℂ) * (deriv (deriv φ.1) y + P y)) =
          fun y : ℝ ↦ (y : ℂ) * deriv (deriv φ.1) y + (y : ℂ) * P y := funext fun _ ↦ by ring
      rw [hae, intervalIntegral.integral_add
        (intervalIntegrable_mul_of_isInL2 hl2_y φ.2.isInH2Interval.isInL2Interval_deriv2)
        (intervalIntegrable_mul_of_isInL2 hl2_y hP_h1.isInL2Interval), h_int_y_d2, zero_add]
    have haff_eq : ∫ y in (-1 : ℝ)..1, (y : ℂ) * (c₀ + c₁ * (y : ℂ)) = (2 / 3 : ℂ) * c₁ := by
      have hae : (fun y : ℝ ↦ (y : ℂ) * (c₀ + c₁ * (y : ℂ))) =
          fun y : ℝ ↦ c₀ * (y : ℂ) + c₁ * (((y ^ 2 : ℝ) : ℂ)) := funext fun y ↦ by
        push_cast; ring
      have hy1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) = 0 := by
        rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
      have hy2 : ∫ y in (-1 : ℝ)..1, (((y ^ 2 : ℝ) : ℂ)) = (2 / 3 : ℂ) := by
        rw [intervalIntegral.integral_ofReal, integral_pow]; norm_num
      have j1 : IntervalIntegrable (fun y : ℝ ↦ c₀ * (y : ℂ)) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have j2 : IntervalIntegrable (fun y : ℝ ↦ c₁ * (((y ^ 2 : ℝ) : ℂ))) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [hae, intervalIntegral.integral_add j1 j2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hy1, hy2, mul_zero, zero_add, mul_comm]
    have hcongr : ∫ y in (-1 : ℝ)..1, (y : ℂ) * (deriv (deriv φ.1) y + P y) =
        ∫ y in (-1 : ℝ)..1, (y : ℂ) * (c₀ + c₁ * (y : ℂ)) :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [hc_ae] with y hy
        have hy' : deriv (deriv φ.1) y + P y = c₀ + c₁ * (y : ℂ) := hy
        rw [hy']
    rw [← haff_eq, ← hcongr, hadd_eq]
  let A : ℝ := ∫ s in (-1 : ℝ)..1, ‖F₁ s‖
  let B : ℝ := ∫ s in (-1 : ℝ)..1, ‖F₁ s‖ ^ 2
  have hF1_int : IntervalIntegrable (fun s ↦ ‖F₁ s‖) volume (-1) 1 :=
    (hF₁.intervalIntegrable neg_one_le_one).norm
  have hF1_sq_int : IntervalIntegrable (fun s ↦ ‖F₁ s‖ ^ 2) volume (-1) 1 :=
    integrable_norm_sq_of_isInL2 hF₁
  have hA_sq : A ^ 2 ≤ 2 * B := by
    have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, (2 * ‖F₁ s‖ - A) ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    have hexp : (fun s : ℝ ↦ (2 * ‖F₁ s‖ - A) ^ 2) =
        fun s ↦ 4 * ‖F₁ s‖ ^ 2 - 4 * A * ‖F₁ s‖ + A ^ 2 := funext fun _ ↦ by ring
    have i1 := hF1_sq_int.const_mul 4
    have i2 := hF1_int.const_mul (4 * A)
    have i3 : IntervalIntegrable (fun _ : ℝ ↦ A ^ 2) volume (-1) 1 := intervalIntegrable_const
    rw [hexp, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hnn
    change 0 ≤ 4 * B - 4 * A * A + (1 - -1) • A ^ 2 at hnn
    rw [smul_eq_mul] at hnn
    linarith only [hnn]
  have hP_bd : ∀ y ∈ I1, ‖P y‖ ≤ A := fun y hy ↦ by
    have h1 : ‖∫ s in (-1 : ℝ)..y, F₁ s‖ ≤ ∫ s in (-1 : ℝ)..y, ‖F₁ s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy.1
    have h2 : ∫ s in (-1 : ℝ)..y, ‖F₁ s‖ ≤ ∫ s in (-1 : ℝ)..1, ‖F₁ s‖ :=
      intervalIntegral.integral_mono_interval (le_refl (-1)) hy.1 hy.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hF1_int
    exact h1.trans h2
  have hc1_norm : ‖c₁‖ ^ 2 ≤ 18 * B := by
    have hnorm : ‖(2 / 3 : ℂ) * c₁‖ ≤ 2 * A := by
      rw [hc1_eq]
      have h1 : ‖∫ y in (-1 : ℝ)..1, (y : ℂ) * P y‖ ≤ ∫ y in (-1 : ℝ)..1, ‖(y : ℂ) * P y‖ :=
        intervalIntegral.norm_integral_le_integral_norm neg_one_le_one
      have h2 : ∫ y in (-1 : ℝ)..1, ‖(y : ℂ) * P y‖ ≤ ∫ y in (-1 : ℝ)..1, A := by
        refine intervalIntegral.integral_mono_on neg_one_le_one
          ((intervalIntegrable_mul_of_isInL2
            (TauCeti.isInL2Interval_of_continuousOn Complex.continuous_ofReal.continuousOn)
            hP_h1.isInL2Interval).norm)
          intervalIntegrable_const fun y hy ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hy_abs : |y| ≤ 1 := abs_le.2 hy
        have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ norm_nonneg _
        calc |y| * ‖P y‖ ≤ 1 * A := mul_le_mul hy_abs (hP_bd y hy) (norm_nonneg _) zero_le_one
          _ = A := one_mul A
      have h3 : ∫ _y in (-1 : ℝ)..1, A = 2 * A := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact h1.trans (h2.trans_eq h3)
    have h23 : ‖(2 / 3 : ℂ) * c₁‖ = (2 / 3 : ℝ) * ‖c₁‖ := by
      rw [norm_mul, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) from by norm_num]
    rw [h23] at hnorm
    have hc1_le : ‖c₁‖ ≤ 3 * A := by linarith only [hnorm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hc1_le 2
    nlinarith only [hsq, hA_sq]
  have hd3_le : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv φ.1)) y‖ ^ 2 ≤ 74 * B := by
    have h1 : ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv φ.1)) y‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖c₁ - F₁ y‖ ^ 2 :=
      intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [hd3_ae] with y hy; rw [hy]
    have h2 : ∫ y in (-1 : ℝ)..1, ‖c₁ - F₁ y‖ ^ 2 ≤
        ∫ y in (-1 : ℝ)..1, (2 * ‖c₁‖ ^ 2 + 2 * ‖F₁ y‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on neg_one_le_one
        (integrable_norm_sq_of_isInL2 ((deriv3_l2_of_h3 hφ_h3).congr_ae hd3_ae))
        (intervalIntegrable_const.add (hF1_sq_int.const_mul 2)) fun y _ ↦ ?_
      have htri : ‖c₁ - F₁ y‖ ≤ ‖c₁‖ + ‖F₁ y‖ := norm_sub_le _ _
      have hsq : ‖c₁ - F₁ y‖ ^ 2 ≤ (‖c₁‖ + ‖F₁ y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖c₁‖ - ‖F₁ y‖)]
    have h3 : ∫ y in (-1 : ℝ)..1, (2 * ‖c₁‖ ^ 2 + 2 * ‖F₁ y‖ ^ 2) = 4 * ‖c₁‖ ^ 2 + 2 * B := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hF1_sq_int.const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      change (1 - -1) * (2 * ‖c₁‖ ^ 2) + 2 * B = _; ring
    rw [h1]
    linarith only [h2, h3, hc1_norm]
  have hLHS_eq : ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
          (1 + (0 : ℝ) ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
          ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
          ((0 : ℝ) ^ 4 + (0 : ℝ) ^ 6) * ‖φ.1 y‖ ^ 2) =
      (∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv φ.1)) y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, ‖deriv (deriv φ.1) y‖ ^ 2 := by
    have hcongr : ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
            (1 + (0 : ℝ) ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
            ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
            ((0 : ℝ) ^ 4 + (0 : ℝ) ^ 6) * ‖φ.1 y‖ ^ 2) =
        ∫ y in (-1 : ℝ)..1, (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 + ‖deriv (deriv φ.1) y‖ ^ 2) :=
      intervalIntegral_congr_Ioo fun y _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (integrable_norm_sq_of_isInL2 (deriv3_l2_of_h3 hφ_h3))
      (integrable_norm_sq_of_isInL2 φ.2.isInH2Interval.isInL2Interval_deriv2)]
  have hB_le : B ≤ ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
    have hnn2 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    rw [intervalIntegral.integral_add hF1_sq_int (integrable_norm_sq_of_isInL2 hF₂)]
    change B ≤ B + ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2
    linarith only [hnn2]
  have hnnB : 0 ≤ B := intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  rw [hLHS_eq]
  linarith only [hd3_le, hd2_le, hB_le, hnnB]

/-- **Uniform-in-frequency clamped biharmonic `H³ ∩ H₀²` a priori estimate**:
there exists a universal constant `C > 0` independent of `ξ : ℝ` and `F₁, F₂ ∈ L²(-1, 1; ℂ)`
such that any `H₀²` weak solution `φ` to `φ'''' - 2ξ² φ'' + ξ⁴ φ = iξ F₂ + F₁'` belongs to
`H³ ∩ H₀²` and satisfies the 3rd-order weighted `ξ`-uniform estimate. -/
theorem clamped_biharmonic_h3_apriori :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) {F₁ F₂ : ℝ → ℂ},
      TauCeti.IsInL2Interval (-1) 1 F₁ →
      TauCeti.IsInL2Interval (-1) 1 F₂ →
      ∀ {φ : H2ZeroComplex},
      (∀ v : H2ZeroComplex,
        ∫ y in (-1 : ℝ)..1,
            (deriv (deriv φ.1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
          ∫ y in (-1 : ℝ)..1,
            (F₁ y * deriv v.1 y + Complex.I * (ξ : ℂ) * F₂ y * v.1 y)) →
      IsInH3ZeroInterval φ.1 ∧
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖φ.1 y‖ ^ 2) ≤
        C * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := modeStokes_apriori_estimate
  refine ⟨2 * C₀ + 100, by linarith only [hC₀_pos], fun ξ F₁ F₂ hF₁ hF₂ φ hsol ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨hh3, hbd⟩ := clamped_biharmonic_h3_zero hF₁ hF₂ hsol
    have hnnF : 0 ≤ ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    exact ⟨hh3, hbd.trans (by nlinarith only [hC₀_pos, hnnF])⟩
  · exact clamped_biharmonic_h3_ne_zero hC₀_pos hC₀ hξ hF₁ hF₂ hsol

end BiharmonicH3Estimate

end TauCeti.PDE.ChannelStokes
