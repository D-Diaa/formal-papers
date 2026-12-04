module

public import PaperLib.Analysis.DelayDifferential.FractionalLyapunov
public import PaperLib.Analysis.DelayDifferential.FractionalSpectrum

import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Characteristic-Root Instability Bridge for Fractional Delay Equations

Connects right-half-plane characteristic roots $\mathrm{Re}(z_0) > 0$ of the scalar two-delay
Caputo quasipolynomial `twoDelayCharPoly` to dynamical Lyapunov instability of the zero
equilibrium via unilateral Laplace transforms, and packages single-delay instability and
diagonal-dominance stability corollaries for $D^\alpha x(t) = a x(t) + b x(t - \tau)$.

## Main declarations

* `FractionalDelayDifferential.not_isFracEquilibriumLyapunovStable_of_re_pos_eq_zero`:
  existence of an open right-half-plane root $\mathrm{Re}(z_0) > 0$ of `twoDelayCharPoly`
  implies failure of Lyapunov stability of the zero equilibrium.
* `FractionalDelayDifferential.not_isFracEquilibriumLyapunovStable_singleDelay_of_re_pos_eq_zero`,
  `FractionalDelayDifferential.not_isFracEquilibriumLyapunovStable_singleDelay_of_gt`,
  `FractionalDelayDifferential.not_isFracEquilibriumLyapunovStable_singleDelay_of_critTau_lt`,
  `FractionalDelayDifferential.isGloballyAsympStable_singleDelay_of_abs_lt`:
  single-delay dynamical instability and diagonal-dominance global asymptotic stability bridges.
-/

public section

namespace FractionalDelayDifferential

open Complex Filter MeasureTheory Set
open scoped Topology

section LaplaceInstabilityBridge

private lemma integral_Ioi_cexp_neg_mul_rpow_div_Gamma {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) *
        ((u ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) = z ^ (-(α : ℂ)) := by
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hG : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'
  have h1 : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * ((u ^ (α - 1) : ℝ) : ℂ)) =
      Complex.exp (-(α : ℂ) * Complex.log z) * (Real.Gamma α : ℂ) := by
    have h0 := Complex.integral_exp_neg_mul_rpow_eq hα hz
    simp only [← neg_mul] at h0
    exact h0
  have h2 : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) *
      ((u ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) =
      (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * ((u ^ (α - 1) : ℝ) : ℂ)) /
        (Real.Gamma α : ℂ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [Complex.ofReal_div, mul_div_assoc]
  rw [h2, h1, mul_div_cancel_right₀ _ hG, Complex.cpow_def_of_ne_zero hz_ne]
  congr 1; ring

private lemma integrableOn_cexp_neg_mul_rpow_div_Gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) *
      ((u ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hmeas : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ioi 0 → AEStronglyMeasurable
      (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) *
        ((u ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) (volume.restrict S) :=
    fun hS hsub ↦ ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
          Or.inl (mem_Ioi.mp (hsub hu)).ne').div_const _))).aestronglyMeasurable hS
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < α - 1)).1.const_mul (Real.Gamma α)⁻¹).mono'
      (hmeas measurableSet_Ioc Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG,
      show (-z * (u : ℂ)).re = -z.re * u by simp [neg_mul, Complex.mul_re]]
    calc Real.exp (-z.re * u) * (u ^ (α - 1) / Real.Gamma α)
        ≤ 1 * (u ^ (α - 1) / Real.Gamma α) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
            (div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le)
      _ = (Real.Gamma α)⁻¹ * u ^ (α - 1) := by ring
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 1).const_mul
        (Real.Gamma α)⁻¹).mono'
      (hmeas measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := mem_Ioi.mp hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos hG,
      show (-z * (u : ℂ)).re = -z.re * u by simp [neg_mul, Complex.mul_re]]
    have hpow : u ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith)
    calc Real.exp (-z.re * u) * (u ^ (α - 1) / Real.Gamma α)
        ≤ Real.exp (-z.re * u) * (1 / Real.Gamma α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hG.le) (Real.exp_pos _).le
      _ = (Real.Gamma α)⁻¹ * Real.exp (-z.re * u) := by ring

private lemma integrableOn_cexp_neg_mul_of_bdd {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bd : ∀ t > 0, ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul M).mono
    (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul hf_meas)
    <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp,
        show (-z * (t : ℂ)).re = -z.re * t by simp [neg_mul, Complex.mul_re],
        mul_comm (Real.exp _), Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hf_bd t (mem_Ioi.mp ht)) (Real.exp_pos _).le

private lemma map_add_right_Ioi (s : ℝ) :
    Measure.map (fun u : ℝ ↦ u + s) (volume.restrict (Ioi 0)) = volume.restrict (Ioi s) := by
  have hm : Measurable (fun u : ℝ ↦ u + s) := by fun_prop
  have hvol : Measure.map (fun u : ℝ ↦ u + s) volume = volume := map_add_right_eq_self volume s
  ext A hA
  rw [Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA),
    Measure.restrict_apply hA, ← hvol,
    Measure.map_apply hm (hA.inter measurableSet_Ioi)]
  congr 1; apply Set.ext; intro x
  change x + s ∈ A ∧ 0 < x ↔ x + s ∈ A ∧ s < x + s
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

private lemma laplace_riemannLiouvilleIntegral_eq {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 ≤ M) {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Ici 0)) (hf_bd : ∀ t ≥ 0, ‖f t‖ ≤ M)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s) =
      z ^ (-(α : ℂ)) * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s := by
  let K : ℝ → ℂ := fun u ↦ Complex.exp (-z * (u : ℂ)) * ((u ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)
  let G : ℝ → ℂ := fun s ↦ Complex.exp (-z * (s : ℂ)) * f s
  have hK_int : IntegrableOn K (Ioi 0) := integrableOn_cexp_neg_mul_rpow_div_Gamma hα0 hα1 hz
  have hG_int : IntegrableOn G (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_bdd hM
      ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (fun t ht ↦ hf_bd t ht.le) hz
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  let H : ℝ × ℝ → ℂ := S.indicator fun p ↦ K (p.1 - p.2) * G p.2
  have hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine AEStronglyMeasurable.indicator ?_ hS_meas
    have hK_m : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (-z * ((p.1 - p.2 : ℝ) : ℂ)) *
          (((p.1 - p.2) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-z * ((p.1 - p.2 : ℝ) : ℂ))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp
          (((continuous_fst.sub continuous_snd).measurable.pow_const _).div_const _))
    exact hK_m.aestronglyMeasurable.mul hG_int.1.comp_snd
  have h_inner : ∀ s : ℝ, Integrable (fun t : ℝ ↦ H (t, s)) (volume.restrict (Ioi 0)) := by
    intro s
    by_cases hs : 0 < s
    · have heq : (fun t : ℝ ↦ H (t, s)) =
          (Ioi s).indicator (fun t : ℝ ↦ K (t - s) * G s) := by
        ext t; by_cases hst : s < t <;> simp [H, S, hs, hst]
      rw [heq, integrable_indicator_iff measurableSet_Ioi]
      dsimp only [IntegrableOn]
      rw [Measure.restrict_restrict measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_left hs.le, ← map_add_right_Ioi s,
        (measurableEmbedding_addRight s).integrable_map_iff]
      simpa [Function.comp_def, add_sub_cancel_right] using hK_int.mul_const (G s)
    · have heq : (fun t : ℝ ↦ H (t, s)) = 0 := by ext t; simp [H, S, hs]
      rw [heq]; exact integrable_zero _ _ _
  have h_norm_int : Integrable (fun s : ℝ ↦ ∫ t : ℝ, ‖H (t, s)‖ ∂(volume.restrict (Ioi 0)))
      (volume.restrict (Ioi 0)) := by
    refine IntegrableOn.congr_fun (hG_int.norm.mul_const (∫ u in Ioi (0 : ℝ), ‖K u‖))
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hs0 : 0 < s := mem_Ioi.mp hs
    have heq : (fun t : ℝ ↦ ‖H (t, s)‖) =
        (Ioi s).indicator (fun t : ℝ ↦ ‖K (t - s)‖ * ‖G s‖) := by
      ext t; by_cases hst : s < t <;> simp [H, S, hs0, hst]
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hs0.le, ← map_add_right_Ioi s,
      (measurableEmbedding_addRight s).integral_map]
    simp only [add_sub_cancel_right, integral_mul_const]
    rw [mul_comm]
  have hH_int : Integrable H
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_prod_iff' hH_meas).mpr ⟨Eventually.of_forall h_inner, h_norm_int⟩
  have h_prod1 : (∫ p : ℝ × ℝ, H p
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s := by
    rw [integral_prod H hH_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have heq : (fun s : ℝ ↦ H (t, s)) = (Ioo 0 t).indicator
        (fun s : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
          ((((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s)) := by
      ext s; by_cases hst : 0 < s ∧ s < t
      · simp only [H, S, hst, and_self, indicator_of_mem, mem_ofPred_eq, mem_Ioo]
        dsimp only [K, G]
        calc Complex.exp (-z * ((t - s : ℝ) : ℂ)) * (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) *
              (Complex.exp (-z * (s : ℂ)) * f s)
            = (Complex.exp (-z * ((t - s : ℝ) : ℂ)) * Complex.exp (-z * (s : ℂ))) *
                ((((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s) := by ring
          _ = Complex.exp (-z * (t : ℂ)) *
                ((((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      · simp [H, S, hst]
    rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul,
      Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl]
  have h_prod2 : (∫ p : ℝ × ℝ, H p
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) =
      z ^ (-(α : ℂ)) * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s := by
    rw [integral_prod_symm H hH_int, ← integral_Ioi_cexp_neg_mul_rpow_div_Gamma hα0 hz,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have heq : (fun t : ℝ ↦ H (t, s)) = (Ioi s).indicator (fun t : ℝ ↦ K (t - s) * G s) := by
      ext t; by_cases hst : s < t <;> simp [H, S, hs0, hst]
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hs0.le, ← map_add_right_Ioi s,
      (measurableEmbedding_addRight s).integral_map]
    simp only [add_sub_cancel_right, integral_mul_const]
    dsimp only [K, G]
  rw [← h_prod1, h_prod2]

private lemma laplace_delay_eq {τ r M : ℝ} (hτ₀ : 0 ≤ τ) (hτr : τ ≤ r) (hM : 0 ≤ M)
    {φ x : ℝ → ℂ} (hx_cont : ContinuousOn x (Ici (-r))) (hx_bd : ∀ t ≥ -r, ‖x t‖ ≤ M)
    (hx_init : ∀ t ∈ Icc (-r) 0, x t = φ t) {z : ℂ} (hz : 0 < z.re) :
    (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * x (s - τ)) =
      Complex.exp (-z * (τ : ℂ)) *
        ((∫ u in Ioc (-τ) 0, Complex.exp (-z * (u : ℂ)) * φ u) +
          ∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * x u) := by
  have hx_shift_cont : ContinuousOn (fun s : ℝ ↦ x (s - τ)) (Ioi 0) :=
    hx_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      have : 0 < s := mem_Ioi.mp hs; change -r ≤ s - τ; linarith
  have hint_tot : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * x (s - τ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_bdd hM (hx_shift_cont.aestronglyMeasurable measurableSet_Ioi)
      (fun s hs ↦ hx_bd (s - τ) (by linarith)) hz
  have hpiece1 : (∫ s in Ioc 0 τ, Complex.exp (-z * (s : ℂ)) * x (s - τ)) =
      Complex.exp (-z * (τ : ℂ)) * ∫ u in Ioc (-τ) 0, Complex.exp (-z * (u : ℂ)) * φ u := by
    have hmap : Measure.map (fun u : ℝ ↦ u + τ) (volume.restrict (Ioc (-τ) 0)) =
        volume.restrict (Ioc 0 τ) := by
      have hm : Measurable (fun u : ℝ ↦ u + τ) := by fun_prop
      have hvol : Measure.map (fun u : ℝ ↦ u + τ) volume = volume := map_add_right_eq_self volume τ
      ext A hA
      rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA,
        ← hvol, Measure.map_apply hm (hA.inter measurableSet_Ioc)]
      congr 1; apply Set.ext; intro s
      change s + τ ∈ A ∧ -τ < s ∧ s ≤ 0 ↔ s + τ ∈ A ∧ 0 < s + τ ∧ s + τ ≤ τ
      constructor <;> rintro ⟨hsA, h1, h2⟩ <;> exact ⟨hsA, by linarith, by linarith⟩
    rw [← hmap, (measurableEmbedding_addRight τ).integral_map, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [add_sub_cancel_right]
    rw [hx_init u ⟨by linarith [hu.1], hu.2⟩, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hpiece2 : (∫ s in Ioi τ, Complex.exp (-z * (s : ℂ)) * x (s - τ)) =
      Complex.exp (-z * (τ : ℂ)) * ∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * x u := by
    rw [← map_add_right_Ioi τ, (measurableEmbedding_addRight τ).integral_map,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [add_sub_cancel_right]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [← Ioc_union_Ioi_eq_Ioi hτ₀, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint_tot.mono_set Ioc_subset_Ioi_self)
    (hint_tot.mono_set (Ioi_subset_Ioi hτ₀)), Ioc_union_Ioi_eq_Ioi hτ₀,
    hpiece1, hpiece2, ← mul_add]

private lemma laplace_identity_of_bdd_complex_sol
    {α c₀ c₁ c₂ τ₁ τ₂ r M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r) (hM : 0 ≤ M)
    {φ x : ℝ → ℂ} (hx_cont : ContinuousOn x (Ici (-r))) (hx_bd : ∀ t ≥ -r, ‖x t‖ ≤ M)
    (hx_init : ∀ t ∈ Icc (-r) 0, x t = φ t)
    (hx_volt : ∀ t ≥ 0, x t = φ 0 +
      ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) *
        ((c₀ : ℂ) * x s + (c₁ : ℂ) * x (s - τ₁) + (c₂ : ℂ) * x (s - τ₂)))
    {z : ℂ} (hz : 0 < z.re) :
    twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z *
        (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * x t) =
      z ^ ((α - 1 : ℝ) : ℂ) * φ 0 +
        (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) *
          (∫ u in Ioc (-τ₁) 0, Complex.exp (-z * (u : ℂ)) * φ u) +
        (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ)) *
          (∫ u in Ioc (-τ₂) 0, Complex.exp (-z * (u : ℂ)) * φ u) := by
  have hr : 0 ≤ r := hτ₁₀.trans hτ₁r
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz
  let X : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * x t
  let f : ℝ → ℂ := fun s ↦ (c₀ : ℂ) * x s + (c₁ : ℂ) * x (s - τ₁) + (c₂ : ℂ) * x (s - τ₂)
  have hf_cont : ContinuousOn f (Ici 0) :=
    ((((continuousOn_const (c := (c₀ : ℂ))).mul
      (hx_cont.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hr)))).add
      ((continuousOn_const (c := (c₁ : ℂ))).mul
        (hx_cont.comp (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ by change -r ≤ s - τ₁; linarith [mem_Ici.mp hs]))).add
      ((continuousOn_const (c := (c₂ : ℂ))).mul
        (hx_cont.comp (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ by change -r ≤ s - τ₂; linarith [mem_Ici.mp hs]))).congr
      fun _ _ ↦ by simp [f, sub_eq_neg_add]
  have hf_bd : ∀ t ≥ 0, ‖f t‖ ≤ (|c₀| + |c₁| + |c₂|) * M := fun t ht ↦ by
    dsimp only [f]
    have h0 := hx_bd t (by linarith)
    have h1 := hx_bd (t - τ₁) (by linarith)
    have h2 := hx_bd (t - τ₂) (by linarith)
    have ht1 := norm_add_le ((c₀ : ℂ) * x t + (c₁ : ℂ) * x (t - τ₁)) ((c₂ : ℂ) * x (t - τ₂))
    have ht2 := norm_add_le ((c₀ : ℂ) * x t) ((c₁ : ℂ) * x (t - τ₁))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht2
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, h0, h1, h2]
  have hX_eq : X = z⁻¹ * φ 0 +
      z ^ (-(α : ℂ)) * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s := by
    have hcongr : X = ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        (φ 0 + ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hx_volt t (mem_Ioi.mp ht).le]
    have h_int1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * φ 0) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (by simpa using hz) 0).mul_const (φ 0)
    have h_intX : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * x t) (Ioi 0) :=
      integrableOn_cexp_neg_mul_of_bdd hM
        ((hx_cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr
          (neg_nonpos.mpr hr)))).aestronglyMeasurable measurableSet_Ioi)
        (fun t ht ↦ hx_bd t (by linarith)) hz
    have h_int2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * f s) (Ioi 0) :=
      (h_intX.sub h_int1).congr_fun (fun t ht ↦ by
        simp only [Pi.sub_apply]; rw [← mul_sub, hx_volt t (mem_Ioi.mp ht).le,
          add_sub_cancel_left]) measurableSet_Ioi
    have hz_inv : -(-1 / z) = z⁻¹ := by field_simp [hz_ne]
    rw [hcongr, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_add _ _ _,
      integral_add h_int1 h_int2, integral_mul_const,
      integral_exp_mul_complex_Ioi (by simpa using hz) 0,
      laplace_riemannLiouvilleIntegral_eq hα0 hα1 (by positivity) hf_cont hf_bd hz]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, hz_inv]
  have hf_lap : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s) =
      ((c₀ : ℂ) + (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) +
        (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ))) * X +
      (c₁ : ℂ) * Complex.exp (-z * (τ₁ : ℂ)) *
        (∫ u in Ioc (-τ₁) 0, Complex.exp (-z * (u : ℂ)) * φ u) +
      (c₂ : ℂ) * Complex.exp (-z * (τ₂ : ℂ)) *
        (∫ u in Ioc (-τ₂) 0, Complex.exp (-z * (u : ℂ)) * φ u) := by
    have hi0 : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * ((c₀ : ℂ) * x s)) (Ioi 0) :=
      integrableOn_cexp_neg_mul_of_bdd (by positivity : 0 ≤ |c₀| * M)
        ((continuousOn_const.mul (hx_cont.mono (Ioi_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (neg_nonpos.mpr hr))))).aestronglyMeasurable measurableSet_Ioi)
        (fun s hs ↦ by
          dsimp only [Pi.mul_apply]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hx_bd s (by linarith)) (abs_nonneg _)) hz
    have hi1 : IntegrableOn (fun s : ℝ ↦
        Complex.exp (-z * (s : ℂ)) * ((c₁ : ℂ) * x (s - τ₁))) (Ioi 0) :=
      integrableOn_cexp_neg_mul_of_bdd (by positivity : 0 ≤ |c₁| * M)
        ((continuousOn_const.mul (hx_cont.comp (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ by change -r ≤ s - τ₁; linarith [mem_Ioi.mp hs])).aestronglyMeasurable
          measurableSet_Ioi)
        (fun s hs ↦ by
          dsimp only [Pi.mul_apply, Function.comp_def, Pi.sub_apply, id_eq]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hx_bd (s - τ₁) (by linarith)) (abs_nonneg _)) hz
    have hi2 : IntegrableOn (fun s : ℝ ↦
        Complex.exp (-z * (s : ℂ)) * ((c₂ : ℂ) * x (s - τ₂))) (Ioi 0) :=
      integrableOn_cexp_neg_mul_of_bdd (by positivity : 0 ≤ |c₂| * M)
        ((continuousOn_const.mul (hx_cont.comp (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ by change -r ≤ s - τ₂; linarith [mem_Ioi.mp hs])).aestronglyMeasurable
          measurableSet_Ioi)
        (fun s hs ↦ by
          dsimp only [Pi.mul_apply, Function.comp_def, Pi.sub_apply, id_eq]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hx_bd (s - τ₂) (by linarith)) (abs_nonneg _)) hz
    have heq : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s) =
        (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₀ : ℂ) * x s)) +
        (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₁ : ℂ) * x (s - τ₁))) +
        (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₂ : ℂ) * x (s - τ₂))) := by
      have hcongr : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * f s) =
          ∫ s in Ioi (0 : ℝ),
            ((fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * ((c₀ : ℂ) * x u)) +
              (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * ((c₁ : ℂ) * x (u - τ₁))) +
             (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * ((c₂ : ℂ) * x (u - τ₂)))) s :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          dsimp only [Pi.add_apply, f]; simp only [neg_mul]; ring
      have h12 : (∫ s in Ioi (0 : ℝ),
          ((fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * ((c₀ : ℂ) * x u)) +
            (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * ((c₁ : ℂ) * x (u - τ₁)))) s) =
          (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₀ : ℂ) * x s)) +
          (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₁ : ℂ) * x (s - τ₁))) :=
        integral_add hi0 hi1
      rw [hcongr]
      exact (integral_add (hi0.add hi1) hi2).trans (congrArg (· + _) h12)
    have hc0 : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₀ : ℂ) * x s)) =
        (c₀ : ℂ) * X := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    have hc1 : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₁ : ℂ) * x (s - τ₁))) =
        (c₁ : ℂ) * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * x (s - τ₁) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    have hc2 : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * ((c₂ : ℂ) * x (s - τ₂))) =
        (c₂ : ℂ) * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) * x (s - τ₂) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    rw [heq, hc0, hc1, hc2, laplace_delay_eq hτ₁₀ hτ₁r hM hx_cont hx_bd hx_init hz,
      laplace_delay_eq hτ₂₀ hτ₂r hM hx_cont hx_bd hx_init hz]
    dsimp only [X]; ring
  have hpow_mul : z ^ (α : ℂ) * z ^ (-(α : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hz_ne, add_neg_cancel, Complex.cpow_zero]
  have hpow_inv : z ^ (α : ℂ) * z⁻¹ = z ^ ((α - 1 : ℝ) : ℂ) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hz_ne]
    congr 1; push_cast; ring
  have hmul := congrArg (z ^ (α : ℂ) * ·) hX_eq
  rw [mul_add, ← mul_assoc, hpow_inv, ← mul_assoc, hpow_mul, one_mul, hf_lap] at hmul
  change twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z * X = _
  rw [twoDelayCharPoly_apply]
  linear_combination hmul

private lemma integral_Ioc_neg_id {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ u in Ioc (-τ) 0, (u : ℂ)) = -((τ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hτ)]
  have h1 := integral_id (a := -τ) (b := 0)
  have h2 : (∫ u in (-τ)..0, (u : ℂ)) = ((∫ u in (-τ)..0, u : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [h2, h1]; push_cast; ring

private lemma integral_Ioc_neg_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ u in Ioc (-τ) 0, (u : ℂ) ^ 2) = ((τ ^ 3 / 3 : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hτ)]
  have h1 := integral_pow (a := -τ) (b := 0) 2
  have h2 : (∫ u in (-τ)..0, ((u ^ 2 : ℝ) : ℂ)) = ((∫ u in (-τ)..0, u ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have h2' : (∫ u in (-τ)..0, (u : ℂ) ^ 2) = ((∫ u in (-τ)..0, u ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using h2
  rw [h2', h1]; push_cast; ring

/-- If `twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂` has an open right-half-plane root $\mathrm{Re}(z_0) > 0$
with $0 < \alpha \le 1$ and $0 \le \tau_1, \tau_2 \le r$, then the zero equilibrium of the linear
two-delay equation is not Lyapunov stable. -/
theorem not_isFracEquilibriumLyapunovStable_of_re_pos_eq_zero
    {α c₀ c₁ c₂ τ₁ τ₂ r : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ₁₀ : 0 ≤ τ₁) (hτ₁r : τ₁ ≤ r) (hτ₂₀ : 0 ≤ τ₂) (hτ₂r : τ₂ ≤ r)
    (hroot : ∃ z₀ : ℂ, 0 < z₀.re ∧ twoDelayCharPoly α c₀ c₁ c₂ τ₁ τ₂ z₀ = 0) :
    ¬ IsFracEquilibriumLyapunovStable α r
      (twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0)) := by
  intro hstab
  have hr : 0 ≤ r := hτ₁₀.trans hτ₁r
  obtain ⟨z₀, hz₀, hchar₀⟩ := hroot
  have hz₀_ne : z₀ ≠ 0 := by intro h0; simp [h0] at hz₀
  obtain ⟨δ, hδ, hsol⟩ := (isFracEquilibriumLyapunovStable_iff _ _ _).mp hstab 1 zero_lt_one
  let F_lin := twoDelayPerturbedField c₀ c₁ c₂ τ₁ τ₂ (fun _ _ ↦ 0)
  have hF_cont : IsContinuousCausalField r F_lin :=
    (isGloballyLipschitzCausalField_twoDelayLinear (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      hτ₁₀ hτ₁r hτ₂₀ hτ₂r).isLocallyLipschitzCausalField.isContinuousCausalField
  have h_test : ∀ φ : ℝ → ℂ, ContinuousOn φ (Icc (-r) 0) →
      (∀ s ∈ Icc (-r) 0, ‖φ s‖ ≤ δ) →
      z₀ ^ ((α - 1 : ℝ) : ℂ) * φ 0 +
        (c₁ : ℂ) * Complex.exp (-z₀ * (τ₁ : ℂ)) *
          (∫ u in Ioc (-τ₁) 0, Complex.exp (-z₀ * (u : ℂ)) * φ u) +
        (c₂ : ℂ) * Complex.exp (-z₀ * (τ₂ : ℂ)) *
          (∫ u in Ioc (-τ₂) 0, Complex.exp (-z₀ * (u : ℂ)) * φ u) = 0 := by
    intro φ hφ_cont hφ_bd
    obtain ⟨x_re, hx_re_sol, hx_re_bd⟩ := hsol (fun s ↦ (φ s).re)
      (Complex.continuous_re.comp_continuousOn hφ_cont)
      fun s hs ↦ (Complex.abs_re_le_norm (φ s)).trans (hφ_bd s hs)
    obtain ⟨x_im, hx_im_sol, hx_im_bd⟩ := hsol (fun s ↦ (φ s).im)
      (Complex.continuous_im.comp_continuousOn hφ_cont)
      fun s hs ↦ (Complex.abs_im_le_norm (φ s)).trans (hφ_bd s hs)
    have hvolt_re := (isGlobalFracDelaySol_iff_eq_add_riemannLiouvilleIntegral hF_cont
      hα0 hα1 hr).mp hx_re_sol
    have hvolt_im := (isGlobalFracDelaySol_iff_eq_add_riemannLiouvilleIntegral hF_cont
      hα0 hα1 hr).mp hx_im_sol
    let x_c : ℝ → ℂ := fun t ↦ (x_re t : ℂ) + (x_im t : ℂ) * Complex.I
    have hx_c_cont : ContinuousOn x_c (Ici (-r)) :=
      (Complex.continuous_ofReal.comp_continuousOn hvolt_re.1 :
        ContinuousOn (fun t ↦ (x_re t : ℂ)) (Ici (-r))).add
        ((Complex.continuous_ofReal.comp_continuousOn hvolt_im.1 :
          ContinuousOn (fun t ↦ (x_im t : ℂ)) (Ici (-r))).mul continuousOn_const)
    have hx_c_bd : ∀ t ≥ -r, ‖x_c t‖ ≤ 2 := fun t ht ↦ by
      have h1 := norm_add_le (x_re t : ℂ) ((x_im t : ℂ) * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      linarith [hx_re_bd t ht, hx_im_bd t ht]
    have hx_c_init : ∀ t ∈ Icc (-r) 0, x_c t = φ t := fun t ht ↦ by
      apply Complex.ext <;> simp [x_c, hvolt_re.2.1 t ht, hvolt_im.2.1 t ht]
    have hx_c_volt : ∀ t ≥ 0, x_c t = φ 0 +
        ∫ s in Ioo 0 t, (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) *
          ((c₀ : ℂ) * x_c s + (c₁ : ℂ) * x_c (s - τ₁) + (c₂ : ℂ) * x_c (s - τ₂)) := by
      intro t ht
      have hre_v := hvolt_re.2.2 t ht
      have him_v := hvolt_im.2.2 t ht
      rw [MeasureTheory.riemannLiouvilleIntegral_def] at hre_v him_v
      simp only [smul_eq_mul] at hre_v him_v
      have hint_re : IntegrableOn (fun s : ℝ ↦
          ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_re) (Ioo 0 t) :=
        ContinuousOn.riemannLiouvilleIntegrable hα0
          (hF_cont.continuousOn ht (hvolt_re.1.mono Icc_subset_Ici_self) :
              ContinuousOn (fun s ↦ F_lin s x_re) (Icc 0 t))
      have hint_im : IntegrableOn (fun s : ℝ ↦
          ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_im) (Ioo 0 t) :=
        ContinuousOn.riemannLiouvilleIntegrable hα0
          (hF_cont.continuousOn ht (hvolt_im.1.mono Icc_subset_Ici_self) :
              ContinuousOn (fun s ↦ F_lin s x_im) (Icc 0 t))
      have hof_re : (∫ s in Ioo 0 t,
          (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * (F_lin s x_re : ℂ)) =
          (((∫ s in Ioo 0 t,
            ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_re) : ℝ) : ℂ) := by
        have h0 : (∫ s in Ioo 0 t,
            (((t - s) ^ (α - 1) / Real.Gamma α * F_lin s x_re : ℝ) : ℂ)) =
            (((∫ s in Ioo 0 t,
              ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_re) : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ)
        simpa only [Complex.ofReal_mul] using h0
      have hof_im : (∫ s in Ioo 0 t,
          (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * (F_lin s x_im : ℂ)) =
          (((∫ s in Ioo 0 t,
            ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_im) : ℝ) : ℂ) := by
        have h0 : (∫ s in Ioo 0 t,
            (((t - s) ^ (α - 1) / Real.Gamma α * F_lin s x_im : ℝ) : ℂ)) =
            (((∫ s in Ioo 0 t,
              ((t - s) ^ (α - 1) / Real.Gamma α) * F_lin s x_im) : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ)
        simpa only [Complex.ofReal_mul] using h0
      have hi_re_c : IntegrableOn (fun s : ℝ ↦
          (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * (F_lin s x_re : ℂ)) (Ioo 0 t) := by
        have h0 : IntegrableOn (fun s : ℝ ↦
            (((t - s) ^ (α - 1) / Real.Gamma α * F_lin s x_re : ℝ) : ℂ)) (Ioo 0 t) :=
          hint_re.ofReal
        simpa only [Complex.ofReal_mul] using h0
      have hi_im_c : IntegrableOn (fun s : ℝ ↦
          (((t - s) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) * (F_lin s x_im : ℂ)) (Ioo 0 t) := by
        have h0 : IntegrableOn (fun s : ℝ ↦
            (((t - s) ^ (α - 1) / Real.Gamma α * F_lin s x_im : ℝ) : ℂ)) (Ioo 0 t) :=
          hint_im.ofReal
        simpa only [Complex.ofReal_mul] using h0
      dsimp only [x_c]; rw [hre_v, him_v, Complex.ofReal_add, Complex.ofReal_add,
        ← hof_re, ← hof_im, add_mul, ← integral_mul_const, add_add_add_comm,
        ← integral_add hi_re_c (hi_im_c.mul_const Complex.I)]
      have h0 : ((φ 0).re : ℂ) + ((φ 0).im : ℂ) * Complex.I = φ 0 := Complex.re_add_im (φ 0)
      rw [h0]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [F_lin, twoDelayPerturbedField_apply, add_zero, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_div]
      ring
    have hid := laplace_identity_of_bdd_complex_sol hα0 hα1 hτ₁₀ hτ₁r hτ₂₀ hτ₂r zero_le_two
      hx_c_cont hx_c_bd hx_c_init hx_c_volt hz₀
    rw [hchar₀, zero_mul] at hid; exact hid.symm
  let c_sc : ℂ := ((δ / (r + 1) ^ 2 : ℝ) : ℂ)
  have hc_sc_ne : c_sc ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hδ (by positivity)).ne'
  have h_pow_test : ∀ k : ℕ, k ≤ 2 →
      z₀ ^ ((α - 1 : ℝ) : ℂ) * (if k = 0 then (1 : ℂ) else 0) +
        (c₁ : ℂ) * Complex.exp (-z₀ * (τ₁ : ℂ)) * (∫ u in Ioc (-τ₁) 0, (u : ℂ) ^ k) +
        (c₂ : ℂ) * Complex.exp (-z₀ * (τ₂ : ℂ)) * (∫ u in Ioc (-τ₂) 0, (u : ℂ) ^ k) = 0 := by
    intro k hk
    let φk : ℝ → ℂ := fun u ↦ c_sc * (u : ℂ) ^ k * Complex.exp (z₀ * (u : ℂ))
    have hφk_cont : ContinuousOn φk (Icc (-r) 0) :=
      Continuous.continuousOn (by fun_prop)
    have hφk_bd : ∀ s ∈ Icc (-r) 0, ‖φk s‖ ≤ δ := fun s hs ↦ by
      dsimp only [φk, c_sc]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hδ.le (by positivity)),
        norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (z₀ * (s : ℂ)).re = z₀.re * s by simp [Complex.mul_re]]
      have hs_abs : |s| ≤ r + 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hpow_le : |s| ^ k ≤ (r + 1) ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg s) hs_abs k).trans
          (pow_le_pow_right₀ (by linarith) hk)
      have hexp_le : Real.exp (z₀.re * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      calc (δ / (r + 1) ^ 2) * |s| ^ k * Real.exp (z₀.re * s)
          ≤ (δ / (r + 1) ^ 2) * (r + 1) ^ 2 * 1 := by gcongr
        _ = δ := by field_simp [(by positivity : (r + 1 : ℝ) ^ 2 ≠ 0)]
    have hk_eq := h_test φk hφk_cont hφk_bd
    have h0_eval : φk 0 = c_sc * (if k = 0 then (1 : ℂ) else 0) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [φk]
      · simp [φk, hk0]
    have hint_eval : ∀ τ : ℝ, (∫ u in Ioc (-τ) 0, Complex.exp (-z₀ * (u : ℂ)) * φk u) =
        c_sc * ∫ u in Ioc (-τ) 0, (u : ℂ) ^ k := fun τ ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      dsimp only [φk]
      calc Complex.exp (-z₀ * (u : ℂ)) * (c_sc * (u : ℂ) ^ k * Complex.exp (z₀ * (u : ℂ)))
          = c_sc * (u : ℂ) ^ k * (Complex.exp (-z₀ * (u : ℂ)) * Complex.exp (z₀ * (u : ℂ))) := by
              ring
        _ = c_sc * (u : ℂ) ^ k := by
              rw [← Complex.exp_add, show -z₀ * (u : ℂ) + z₀ * (u : ℂ) = 0 by ring,
                Complex.exp_zero, mul_one]
    rw [h0_eval, hint_eval τ₁, hint_eval τ₂] at hk_eq
    have hfac : c_sc * (z₀ ^ ((α - 1 : ℝ) : ℂ) * (if k = 0 then (1 : ℂ) else 0) +
        (c₁ : ℂ) * Complex.exp (-z₀ * (τ₁ : ℂ)) * (∫ u in Ioc (-τ₁) 0, (u : ℂ) ^ k) +
        (c₂ : ℂ) * Complex.exp (-z₀ * (τ₂ : ℂ)) * (∫ u in Ioc (-τ₂) 0, (u : ℂ) ^ k)) = 0 := by
      linear_combination hk_eq
    exact (mul_eq_zero.mp hfac).resolve_left hc_sc_ne
  have h0 := h_pow_test 0 (by decide)
  have h1 := h_pow_test 1 (by decide)
  have h2 := h_pow_test 2 (by decide)
  have hi0 : ∀ τ : ℝ, 0 ≤ τ → (∫ _ in Ioc (-τ) 0, (1 : ℂ)) = (τ : ℂ) := fun τ hτ ↦ by
    rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hτ), intervalIntegral.integral_const,
      sub_neg_eq_add, zero_add, Complex.real_smul, mul_one]
  simp only [pow_zero, ↓reduceIte, mul_one, hi0 τ₁ hτ₁₀, hi0 τ₂ hτ₂₀] at h0
  simp only [pow_one, one_ne_zero, ↓reduceIte, mul_zero, zero_add,
    integral_Ioc_neg_id hτ₁₀, integral_Ioc_neg_id hτ₂₀] at h1
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_add,
    integral_Ioc_neg_sq hτ₁₀, integral_Ioc_neg_sq hτ₂₀] at h2
  let u₁ : ℂ := (c₁ : ℂ) * (τ₁ : ℂ) * Complex.exp (-z₀ * (τ₁ : ℂ))
  let u₂ : ℂ := (c₂ : ℂ) * (τ₂ : ℂ) * Complex.exp (-z₀ * (τ₂ : ℂ))
  have hu_lin : u₁ * (τ₁ : ℂ) + u₂ * (τ₂ : ℂ) = 0 := by
    have h1' : -((2 : ℂ)⁻¹) * (u₁ * (τ₁ : ℂ) + u₂ * (τ₂ : ℂ)) = 0 := by
      convert h1 using 1; dsimp only [u₁, u₂]; push_cast; ring
    exact (mul_eq_zero.mp h1').resolve_left (neg_ne_zero.mpr (inv_ne_zero two_ne_zero))
  have hu_quad : u₁ * (τ₁ : ℂ) ^ 2 + u₂ * (τ₂ : ℂ) ^ 2 = 0 := by
    have h2' : ((3 : ℂ)⁻¹) * (u₁ * (τ₁ : ℂ) ^ 2 + u₂ * (τ₂ : ℂ) ^ 2) = 0 := by
      convert h2 using 1; dsimp only [u₁, u₂]; push_cast; ring
    exact (mul_eq_zero.mp h2').resolve_left (inv_ne_zero (by norm_num))
  have hu_sum : u₁ + u₂ = 0 := by
    by_cases hτ₁_zero : (τ₁ : ℂ) = 0
    · have hu₁0 : u₁ = 0 := by simp [u₁, hτ₁_zero]
      rw [hu₁0, zero_mul, zero_add] at hu_lin
      rcases mul_eq_zero.mp hu_lin with hu₂0 | hτ₂0
      · simp [hu₁0, hu₂0]
      · simp [u₁, u₂, hτ₁_zero, hτ₂0]
    · by_cases hτ_eq : (τ₁ : ℂ) = (τ₂ : ℂ)
      · rw [← hτ_eq] at hu_lin
        have hfac : (u₁ + u₂) * (τ₁ : ℂ) = 0 := by linear_combination hu_lin
        exact (mul_eq_zero.mp hfac).resolve_right hτ₁_zero
      · have hdiff : (τ₁ : ℂ) - (τ₂ : ℂ) ≠ 0 := sub_ne_zero.mpr hτ_eq
        have hu₁_eq : u₁ * (τ₁ : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ)) = 0 := by
          linear_combination hu_quad - (τ₂ : ℂ) * hu_lin
        have hu₁0 : u₁ = 0 :=
          Or.resolve_right (mul_eq_zero.mp (Or.resolve_right (mul_eq_zero.mp hu₁_eq) hdiff))
            hτ₁_zero
        rw [hu₁0, zero_mul, zero_add] at hu_lin
        rcases mul_eq_zero.mp hu_lin with hu₂0 | hτ₂0
        · simp [hu₁0, hu₂0]
        · simp [u₁, u₂, hu₁0, hτ₂0]
  have hpow0 : z₀ ^ ((α - 1 : ℝ) : ℂ) = 0 := by
    have h0' : z₀ ^ ((α - 1 : ℝ) : ℂ) + u₁ + u₂ = 0 := by
      convert h0 using 1; dsimp only [u₁, u₂]; ring
    linear_combination h0' - hu_sum
  rw [Complex.cpow_def_of_ne_zero hz₀_ne] at hpow0
  exact Complex.exp_ne_zero _ hpow0

/-- Single-delay specialization of `not_isFracEquilibriumLyapunovStable_of_re_pos_eq_zero`. -/
theorem not_isFracEquilibriumLyapunovStable_singleDelay_of_re_pos_eq_zero
    {α a b τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hroot : ∃ z₀ : ℂ, 0 < z₀.re ∧ singleDelayCharPoly α a b τ z₀ = 0) :
    ¬ IsFracEquilibriumLyapunovStable α τ
      (twoDelayPerturbedField a b 0 τ 0 (fun _ _ ↦ 0)) := by
  refine not_isFracEquilibriumLyapunovStable_of_re_pos_eq_zero hα0 hα1 hτ (le_refl τ)
    le_rfl hτ ?_
  obtain ⟨z₀, hz₀, hchar⟩ := hroot
  refine ⟨z₀, hz₀, ?_⟩
  rw [twoDelayCharPoly_apply]
  rw [singleDelayCharPoly_apply] at hchar
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  exact hchar

/-- In the single-delay instability region $b > -a$ ($\tau \ge 0$, $0 < \alpha \le 1$), the zero
equilibrium is not Lyapunov stable. -/
theorem not_isFracEquilibriumLyapunovStable_singleDelay_of_gt
    {α a b τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : -a < b) (hτ : 0 ≤ τ) :
    ¬ IsFracEquilibriumLyapunovStable α τ
      (twoDelayPerturbedField a b 0 τ 0 (fun _ _ ↦ 0)) := by
  obtain ⟨x, hx, hchar⟩ := exists_pos_real_singleDelayCharPoly_eq_zero_of_gt hα0 hα1 hab hτ
  exact not_isFracEquilibriumLyapunovStable_singleDelay_of_re_pos_eq_zero hα0 hα1 hτ
    ⟨(x : ℂ), by simpa using hx, hchar⟩

/-- For $b < -|a|$ and $\tau > \tau_{\mathrm{cr}}$, the single-delay zero equilibrium is not
Lyapunov stable. -/
theorem not_isFracEquilibriumLyapunovStable_singleDelay_of_critTau_lt
    {α a b τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|)
    (hτ : singleDelayCritTau α a b < τ) :
    ¬ IsFracEquilibriumLyapunovStable α τ
      (twoDelayPerturbedField a b 0 τ 0 (fun _ _ ↦ 0)) := by
  have hτ0 : 0 ≤ τ := (singleDelayCritTau_pos hα0 hα1 hb).le.trans hτ.le
  exact not_isFracEquilibriumLyapunovStable_singleDelay_of_re_pos_eq_zero hα0 hα1 hτ0
    (exists_re_pos_singleDelayCharPoly_eq_zero_of_gt hα0 hα1 hb hτ)

/-- For $a < b < -a$ (which forces $a < 0$), the single-delay zero equilibrium is globally
asymptotically stable for all $\tau \ge 0$. -/
theorem isGloballyAsympStable_singleDelay_of_abs_lt
    {α a b τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hab1 : a < b) (hab2 : b < -a)
    (hτ : 0 ≤ τ) :
    IsFracEquilibriumGloballyAsympStable α τ
      (twoDelayPerturbedField a b 0 τ 0 (fun _ _ ↦ 0)) := by
  have hdom : |b| + |(0 : ℝ)| < -a := by
    rw [abs_zero, add_zero, abs_lt]; exact ⟨by linarith, hab2⟩
  exact isGloballyAsympStable_of_diagDom hα0 hα1 hτ (le_refl τ) le_rfl hτ hdom

end LaplaceInstabilityBridge

end FractionalDelayDifferential
