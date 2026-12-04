module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Karamata's Abelian Theorem for Laplace Integrals

Building on `PaperLib.Analysis.Asymptotics.RegularVariation` and
`TauCeti.MeasureTheory.Integral.RpowLaplace`, this module proves global Laplace integrability and
Karamata's Abelian theorem for Laplace integrals $\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$
as $s \to 0^+$ when $f(t) \sim t^\rho L(t)$ ($\rho > -1$) for a Borel measurable slowly varying
function $L$, as well as the direct form for regularly varying functions.

## Main declarations

- `Asymptotics.IsSlowlyVarying.integrableOn_exp_neg_mul_of_isBigO`: global Laplace integrability on
  $(0, \infty)$ for a locally integrable function on $[0, \infty)$ dominated by $t^\rho L(t)$ at
  $+\infty$.
- `Asymptotics.IsSlowlyVarying.tendsto_integral_exp_neg_mul_div`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_integral_exp_neg_mul`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_exp_neg_mul`: Karamata's Abelian theorem
  for Laplace integrals on $(0, \infty)$ as $s \to 0^+$ when $\rho > -1$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### Karamata's Abelian Theorem for Laplace Integrals -/

private lemma isEquivalent_of_tendsto_div_const {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) :
    f ~[l] (fun x ↦ c * g x) := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 := h.div_const c
  rw [div_self hc] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm (g x) c]

/-- Global Laplace integrability on $(0, \infty)$ for a locally integrable function on $[0, \infty)$
dominated at $+\infty$ by $t^\rho L(t)$ for a Borel measurable slowly varying function $L$. -/
theorem IsSlowlyVarying.integrableOn_exp_neg_mul_of_isBigO {L f : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hfO : f =O[atTop] (fun t ↦ t ^ ρ * L t)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
  obtain ⟨M, hM_pos, hM_ev⟩ := hfO.exists_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (isBigOWith_iff.mp hM_ev)
  obtain ⟨T₂, _, hpos_L, hpot_L⟩ := hL.exists_potter_bound hmeas one_lt_two zero_lt_one
  let T₀ : ℝ := max 1 (max T₁ T₂)
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hT₀_T₂ : T₂ ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  rw [(Ioc_union_Ioi_eq_Ioi hT₀_pos.le).symm]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · have hf_int : IntegrableOn f (Ioc 0 T₀) volume :=
      (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine hf_int.norm.mono' (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
      hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  · let a : ℝ := max 1 (ρ + 2)
    have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    have h_dom : IntegrableOn
        (fun t : ℝ ↦ (M * (2 * L T₀ / T₀)) * (t ^ (a - 1) * Real.exp (-(s * t))))
        (Ioi T₀) volume := ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha_pos hs).mono_set
      (Ioi_subset_Ioi hT₀_pos.le)).const_mul _
    refine h_dom.mono' (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
      (hloc.mono_set ((Ioi_subset_Ioi hT₀_pos.le).trans
        Ioi_subset_Ici_self)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_T₀ : T₀ ≤ t := ht.le
    have ht_one : 1 ≤ t := (le_max_left _ _).trans ht_T₀
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_one
    have h_ft := hT₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht_T₀)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos ρ)
      (hpos_L t (hT₀_T₂.trans ht_T₀)))] at h_ft
    have h_pot := hpot_L T₀ hT₀_T₂ t (hT₀_T₂.trans ht_T₀)
    rw [max_rpow_eq_of_one_le ((one_le_div hT₀_pos).mpr ht_T₀) zero_lt_one, Real.rpow_one] at h_pot
    have hLT₀_pos : 0 < L T₀ := hpos_L T₀ hT₀_T₂
    have hLt_le : L t ≤ 2 * (t / T₀) * L T₀ := (div_le_iff₀ hLT₀_pos).mp h_pot
    have h_rpow_le : t ^ (ρ + 1) ≤ t ^ (a - 1) := Real.rpow_le_rpow_of_exponent_le ht_one
      (by dsimp only [a]; linarith [le_max_right 1 (ρ + 2)])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
    calc Real.exp (-(s * t)) * |f t|
        ≤ Real.exp (-(s * t)) * (M * (t ^ ρ * (2 * (t / T₀) * L T₀))) :=
          mul_le_mul_of_nonneg_left (h_ft.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLt_le (Real.rpow_nonneg ht_pos.le ρ)) hM_pos.le))
            (Real.exp_nonneg _)
      _ = (M * (2 * L T₀ / T₀)) * (t ^ (ρ + 1) * Real.exp (-(s * t))) := by
          rw [Real.rpow_add_one ht_pos.ne']; ring
      _ ≤ (M * (2 * L T₀ / T₀)) * (t ^ (a - 1) * Real.exp (-(s * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_rpow_le (Real.exp_nonneg _))
            (by positivity)

private lemma tendsto_laplace_tail_div {L f : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ρ C T₀ M : ℝ} (hρ : -1 < ρ) (hT₀_pos : 0 < T₀)
    (hpos_L : ∀ x ≥ T₀, 0 < L x)
    (hpot_L : ∀ x ≥ T₀, ∀ y ≥ T₀, L y / L x ≤ 2 * max ((y / x) ^ ((ρ + 1) / 2))
      ((y / x) ^ (-((ρ + 1) / 2))))
    (hf_bound : ∀ t ≥ T₀, |f t| ≤ M * (t ^ ρ * L t)) (hM : 0 ≤ M)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hfO : f =O[atTop] (fun t ↦ t ^ ρ * L t))
    (hlim : Tendsto (fun t ↦ f t / (t ^ ρ * L t)) atTop (𝓝 C)) :
    Tendsto (fun s : ℝ ↦
      (∫ t in Ioi T₀, Real.exp (-s * t) * f t) / (s ^ (-(ρ + 1)) * L s⁻¹))
      (𝓝[>] 0) (𝓝 (C * Real.Gamma (ρ + 1))) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  let δ : ℝ := (ρ + 1) / 2
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun s u ↦
    (Ioi (s * T₀)).indicator (fun u ↦ Real.exp (-u) * f (u / s) / (s ^ (-ρ) * L s⁻¹)) u
  let bound : ℝ → ℝ := fun u ↦
    2 * M * (u ^ (ρ - δ) * Real.exp (-(1 * u)) + u ^ (ρ + δ) * Real.exp (-(1 * u)))
  have h_bound_int : Integrable bound μ := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (ρ - δ) * Real.exp (-(1 * u))) (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ρ - δ + 1)
        (by dsimp only [δ]; linarith) zero_lt_one).congr_fun
          (fun u _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (ρ + δ) * Real.exp (-(1 * u))) (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ρ + δ + 1)
        (by dsimp only [δ]; linarith) zero_lt_one).congr_fun
          (fun u _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
    exact (h1.add h2).const_mul (2 * M)
  have hF_meas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h_int_T₀ := (hL.integrableOn_exp_neg_mul_of_isBigO hmeas hloc hfO hs).mono_set
      (Ioi_subset_Ioi hT₀_pos.le)
    have h_comp : IntegrableOn
        (fun u ↦ Real.exp (-s * (s⁻¹ * u)) * f (s⁻¹ * u) / (s ^ (-ρ) * L s⁻¹))
        (Ioi (s * T₀)) volume :=
      ((integrableOn_Ioi_comp_mul_left_iff (fun t ↦ Real.exp (-s * t) * f t) (s * T₀)
        (inv_pos.mpr hs)).mpr (by rwa [inv_mul_cancel_left₀ hs.ne'])).div_const _
    have h_congr : IntegrableOn (fun u ↦ Real.exp (-u) * f (u / s) / (s ^ (-ρ) * L s⁻¹))
        (Ioi (s * T₀)) volume := h_comp.congr_fun (fun u _ ↦ by
      dsimp only; rw [div_eq_inv_mul u s]; congr 3; field_simp [hs.ne']) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr h_congr).aestronglyMeasurable.restrict
  have hF_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, ‖F s u‖ ≤ bound u := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop T₀)] with s (hs : 0 < s) hs_inv
    have hLs_pos : 0 < L s⁻¹ := hpos_L s⁻¹ hs_inv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    dsimp only [F, bound]
    by_cases h_mem : s * T₀ < u
    · rw [indicator_of_mem (s := Ioi (s * T₀)) h_mem]
      have hus_T₀ : T₀ ≤ u / s := (le_div_iff₀ hs).mpr (by linarith)
      have h_pot := hpot_L s⁻¹ hs_inv (u / s) hus_T₀
      rw [div_eq_mul_inv (u / s), inv_inv, div_mul_cancel₀ u hs.ne'] at h_pot
      have h_max_le : max (u ^ δ) (u ^ (-δ)) ≤ u ^ (-δ) + u ^ δ := by
        rcases max_choice (u ^ δ) (u ^ (-δ)) with hm | hm <;> rw [hm] <;>
          linarith [Real.rpow_pos_of_pos hu_pos δ, Real.rpow_pos_of_pos hu_pos (-δ)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs _) hLs_pos)]
      have h_id : (u / s) ^ ρ / s ^ (-ρ) = u ^ ρ := by
        rw [Real.div_rpow hu_pos.le hs.le, Real.rpow_neg hs.le, div_inv_eq_mul,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs ρ).ne']
      calc Real.exp (-u) * |f (u / s)| / (s ^ (-ρ) * L s⁻¹)
          ≤ Real.exp (-u) * (M * ((u / s) ^ ρ * L (u / s))) / (s ^ (-ρ) * L s⁻¹) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf_bound _ hus_T₀)
              (Real.exp_nonneg _)) (mul_pos (Real.rpow_pos_of_pos hs _) hLs_pos).le
        _ = M * Real.exp (-u) * ((u / s) ^ ρ / s ^ (-ρ)) * (L (u / s) / L s⁻¹) := by ring
        _ ≤ M * Real.exp (-u) * u ^ ρ * (2 * (u ^ (-δ) + u ^ δ)) := by
            rw [h_id]; exact mul_le_mul_of_nonneg_left
              (h_pot.trans (mul_le_mul_of_nonneg_left h_max_le two_pos.le)) (by positivity)
        _ = 2 * M * (u ^ (ρ - δ) * Real.exp (-(1 * u)) + u ^ (ρ + δ) * Real.exp (-(1 * u))) := by
            rw [one_mul, show M * Real.exp (-u) * u ^ ρ * (2 * (u ^ (-δ) + u ^ δ)) =
              2 * M * ((u ^ ρ * u ^ (-δ)) * Real.exp (-u) + (u ^ ρ * u ^ δ) * Real.exp (-u))
              by ring, ← Real.rpow_add hu_pos, ← sub_eq_add_neg, ← Real.rpow_add hu_pos]
    · rw [indicator_of_notMem (s := Ioi (s * T₀)) h_mem, norm_zero]; positivity
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun s ↦ F s u) (𝓝[>] 0) (𝓝 (C * (u ^ ρ * Real.exp (-u)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hus_top : Tendsto (fun s : ℝ ↦ u / s) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu_pos
    have h_L_lim : Tendsto (fun s : ℝ ↦ L (u / s) / L s⁻¹) (𝓝[>] 0) (𝓝 1) :=
      ((hL.tendsto_div hu_pos).comp tendsto_inv_nhdsGT_zero).congr fun s ↦
        congr_arg (fun x ↦ L x / L s⁻¹) (div_eq_mul_inv u s).symm
    have h_prod := ((tendsto_const_nhds (x := u ^ ρ * Real.exp (-u))).mul
      (hlim.comp hus_top)).mul h_L_lim
    rw [mul_one, mul_comm (u ^ ρ * Real.exp (-u)) C] at h_prod
    have h0 : Tendsto (fun s : ℝ ↦ s * T₀) (𝓝[>] 0) (𝓝 (0 * T₀)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul_const T₀
    rw [zero_mul] at h0
    refine h_prod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds hu_pos),
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop T₀)] with s (hs : 0 < s) h_lt hs_inv
    dsimp only [F]; rw [indicator_of_mem (s := Ioi (s * T₀)) h_lt]
    have hLus_ne := (hpos_L (u / s) ((le_div_iff₀ hs).mpr (by linarith))).ne'
    change u ^ ρ * Real.exp (-u) * (f (u / s) / ((u / s) ^ ρ * L (u / s))) *
      (L (u / s) / L s⁻¹) = Real.exp (-u) * f (u / s) / (s ^ (-ρ) * L s⁻¹)
    rw [Real.div_rpow hu_pos.le hs.le, Real.rpow_neg hs.le]
    field_simp [(Real.rpow_pos_of_pos hu_pos ρ).ne', (Real.rpow_pos_of_pos hs ρ).ne',
      hLus_ne, (hpos_L s⁻¹ hs_inv).ne']
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
  have h_int_eval : ∫ u, C * (u ^ ρ * Real.exp (-u)) ∂μ = C * Real.Gamma (ρ + 1) := by
    change ∫ u in Ioi (0 : ℝ), C * (u ^ ρ * Real.exp (-u)) = C * Real.Gamma (ρ + 1)
    have hγ := Real.integral_rpow_mul_exp_neg_mul_Ioi hρ1 zero_lt_one
    rw [add_sub_cancel_right, div_one, Real.one_rpow, one_mul] at hγ
    have h_eq : ∫ u in Ioi (0 : ℝ), u ^ ρ * Real.exp (-u) =
        ∫ u in Ioi (0 : ℝ), u ^ ρ * Real.exp (-(1 * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [one_mul]
    rw [integral_const_mul, h_eq, hγ]
  rw [h_int_eval] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  change ∫ u in Ioi (0 : ℝ), F s u =
    (∫ t in Ioi T₀, Real.exp (-s * t) * f t) / (s ^ (-(ρ + 1)) * L s⁻¹)
  dsimp only [F]
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (mul_pos hs hT₀_pos).le)]
  have h_cov := integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * f (u / s) / (s ^ (-ρ) * L s⁻¹)) T₀ hs
  rw [smul_eq_mul] at h_cov; rw [← h_cov]
  have h_congr : ∫ t in Ioi T₀, Real.exp (-(s * t)) * f (s * t / s) / (s ^ (-ρ) * L s⁻¹) =
      (∫ t in Ioi T₀, Real.exp (-s * t) * f t) / (s ^ (-ρ) * L s⁻¹) := by
    rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_div_cancel_left₀ t hs.ne', neg_mul]
  rw [h_congr, show -(ρ + 1) = -1 + -ρ by ring, Real.rpow_add hs, Real.rpow_neg_one]
  field_simp [hs.ne']

/-- Karamata's Abelian Theorem for Laplace integrals: if $L$ is Borel measurable and slowly varying
at $+\infty$, $\rho > -1$, $f$ is locally integrable on $[0, \infty)$, and
$\lim_{t \to +\infty} f(t) / (t^\rho L(t)) = C$, then
$\lim_{s \to 0^+} (\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t) / (s^{-(\rho + 1)} L(s^{-1}))
= C \Gamma(\rho + 1)$. -/
theorem IsSlowlyVarying.tendsto_integral_exp_neg_mul_div {L f : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ C : ℝ} (hρ : -1 < ρ)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hlim : Tendsto (fun t ↦ f t / (t ^ ρ * L t)) atTop (𝓝 C)) :
    Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * f t) / (s ^ (-(ρ + 1)) * L s⁻¹))
      (𝓝[>] 0) (𝓝 (C * Real.Gamma (ρ + 1))) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds C zero_lt_one))
  obtain ⟨T₂, _, hpos_L, hpot_L⟩ := hL.exists_potter_bound hmeas one_lt_two (half_pos hρ1)
  let T₀ : ℝ := max 1 (max T₁ T₂)
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hT₀_T₂ : T₂ ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  let M : ℝ := |C| + 1
  have hf_bound : ∀ t ≥ T₀, |f t| ≤ M * (t ^ ρ * L t) := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hLt_pos : 0 < L t := hpos_L t (hT₀_T₂.trans ht)
    have hd := hT₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
    rw [Real.dist_eq] at hd
    have h_abs : |f t / (t ^ ρ * L t)| ≤ M := by
      dsimp only [M]; linarith [abs_sub_abs_le_abs_sub (f t / (t ^ ρ * L t)) C]
    rw [abs_div, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos ρ) hLt_pos)] at h_abs
    exact (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos ht_pos ρ) hLt_pos)).mp h_abs
  have hfO : f =O[atTop] (fun t ↦ t ^ ρ * L t) := (isBigOWith_iff.mpr <| by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos
      (Real.rpow_pos_of_pos (hT₀_pos.trans_le ht) ρ) (hpos_L t (hT₀_T₂.trans ht)))]
    exact hf_bound t ht).isBigO
  have h_head : Tendsto (fun s : ℝ ↦
      (∫ t in Ioc 0 T₀, Real.exp (-s * t) * f t) / (s ^ (-(ρ + 1)) * L s⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hf_int : IntegrableOn f (Ioc 0 T₀) volume :=
      (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have h_den : Tendsto (fun s : ℝ ↦ s ^ (-(ρ + 1)) * L s⁻¹) (𝓝[>] 0) atTop :=
      ((hL.tendsto_rpow_mul_atTop hmeas hρ1).comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          dsimp only [Function.comp_apply]; rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le])
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := ∫ t in Ioc 0 T₀, |f t|)).div_atTop h_den)
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop T₀)] with s (hs : 0 < s) hs_inv
    have h_den_pos : 0 < s ^ (-(ρ + 1)) * L s⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos hs _) (hpos_L s⁻¹ (hT₀_T₂.trans hs_inv))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h_den_pos]
    refine div_le_div_of_nonneg_right ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (((hL.integrableOn_exp_neg_mul_of_isBigO hmeas hloc hfO hs).mono_set
        Ioc_subset_Ioi_self).norm) hf_int.norm measurableSet_Ioc fun t ht ↦ ?_)) h_den_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have h_tail := tendsto_laplace_tail_div hL hmeas hρ hT₀_pos
    (fun x hx ↦ hpos_L x (hT₀_T₂.trans hx))
    (fun x hx y hy ↦ hpot_L x (hT₀_T₂.trans hx) y (hT₀_T₂.trans hy))
    hf_bound (by positivity) hloc hfO hlim
  have h_sum := h_head.add h_tail
  rw [zero_add] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hint := hL.integrableOn_exp_neg_mul_of_isBigO hmeas hloc hfO hs
  rw [← Ioc_union_Ioi_eq_Ioi hT₀_pos.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi hT₀_pos.le)), add_div]

/-- Asymptotic-equivalence form of Karamata's Abelian Theorem for $f \sim t^\rho L(t)$
($\rho > -1$). -/
theorem IsSlowlyVarying.isEquivalent_integral_exp_neg_mul {L f : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : -1 < ρ)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hfeq : f ~[atTop] (fun t ↦ t ^ ρ * L t)) :
    (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      (fun s ↦ Real.Gamma (ρ + 1) * s ^ (-(ρ + 1)) * L s⁻¹) := by
  have hg_ne : ∀ᶠ t in atTop, t ^ ρ * L t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with t ht hLt
    exact mul_ne_zero (Real.rpow_pos_of_pos ht ρ).ne' hLt
  have hab := hL.tendsto_integral_exp_neg_mul_div hmeas hρ hloc
    ((isEquivalent_iff_tendsto_one hg_ne).mp hfeq)
  rw [one_mul] at hab
  exact (isEquivalent_of_tendsto_div_const (Real.Gamma_pos_of_pos (by linarith)).ne' hab).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun s ↦ by ring)

/-- Karamata's Abelian Theorem for a Borel measurable regularly varying function $f$ of index
$\rho > -1$ that is locally integrable on $[0, \infty)$:
$\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t \sim \Gamma(\rho + 1) s^{-1} f(s^{-1})$ as
$s \to 0^+$. -/
theorem IsRegularlyVarying.isEquivalent_integral_exp_neg_mul {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : -1 < ρ)
    (hloc : LocallyIntegrableOn f (Ici 0) volume) :
    (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      (fun s ↦ Real.Gamma (ρ + 1) * s⁻¹ * f s⁻¹) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-ρ) * f t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  have hfeq : f ~[atTop] (fun t ↦ t ^ ρ * L t) := EventuallyEq.isEquivalent <|
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  refine (hL.isEquivalent_integral_exp_neg_mul ((measurable_id.pow_const (-ρ)).mul hmeas) hρ hloc
    hfeq).trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [L]
  have hs_pow : s ^ (-(ρ + 1)) * (s⁻¹) ^ (-ρ) = s⁻¹ := by
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_add hs,
      show -(ρ + 1) + ρ = -1 by ring, Real.rpow_neg_one]
  calc Real.Gamma (ρ + 1) * s ^ (-(ρ + 1)) * ((s⁻¹) ^ (-ρ) * f s⁻¹)
      = Real.Gamma (ρ + 1) * (s ^ (-(ρ + 1)) * (s⁻¹) ^ (-ρ)) * f s⁻¹ := by ring
    _ = Real.Gamma (ρ + 1) * s⁻¹ * f s⁻¹ := by rw [hs_pow]

end Asymptotics
