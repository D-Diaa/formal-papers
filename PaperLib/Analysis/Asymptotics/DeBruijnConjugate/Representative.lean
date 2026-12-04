module

public import PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Strictly Monotone Regularly Varying Representatives and Composition Stability

This module supplements `PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic` and
`PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Quantile` with:

1. **Composition stability under asymptotic equivalence**: if $f$ is Borel measurable and regularly
   varying of index $\rho$ at $+\infty$, $g_1 \sim g_2$, and $g_2(x) \to +\infty$, then
   $f(g_1(x)) \sim f(g_2(x))$; if $L$ is Borel measurable and slowly varying and
   $g(x) / x \to c > 0$, then $L(g(x)) / L(x) \to 1$.
2. **Continuous strictly monotone regularly varying representatives**: if $L$ is Borel measurable
   and slowly varying at $+\infty$ and $\rho > 0$, then there exists a globally nondecreasing
   function $f \colon \mathbb{R} \to \mathbb{R}$ that is continuous, strictly increasing, and
   strictly positive on $(0, \infty)$ with $f(x) \to 0$ as $x \to 0^+$, $f(x) \to +\infty$ as
   $x \to +\infty$, $f \in RV_\rho$, and $f(x) \sim x^\rho L(x)$ as $x \to +\infty$.
3. **Two-sided generalized inverse identities and the canonical representative `deBruijnRep`**:
   exact left/right inverse and global monotonicity properties of `generalizedInverse` for
   continuous strictly increasing functions from $(0, \infty)$ onto $(0, \infty)$, together with
   the canonical representative `Asymptotics.deBruijnRep L` of $x \mapsto x L(x)$ (totalized to
   `id` outside the measurable slowly varying domain).

## Main declarations

- `Asymptotics.IsRegularlyVarying.comp_isEquivalent`,
  `Asymptotics.IsSlowlyVarying.comp_isEquivalent`,
  `Asymptotics.IsSlowlyVarying.tendsto_div_comp`: composition stability of measurable regularly
  and slowly varying functions under asymptotic equivalence.
- `Asymptotics.IsSlowlyVarying.exists_isEquivalent_continuous_strictMonoOn_rpow_mul`:
  continuous strictly increasing regularly varying representative $f(x) \sim x^\rho L(x)$ for
  $\rho > 0$.
- `Asymptotics.generalizedInverse_pos_of_continuousOn`,
  `Asymptotics.apply_generalizedInverse_of_continuousOn`,
  `Asymptotics.generalizedInverse_apply_of_strictMonoOn`,
  `Asymptotics.monotone_generalizedInverse_of_strictMonoOn`: exact two-sided inverse properties of
  `generalizedInverse` for continuous strictly increasing functions from $(0, \infty)$ onto
  $(0, \infty)$.
- `Asymptotics.IsDeBruijnConjugate.tendsto_mul_comp`: left composition limit projection from
  `IsDeBruijnConjugate`.
- `Asymptotics.deBruijnRep`, `Asymptotics.deBruijnRep_eq_id_of_not`,
  `Asymptotics.continuousOn_deBruijnRep`, `Asymptotics.strictMonoOn_deBruijnRep`,
  `Asymptotics.monotone_deBruijnRep`, `Asymptotics.measurable_deBruijnRep`,
  `Asymptotics.deBruijnRep_pos`, `Asymptotics.tendsto_deBruijnRep_nhdsGT_zero`,
  `Asymptotics.tendsto_deBruijnRep_atTop`,
  `Asymptotics.IsSlowlyVarying.isRegularlyVarying_deBruijnRep`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_deBruijnRep`: canonical continuous strictly increasing
  representative of $x \mapsto x L(x)$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Composition Stability and Continuous Strictly Monotone Representatives -/

/-- Composition stability of Borel measurable regularly varying functions under asymptotic
equivalence: if $f$ is measurable and regularly varying of index $\rho$, $g_1 \sim g_2$, and
$g_2(x) \to +\infty$, then $f(g_1(x)) \sim f(g_2(x))$ as $x \to +\infty$. -/
theorem IsRegularlyVarying.comp_isEquivalent {f g₁ g₂ : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hg : g₁ ~[atTop] g₂)
    (hg₂ : Tendsto g₂ atTop atTop) :
    (fun x ↦ f (g₁ x)) ~[atTop] (fun x ↦ f (g₂ x)) := by
  have hrat : Tendsto (fun x ↦ g₁ x / g₂ x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg₂.eventually_ne_atTop 0)).mp hg
  have hpow : Tendsto (fun x ↦ (g₁ x / g₂ x) ^ ρ) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.comp hrat
    simpa only [Function.comp_def, Real.one_rpow] using h
  have huct := hf.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2) (b := 2)
  have hdiff : Tendsto (fun x ↦ f (g₁ x) / f (g₂ x) - (g₁ x / g₂ x) ^ ρ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp huct ε hε)
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      (hg₂.eventually (eventually_ge_atTop (max Y 1))).and <|
        hrat.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨hg₂_ge, hmem⟩ := hX x hx
    have hg₂_pos : 0 < g₂ x := zero_lt_one.trans_le ((le_max_right Y 1).trans hg₂_ge)
    have hstep := hY (g₂ x) ((le_max_left Y 1).trans hg₂_ge) (g₁ x / g₂ x) hmem
    rw [div_mul_cancel₀ _ hg₂_pos.ne', Real.dist_eq, abs_sub_comm] at hstep
    simpa only [Real.dist_eq, sub_zero] using hstep
  refine isEquivalent_of_tendsto_one ?_
  simpa only [zero_add] using (hdiff.add hpow).congr fun x ↦ by
    dsimp only [Pi.div_apply]; ring

/-- Composition stability of Borel measurable slowly varying functions under asymptotic
equivalence: if $L$ is measurable and slowly varying, $g_1 \sim g_2$, and $g_2(x) \to +\infty$,
then $L(g_1(x)) \sim L(g_2(x))$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.comp_isEquivalent {L g₁ g₂ : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) (hg : g₁ ~[atTop] g₂) (hg₂ : Tendsto g₂ atTop atTop) :
    (fun x ↦ L (g₁ x)) ~[atTop] (fun x ↦ L (g₂ x)) :=
  hL.isRegularlyVarying.comp_isEquivalent hmeas hg hg₂

/-- Composition stability of Borel measurable slowly varying functions along $g(x) / x \to c > 0$:
if $L$ is measurable and slowly varying and $g(x) / x \to c > 0$, then
$L(g(x)) / L(x) \to 1$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.tendsto_div_comp {L g : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {c : ℝ} (hc : 0 < c)
    (hg : Tendsto (fun x ↦ g x / x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ L (g x) / L x) atTop (𝓝 1) := by
  have huct := hL.tendstoUniformlyOn_div hmeas (half_pos hc) (b := 2 * c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
      (Metric.tendstoUniformlyOn_iff.mp huct ε hε).and <|
        hg.eventually (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hu, hgx⟩ := hX x hx
  have hstep := hu (g x / x) hgx
  rwa [div_mul_cancel₀ _ hx0.ne', dist_comm] at hstep

private lemma intervalIntegrable_div_of_bddAbove {ε : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmeas : Measurable ε) (hbdd : BddAbove ((fun t ↦ |ε t|) '' Ici x₀))
    {a b : ℝ} (ha : x₀ ≤ a) (hb : x₀ ≤ b) :
    IntervalIntegrable (fun t ↦ ε t / t) volume a b := by
  obtain ⟨M, hM⟩ := hbdd
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ uIoc_subset_uIcc)
  refine (integrableOn_const (C := max M 0 / x₀) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_x₀ : x₀ ≤ t := (le_min ha hb).trans ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans_le ht_x₀)]
  exact div_le_div₀ (le_max_right M 0)
    ((hM (mem_image_of_mem _ ht_x₀)).trans (le_max_left M 0)) hx₀ ht_x₀

/-- Continuous strictly monotone regularly varying representative: for every Borel measurable
slowly varying function $L$ at $+\infty$ and $\rho > 0$, there exists a monotone function
$f \colon \mathbb{R} \to \mathbb{R}$ that is continuous, strictly increasing, and strictly
positive on $(0, \infty)$, tends to $0$ at $0^+$ and to $+\infty$ at $+\infty$, is regularly
varying of index $\rho$, and satisfies $f(x) \sim x^\rho L(x)$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.exists_isEquivalent_continuous_strictMonoOn_rpow_mul
    {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Ioi 0) ∧
      StrictMonoOn f (Ioi 0) ∧
      Monotone f ∧
      (∀ x ∈ Ioi (0 : ℝ), 0 < f x) ∧
      Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto f atTop atTop ∧
      IsRegularlyVarying f ρ ∧
      f ~[atTop] (fun x ↦ x ^ ρ * L x) := by
  obtain ⟨c, ε, x₀, c₀, hx₀, hc₀, hc_lim, hε_meas, hε_bdd, hε_lim, hrep⟩ :=
    hL.hasKaramataRepresentation hmeas
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hε_lim (ρ / 2) (half_pos hρ)
  let x₁ : ℝ := max x₀ X₁
  have hx₀_x₁ : x₀ ≤ x₁ := le_max_left x₀ X₁
  have hx₁_pos : 0 < x₁ := hx₀.trans_le hx₀_x₁
  have hε_small : ∀ t ≥ x₁, |ε t| ≤ ρ / 2 := fun t ht ↦ by
    have ht' := hX₁ t ((le_max_right x₀ X₁).trans ht)
    rw [Real.dist_eq, sub_zero] at ht'
    exact ht'.le
  have hint : ∀ a b, x₀ ≤ a → x₀ ≤ b → IntervalIntegrable (fun t ↦ ε t / t) volume a b :=
    fun a b ha hb ↦ intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd ha hb
  let LStar : ℝ → ℝ := fun x ↦ c₀ * Real.exp (∫ t in x₀..x, ε t / t)
  let fStar : ℝ → ℝ := fun x ↦ x ^ ρ * LStar x
  let f : ℝ → ℝ := fun x ↦
    if x ≤ 0 then 0 else if x ≤ x₁ then fStar x₁ * (x / x₁) ^ ρ else fStar x
  have hLStar_pos : ∀ x : ℝ, 0 < LStar x := fun x ↦ mul_pos hc₀ (Real.exp_pos _)
  have hfStar_pos : ∀ {x : ℝ}, 0 < x → 0 < fStar x :=
    fun {x} hx ↦ mul_pos (Real.rpow_pos_of_pos hx ρ) (hLStar_pos x)
  have hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x := fun x (hx : 0 < x) ↦ by
    dsimp only [f]
    split_ifs with h0 h1
    · exact absurd hx (not_lt.mpr h0)
    · exact mul_pos (hfStar_pos hx₁_pos) (Real.rpow_pos_of_pos (div_pos hx hx₁_pos) ρ)
    · exact hfStar_pos hx
  have hfStar_cont : ContinuousOn fStar (Ici x₁) := by
    have h_int_cont : ContinuousOn (fun x ↦ ∫ t in x₀..x, ε t / t) (Ici x₁) := by
      intro x hx
      have hx0 : x₀ ≤ x + 1 := hx₀_x₁.trans (hx.trans (lt_add_one x).le)
      have hc_uIcc := intervalIntegral.continuousOn_primitive_interval'
        (hint x₀ (x + 1) le_rfl hx0) (a := x₀) (left_mem_uIcc)
      rw [uIcc_of_le hx0] at hc_uIcc
      have hmem : Icc x₀ (x + 1) ∈ 𝓝[Ici x₁] x := mem_nhdsWithin.mpr
        ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
          fun y hy ↦ ⟨hx₀_x₁.trans hy.2, hy.1.le⟩⟩
      exact (hc_uIcc x ⟨hx₀_x₁.trans hx, (lt_add_one x).le⟩).mono_left
        (nhdsWithin_le_iff.mpr hmem)
    have hL_cont : ContinuousOn LStar (Ici x₁) :=
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h_int_cont)
    exact (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hx₁_pos.trans_le hx).ne').mul hL_cont
  have hleft_cont : ContinuousOn (fun x : ℝ ↦ fStar x₁ * (x / x₁) ^ ρ) (Ioi 0) :=
    continuousOn_const.mul ((continuousOn_id.div_const x₁).rpow_const fun x (hx : 0 < x) ↦
      Or.inl (div_pos hx hx₁_pos).ne')
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hf_eq : EqOn f (fun x ↦ if x ≤ x₁ then fStar x₁ * (x / x₁) ^ ρ else fStar x) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ by
        have hnx : ¬ x ≤ 0 := not_le.mpr hx
        dsimp only [f]
        simp only [hnx, ↓reduceIte]
    refine ContinuousOn.congr ?_ hf_eq
    refine ContinuousOn.if ?_ (hleft_cont.mono inter_subset_left) ?_
    · rintro a ⟨_, ha⟩
      change a ∈ frontier (Iic x₁) at ha
      rw [frontier_Iic, mem_singleton_iff] at ha
      subst ha
      rw [div_self hx₁_pos.ne', Real.one_rpow, mul_one]
    · refine hfStar_cont.mono fun x hx ↦ ?_
      have hcl : closure {y : ℝ | ¬ y ≤ x₁} = Ici x₁ := by
        have hset : {y : ℝ | ¬ y ≤ x₁} = Ioi x₁ := by ext y; simp
        rw [hset, closure_Ioi]
      rw [hcl] at hx
      exact hx.2
  have hfStar_strictMono : StrictMonoOn fStar (Ici x₁) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx₁_pos.trans_le hx
    have hy_pos : 0 < y := hx_pos.trans hxy
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint x₀ x le_rfl (hx₀_x₁.trans hx))
      (hint x y (hx₀_x₁.trans hx) (hx₀_x₁.trans (hx.trans hxy.le)))
    have h_low_int : -(ρ / 2) * Real.log (y / x) ≤ ∫ t in x..y, ε t / t := by
      have hint_inv : IntervalIntegrable (fun t : ℝ ↦ -(ρ / 2) * t⁻¹) volume x y :=
        ((continuousOn_inv₀.mono fun t (ht : t ∈ Icc x y) ↦
          (hx_pos.trans_le ht.1).ne').intervalIntegrable_of_Icc hxy.le).const_mul _
      have hmono := intervalIntegral.integral_mono_on hxy.le hint_inv
        (hint x y (hx₀_x₁.trans hx) (hx₀_x₁.trans (hx.trans hxy.le))) fun t ht ↦ by
          have ht_pos : 0 < t := hx_pos.trans_le ht.1
          have hε_low : -(ρ / 2) ≤ ε t := (abs_le.mp (hε_small t (hx.trans ht.1))).1
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hε_low (inv_nonneg.mpr ht_pos.le)
      rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos hx_pos hy_pos] at hmono
    have hyx_pos : 0 < y / x := div_pos hy_pos hx_pos
    have h_exp_low : (y / x) ^ (-(ρ / 2)) ≤ Real.exp (∫ t in x..y, ε t / t) := by
      have hlog : Real.log ((y / x) ^ (-(ρ / 2))) = -(ρ / 2) * Real.log (y / x) := by
        rw [Real.log_rpow hyx_pos, mul_comm]
      rw [← hlog] at h_low_int
      have h := Real.exp_le_exp.mpr h_low_int
      rwa [Real.exp_log (Real.rpow_pos_of_pos hyx_pos _)] at h
    have h_div_eq : fStar y / fStar x = (y / x) ^ ρ * Real.exp (∫ t in x..y, ε t / t) := by
      dsimp only [fStar, LStar]
      rw [Real.div_rpow hy_pos.le hx_pos.le, ← hadj, Real.exp_add]
      field_simp [hc₀.ne', (Real.exp_pos (∫ t in x₀..x, ε t / t)).ne']
    have h_one_lt : 1 < fStar y / fStar x := by
      have h1 : 1 < (y / x) ^ (ρ / 2) :=
        Real.one_lt_rpow ((one_lt_div hx_pos).mpr hxy) (half_pos hρ)
      have h2 : (y / x) ^ (ρ / 2) ≤ (y / x) ^ ρ * Real.exp (∫ t in x..y, ε t / t) := by
        have hpow : (y / x) ^ (ρ / 2) = (y / x) ^ ρ * (y / x) ^ (-(ρ / 2)) := by
          rw [← Real.rpow_add hyx_pos]
          congr 1
          ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_left h_exp_low (Real.rpow_nonneg hyx_pos.le ρ)
      linarith
    exact (one_lt_div (hfStar_pos hx_pos)).mp h_one_lt
  have hf_strictMono : StrictMonoOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hnx : ¬ x ≤ 0 := not_le.mpr hx_pos
    have hny : ¬ y ≤ 0 := not_le.mpr hy_pos
    by_cases h1x : x ≤ x₁ <;> by_cases h1y : y ≤ x₁
    · dsimp only [f]
      simp only [hnx, hny, h1x, h1y, ↓reduceIte]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (div_pos hx_pos hx₁_pos).le (div_lt_div_of_pos_right hxy hx₁_pos) hρ)
        (hfStar_pos hx₁_pos)
    · dsimp only [f]
      simp only [hnx, hny, h1x, h1y, ↓reduceIte]
      have hle : fStar x₁ * (x / x₁) ^ ρ ≤ fStar x₁ := by
        have h1 : (x / x₁) ^ ρ ≤ 1 :=
          Real.rpow_le_one (div_pos hx_pos hx₁_pos).le ((div_le_one hx₁_pos).mpr h1x) hρ.le
        exact mul_le_of_le_one_right (hfStar_pos hx₁_pos).le h1
      exact hle.trans_lt (hfStar_strictMono le_rfl (not_le.mp h1y).le (not_le.mp h1y))
    · exact absurd (hxy.trans_le h1y).le h1x
    · dsimp only [f]
      simp only [hnx, hny, h1x, h1y, ↓reduceIte]
      exact hfStar_strictMono (not_le.mp h1x).le (not_le.mp h1x |>.le.trans hxy.le) hxy
  have hf_mono : Monotone f := by
    intro a b hab
    by_cases hb : b ≤ 0
    · have ha : a ≤ 0 := hab.trans hb
      dsimp only [f]
      simp only [ha, hb, ↓reduceIte, le_rfl]
    · have hb_pos : 0 < b := not_le.mp hb
      by_cases ha : a ≤ 0
      · have hfa : f a = 0 := by dsimp only [f]; simp only [ha, ↓reduceIte]
        rw [hfa]
        exact (hf_pos b hb_pos).le
      · exact hf_strictMono.monotoneOn (not_le.mp ha) hb_pos hab
  have hf_zero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ x / x₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ x / x₁) (𝓝[>] (0 : ℝ)) (𝓝 (0 / x₁)) :=
        ((continuous_id.div_const x₁).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using h
    have hrpow : Tendsto (fun x : ℝ ↦ fStar x₁ * (x / x₁) ^ ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const (0 : ℝ) ρ (Or.inr hρ.le)).tendsto.comp hdiv
      rw [Function.comp_def, Real.zero_rpow hρ.ne'] at h
      simpa only [mul_zero] using h.const_mul (fStar x₁)
    refine hrpow.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx₁_pos] with x hx
    have hnx : ¬ x ≤ 0 := not_le.mpr hx.1
    dsimp only [f]
    simp only [hnx, hx.2.le, ↓reduceIte]
  have hf_eq : f ~[atTop] (fun x ↦ x ^ ρ * L x) := by
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun x ↦ c₀ / c x) atTop (𝓝 1) := by
      have h : Tendsto (fun x ↦ c₀ / c x) atTop (𝓝 (c₀ / c₀)) :=
        tendsto_const_nhds.div hc_lim hc₀.ne'
      rwa [div_self hc₀.ne'] at h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop x₁, hc_lim.eventually (lt_mem_nhds hc₀)] with x hx hcx
    have hx_pos : 0 < x := hx₁_pos.trans hx
    have hnx : ¬ x ≤ 0 := not_le.mpr hx_pos
    have hnx₁ : ¬ x ≤ x₁ := not_le.mpr hx
    have hf_val : f x = fStar x := by dsimp only [f]; simp only [hnx, hnx₁, ↓reduceIte]
    have hL_val : L x = c x * Real.exp (∫ t in x₀..x, ε t / t) :=
      hrep x (hx₀_x₁.trans hx.le)
    dsimp only [Pi.div_apply]
    rw [hf_val]
    dsimp only [fStar, LStar]
    rw [hL_val]
    have hexp_ne : Real.exp (∫ t in x₀..x, ε t / t) ≠ 0 := (Real.exp_pos _).ne'
    have hxρ_ne : x ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hx_pos ρ).ne'
    field_simp [hcx.ne', hexp_ne, hxρ_ne]
  have hf_rv : IsRegularlyVarying f ρ := (hL.rpow_mul ρ).of_isEquivalent hf_eq
  have hf_top : Tendsto f atTop atTop :=
    hf_eq.symm.tendsto_atTop (hL.tendsto_rpow_mul_atTop hmeas hρ)
  exact ⟨f, hf_cont, hf_strictMono, hf_mono, hf_pos, hf_zero, hf_top, hf_rv, hf_eq⟩

private lemma exists_preimage_of_continuousOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) (htop : Tendsto f atTop atTop)
    {y : ℝ} (hy : 0 < y) : ∃ x ∈ Ioi (0 : ℝ), f x = y := by
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((hzero.eventually (Iio_mem_nhds hy)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_ge⟩ := ((htop.eventually_gt_atTop y).and
    (eventually_ge_atTop (a + 1))).exists
  have hab : a ≤ b := by linarith
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hab (hcont.mono hsub) ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨x, hsub hx_mem, hfx⟩

private lemma generalizedInverse_eq_of_eq {f : ℝ → ℝ} (hmono : StrictMonoOn f (Ioi 0))
    {x₀ y : ℝ} (hx₀ : 0 < x₀) (hfx₀ : f x₀ = y) : generalizedInverse f y = x₀ := by
  rw [generalizedInverse_def]
  have hset : {x : ℝ | 0 < x ∧ y ≤ f x} = Ici x₀ := by
    ext x
    constructor
    · rintro ⟨hx, hle⟩
      exact (hmono.le_iff_le hx₀ hx).mp (hfx₀.symm ▸ hle)
    · intro hx
      exact ⟨hx₀.trans_le hx, hfx₀.symm ▸ hmono.monotoneOn hx₀ (hx₀.trans_le hx) hx⟩
  rw [hset, csInf_Ici]

/-- Positivity of `generalizedInverse f y` for $y > 0$ when $f$ is continuous on $(0, \infty)$,
strictly increasing on $(0, \infty)$, $f(x) \to 0$ as $x \to 0^+$, and $f(x) \to +\infty$ as
$x \to +\infty$. -/
theorem generalizedInverse_pos_of_continuousOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hmono : StrictMonoOn f (Ioi 0)) (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htop : Tendsto f atTop atTop) {y : ℝ} (hy : 0 < y) :
    0 < generalizedInverse f y := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := exists_preimage_of_continuousOn hcont hzero htop hy
  rwa [generalizedInverse_eq_of_eq hmono hx₀ hfx₀]

/-- Right inverse identity $f(f^\leftarrow(y)) = y$ for $y > 0$ when $f$ is continuous on
$(0, \infty)$, strictly increasing on $(0, \infty)$, $f(x) \to 0$ as $x \to 0^+$, and
$f(x) \to +\infty$ as $x \to +\infty$. -/
theorem apply_generalizedInverse_of_continuousOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hmono : StrictMonoOn f (Ioi 0)) (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htop : Tendsto f atTop atTop) {y : ℝ} (hy : 0 < y) :
    f (generalizedInverse f y) = y := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := exists_preimage_of_continuousOn hcont hzero htop hy
  rwa [generalizedInverse_eq_of_eq hmono hx₀ hfx₀]

/-- Left inverse identity $f^\leftarrow(f(x)) = x$ for $x > 0$ when $f$ is strictly increasing on
$(0, \infty)$. -/
theorem generalizedInverse_apply_of_strictMonoOn {f : ℝ → ℝ} (hmono : StrictMonoOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    generalizedInverse f (f x) = x :=
  generalizedInverse_eq_of_eq hmono hx rfl

/-- Global monotonicity of `generalizedInverse f` on $\mathbb{R}$ when $f$ is continuous,
strictly increasing, and strictly positive on $(0, \infty)$ with $f(x) \to 0$ as $x \to 0^+$ and
$f(x) \to +\infty$ as $x \to +\infty$. -/
theorem monotone_generalizedInverse_of_strictMonoOn {f : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hmono : StrictMonoOn f (Ioi 0)) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) (htop : Tendsto f atTop atTop) :
    Monotone (generalizedInverse f) := by
  have hnonpos : ∀ y ≤ (0 : ℝ), generalizedInverse f y = 0 := fun y hy ↦ by
    rw [generalizedInverse_def]
    have hset : {x : ℝ | 0 < x ∧ y ≤ f x} = Ioi 0 := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hy.trans (hpos x hx).le⟩⟩
    have hsInf : sInf (Ioi (0 : ℝ)) = 0 := by
      refine le_antisymm ?_ (le_csInf nonempty_Ioi fun x hx ↦ hx.le)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hle : sInf (Ioi (0 : ℝ)) ≤ ε / 2 :=
        csInf_le ⟨0, fun _ hx ↦ hx.le⟩ (half_pos hε)
      linarith
    rw [hset, hsInf]
  intro y₁ y₂ hy
  by_cases hy₂ : y₂ ≤ 0
  · rw [hnonpos y₁ (hy.trans hy₂), hnonpos y₂ hy₂]
  · have hy₂_pos : 0 < y₂ := not_le.mp hy₂
    by_cases hy₁ : y₁ ≤ 0
    · rw [hnonpos y₁ hy₁]
      exact (generalizedInverse_pos_of_continuousOn hcont hmono hzero htop hy₂_pos).le
    · have hy₁_pos : 0 < y₁ := not_le.mp hy₁
      have hg₁ := generalizedInverse_pos_of_continuousOn hcont hmono hzero htop hy₁_pos
      have hg₂ := generalizedInverse_pos_of_continuousOn hcont hmono hzero htop hy₂_pos
      refine (hmono.le_iff_le hg₁ hg₂).mp ?_
      rwa [apply_generalizedInverse_of_continuousOn hcont hmono hzero htop hy₁_pos,
        apply_generalizedInverse_of_continuousOn hcont hmono hzero htop hy₂_pos]

/-! ### 2. Canonical Continuous Strictly Monotone Representative `deBruijnRep` -/

/-- The defining composition limit $\lim_{u \to +\infty} L(u) \widetilde{L}(u L(u)) = 1$ of a
De Bruijn conjugate pair. -/
lemma IsDeBruijnConjugate.tendsto_mul_comp {L Ltilde : ℝ → ℝ}
    (h : IsDeBruijnConjugate L Ltilde) :
    Tendsto (fun u ↦ L u * Ltilde (u * L u)) atTop (𝓝 1) := h.2.2.1

/-- Canonical continuous strictly increasing regularly varying representative of
$x \mapsto x L(x)$ on $(0, \infty)$ for Borel measurable slowly varying $L$ (totalized to `id`
outside the measurable slowly varying domain). -/
noncomputable def deBruijnRep (L : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : IsSlowlyVarying L ∧ Measurable L then
    Classical.choose
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)
  else id

/-- Totalization guard: when `¬ (IsSlowlyVarying L ∧ Measurable L)`, `deBruijnRep L = id`. -/
theorem deBruijnRep_eq_id_of_not {L : ℝ → ℝ} (h : ¬ (IsSlowlyVarying L ∧ Measurable L)) :
    deBruijnRep L = id := by
  classical
  dsimp only [deBruijnRep]
  exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- On $(0, \infty)$, `deBruijnRep L` is continuous for every $L$. -/
theorem continuousOn_deBruijnRep (L : ℝ → ℝ) : ContinuousOn (deBruijnRep L) (Ioi 0) := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).1
  · exact continuousOn_id

/-- On $(0, \infty)$, `deBruijnRep L` is strictly increasing for every $L$. -/
theorem strictMonoOn_deBruijnRep (L : ℝ → ℝ) : StrictMonoOn (deBruijnRep L) (Ioi 0) := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).2.1
  · exact strictMono_id.strictMonoOn (Ioi 0)

/-- Globally on $\mathbb{R}$, `deBruijnRep L` is monotone for every $L$. -/
theorem monotone_deBruijnRep (L : ℝ → ℝ) : Monotone (deBruijnRep L) := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).2.2.1
  · exact monotone_id

/-- Unconditional Borel measurability of `deBruijnRep L`. -/
theorem measurable_deBruijnRep (L : ℝ → ℝ) : Measurable (deBruijnRep L) :=
  (monotone_deBruijnRep L).measurable

/-- Positivity of `deBruijnRep L` on $(0, \infty)$ for every $L$. -/
theorem deBruijnRep_pos (L : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : 0 < deBruijnRep L x := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).2.2.2.1 x hx
  · exact hx

/-- Zero-limit property $\lim_{x \to 0^+} \text{deBruijnRep}\,L\,(x) = 0$ for every $L$. -/
theorem tendsto_deBruijnRep_nhdsGT_zero (L : ℝ → ℝ) :
    Tendsto (deBruijnRep L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).2.2.2.2.1
  · exact continuousWithinAt_id

/-- Growth to $+\infty$: $\lim_{x \to +\infty} \text{deBruijnRep}\,L\,(x) = +\infty$ for every
$L$. -/
theorem tendsto_deBruijnRep_atTop (L : ℝ → ℝ) : Tendsto (deBruijnRep L) atTop atTop := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h
  · exact (Classical.choose_spec
      (h.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h.2 zero_lt_one)).2.2.2.2.2.1
  · exact tendsto_id

/-- When $L$ is Borel measurable and slowly varying, `deBruijnRep L` is regularly varying of index
$1$ at $+\infty$. -/
theorem IsSlowlyVarying.isRegularlyVarying_deBruijnRep {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : IsRegularlyVarying (deBruijnRep L) 1 := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h'
  · have hex := h'.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h'.2 zero_lt_one
    exact (Classical.choose_spec hex).2.2.2.2.2.2.1
  · exact absurd ⟨hL, hmeas⟩ h'

/-- When $L$ is Borel measurable and slowly varying, `deBruijnRep L x ~ x * L x` as
$x \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_deBruijnRep {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : deBruijnRep L ~[atTop] (fun x ↦ x * L x) := by
  classical
  dsimp only [deBruijnRep]
  split_ifs with h'
  · have hex := h'.1.exists_isEquivalent_continuous_strictMonoOn_rpow_mul h'.2 zero_lt_one
    simpa only [Real.rpow_one] using (Classical.choose_spec hex).2.2.2.2.2.2.2
  · exact absurd ⟨hL, hmeas⟩ h'

end Asymptotics
