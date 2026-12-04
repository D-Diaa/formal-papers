module

public import PaperLib.Analysis.Asymptotics.Karamata

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Karamata Integral Characterizations and the de Haan Class

Extending `PaperLib.Analysis.Asymptotics.RegularVariation` and
`PaperLib.Analysis.Asymptotics.Karamata` (`Asymptotics` namespace), this module develops:

1. **Karamata's integral characterization** (direct $\alpha > -1$ and tail $\alpha < -1$
   equivalences between `IsRegularlyVarying U α` and the integral ratio limit
   $x U(x) / \int U \to |\alpha + 1|$ via logarithmic-derivative absolute continuity).
2. **The de Haan class $\Pi_\beta(L)$** (`Asymptotics.IsDeHaan`), algebraic invariance and
   characterizations on $t > 1$, elementary polynomial dominance without measurability on $L$ for
   monotone functions in $\Pi_\beta(L)$, and the Mellin-tail limit
   $\int_1^\infty y^{-\alpha - 1} \frac{f(xy) - f(x)}{L(x)}\,\mathrm{d}y \to \beta / \alpha^2$.

## Main declarations

- `Asymptotics.IsRegularlyVarying.of_tendsto_mul_div_integral`,
  `Asymptotics.IsRegularlyVarying.of_tendsto_mul_div_integral_zero`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_zero`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_integral_of_pos`,
  `Asymptotics.isRegularlyVarying_iff_tendsto_mul_div_integral`,
  `Asymptotics.isRegularlyVarying_iff_tendsto_mul_div_integral_zero`: Karamata's direct
  ($\alpha > -1$) integral characterization.
- `Asymptotics.IsRegularlyVarying.of_tendsto_mul_div_setIntegral_Ioi`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_setIntegral_Ioi`,
  `Asymptotics.isRegularlyVarying_iff_tendsto_mul_div_setIntegral_Ioi`: Karamata's tail
  ($\alpha < -1$) integral characterization.
- `Asymptotics.IsDeHaan`, `Asymptotics.isDeHaan_iff`, `Asymptotics.isDeHaan_def`,
  `Asymptotics.isDeHaan_iff_gt_one`: the de Haan class $\Pi_\beta(L)$ and its $t > 1$
  characterization.
- `Asymptotics.integrableOn_Ioi_rpow_neg_sub_one_mul_log`,
  `Asymptotics.integral_Ioi_rpow_neg_sub_one_mul_log`,
  `Asymptotics.IsDeHaan.eventually_sub_div_le_rpow`,
  `Asymptotics.IsDeHaan.tendsto_setIntegral_Ioi_rpow_mul_sub_div`: Geluk–de Haan polynomial
  increment bound and Mellin-tail limit for monotone functions in $\Pi_\beta(L)$.
- `Asymptotics.isDeHaan_log`, `Asymptotics.not_isDeHaan_exp`,
  `Asymptotics.exists_isDeHaan`, `Asymptotics.exists_not_isDeHaan`: basic examples.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Karamata's Integral Characterizations ($\alpha > -1$ and $\alpha < -1$) -/

private lemma abs_integral_sub_const_div_le_of_le {h : ℝ → ℝ} {γ ε a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t ↦ h t / t) volume a b)
    (hbound : ∀ t ∈ Icc a b, |h t - γ| ≤ ε) :
    |(∫ t in a..b, h t / t) - γ * Real.log (b / a)| ≤ ε * Real.log (b / a) := by
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b :=
    (continuousOn_inv₀.mono fun t ht ↦
      (ha.trans_le (by rwa [uIcc_of_le hab] at ht : t ∈ Icc a b).1).ne').intervalIntegrable
  have hdiv_int : IntervalIntegrable (fun t : ℝ ↦ γ / t) volume a b := by
    refine (hinv_int.const_mul γ).congr_ae ?_
    exact Eventually.of_forall fun t ↦ (div_eq_mul_inv γ t).symm
  have hlog_eq : ∫ t in a..b, γ / t = γ * Real.log (b / a) := by
    have h1 : (fun t : ℝ ↦ γ / t) = fun t ↦ γ * t⁻¹ := funext fun t ↦ div_eq_mul_inv γ t
    rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]
  rw [← hlog_eq, ← intervalIntegral.integral_sub hint hdiv_int, ← Real.norm_eq_abs]
  have h_le : ∫ t in a..b, ‖h t / t - γ / t‖ ≤ ∫ t in a..b, ε * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hab (hint.sub hdiv_int).norm
      (hinv_int.const_mul ε) fun t ht ↦ ?_
    have ht_pos : 0 < t := ha.trans_le ht.1
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos ht_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hbound t ht) (inv_nonneg.mpr ht_pos.le)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)] at h_le
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans h_le

private lemma tendsto_div_of_tendsto_log_deriv {I V : ℝ → ℝ} {γ c : ℝ}
    (hc : 0 < c) (hγ : Tendsto (fun t ↦ t * V t / I t) atTop (𝓝 γ))
    (hI_pos : ∀ᶠ x in atTop, 0 < I x)
    (h_ftc : ∃ T > 0, ∀ a b, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ V t / I t) volume a b ∧
      (∫ t in a..b, V t / I t) = Real.log (I b) - Real.log (I a)) :
    Tendsto (fun x ↦ I (c * x) / I x) atTop (𝓝 (c ^ γ)) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hI_pos
  obtain ⟨T₂, hT₂_pos, hT₂⟩ := h_ftc
  let T : ℝ := max T₁ T₂
  have hT_pos : 0 < T := hT₂_pos.trans_le (le_max_right _ _)
  have hlog_lim : Tendsto (fun x ↦ Real.log (I (c * x)) - Real.log (I x))
      atTop (𝓝 (γ * Real.log c)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := |Real.log c| + 1
    have hL_pos : 0 < L := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hγ (ε / L) (div_pos hε hL_pos)
    let X : ℝ := max (max T (T / c)) (max M (M / c))
    refine ⟨X, fun x hx ↦ ?_⟩
    have hx_T : T ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hcx_T : T ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
    have hx_M : M ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hcx_M : M ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
    have hx_pos : 0 < x := hT_pos.trans_le hx_T
    have hcx_pos : 0 < c * x := mul_pos hc hx_pos
    have h_bdd : ∀ t, min x (c * x) ≤ t → |t * V t / I t - γ| ≤ ε / L := fun t ht ↦ by
      have ht_M : M ≤ t := (le_min hx_M hcx_M).trans ht
      have hdist := hM t ht_M
      rw [Real.dist_eq] at hdist
      exact hdist.le
    have h_rewrite : ∀ a b, 0 < a → a ≤ b →
        IntervalIntegrable (fun t ↦ V t / I t) volume a b →
        IntervalIntegrable (fun t ↦ (t * V t / I t) / t) volume a b ∧
          ∫ t in a..b, (t * V t / I t) / t = ∫ t in a..b, V t / I t := by
      intro a b ha hab hint
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).congr_fun
          (fun t ht ↦ ?_) measurableSet_Ioc), intervalIntegral.integral_congr fun t ht ↦ ?_⟩
      · have ht_pos : 0 < t := ha.trans ht.1
        dsimp only
        symm
        rw [div_div, mul_comm (I t) t, ← div_div, mul_div_cancel_left₀ _ ht_pos.ne']
      · rw [uIcc_of_le hab] at ht
        have ht_pos : 0 < t := ha.trans_le ht.1
        rw [div_div, mul_comm (I t) t, ← div_div, mul_div_cancel_left₀ _ ht_pos.ne']
    rcases le_total 1 c with hc1 | hc1
    · have hle : x ≤ c * x := le_mul_of_one_le_left hx_pos.le hc1
      obtain ⟨hint, hftc⟩ := hT₂ x (c * x) ((le_max_right T₁ T₂).trans hx_T) hle
      obtain ⟨hint', heq'⟩ := h_rewrite x (c * x) hx_pos hle hint
      have hbd := abs_integral_sub_const_div_le_of_le hx_pos hle hint'
        fun t ht ↦ h_bdd t ((min_eq_left hle).symm ▸ ht.1)
      rw [heq', hftc, mul_div_cancel_right₀ c hx_pos.ne'] at hbd
      have hlt : ε / L * Real.log c < ε := by
        calc ε / L * Real.log c ≤ ε / L * |Real.log c| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hε hL_pos).le
          _ < ε / L * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) (div_pos hε hL_pos)
          _ = ε := div_mul_cancel₀ ε hL_pos.ne'
      rw [Real.dist_eq]; exact hbd.trans_lt hlt
    · have hle : c * x ≤ x := mul_le_of_le_one_left hx_pos.le hc1
      obtain ⟨hint, hftc⟩ := hT₂ (c * x) x ((le_max_right T₁ T₂).trans hcx_T) hle
      obtain ⟨hint', heq'⟩ := h_rewrite (c * x) x hcx_pos hle hint
      have hbd := abs_integral_sub_const_div_le_of_le hcx_pos hle hint'
        fun t ht ↦ h_bdd t ((min_eq_right hle).symm ▸ ht.1)
      have h_ratio : x / (c * x) = c⁻¹ := by field_simp [hx_pos.ne', hc.ne']
      rw [heq', hftc, h_ratio, Real.log_inv] at hbd
      have hEq : Real.log (I (c * x)) - Real.log (I x) - γ * Real.log c =
          -((Real.log (I x) - Real.log (I (c * x))) - γ * (-Real.log c)) := by ring
      rw [Real.dist_eq, hEq, abs_neg]
      have hlt : ε / L * (-Real.log c) < ε := by
        have h_abs : -Real.log c = |Real.log c| :=
          (abs_of_nonpos (Real.log_nonpos hc.le hc1)).symm
        rw [h_abs]
        calc ε / L * |Real.log c| < ε / L * L :=
              mul_lt_mul_of_pos_left (by dsimp [L]; linarith) (div_pos hε hL_pos)
          _ = ε := div_mul_cancel₀ ε hL_pos.ne'
      exact hbd.trans_lt hlt
  have hexp := (Real.continuous_exp.tendsto (γ * Real.log c)).comp hlog_lim
  rw [Function.comp_def, mul_comm γ (Real.log c), ← Real.rpow_def_of_pos hc] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (max T₁ (T₁ / c))] with x hx
  have hx1 : T₁ ≤ x := (le_max_left _ _).trans hx
  have hcx1 : T₁ ≤ c * x := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
  rw [Real.exp_sub, Real.exp_log (hT₁ _ hcx1), Real.exp_log (hT₁ _ hx1)]

private lemma isRegularlyVarying_of_tendsto_mul_div_ftc {I V U : ℝ → ℝ} {α : ℝ}
    (h_val : α + 1 ≠ 0) (hsgn : Tendsto (fun x ↦ x * U x / I x) atTop (𝓝 |α + 1|))
    (hV_eq : ∀ x, V x = if 0 < α + 1 then U x else -U x)
    (hI_pos : ∀ᶠ x in atTop, 0 < I x)
    (h_ftc : ∃ T > 0, ∀ a b, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ V t / I t) volume a b ∧
      (∫ t in a..b, V t / I t) = Real.log (I b) - Real.log (I a)) :
    IsRegularlyVarying U α := by
  have hI_rv : IsRegularlyVarying I (α + 1) := by
    refine ⟨hI_pos, fun c hc ↦ tendsto_div_of_tendsto_log_deriv hc ?_ hI_pos h_ftc⟩
    by_cases hpos : 0 < α + 1
    · have hV : V = U := funext fun x ↦ by simp [hV_eq x, hpos]
      rw [hV, abs_of_pos hpos] at *
      exact hsgn
    · have hneg : α + 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h_val
      have hV : V = fun x ↦ -U x := funext fun x ↦ by simp [hV_eq x, hpos]
      rw [hV, abs_of_neg hneg] at *
      have hneg_lim := hsgn.neg
      rw [neg_neg] at hneg_lim
      exact hneg_lim.congr fun x ↦ by ring
  have h_base : IsRegularlyVarying (fun x ↦ |α + 1| * (x⁻¹ * I x)) α := by
    have hinv_id : IsRegularlyVarying (fun x : ℝ ↦ x⁻¹) (-1) :=
      (isRegularlyVarying_rpow (-1)).congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        by simp [Real.rpow_neg_one])
    have hmul := (hinv_id.mul hI_rv).congr (Eventually.of_forall fun _ ↦ rfl)
    have h_idx : -1 + (α + 1) = α := by ring
    rw [h_idx] at hmul
    have hsv := (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hmul).const_mul
      (abs_pos.mpr h_val)
    refine isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mpr ?_
    exact hsv.congr (Eventually.of_forall fun x ↦ by ring)
  refine h_base.of_isEquivalent ?_
  rw [isEquivalent_iff_tendsto_one ?_]
  · have hdiv : Tendsto (fun x ↦ (x * U x / I x) / |α + 1|) atTop (𝓝 (|α + 1| / |α + 1|)) :=
      hsgn.div_const |α + 1|
    rw [div_self (abs_pos.mpr h_val).ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hI_pos] with x hx hIx
    dsimp only [Pi.div_apply]
    field_simp [hx.ne', hIx.ne', (abs_pos.mpr h_val).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hI_pos] with x hx hIx
    exact mul_ne_zero (abs_pos.mpr h_val).ne' (mul_ne_zero (inv_ne_zero hx.ne') hIx.ne')

private lemma isEquivalent_of_tendsto_div_one_sub_aux {U I : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (heq : I ~[atTop] fun x ↦ x * U x / c) (hU : ∀ᶠ x in atTop, 0 < U x) :
    Tendsto (fun x ↦ x * U x / I x) atTop (𝓝 c) := by
  have h_ne : ∀ᶠ x in atTop, x * U x / c ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU] with x hx hUx
    exact div_ne_zero (mul_ne_zero hx.ne' hUx.ne') hc
  have h1 : Tendsto (fun x ↦ I x / (x * U x / c)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one h_ne).mp heq
  have h2 := (h1.inv₀ one_ne_zero).mul_const c
  rw [inv_one, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hU, h1.eventually_ne one_ne_zero]
    with x hx hUx hne
  have hint_ne : I x ≠ 0 := by intro h0; simp [h0] at hne
  field_simp [hx.ne', hUx.ne', hint_ne, hc]

/-- **Karamata's Direct Integral Converse** ($\alpha > -1$, lower threshold $x_0 > 0$):
if $U$ is locally integrable on $[x_0, \infty)$, eventually positive, and
$x U(x) / \int_{x_0}^x U(t)\,\mathrm{d}t \to \alpha + 1$, then $U$ is regularly varying of index
$\alpha$ at $+\infty$. -/
theorem IsRegularlyVarying.of_tendsto_mul_div_integral {U : ℝ → ℝ} {α x₀ : ℝ}
    (hα : -1 < α) (hx₀ : 0 < x₀) (hloc : LocallyIntegrableOn U (Ici x₀) volume)
    (hU_pos : ∀ᶠ x in atTop, 0 < U x)
    (hlim : Tendsto (fun x ↦ x * U x / ∫ t in x₀..x, U t) atTop (𝓝 (α + 1))) :
    IsRegularlyVarying U α := by
  have hα1 : 0 < α + 1 := by linarith
  let I : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, U t
  have hI_pos : ∀ᶠ x in atTop, 0 < I x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU_pos, hlim.eventually (lt_mem_nhds hα1)]
      with x hx hUx hpos
    by_contra hle; push Not at hle
    exact (div_nonpos_of_nonneg_of_nonpos (mul_pos hx hUx).le hle).not_gt hpos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hI_pos
  let T : ℝ := max x₀ T₀
  have hT_pos : 0 < T := hx₀.trans_le (le_max_left _ _)
  have h_ftc : ∀ a b, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ U t / I t) volume a b ∧
      (∫ t in a..b, U t / I t) = Real.log (I b) - Real.log (I a) := by
    intro a b ha hab
    let U' : ℝ → ℝ := (Icc a b).indicator U
    have ha_x₀ : x₀ ≤ a := (le_max_left x₀ T₀).trans ha
    have hloc_ab : IntegrableOn U (Icc a b) volume :=
      (hloc.mono_set (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha_x₀))).integrableOn_isCompact isCompact_Icc
    have hU'_int : Integrable U' volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hloc_ab
    have hI_sub : ∀ x ∈ Icc a b, I x = I a + ∫ t in a..x, U' t := fun x hx ↦ by
      have hint1 : IntervalIntegrable U volume x₀ a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha_x₀).mpr
          ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
      have hint2 : IntervalIntegrable U volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hloc_ab.mono_set (Icc_subset_Icc_right hx.2))
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      exact (Set.indicator_of_mem (s := Icc a b) ⟨ht.1, ht.2.trans hx.2⟩ U).symm
    have hI_ac : AbsolutelyContinuousOnInterval I a b :=
      (((LipschitzWith.const (I a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hU'_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)).congr fun x hx ↦ (hI_sub x (uIcc_of_le hab ▸ hx)).symm
    have hI_ne : ∀ t ∈ uIcc a b, I t ≠ 0 := fun t ht ↦
      (hT₀ t (((le_max_right x₀ T₀).trans ha).trans (uIcc_of_le hab ▸ ht).1)).ne'
    have hI_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt I (U t) t := by
      have h_ae := LocallyIntegrable.ae_hasDerivAt_integral hU'_int.locallyIntegrable
      filter_upwards [h_ae, volume.ae_ne a, volume.ae_ne b] with t ht _ htb hmem
      rw [uIoc_of_le hab] at hmem
      have ht_oo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
      have hU't : U' t = U t := Set.indicator_of_mem (s := Icc a b) ⟨hmem.1.le, hmem.2⟩ U
      rw [← hU't]
      refine ((ht a).const_add (I a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with x hx
      exact hI_sub x ⟨hx.1.le, hx.2.le⟩
    exact ⟨hI_ac.intervalIntegrable_div_of_ae_hasDerivAt hI_ne hI_deriv,
      hI_ac.integral_div_eq_log_sub_log hI_ne hI_deriv⟩
  exact isRegularlyVarying_of_tendsto_mul_div_ftc hα1.ne'
    (by simpa [abs_of_pos hα1] using hlim) (fun x ↦ by simp [hα1])
    hI_pos ⟨T, hT_pos, h_ftc⟩

/-- **Karamata's Direct Integral Converse** ($\alpha > -1$, origin integral $\int_0^x$):
if $U$ is interval-integrable on $[0, x]$ for every $x > 0$, eventually positive, and
$x U(x) / \int_0^x U(t)\,\mathrm{d}t \to \alpha + 1$, then $U$ is regularly varying of index
$\alpha$ at $+\infty$. -/
theorem IsRegularlyVarying.of_tendsto_mul_div_integral_zero {U : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hU_int : ∀ x > 0, IntervalIntegrable U volume 0 x)
    (hU_pos : ∀ᶠ x in atTop, 0 < U x)
    (hlim : Tendsto (fun x ↦ x * U x / ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 (α + 1))) :
    IsRegularlyVarying U α := by
  have hα1 : 0 < α + 1 := by linarith
  let I : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, U t
  have hI_pos : ∀ᶠ x in atTop, 0 < I x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU_pos, hlim.eventually (lt_mem_nhds hα1)]
      with x hx hUx hpos
    by_contra hle; push Not at hle
    exact (div_nonpos_of_nonneg_of_nonpos (mul_pos hx hUx).le hle).not_gt hpos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hI_pos
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have h_ftc : ∀ a b, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ U t / I t) volume a b ∧
      (∫ t in a..b, U t / I t) = Real.log (I b) - Real.log (I a) := by
    intro a b ha hab
    have ha_pos : 0 < a := hT_pos.trans_le ha
    let U' : ℝ → ℝ := (Icc a b).indicator U
    have hsub_ab : uIcc a b ⊆ uIcc 0 b := by
      rw [uIcc_of_le hab, uIcc_of_le (ha_pos.le.trans hab)]
      exact Icc_subset_Icc ha_pos.le le_rfl
    have hU'_int : Integrable U' volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
          ((hU_int b (ha_pos.trans_le hab)).mono_set hsub_ab))
    have hI_sub : ∀ x ∈ Icc a b, I x = I a + ∫ t in a..x, U' t := fun x hx ↦ by
      have hx_pos : 0 < x := ha_pos.trans_le hx.1
      have hsub_ax : uIcc a x ⊆ uIcc 0 x := by
        rw [uIcc_of_le hx.1, uIcc_of_le hx_pos.le]
        exact Icc_subset_Icc ha_pos.le le_rfl
      have hint2 : IntervalIntegrable U volume a x := (hU_int x hx_pos).mono_set hsub_ax
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hU_int a ha_pos) hint2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      exact (Set.indicator_of_mem (s := Icc a b) ⟨ht.1, ht.2.trans hx.2⟩ U).symm
    have hI_ac : AbsolutelyContinuousOnInterval I a b :=
      (((LipschitzWith.const (I a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hU'_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)).congr fun x hx ↦ (hI_sub x (uIcc_of_le hab ▸ hx)).symm
    have hI_ne : ∀ t ∈ uIcc a b, I t ≠ 0 := fun t ht ↦
      (hT₀ t (((le_max_right 1 T₀).trans ha).trans (uIcc_of_le hab ▸ ht).1)).ne'
    have hI_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt I (U t) t := by
      have h_ae := LocallyIntegrable.ae_hasDerivAt_integral hU'_int.locallyIntegrable
      filter_upwards [h_ae, volume.ae_ne a, volume.ae_ne b] with t ht _ htb hmem
      rw [uIoc_of_le hab] at hmem
      have ht_oo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
      have hU't : U' t = U t := Set.indicator_of_mem (s := Icc a b) ⟨hmem.1.le, hmem.2⟩ U
      rw [← hU't]
      refine ((ht a).const_add (I a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with x hx
      exact hI_sub x ⟨hx.1.le, hx.2.le⟩
    exact ⟨hI_ac.intervalIntegrable_div_of_ae_hasDerivAt hI_ne hI_deriv,
      hI_ac.integral_div_eq_log_sub_log hI_ne hI_deriv⟩
  exact isRegularlyVarying_of_tendsto_mul_div_ftc hα1.ne'
    (by simpa [abs_of_pos hα1] using hlim) (fun x ↦ by simp [hα1])
    hI_pos ⟨T, hT_pos, h_ftc⟩

/-- **Karamata's Direct Integration Theorem** ($\alpha > -1$, arbitrary threshold $x_0 > 0$):
if $U \in \mathrm{RV}_\alpha$ is Borel measurable and locally integrable on $[x_0, \infty)$, then
$\int_{x_0}^x U(t)\,\mathrm{d}t \sim \frac{x U(x)}{\alpha + 1}$ and
$x U(x) / \int_{x_0}^x U(t)\,\mathrm{d}t \to \alpha + 1$. -/
theorem IsRegularlyVarying.isEquivalent_integral_of_pos {U : ℝ → ℝ} {α x₀ : ℝ}
    (hU : IsRegularlyVarying U α) (hmeas : Measurable U) (hα : -1 < α) (hx₀ : 0 < x₀)
    (hloc : LocallyIntegrableOn U (Ici x₀) volume) :
    ((fun x ↦ ∫ t in x₀..x, U t) ~[atTop] fun x ↦ x * U x / (α + 1)) ∧
      Tendsto (fun x ↦ x * U x / ∫ t in x₀..x, U t) atTop (𝓝 (α + 1)) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-α) * U t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hU
  have hL_meas : Measurable L := (measurable_id.pow_const (-α)).mul hmeas
  have heq_main := hL.isEquivalent_integral_rpow_mul hL_meas hα hx₀ (fun x hx ↦ by
    obtain ⟨s, hs, hfs⟩ := hloc x hx
    refine ⟨s ∩ Ici x₀, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
    exact (hfs.mono_set inter_subset_left).congr
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (ae_restrict_mem measurableSet_Ici)).mono fun t ht ↦ by
        have ht_pos : 0 < t := hx₀.trans_le ht
        dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero,
          one_mul]))
  have h_lhs : (fun x ↦ ∫ t in x₀..x, t ^ α * L t) =ᶠ[atTop] fun x ↦ ∫ t in x₀..x, U t := by
    filter_upwards [eventually_ge_atTop x₀] with x hx
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have ht_pos : 0 < t := hx₀.trans_le ht.1
    dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero,
      one_mul]
  have h_rhs : (fun x ↦ x ^ (α + 1) * L x / (α + 1)) =ᶠ[atTop] fun x ↦ x * U x / (α + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    rw [Real.rpow_add_one hx.ne',
      show x ^ α * x * (x ^ (-α) * U x) = (x ^ α * x ^ (-α)) * (x * U x) by ring,
      ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  have heq : (fun x ↦ ∫ t in x₀..x, U t) ~[atTop] fun x ↦ x * U x / (α + 1) :=
    h_lhs.symm.isEquivalent.trans (heq_main.trans h_rhs.isEquivalent)
  exact ⟨heq, isEquivalent_of_tendsto_div_one_sub_aux (by linarith) heq hU.eventually_pos⟩

/-- **Karamata's Direct Integration Theorem** ($\alpha > -1$, origin integral $\int_0^x$):
if $U \in \mathrm{RV}_\alpha$ is Borel measurable and interval-integrable on $[0, x]$ for every
$x > 0$, then $\int_0^x U(t)\,\mathrm{d}t \sim \frac{x U(x)}{\alpha + 1}$ and
$x U(x) / \int_0^x U(t)\,\mathrm{d}t \to \alpha + 1$. -/
theorem IsRegularlyVarying.isEquivalent_integral_zero {U : ℝ → ℝ} {α : ℝ}
    (hU : IsRegularlyVarying U α) (hmeas : Measurable U) (hα : -1 < α)
    (hU_int : ∀ x > 0, IntervalIntegrable U volume 0 x) :
    ((fun x ↦ ∫ t in (0 : ℝ)..x, U t) ~[atTop] fun x ↦ x * U x / (α + 1)) ∧
      Tendsto (fun x ↦ x * U x / ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 (α + 1)) := by
  have hloc : LocallyIntegrableOn U (Ici (1 : ℝ)) volume := fun y hy ↦ by
    have hy1 : 1 ≤ y := mem_Ici.mp hy
    have hsub : uIcc 1 (y + 1) ⊆ uIcc 0 (y + 1) := by
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y + 1), uIcc_of_le (by linarith : (0 : ℝ) ≤ y + 1)]
      exact Icc_subset_Icc zero_le_one le_rfl
    refine ⟨Icc 1 (y + 1), mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio,
      mem_Iio.mpr (by linarith), fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩, ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (1 : ℝ) ≤ y + 1)).mp
      ((hU_int (y + 1) (by linarith)).mono_set hsub)
  obtain ⟨heq1, _⟩ := hU.isEquivalent_integral_of_pos hmeas hα zero_lt_one hloc
  have hα1 : 0 < α + 1 := by linarith
  let L : ℝ → ℝ := fun t ↦ t ^ (-α) * U t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hU
  have hL_meas : Measurable L := (measurable_id.pow_const (-α)).mul hmeas
  have h_top : Tendsto (fun x ↦ x * U x / (α + 1)) atTop atTop := by
    have ht := (hL.tendsto_rpow_mul_atTop hL_meas hα1).atTop_div_const hα1
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    rw [Real.rpow_add_one hx.ne',
      show x ^ α * x * (x ^ (-α) * U x) = (x ^ α * x ^ (-α)) * (x * U x) by ring,
      ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  have h_head : (fun _ : ℝ ↦ ∫ t in (0 : ℝ)..1, U t) =o[atTop] fun x ↦ x * U x / (α + 1) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp h_top))
  have h_sum_ev : (fun x ↦ ∫ t in (0 : ℝ)..x, U t) =ᶠ[atTop]
      ((fun x ↦ ∫ t in (1 : ℝ)..x, U t) + fun _ : ℝ ↦ ∫ t in (0 : ℝ)..1, U t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsub : uIcc 1 x ⊆ uIcc 0 x := by
      rw [uIcc_of_le hx, uIcc_of_le (zero_le_one.trans hx)]
      exact Icc_subset_Icc zero_le_one le_rfl
    have h1x : IntervalIntegrable U volume 1 x := (hU_int x (zero_lt_one.trans_le hx)).mono_set hsub
    dsimp only [Pi.add_apply]
    rw [add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals (hU_int 1 zero_lt_one) h1x).symm
  have heq : (fun x ↦ ∫ t in (0 : ℝ)..x, U t) ~[atTop] fun x ↦ x * U x / (α + 1) :=
    h_sum_ev.isEquivalent.trans (heq1.add_isLittleO h_head)
  exact ⟨heq, isEquivalent_of_tendsto_div_one_sub_aux hα1.ne' heq hU.eventually_pos⟩

/-- **Karamata's Direct Integration Characterization** ($\alpha > -1$, threshold $x_0 > 0$). -/
theorem isRegularlyVarying_iff_tendsto_mul_div_integral {U : ℝ → ℝ} {α x₀ : ℝ}
    (hα : -1 < α) (hx₀ : 0 < x₀) (hmeas : Measurable U)
    (hloc : LocallyIntegrableOn U (Ici x₀) volume) (hU_pos : ∀ᶠ x in atTop, 0 < U x) :
    IsRegularlyVarying U α ↔
      Tendsto (fun x ↦ x * U x / ∫ t in x₀..x, U t) atTop (𝓝 (α + 1)) :=
  ⟨fun h ↦ (h.isEquivalent_integral_of_pos hmeas hα hx₀ hloc).2,
   fun h ↦ IsRegularlyVarying.of_tendsto_mul_div_integral hα hx₀ hloc hU_pos h⟩

/-- **Karamata's Direct Integration Characterization** ($\alpha > -1$, origin integral
$\int_0^x$). -/
theorem isRegularlyVarying_iff_tendsto_mul_div_integral_zero {U : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hmeas : Measurable U)
    (hU_int : ∀ x > 0, IntervalIntegrable U volume 0 x) (hU_pos : ∀ᶠ x in atTop, 0 < U x) :
    IsRegularlyVarying U α ↔
      Tendsto (fun x ↦ x * U x / ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 (α + 1)) :=
  ⟨fun h ↦ (h.isEquivalent_integral_zero hmeas hα hU_int).2,
   fun h ↦ IsRegularlyVarying.of_tendsto_mul_div_integral_zero hα hU_int hU_pos h⟩

/-- **Karamata's Tail Integral Converse** ($\alpha < -1$):
if $U$ is eventually positive and $x U(x) / \int_x^\infty U(t)\,\mathrm{d}t \to -(\alpha + 1)$,
then $U$ is regularly varying of index $\alpha$ at $+\infty$. (Tail integrability is inferred
automatically from the nonzero ratio limit.) -/
theorem IsRegularlyVarying.of_tendsto_mul_div_setIntegral_Ioi {U : ℝ → ℝ} {α : ℝ}
    (hα : α < -1) (hU_pos : ∀ᶠ x in atTop, 0 < U x)
    (hlim : Tendsto (fun x ↦ x * U x / ∫ t in Ioi x, U t) atTop (𝓝 (-(α + 1)))) :
    IsRegularlyVarying U α := by
  have h_neg : α + 1 < 0 := by linarith
  have h_pos : 0 < -(α + 1) := by linarith
  let J : ℝ → ℝ := fun x ↦ ∫ t in Ioi x, U t
  have hJ_pos : ∀ᶠ x in atTop, 0 < J x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU_pos, hlim.eventually (lt_mem_nhds h_pos)]
      with x hx hUx hdiv
    by_contra hle; push Not at hle
    exact (div_nonpos_of_nonneg_of_nonpos (mul_pos hx hUx).le hle).not_gt hdiv
  obtain ⟨x₀, hx₀_pos, hJx₀_ne⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hJ_pos.mono fun _ h ↦ h.ne')).exists
  have hx₀_int : IntegrableOn U (Ioi x₀) volume := by
    by_contra hnot
    exact hJx₀_ne (integral_undef hnot)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hJ_pos
  let T : ℝ := max (x₀ + 1) T₀
  have hT_pos : 0 < T := (by linarith : 0 < x₀ + 1).trans_le (le_max_left _ _)
  have h_ftc : ∀ a b, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ (-U t) / J t) volume a b ∧
      (∫ t in a..b, (-U t) / J t) = Real.log (J b) - Real.log (J a) := by
    intro a b ha hab
    have ha_x₀ : x₀ < a := lt_of_lt_of_le (lt_add_one x₀) ((le_max_left _ _).trans ha)
    let U' : ℝ → ℝ := (Ioi x₀).indicator U
    have hU'_int : Integrable U' volume := (integrable_indicator_iff measurableSet_Ioi).mpr hx₀_int
    have h_sub_I : ∀ x, a ≤ x → ∫ t in a..x, U' t = J a - J x := fun x hax ↦ by
      have ha_int : IntegrableOn U (Ioi a) volume :=
        hx₀_int.mono_set (Ioi_subset_Ioi ha_x₀.le)
      have hx_int : IntegrableOn U (Ioi x) volume :=
        hx₀_int.mono_set (Ioi_subset_Ioi (ha_x₀.le.trans hax))
      have h_split : Ioi a = Ioc a x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hax).symm
      have h_eq_set : ∫ t in Ioi a, U t = (∫ t in Ioc a x, U t) + ∫ t in Ioi x, U t := by
        rw [h_split]
        exact setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (ha_int.mono_set Ioc_subset_Ioi_self) hx_int
      have h_int_eq : ∫ t in a..x, U' t = ∫ t in Ioc a x, U t := by
        rw [intervalIntegral.integral_of_le hax]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          Set.indicator_of_mem (s := Ioi x₀) (ha_x₀.trans ht.1) U
      dsimp only [J]; linarith
    have hJ_sub : ∀ x ∈ Icc a b, J x = J a - ∫ t in a..x, U' t := fun x hx ↦ by
      rw [h_sub_I x hx.1]; ring
    have hJ_ac : AbsolutelyContinuousOnInterval J a b := by
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ J a) a b :=
        (LipschitzWith.const (J a)).lipschitzOnWith.absolutelyContinuousOnInterval
      have hi := hU'_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
        (left_mem_uIcc (a := a) (b := b))
      exact (hc.sub hi).congr fun x hx ↦ (hJ_sub x (uIcc_of_le hab ▸ hx)).symm
    have hJ_ne : ∀ t ∈ uIcc a b, J t ≠ 0 := fun t ht ↦
      (hT₀ t (((le_max_right _ _).trans ha).trans (uIcc_of_le hab ▸ ht).1)).ne'
    have hJ_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt J (-U t) t := by
      have h_ae := LocallyIntegrable.ae_hasDerivAt_integral hU'_int.locallyIntegrable
      filter_upwards [h_ae, volume.ae_ne b] with t ht htb hmem
      rw [uIoc_of_le hab] at hmem
      have ht_oo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
      have hU't : U' t = U t := Set.indicator_of_mem (s := Ioi x₀) (ha_x₀.trans hmem.1) U
      rw [← hU't]
      refine ((ht a).const_sub (J a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with x hx
      exact hJ_sub x ⟨hx.1.le, hx.2.le⟩
    exact ⟨hJ_ac.intervalIntegrable_div_of_ae_hasDerivAt hJ_ne hJ_deriv,
      hJ_ac.integral_div_eq_log_sub_log hJ_ne hJ_deriv⟩
  refine isRegularlyVarying_of_tendsto_mul_div_ftc h_neg.ne ?_
    (fun x ↦ by simp [not_lt.mpr h_neg.le]) hJ_pos ⟨T, hT_pos, h_ftc⟩
  simpa only [abs_of_neg h_neg] using hlim

/-- **Karamata's Tail Integration Theorem** ($\alpha < -1$):
if $U \in \mathrm{RV}_\alpha$ ($\alpha < -1$) is Borel measurable, then $U$ is eventually
integrable on $(x, \infty)$, $\int_x^\infty U(t)\,\mathrm{d}t \sim \frac{x U(x)}{-(\alpha + 1)}$,
and $x U(x) / \int_x^\infty U(t)\,\mathrm{d}t \to -(\alpha + 1)$. -/
theorem IsRegularlyVarying.isEquivalent_setIntegral_Ioi {U : ℝ → ℝ} {α : ℝ}
    (hU : IsRegularlyVarying U α) (hmeas : Measurable U) (hα : α < -1) :
    (∀ᶠ x in atTop, IntegrableOn U (Ioi x) volume) ∧
      ((fun x ↦ ∫ t in Ioi x, U t) ~[atTop] fun x ↦ x * U x / (-(α + 1))) ∧
      Tendsto (fun x ↦ x * U x / ∫ t in Ioi x, U t) atTop (𝓝 (-(α + 1))) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-α) * U t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hU
  have hL_meas : Measurable L := (measurable_id.pow_const (-α)).mul hmeas
  have hint_ev := hL.eventually_integrableOn_Ioi_rpow_mul hL_meas hα
  have hint : ∀ᶠ x in atTop, IntegrableOn U (Ioi x) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hint_ev] with x hx hIx
    refine hIx.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := hx.trans ht
    dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero,
      one_mul]
  have heq_main := hL.isEquivalent_setIntegral_Ioi_rpow_mul hL_meas hα
  have h_lhs : (fun x ↦ ∫ t in Ioi x, t ^ α * L t) =ᶠ[atTop] fun x ↦ ∫ t in Ioi x, U t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := hx.trans ht
    dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero,
      one_mul]
  have h_rhs : (fun x ↦ x ^ (α + 1) * L x / (-α - 1)) =ᶠ[atTop]
      fun x ↦ x * U x / (-(α + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    rw [Real.rpow_add_one hx.ne',
      show x ^ α * x * (x ^ (-α) * U x) = (x ^ α * x ^ (-α)) * (x * U x) by ring,
      ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul,
      show -α - 1 = -(α + 1) by ring]
  have heq : (fun x ↦ ∫ t in Ioi x, U t) ~[atTop] fun x ↦ x * U x / (-(α + 1)) :=
    h_lhs.symm.isEquivalent.trans (heq_main.trans h_rhs.isEquivalent)
  exact ⟨hint, heq, isEquivalent_of_tendsto_div_one_sub_aux (by linarith) heq hU.eventually_pos⟩

/-- **Karamata's Tail Integral Characterization** ($\alpha < -1$). -/
theorem isRegularlyVarying_iff_tendsto_mul_div_setIntegral_Ioi {U : ℝ → ℝ} {α : ℝ}
    (hα : α < -1) (hmeas : Measurable U) (hU_pos : ∀ᶠ x in atTop, 0 < U x) :
    IsRegularlyVarying U α ↔
      Tendsto (fun x ↦ x * U x / ∫ t in Ioi x, U t) atTop (𝓝 (-(α + 1))) :=
  ⟨fun h ↦ (h.isEquivalent_setIntegral_Ioi hmeas hα).2.2,
   fun h ↦ IsRegularlyVarying.of_tendsto_mul_div_setIntegral_Ioi hα hU_pos h⟩

/-! ### 2. The de Haan Class $\Pi_\beta(L)$ -/

/-- The **de Haan class** $\Pi_\beta(L)$: $L : \mathbb{R} \to \mathbb{R}$ is slowly varying at
$+\infty$ and $\lim_{x \to +\infty} (f(t x) - f(x)) / L(x) = \beta \log t$ for every $t > 0$. -/
@[expose]
def IsDeHaan (f L : ℝ → ℝ) (β : ℝ) : Prop :=
  IsSlowlyVarying L ∧ ∀ t > 0, Tendsto (fun x ↦ (f (t * x) - f x) / L x) atTop (𝓝 (β * Real.log t))

/-- Characterization of `IsDeHaan f L β` by slow variation of `L` and increment limits for all
`t > 0`. -/
lemma isDeHaan_iff {f L : ℝ → ℝ} {β : ℝ} :
    IsDeHaan f L β ↔ IsSlowlyVarying L ∧
      ∀ t > 0, Tendsto (fun x ↦ (f (t * x) - f x) / L x) atTop (𝓝 (β * Real.log t)) :=
  Iff.rfl

/-- Definitional unfolding of `IsDeHaan f L β`. -/
lemma isDeHaan_def (f L : ℝ → ℝ) (β : ℝ) :
    IsDeHaan f L β = (IsSlowlyVarying L ∧
      ∀ t > 0, Tendsto (fun x ↦ (f (t * x) - f x) / L x) atTop (𝓝 (β * Real.log t))) :=
  rfl

/-- Auxiliary slow variation extraction from `IsDeHaan f L β`. -/
lemma IsDeHaan.isSlowlyVarying {f L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f L β) :
    IsSlowlyVarying L := hf.1

/-- Increment limit `(f (t * x) - f x) / L x → β * Real.log t` for `t > 0`. -/
lemma IsDeHaan.tendsto_sub_div {f L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f L β) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun x ↦ (f (t * x) - f x) / L x) atTop (𝓝 (β * Real.log t)) := hf.2 t ht

/-- Right-multiplied increment limit `(f (x * t) - f x) / L x → β * Real.log t` for `t > 0`. -/
lemma IsDeHaan.tendsto_sub_div_mul_right {f L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f L β) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun x ↦ (f (x * t) - f x) / L x) atTop (𝓝 (β * Real.log t)) := by
  simpa only [mul_comm] using hf.tendsto_sub_div ht

/-- Equivalence characterizing `IsDeHaan f L β` via `t > 1` only. -/
theorem isDeHaan_iff_gt_one {f L : ℝ → ℝ} {β : ℝ} :
    IsDeHaan f L β ↔ IsSlowlyVarying L ∧
      ∀ t > 1, Tendsto (fun x ↦ (f (t * x) - f x) / L x) atTop (𝓝 (β * Real.log t)) := by
  refine ⟨fun ⟨hL, h⟩ ↦ ⟨hL, fun t ht ↦ h t (zero_lt_one.trans ht)⟩, fun ⟨hL, h⟩ ↦ ⟨hL, ?_⟩⟩
  intro t ht
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hinv : 1 < t⁻¹ := one_lt_inv₀ ht |>.mpr ht1
    have hcomp := ((h t⁻¹ hinv).comp (tendsto_id.const_mul_atTop ht)).mul
      (hL.tendsto_div ht)
    have h_lim_eq : -(β * Real.log t⁻¹ * 1) = β * Real.log t := by
      rw [Real.log_inv]; ring
    rw [← h_lim_eq]
    refine hcomp.neg.congr' ?_
    filter_upwards [hL.eventually_ne_zero, (tendsto_id.const_mul_atTop ht).eventually
      hL.eventually_ne_zero] with x hLx hLtx
    dsimp only [Function.comp_apply, id_eq] at hLtx ⊢
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    field_simp [hLx, hLtx]; ring
  · simp
  · exact h t ht1

/-- `IsDeHaan f L β` is invariant under eventual equality of `f` along `atTop`. -/
theorem IsDeHaan.congr {f₁ f₂ L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f₁ L β)
    (heq : f₁ =ᶠ[atTop] f₂) : IsDeHaan f₂ L β := by
  refine ⟨hf.isSlowlyVarying, fun t ht ↦ ?_⟩
  have hmul : ∀ᶠ x in atTop, f₁ (t * x) = f₂ (t * x) :=
    (tendsto_id.const_mul_atTop ht).eventually heq
  exact (hf.tendsto_sub_div ht).congr'
    (hmul.mp (heq.mono fun x h1 h2 ↦ by dsimp only; rw [h1, h2]))

/-- Scaling `f` by `c : ℝ` scales the de Haan index by `c`. -/
theorem IsDeHaan.const_mul {f L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f L β) (c : ℝ) :
    IsDeHaan (fun x ↦ c * f x) L (c * β) := by
  refine ⟨hf.isSlowlyVarying, fun t ht ↦ ?_⟩
  have h := (hf.tendsto_sub_div ht).const_mul c
  rw [show c * (β * Real.log t) = (c * β) * Real.log t by ring] at h
  exact h.congr fun x ↦ by dsimp only; ring

/-- Adding a constant to `f` preserves `IsDeHaan`. -/
theorem IsDeHaan.add_const {f L : ℝ → ℝ} {β : ℝ} (hf : IsDeHaan f L β) (c : ℝ) :
    IsDeHaan (fun x ↦ f x + c) L β := by
  refine ⟨hf.isSlowlyVarying, fun t ht ↦ ?_⟩
  exact (hf.tendsto_sub_div ht).congr fun x ↦ by dsimp only; ring_nf

/-- Adding two functions in `Π_β₁(L)` and `Π_β₂(L)` yields a function in `Π_{β₁ + β₂}(L)`. -/
theorem IsDeHaan.add {f₁ f₂ L : ℝ → ℝ} {β₁ β₂ : ℝ}
    (hf₁ : IsDeHaan f₁ L β₁) (hf₂ : IsDeHaan f₂ L β₂) :
    IsDeHaan (fun x ↦ f₁ x + f₂ x) L (β₁ + β₂) := by
  refine ⟨hf₁.isSlowlyVarying, fun t ht ↦ ?_⟩
  have h := (hf₁.tendsto_sub_div ht).add (hf₂.tendsto_sub_div ht)
  rw [show β₁ * Real.log t + β₂ * Real.log t = (β₁ + β₂) * Real.log t by ring] at h
  exact h.congr fun x ↦ by dsimp only; ring

/-- The natural logarithm belongs to $\Pi_1(1)$. -/
theorem isDeHaan_log : IsDeHaan Real.log (fun _ ↦ 1) 1 := by
  refine ⟨isSlowlyVarying_const zero_lt_one, fun t ht ↦ ?_⟩
  rw [one_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_mul ht.ne' hx.ne', add_sub_cancel_right, div_one]

/-- The exponential function does not belong to $\Pi_\beta(L)$ for any $L, \beta$. -/
theorem not_isDeHaan_exp (L : ℝ → ℝ) (β : ℝ) : ¬ IsDeHaan Real.exp L β := by
  rintro ⟨hL, h⟩
  obtain ⟨T_pos, hT_pos⟩ := eventually_atTop.mp hL.eventually_pos
  obtain ⟨T_2, hT_2⟩ := eventually_atTop.mp
    ((hL.tendsto_div two_pos).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let u₀ : ℝ := max 1 (max T_pos T_2)
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hL_pow : ∀ k : ℕ, 0 < L ((2 : ℝ) ^ k * u₀) ∧ L ((2 : ℝ) ^ k * u₀) ≤ (2 : ℝ) ^ k * L u₀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨hT_pos u₀ ((le_max_left _ _).trans (le_max_right _ _)), le_rfl⟩
    | succ k ih =>
      have hk_ge : max T_pos T_2 ≤ (2 : ℝ) ^ k * u₀ :=
        (le_max_right _ _).trans (le_mul_of_one_le_left hu₀_pos.le (one_le_pow₀ one_le_two))
      have h_pos_next : 0 < L ((2 : ℝ) ^ (k + 1) * u₀) :=
        hT_pos _ ((le_max_left _ _).trans
          ((le_max_right _ _).trans (le_mul_of_one_le_left hu₀_pos.le (one_le_pow₀ one_le_two))))
      have h_div : L (2 * ((2 : ℝ) ^ k * u₀)) / L ((2 : ℝ) ^ k * u₀) < 2 :=
        hT_2 _ ((le_max_right _ _).trans hk_ge)
      have h_mul : L (2 * ((2 : ℝ) ^ k * u₀)) ≤ 2 * L ((2 : ℝ) ^ k * u₀) :=
        ((div_lt_iff₀ ih.1).mp h_div).le
      refine ⟨h_pos_next, ?_⟩
      rw [pow_succ', mul_assoc]
      nlinarith [ih.2]
  let x : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * u₀
  have hx_top : Tendsto x atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hu₀_pos
  have h_lim_seq : Tendsto (fun k ↦ (Real.exp (2 * x k) - Real.exp (x k)) / L (x k))
      atTop (𝓝 (β * Real.log 2)) :=
    (h 2 two_pos).comp hx_top
  have hLu₀_pos : 0 < L u₀ := hT_pos u₀ ((le_max_left _ _).trans (le_max_right _ _))
  have h_exp_top : Tendsto (fun k ↦ (Real.exp (2 * x k) - Real.exp (x k)) / (x k * (L u₀ / u₀)))
      atTop atTop := by
    have hc : 0 < (Real.exp 1 - 1) * (u₀ / L u₀) :=
      mul_pos (sub_pos.mpr (by linarith [Real.add_one_lt_exp one_ne_zero]))
        (div_pos hu₀_pos hLu₀_pos)
    have h_base : Tendsto (fun t : ℝ ↦ (Real.exp t / t) * ((Real.exp 1 - 1) * (u₀ / L u₀)))
        atTop atTop :=
      ((Real.tendsto_exp_div_pow_atTop 1).congr fun t ↦ by simp).atTop_mul_const hc
    have h_quot : Tendsto (fun t : ℝ ↦ (Real.exp (2 * t) - Real.exp t) / (t * (L u₀ / u₀)))
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ h_base
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have h2e : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [← Real.exp_add, two_mul]
      have he_le : Real.exp 1 - 1 ≤ Real.exp t - 1 := sub_le_sub_right (Real.exp_le_exp.mpr ht) 1
      have h_eq : (Real.exp (2 * t) - Real.exp t) / (t * (L u₀ / u₀)) =
          (Real.exp t / t) * ((Real.exp t - 1) * (u₀ / L u₀)) := by
        rw [h2e]; field_simp [ht_pos.ne', hu₀_pos.ne', hLu₀_pos.ne']
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he_le (div_pos hu₀_pos hLu₀_pos).le)
        (div_nonneg (Real.exp_pos t).le ht_pos.le)
    exact h_quot.comp hx_top
  have h_mono : ∀ k : ℕ,
      (Real.exp (2 * x k) - Real.exp (x k)) / (x k * (L u₀ / u₀)) ≤
        (Real.exp (2 * x k) - Real.exp (x k)) / L (x k) := fun k ↦ by
    have hx_pos : 0 < x k := mul_pos (pow_pos two_pos k) hu₀_pos
    have hLk := hL_pow k
    have h_le : L (x k) ≤ x k * (L u₀ / u₀) := by
      dsimp only [x]
      calc L ((2 : ℝ) ^ k * u₀) ≤ (2 : ℝ) ^ k * L u₀ := hLk.2
        _ = (2 : ℝ) ^ k * u₀ * (L u₀ / u₀) := by field_simp [hu₀_pos.ne']
    have h_num : 0 ≤ Real.exp (2 * x k) - Real.exp (x k) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    exact div_le_div_of_nonneg_left h_num hLk.1 h_le
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_mono h_mono h_exp_top) _ h_lim_seq

/-- There exist functions belonging to a de Haan class. -/
theorem exists_isDeHaan : ∃ f L β, IsDeHaan f L β := ⟨Real.log, fun _ ↦ 1, 1, isDeHaan_log⟩

/-- There exist functions not belonging to any de Haan class. -/
theorem exists_not_isDeHaan : ∃ f L β, ¬ IsDeHaan f L β :=
  ⟨Real.exp, fun _ ↦ 1, 0, not_isDeHaan_exp _ _⟩

/-! ### 3. Geluk–de Haan Monotone Increment Bound and Mellin-Tail Limit -/

/-- Exact convergence and evaluation $\int_1^\infty y^{-\alpha - 1} \log y\,\mathrm{d}y
= 1/\alpha^2$ for $\alpha > 0$. -/
theorem integrableOn_Ioi_rpow_neg_sub_one_mul_log {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-α - 1) * Real.log y) (Ioi 1) volume := by
  let δ : ℝ := α / 2
  have hδ : 0 < δ := half_pos hα
  have h_dom : IntegrableOn (fun y : ℝ ↦ δ⁻¹ * y ^ (-(1 + δ))) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp only [δ]; linarith) zero_lt_one).const_mul δ⁻¹
  refine h_dom.mono'
    (((measurable_id.pow_const (-α - 1)).mul Real.measurable_log).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hy_pos : 0 < y := zero_lt_one.trans hy
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy.le
  have hlog_le : Real.log y ≤ δ⁻¹ * y ^ δ := by
    have h1 : δ * Real.log y ≤ y ^ δ := by
      have h_e := Real.add_one_le_exp (δ * Real.log y)
      rw [mul_comm δ, ← Real.rpow_def_of_pos hy_pos] at h_e
      linarith
    exact (le_inv_mul_iff₀ hδ).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) hlog_nn)]
  calc y ^ (-α - 1) * Real.log y
      ≤ y ^ (-α - 1) * (δ⁻¹ * y ^ δ) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hy_pos.le _)
    _ = δ⁻¹ * y ^ (δ - α - 1) := by
        rw [show y ^ (-α - 1) * (δ⁻¹ * y ^ δ) = δ⁻¹ * (y ^ (-α - 1) * y ^ δ) by ring,
          ← Real.rpow_add hy_pos]; congr 2; ring
    _ ≤ δ⁻¹ * y ^ (-(1 + δ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
        exact Real.rpow_le_rpow_of_exponent_le hy.le (by dsimp only [δ]; linarith)

/-- Exact evaluation $\int_1^\infty y^{-\alpha - 1} \log y\,\mathrm{d}y = 1/\alpha^2$ for
$\alpha > 0$. -/
theorem integral_Ioi_rpow_neg_sub_one_mul_log {α : ℝ} (hα : 0 < α) :
    ∫ y in Ioi (1 : ℝ), y ^ (-α - 1) * Real.log y = 1 / α ^ 2 := by
  let F : ℝ → ℝ := fun y ↦ -(y ^ (-α) / α) * (Real.log y + α⁻¹)
  have hF_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F (y ^ (-α - 1) * Real.log y) y := by
    intro y hy
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * y ^ (-α - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have hpow' : HasDerivAt (fun t : ℝ ↦ -(t ^ (-α) / α)) (y ^ (-α - 1)) y := by
      have h1 := (hpow.div_const α).neg
      have h2 : -((-α) * y ^ (-α - 1) / α) = y ^ (-α - 1) := by field_simp [hα.ne']
      rwa [h2] at h1
    have hlog : HasDerivAt (fun t ↦ Real.log t + α⁻¹) y⁻¹ y :=
      (Real.hasDerivAt_log hy.ne').add_const α⁻¹
    have hmul := hpow'.mul hlog
    have h1 : y ^ (-α) * y⁻¹ = y ^ (-α - 1) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy]; ring_nf
    have h_eq : y ^ (-α - 1) * (Real.log y + α⁻¹) + -(y ^ (-α) / α) * y⁻¹ =
        y ^ (-α - 1) * Real.log y := by
      calc y ^ (-α - 1) * (Real.log y + α⁻¹) + -(y ^ (-α) / α) * y⁻¹
          = y ^ (-α - 1) * Real.log y + y ^ (-α - 1) * α⁻¹ - (y ^ (-α) * y⁻¹) * α⁻¹ := by
            ring
        _ = y ^ (-α - 1) * Real.log y := by rw [h1]; ring
    exact h_eq ▸ hmul
  have h_lim : Tendsto (fun R : ℝ ↦ ∫ y in (1 : ℝ)..R, y ^ (-α - 1) * Real.log y)
      atTop (𝓝 (1 / α ^ 2)) := by
    have h_pow : Tendsto (fun R : ℝ ↦ R ^ (-α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    have h_pow_log : Tendsto (fun R : ℝ ↦ R ^ (-α) * Real.log R) atTop (𝓝 0) :=
      isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log hα
    have h_F_lim : Tendsto F atTop (𝓝 0) := by
      have h_eq : F = fun R ↦ -(R ^ (-α) * Real.log R) / α - R ^ (-α) / α ^ 2 := by
        ext R; dsimp only [F]; ring
      rw [h_eq]
      simpa using (h_pow_log.neg.div_const α).sub (h_pow.div_const (α ^ 2))
    have h_rhs : Tendsto (fun R : ℝ ↦ F R - F 1) atTop (𝓝 (0 - F 1)) :=
      h_F_lim.sub tendsto_const_nhds
    have h_val : 0 - F 1 = 1 / α ^ 2 := by
      dsimp only [F]; rw [Real.one_rpow, Real.log_one, zero_add]; field_simp [hα.ne']; ring
    rw [h_val] at h_rhs
    refine h_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-α - 1) * Real.log y) volume 1 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        ((integrableOn_Ioi_rpow_neg_sub_one_mul_log hα).mono_set Ioc_subset_Ioi_self)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hF_deriv y (zero_lt_one.trans_le (uIcc_of_le hR ▸ hy).1)) hint).symm
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_Ioi_rpow_neg_sub_one_mul_log hα)
      tendsto_id) h_lim

/-- **Geluk–de Haan Monotone Increment Bound** (Geluk–de Haan 1987, Corollary 1.15):
if $f \in \Pi_\beta(L)$ is monotone nondecreasing on $[x_0, \infty)$, then for every $\delta > 0$
there exist $C > 0$ and $X \ge \max 1 x_0$ such that $0 < L(x)$ for all $x \ge X$ and
$0 \le (f(x y) - f(x)) / L(x) \le C y^\delta$ for all $x \ge X$ and all $y \ge 1$.
(Requires no measurability assumption on $L$ or $f$.) -/
theorem IsDeHaan.eventually_sub_div_le_rpow {f L : ℝ → ℝ} {β x₀ δ : ℝ}
    (hf : IsDeHaan f L β) (hmono : MonotoneOn f (Ici x₀)) (hδ : 0 < δ) :
    ∃ C > 0, ∃ X ≥ max 1 x₀, (∀ x ≥ X, 0 < L x) ∧
      ∀ x ≥ X, ∀ y ≥ 1,
        0 ≤ (f (x * y) - f x) / L x ∧ (f (x * y) - f x) / L x ≤ C * y ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow one_lt_two hδ
  let M₀ : ℝ := |β| * Real.log 2 + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have h_lt_M₀ : β * Real.log 2 < M₀ := by
    have h_le : β * Real.log 2 ≤ |β| * Real.log 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self β) (Real.log_pos one_lt_two).le
    dsimp only [M₀]; linarith
  obtain ⟨X_pos, hX_pos⟩ := eventually_atTop.mp hf.isSlowlyVarying.eventually_pos
  obtain ⟨X_L, hX_L⟩ := eventually_atTop.mp
    ((hf.isSlowlyVarying.tendsto_div two_pos).eventually (gt_mem_nhds h2δ))
  obtain ⟨X_f, hX_f⟩ := eventually_atTop.mp
    ((hf.tendsto_sub_div two_pos).eventually (gt_mem_nhds h_lt_M₀))
  let X : ℝ := max (max 1 x₀) (max X_pos (max X_L X_f))
  have hX_ge : max 1 x₀ ≤ X := le_max_left _ _
  have hpos : ∀ x ≥ X, 0 < L x := fun x hx ↦
    hX_pos x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hL2 : ∀ x ≥ X, L (2 * x) ≤ (2 : ℝ) ^ δ * L x := fun x hx ↦ by
    have hdiv := hX_L x (((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans hx)
    exact ((div_lt_iff₀ (hpos x hx)).mp hdiv).le
  have hf2 : ∀ x ≥ X, f (2 * x) - f x ≤ M₀ * L x := fun x hx ↦ by
    have hdiv := hX_f x (((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans hx)
    exact ((div_lt_iff₀ (hpos x hx)).mp hdiv).le
  let C : ℝ := M₀ * (2 : ℝ) ^ δ / ((2 : ℝ) ^ δ - 1)
  have hC_pos : 0 < C := div_pos (mul_pos hM₀_pos (by positivity)) (sub_pos.mpr h2δ)
  refine ⟨C, hC_pos, X, hX_ge, hpos, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 x₀).trans (hX_ge.trans hx))
  have hx_x₀ : x₀ ≤ x := (le_max_right 1 x₀).trans (hX_ge.trans hx)
  have hLx_pos : 0 < L x := hpos x hx
  have h_nn : 0 ≤ (f (x * y) - f x) / L x := by
    refine div_nonneg (sub_nonneg.mpr ?_) hLx_pos.le
    exact hmono hx_x₀ (hx_x₀.trans (le_mul_of_one_le_right hx_pos.le hy))
      (le_mul_of_one_le_right hx_pos.le hy)
  refine ⟨h_nn, ?_⟩
  have h_pow_ex : ∃ k : ℕ, y ≤ (2 : ℝ) ^ k :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop y).exists
  classical
  let k : ℕ := Nat.find h_pow_ex
  have hk_spec : y ≤ (2 : ℝ) ^ k := Nat.find_spec h_pow_ex
  have h_pow_step : ∀ n : ℕ, L ((2 : ℝ) ^ n * x) ≤ ((2 : ℝ) ^ δ) ^ n * L x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_ge : X ≤ (2 : ℝ) ^ n * x :=
        hx.trans (le_mul_of_one_le_left hx_pos.le (one_le_pow₀ one_le_two))
      rw [pow_succ', mul_assoc, pow_succ']
      calc L (2 * ((2 : ℝ) ^ n * x)) ≤ (2 : ℝ) ^ δ * L ((2 : ℝ) ^ n * x) := hL2 _ hn_ge
        _ ≤ (2 : ℝ) ^ δ * (((2 : ℝ) ^ δ) ^ n * L x) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ) ^ n * L x := by ring
  have h_sum_le : (f ((2 : ℝ) ^ k * x) - f x) ≤
      (M₀ * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ δ) ^ j) * L x := by
    have h_tel : f ((2 : ℝ) ^ k * x) - f x =
        ∑ j ∈ Finset.range k, (f (2 * ((2 : ℝ) ^ j * x)) - f ((2 : ℝ) ^ j * x)) := by
      have h_eq := Finset.sum_range_sub (fun j ↦ f ((2 : ℝ) ^ j * x)) k
      simp only [pow_zero, one_mul] at h_eq
      rw [← h_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_assoc]
    rw [h_tel, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_ge : X ≤ (2 : ℝ) ^ j * x :=
      hx.trans (le_mul_of_one_le_left hx_pos.le (one_le_pow₀ one_le_two))
    calc f (2 * ((2 : ℝ) ^ j * x)) - f ((2 : ℝ) ^ j * x)
        ≤ M₀ * L ((2 : ℝ) ^ j * x) := hf2 _ hj_ge
      _ ≤ M₀ * (((2 : ℝ) ^ δ) ^ j * L x) := mul_le_mul_of_nonneg_left (h_pow_step j) hM₀_pos.le
      _ = M₀ * ((2 : ℝ) ^ δ) ^ j * L x := by ring
  have h_mono_xy : f (x * y) - f x ≤ f ((2 : ℝ) ^ k * x) - f x := by
    refine sub_le_sub_right ?_ (f x)
    have hxy_le : x * y ≤ (2 : ℝ) ^ k * x := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk_spec hx_pos.le
    exact hmono (hx_x₀.trans (le_mul_of_one_le_right hx_pos.le hy))
      (hx_x₀.trans (le_mul_of_one_le_left hx_pos.le (one_le_pow₀ one_le_two))) hxy_le
  have h_geom :
      ∑ j ∈ Finset.range k, ((2 : ℝ) ^ δ) ^ j ≤ ((2 : ℝ) ^ δ) ^ k / ((2 : ℝ) ^ δ - 1) := by
    rw [geom_sum_eq h2δ.ne']
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr h2δ).le
  have h_pow_y : ((2 : ℝ) ^ δ) ^ k ≤ (2 : ℝ) ^ δ * y ^ δ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hδ.le)
        (Real.one_le_rpow hy hδ.le)
    · have hk_min : (2 : ℝ) ^ (k - 1) < y := by
        by_contra hle; push Not at hle
        exact (Nat.find_min h_pow_ex (Nat.sub_lt hk_pos zero_lt_one)).elim hle
      have h2k_lt : (2 : ℝ) ^ k < 2 * y := by
        calc (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hk_pos]
          _ < 2 * y := by linarith
      have hrpow_le : ((2 : ℝ) ^ k) ^ δ ≤ (2 * y) ^ δ :=
        Real.rpow_le_rpow (by positivity) h2k_lt.le hδ.le
      have h_comm : ((2 : ℝ) ^ δ) ^ k = ((2 : ℝ) ^ k) ^ δ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) k, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm δ (k : ℝ)]
      rw [h_comm, ← Real.mul_rpow two_pos.le (zero_le_one.trans hy)]
      exact hrpow_le
  have h_div : (f (x * y) - f x) / L x ≤ M₀ * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ δ) ^ j :=
    (div_le_iff₀ hLx_pos).mpr (h_mono_xy.trans h_sum_le)
  calc (f (x * y) - f x) / L x
      ≤ M₀ * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ δ) ^ j := h_div
    _ ≤ M₀ * (((2 : ℝ) ^ δ) ^ k / ((2 : ℝ) ^ δ - 1)) :=
        mul_le_mul_of_nonneg_left h_geom hM₀_pos.le
    _ ≤ M₀ * ((2 : ℝ) ^ δ * y ^ δ / ((2 : ℝ) ^ δ - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_pow_y (sub_pos.mpr h2δ).le)
          hM₀_pos.le
    _ = C * y ^ δ := by dsimp only [C]; ring

/-- **Monotone de Haan Mellin-Tail Limit**: if $f \in \Pi_\beta(L)$ is monotone nondecreasing on
$[x_0, \infty)$ and $\alpha > 0$, then for sufficiently large $x$ the function
$y \mapsto y^{-\alpha - 1} \frac{f(x y) - f(x)}{L(x)}$ is integrable on $(1, \infty)$ and
$$\lim_{x \to +\infty} \int_1^\infty y^{-\alpha - 1}
  \frac{f(x y) - f(x)}{L(x)}\,\mathrm{d}y = \frac{\beta}{\alpha^2}.$$ -/
theorem IsDeHaan.tendsto_setIntegral_Ioi_rpow_mul_sub_div {f L : ℝ → ℝ} {β x₀ α : ℝ}
    (hf : IsDeHaan f L β) (hmono : MonotoneOn f (Ici x₀)) (hα : 0 < α) :
    (∀ᶠ x in atTop,
        IntegrableOn (fun y ↦ y ^ (-α - 1) * ((f (x * y) - f x) / L x)) (Ioi 1) volume) ∧
      Tendsto (fun x ↦ ∫ y in Ioi (1 : ℝ), y ^ (-α - 1) * ((f (x * y) - f x) / L x))
        atTop (𝓝 (β / α ^ 2)) := by
  let δ : ℝ := α / 2
  have hδ : 0 < δ := half_pos hα
  obtain ⟨C, hC_pos, X, hX_ge, hL_pos, hbd⟩ := hf.eventually_sub_div_le_rpow hmono hδ
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let G : ℝ → ℝ → ℝ := fun x y ↦ y ^ (-α - 1) * ((f (x * y) - f x) / L x)
  let bound : ℝ → ℝ := fun y ↦ C * y ^ (δ - α - 1)
  have h_bound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp only [δ]; linarith) zero_lt_one).const_mul C
  have hG_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (G x) μ := by
    filter_upwards [eventually_ge_atTop X] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 x₀).trans (hX_ge.trans hx))
    have hx_x₀ : x₀ ≤ x := (le_max_right 1 x₀).trans (hX_ge.trans hx)
    let g : ℝ → ℝ := fun y ↦ if y ≤ 1 then 0 else (f (x * y) - f x) / L x
    have hg_mono : Monotone g := by
      intro y₁ y₂ hy₁₂
      by_cases h1 : y₁ ≤ 1 <;> by_cases h2 : y₂ ≤ 1
      · simp [g, h1, h2]
      · simp only [g, ite_eq_left h1, ite_eq_right h2]
        exact (hbd x hx y₂ (not_le.mp h2).le).1
      · exfalso; exact h1 (hy₁₂.trans h2)
      · simp only [g, ite_eq_right h1, ite_eq_right h2]
        refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ (f x)) (hL_pos x hx).le
        exact hmono (hx_x₀.trans (le_mul_of_one_le_right hx_pos.le (not_le.mp h1).le))
          (hx_x₀.trans (le_mul_of_one_le_right hx_pos.le (not_le.mp h2).le))
          (mul_le_mul_of_nonneg_left hy₁₂ hx_pos.le)
    have h_eq : G x =ᵐ[μ] fun y ↦ y ^ (-α - 1) * g y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      dsimp only [G, g]; rw [ite_eq_right (not_le.mpr hy)]
    have h_meas_rhs : Measurable (fun y ↦ y ^ (-α - 1) * g y) :=
      (measurable_id.pow_const (-α - 1)).mul hg_mono.measurable
    exact h_meas_rhs.aestronglyMeasurable.congr h_eq.symm
  have hG_le : ∀ᶠ x in atTop, ∀ᵐ y ∂μ, ‖G x y‖ ≤ bound y := by
    filter_upwards [eventually_ge_atTop X] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy_pos : 0 < y := zero_lt_one.trans hy
    have hxy := hbd x hx y hy.le
    dsimp only [G, bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) hxy.1)]
    calc y ^ (-α - 1) * ((f (x * y) - f x) / L x)
        ≤ y ^ (-α - 1) * (C * y ^ δ) :=
          mul_le_mul_of_nonneg_left hxy.2 (Real.rpow_nonneg hy_pos.le _)
      _ = C * y ^ (δ - α - 1) := by
          rw [show y ^ (-α - 1) * (C * y ^ δ) = C * (y ^ (-α - 1) * y ^ δ) by ring,
            ← Real.rpow_add hy_pos]; congr 2; ring
  have hint_ev : ∀ᶠ x in atTop, IntegrableOn (G x) (Ioi 1) volume := by
    filter_upwards [hG_meas, hG_le] with x hx_m hx_l
    exact h_bound_int.mono' hx_m hx_l
  have hG_lim : ∀ᵐ y ∂μ, Tendsto (fun x ↦ G x y) atTop (𝓝 (y ^ (-α - 1) * (β * Real.log y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    exact tendsto_const_nhds.mul (hf.tendsto_sub_div_mul_right (zero_lt_one.trans hy))
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_le h_bound_int hG_lim
  have h_eval : ∫ y, y ^ (-α - 1) * (β * Real.log y) ∂μ = β / α ^ 2 := by
    change ∫ y in Ioi (1 : ℝ), y ^ (-α - 1) * (β * Real.log y) = β / α ^ 2
    have h_eq : (fun y : ℝ ↦ y ^ (-α - 1) * (β * Real.log y)) =
        fun y : ℝ ↦ β * (y ^ (-α - 1) * Real.log y) := by ext y; ring
    rw [h_eq, MeasureTheory.integral_const_mul, integral_Ioi_rpow_neg_sub_one_mul_log hα]
    ring
  rw [h_eval] at h_dct
  exact ⟨hint_ev, h_dct⟩

end Asymptotics
