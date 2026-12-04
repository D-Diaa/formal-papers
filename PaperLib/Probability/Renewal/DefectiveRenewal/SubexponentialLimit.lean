module

public import PaperLib.Probability.Renewal.HeavyTail.SubexponentialKesten

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Defective Renewal Equations and Exponential Kernel Tail Preservation

This module establishes the defective renewal density tail equivalence
`ProbabilityTheory.defectiveRenewalDensity_isEquivalent`, existence, minimality, Volterra
uniqueness, and tail asymptotics for the Neumann renewal series solution
`ProbabilityTheory.renewalSeriesSol`, and exponential kernel tail preservation under regular
variation (`ProbabilityTheory.isEquivalent_posDensityConv_exp_neg_of_isRegularlyVarying`).

## Main declarations

- `ProbabilityTheory.defectiveRenewalDensity_isEquivalent`,
  `ProbabilityTheory.measurable_defectiveRenewalDensity`,
  `ProbabilityTheory.measurable_renewalSeriesSol`,
  `ProbabilityTheory.renewalSeriesSol_eq_add_posDensityConv`,
  `ProbabilityTheory.renewalSeriesSol_le_of_eq_add_posDensityConv`,
  `ProbabilityTheory.eq_renewalSeriesSol_of_locallyBounded`,
  `ProbabilityTheory.renewalSeriesSol_isEquivalent`,
  `ProbabilityTheory.isEquivalent_posDensityConv_exp_neg_of_isRegularlyVarying`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

namespace ProbabilityTheory

private lemma indicator_Ioo_sub_eq {α : Type*} [Zero α] (h : ℝ → α) (a b t s : ℝ) :
    (Ioo (t - b) (t - a)).indicator h (t - s) = (Ioo a b).indicator (fun x ↦ h (t - x)) s := by
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem (s := Ioo (t - b) (t - a)) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      indicator_of_mem (s := Ioo a b) hs]
  · rw [indicator_of_notMem (s := Ioo (t - b) (t - a))
      (fun h' ↦ hs ⟨by linarith [h'.2], by linarith [h'.1]⟩),
      indicator_of_notMem (s := Ioo a b) hs]

private lemma setIntegral_Ioo_sub (h : ℝ → ℝ) (a b t : ℝ) :
    ∫ s in Ioo a b, h (t - s) = ∫ u in Ioo (t - b) (t - a), h u := by
  simp only [← integral_indicator measurableSet_Ioo]
  rw [← integral_sub_left_eq_self (fun u ↦ (Ioo (t - b) (t - a)).indicator h u) volume t]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm)

private lemma integrableOn_Ioo_sub {h : ℝ → ℝ} {a b t : ℝ}
    (hh : IntegrableOn h (Ioo (t - b) (t - a)) volume) :
    IntegrableOn (fun s ↦ h (t - s)) (Ioo a b) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have heq : (Ioo a b).indicator (fun s ↦ h (t - s)) =
      fun s ↦ (Ioo (t - b) (t - a)).indicator h (t - s) :=
    funext fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm
  rw [heq]
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr hh).comp_sub_left t

private lemma setIntegral_Ioo_split {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hint : IntegrableOn h (Ioo a c) volume) :
    ∫ s in Ioo a c, h s = (∫ s in Ioo a b, h s) + ∫ s in Ioo b c, h s := by
  have h1 : IntegrableOn h (Ioc a b) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hint.mono_set (Ioo_subset_Ioo_right hbc.le)
  have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← Ioc_union_Ioo_eq_Ioo hab hbc, setIntegral_union hdisj measurableSet_Ioo h1
    (hint.mono_set (Ioo_subset_Ioo_left hab)), integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_of_nonneg_bound {g : ℝ → ℝ} {a b C : ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ s ∈ Ioo a b, 0 ≤ g s) (hC : ∀ s ∈ Ioo a b, g s ≤ C) :
    IntegrableOn g (Ioo a b) volume := by
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    hg_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s hs)]; exact hC s hs


private lemma setIntegral_Ioo_sub_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in Ioo 0 t, (t - s) ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hrefl := setIntegral_Ioo_sub (fun u ↦ u ^ n) 0 t t
  rw [sub_self, sub_zero] at hrefl
  rw [hrefl, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma factorial_conv_step {g k : ℝ → ℝ} {u C M : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hg_meas : Measurable g) (hk_meas : Measurable k) (hg0 : ∀ s > 0, 0 ≤ g s)
    (hk0 : ∀ s > 0, 0 ≤ k s)
    (hg_le : ∀ s ∈ Ioo 0 u, g (u - s) ≤ C * (u - s) ^ n / (n.factorial : ℝ))
    (hk_le : ∀ s ∈ Ioo 0 u, k s ≤ M) (hC0 : 0 ≤ C) :
    posDensityConv g k u ≤ C * M * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [posDensityConv_apply]
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (C * M / (n.factorial : ℝ)) * (u - s) ^ n) (Ioo 0 u) volume :=
    ((continuous_const.sub continuous_id).pow n |>.const_mul _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hpt : ∀ s ∈ Ioo 0 u, g (u - s) * k s ≤ (C * M / (n.factorial : ℝ)) * (u - s) ^ n := by
    intro s hs
    calc g (u - s) * k s ≤ (C * (u - s) ^ n / (n.factorial : ℝ)) * M :=
          mul_le_mul (hg_le s hs) (hk_le s hs) (hk0 s hs.1)
            (div_nonneg (mul_nonneg hC0 (pow_nonneg (sub_pos.mpr hs.2).le n)) (Nat.cast_nonneg _))
      _ = (C * M / (n.factorial : ℝ)) * (u - s) ^ n := by ring
  have hint : IntegrableOn (fun s ↦ g (u - s) * k s) (Ioo 0 u) volume := by
    refine hdom_int.mono'
      ((hg_meas.comp (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _ (sub_pos.mpr hs.2)) (hk0 s hs.1))]
    exact hpt s hs
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  calc ∫ s in Ioo 0 u, g (u - s) * k s
      ≤ ∫ s in Ioo 0 u, (C * M / (n.factorial : ℝ)) * (u - s) ^ n :=
        setIntegral_mono_on hint hdom_int measurableSet_Ioo hpt
    _ = (C * M / (n.factorial : ℝ)) * (u ^ (n + 1) / (n + 1 : ℝ)) := by
        rw [integral_const_mul, setIntegral_Ioo_sub_pow hu n]
    _ = C * M * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hnf, hn1]

/-! ### Defective Renewal Equation and Exponential Tail Preservation -/

private lemma posDensityConvPow_div_const (k : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∀ (n : ℕ) (t : ℝ),
      posDensityConvPow k (n + 1) t = ρ ^ (n + 1) * posDensityConvPow (fun s ↦ k s / ρ) (n + 1) t
  | 0, t => by simp [mul_div_cancel₀ _ hρ]
  | n + 1, t => by
    simp only [posDensityConvPow_add_two, posDensityConv_apply]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [posDensityConvPow_div_const k hρ n (t - s), pow_succ]
    field_simp [hρ]; ring

/-- Defective renewal density tail equivalence: if $k$ is a nonnegative locally bounded kernel on
$(0, \infty)$ with $\rho = \int_0^\infty k \in (0, 1)$ whose normalized density $f = k / \rho$ is
subexponential and satisfies a local Kesten bound, then
$\sum_{n=1}^\infty k^{\ast n}(t) \sim k(t) / (1 - \rho)^2$ as $t \to +\infty$. -/
theorem defectiveRenewalDensity_isEquivalent {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M)
    (hk_int : IntegrableOn k (Ioi 0) volume) (hρ : ∫ s in Ioi 0, k s ∈ Ioo 0 1)
    (hf_sub : IsSubexponentialDensity (fun s ↦ k s / ∫ u in Ioi 0, k u))
    (hf_kesten : ∀ ε ∈ Ioo 0 1, ∃ C > 0, ∃ t₀ > 0, ∀ n ≥ 1, ∀ t ≥ t₀,
      posDensityConvPow (fun s ↦ k s / ∫ u in Ioi 0, k u) n t ≤
        C * (1 + ε) ^ n * (k t / ∫ u in Ioi 0, k u)) :
    defectiveRenewalDensity k ~[atTop] fun t ↦ k t / (1 - ∫ s in Ioi 0, k s) ^ 2 := by
  let ρ : ℝ := ∫ u in Ioi 0, k u
  have hρ_pos : 0 < ρ := hρ.1
  have hρ_lt1 : ρ < 1 := hρ.2
  have hk_int_self : IntegrableOn k (Ioi 0) volume := hk_int
  have h_sum_t : ∀ t : ℝ, Summable (fun n : ℕ ↦ posDensityConvPow k (n + 1) t) :=
    summable_posDensityConvPow hk_meas hk0 hk_loc
  let f : ℝ → ℝ := fun s ↦ k s / ρ
  let ε : ℝ := min (1 / 2) ((1 - ρ) / (2 * ρ))
  have hε_mem : ε ∈ Ioo 0 1 :=
    ⟨lt_min (by norm_num) (div_pos (by linarith) (by positivity)),
     (min_le_left _ _).trans_lt (by norm_num)⟩
  let r : ℝ := ρ * (1 + ε)
  have hr_pos : 0 < r := mul_pos hρ_pos (by linarith [hε_mem.1])
  have hr_lt1 : r < 1 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) ((1 - ρ) / (2 * ρ))) hρ_pos.le
    rw [show ρ * ((1 - ρ) / (2 * ρ)) = (1 - ρ) / 2 by field_simp [hρ_pos.ne']] at hmul
    dsimp only [r, ε]; linarith
  obtain ⟨C, _, t₀, ht₀_pos, hkest⟩ := hf_kesten ε hε_mem
  have hf_pos : ∀ᶠ t in atTop, 0 < f t :=
    (isLongTailedDensity_iff.mp (isSubexponentialDensity_iff.mp hf_sub).2.1).1
  have h_term_lim : ∀ n : ℕ, Tendsto (fun t ↦ posDensityConvPow k (n + 1) t / k t) atTop
      (𝓝 (((n + 1 : ℕ) : ℝ) * ρ ^ n)) := fun n ↦ by
    have heq_n := hf_sub.isEquivalent_posDensityConvPow (Nat.succ_pos n)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
      (hf_pos.mono fun _ h ↦ (mul_pos hn_pos h).ne')).mp heq_n
    have h2 := (h1.mul_const ((n + 1 : ℕ) : ℝ)).mul_const (ρ ^ n); rw [one_mul] at h2
    refine h2.congr' (hf_pos.mono fun t hft ↦ ?_)
    have hkt_pos : 0 < k t := (div_pos_iff_of_pos_right hρ_pos).mp hft
    have hdiv := posDensityConvPow_div_const k hρ_pos.ne' n t
    change posDensityConvPow k (n + 1) t =
      ρ ^ (n + 1) * posDensityConvPow (fun s ↦ k s / ∫ u in Ioi 0, k u) (n + 1) t at hdiv
    dsimp only [Pi.div_apply, f, Nat.succ_eq_add_one]
    rw [hdiv, pow_succ]; field_simp [hkt_pos.ne', hρ_pos.ne']
  have h_dom : ∀ᶠ t in atTop, ∀ n : ℕ, ‖posDensityConvPow k (n + 1) t / k t‖ ≤
      C * (1 + ε) * r ^ n := by
    filter_upwards [eventually_ge_atTop t₀, hf_pos] with t ht hft n
    have hkt_pos : 0 < k t := (div_pos_iff_of_pos_right hρ_pos).mp hft
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (posDensityConvPow_nonneg hk0 (n + 1) (ht₀_pos.trans_le ht)) hkt_pos.le),
      posDensityConvPow_div_const k hρ_pos.ne' n t]
    calc ρ ^ (n + 1) * posDensityConvPow f (n + 1) t / k t
        ≤ ρ ^ (n + 1) * (C * (1 + ε) ^ (n + 1) * (k t / ρ)) / k t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hkest (n + 1) (Nat.succ_pos n) t ht) (pow_nonneg hρ_pos.le _)) hkt_pos.le
      _ = C * (1 + ε) * r ^ n := by
          dsimp only [r]; rw [pow_succ, pow_succ (1 + ε), mul_pow]
          field_simp [hkt_pos.ne', hρ_pos.ne']
  have h_tannery := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (C * (1 + ε))) h_term_lim h_dom
  have h_eval : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ρ ^ n) = 1 / (1 - ρ) ^ 2 := by
    have hs1 : HasSum (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) (ρ / (1 - ρ) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos hρ_pos])
    have hs_add := (hs1.add (hasSum_geometric_of_lt_one hρ_pos.le hρ_lt1)).tsum_eq
    rw [show (fun n : ℕ ↦ (n : ℝ) * ρ ^ n + ρ ^ n) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ n by
      ext n; push_cast; ring] at hs_add
    rw [hs_add]; have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_lt1.ne'
    field_simp [h1ρ, hk_int_self]; ring
  rw [h_eval] at h_tannery
  have h1ρ_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ_lt1)
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h_mul := h_tannery.mul_const ((1 - ρ) ^ 2)
  rw [one_div_mul_cancel h1ρ_pos.ne'] at h_mul
  refine h_mul.congr' (hf_pos.mono fun t hft ↦ ?_)
  have hkt_pos : 0 < k t := (div_pos_iff_of_pos_right hρ_pos).mp hft
  have h_tsum_div : (∑' n : ℕ, posDensityConvPow k (n + 1) t / k t) =
      defectiveRenewalDensity k t / k t := by
    rw [defectiveRenewalDensity_apply, ← tsum_div_const]
  dsimp only [Pi.div_apply]; rw [h_tsum_div]; dsimp only [ρ]; field_simp [hkt_pos.ne', h1ρ_pos.ne']

private lemma measurable_tsum_of_summable {f : ℕ → ℝ → ℝ} (hf : ∀ n, Measurable (f n))
    (hsum : ∀ t, Summable (fun n ↦ f n t)) : Measurable fun t ↦ ∑' n, f n t :=
  measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, f n x)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hf n)
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

/-- Borel measurability of `defectiveRenewalDensity k`. -/
theorem measurable_defectiveRenewalDensity {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M) :
    Measurable (defectiveRenewalDensity k) := by
  rw [defectiveRenewalDensity_def]
  exact measurable_tsum_of_summable (fun n ↦ measurable_posDensityConvPow hk_meas (n + 1))
    (summable_posDensityConvPow hk_meas hk0 hk_loc)

/-- Borel measurability of `renewalSeriesSol h k`. -/
theorem measurable_renewalSeriesSol {h k : ℝ → ℝ} (hh_meas : Measurable h) (hk_meas : Measurable k)
    (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t) (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M) :
    Measurable (renewalSeriesSol h k) := by
  rw [renewalSeriesSol_def]
  exact measurable_tsum_of_summable (fun n ↦ measurable_forcingConvPow hh_meas hk_meas n)
    (summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc)

private lemma posDensityConv_tsum_eq {k : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {t : ℝ} (_ht : 0 < t)
    (hF_meas : ∀ n, Measurable (F n)) (hk_meas : Measurable k)
    (hF0 : ∀ n s, 0 < s → 0 ≤ F n s) (hk0 : ∀ s > 0, 0 ≤ k s)
    (hF_sum : ∀ s, Summable (fun n ↦ F n s))
    (h_term_int : ∀ n, IntegrableOn (fun s ↦ F n (t - s) * k s) (Ioo 0 t) volume)
    (h_rhs_sum : Summable (fun n ↦ ∫ s in Ioo 0 t, F n (t - s) * k s)) :
    posDensityConv (fun s ↦ ∑' n : ℕ, F n s) k t = ∑' n : ℕ, ∫ s in Ioo 0 t, F n (t - s) * k s := by
  have hS0 : ∀ s > 0, 0 ≤ ∑' n : ℕ, F n s := fun s hs ↦ tsum_nonneg fun n ↦ hF0 n s hs
  have hS_meas : Measurable fun s ↦ ∑' n : ℕ, F n s := measurable_tsum_of_summable hF_meas hF_sum
  have h_term_eval : ∀ n, (∫⁻ s in Ioo 0 t, ENNReal.ofReal (F n (t - s) * k s)) =
      ENNReal.ofReal (∫ s in Ioo 0 t, F n (t - s) * k s) := fun n ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (hF0 n _ (sub_pos.mpr hs.2)) (hk0 s hs.1))
      (h_term_int n).aestronglyMeasurable, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (hasFiniteIntegral_iff_eNorm.mp (h_term_int n).2).ne
      (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ Real.eNorm_eq_ofReal
        (mul_nonneg (hF0 n _ (sub_pos.mpr hs.2)) (hk0 s hs.1)) ▸ le_rfl)
  have h_enorm : (∫⁻ s in Ioo 0 t, ENNReal.ofReal ((∑' n : ℕ, F n (t - s)) * k s)) =
      ENNReal.ofReal (∑' n : ℕ, ∫ s in Ioo 0 t, F n (t - s) * k s) := by
    have h_pt : (∫⁻ s in Ioo 0 t, ENNReal.ofReal ((∑' n : ℕ, F n (t - s)) * k s)) =
        ∫⁻ s in Ioo 0 t, ∑' n : ℕ, ENNReal.ofReal (F n (t - s) * k s) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg (hF0 n _ (sub_pos.mpr hs.2)) (hk0 s hs.1))
          ((hF_sum (t - s)).mul_right _)]
    have h_meas_fn : ∀ n : ℕ,
        Measurable fun s ↦ ENNReal.ofReal (F n (t - s) * k s) := fun n ↦
      (((hF_meas n).comp (measurable_const.sub measurable_id)).mul hk_meas).ennreal_ofReal
    rw [h_pt, lintegral_tsum (fun n ↦ (h_meas_fn n).aemeasurable)]
    simp_rw [h_term_eval]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hF0 n _ (sub_pos.mpr hs.2)) (hk0 s hs.1)) h_rhs_sum).symm
  have hint : IntegrableOn (fun s ↦ (∑' n : ℕ, F n (t - s)) * k s) (Ioo 0 t) volume :=
    ⟨((hS_meas.comp (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦
        Real.eNorm_eq_ofReal (mul_nonneg (hS0 _ (sub_pos.mpr hs.2)) (hk0 s hs.1)) ▸ le_rfl).trans_lt
        (h_enorm ▸ ENNReal.ofReal_lt_top))⟩
  have h_nn : 0 ≤ ∑' n : ℕ, ∫ s in Ioo 0 t, F n (t - s) * k s :=
    tsum_nonneg fun n ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hF0 n _ (sub_pos.mpr hs.2)) (hk0 s hs.1)
  rw [posDensityConv_apply, integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (hS0 _ (sub_pos.mpr hs.2)) (hk0 s hs.1)) hint.aestronglyMeasurable,
    h_enorm, ENNReal.toReal_ofReal h_nn]

/-- Existence, local integrability, global $L^1$ norm, and integral identity for the Neumann
renewal series solution $z = \sum_{n=0}^\infty h \ast k^{\ast n}$. -/
theorem renewalSeriesSol_eq_add_posDensityConv {h k : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t)
    (hh_int : IntegrableOn h (Ioi 0) volume) (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M)
    (hk_int : IntegrableOn k (Ioi 0) volume) (hρ : ∫ s in Ioi 0, k s < 1) :
    let z := renewalSeriesSol h k
    (∀ t > 0, z t = h t + posDensityConv z k t) ∧
      (∀ T > 0, IntegrableOn z (Ioc 0 T) volume) ∧
      IntegrableOn z (Ioi 0) volume ∧
      ∫ t in Ioi 0, z t = (∫ s in Ioi 0, h s) / (1 - ∫ s in Ioi 0, k s) ∧
      ((∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, h s ≤ M) →
        ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, z s ≤ M) := by
  intro z
  let ρ : ℝ := ∫ s in Ioi 0, k s
  have hρ_nn : 0 ≤ ρ := setIntegral_nonneg measurableSet_Ioi hk0
  have hz_meas : Measurable z := measurable_renewalSeriesSol hh_meas hk_meas hh0 hk0 hh_int hk_loc
  have hz0 : ∀ t > 0, 0 ≤ z t := fun t ht ↦ by
    dsimp only [z]; rw [renewalSeriesSol_apply]
    exact tsum_nonneg fun n ↦ forcingConvPow_nonneg hh0 hk0 n ht
  have hz_sum : ∀ n : ℕ, ∫ t in Ioi 0, forcingConvPow h k n t = (∫ s in Ioi 0, h s) * ρ ^ n :=
    setIntegral_Ioi_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_int
  have h_sum_int : Summable fun n : ℕ ↦ ∫ t in Ioi 0, ‖forcingConvPow h k n t‖ := by
    have hnorm : (fun n : ℕ ↦ ∫ t in Ioi 0, ‖forcingConvPow h k n t‖) =
        fun n : ℕ ↦ (∫ s in Ioi 0, h s) * ρ ^ n := by
      ext n; rw [← hz_sum n]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (forcingConvPow_nonneg hh0 hk0 n ht)]
    rw [hnorm]; exact (summable_geometric_of_lt_one hρ_nn hρ).mul_left _
  have h_fub : HasSum (fun n : ℕ ↦ ∫ t in Ioi 0, forcingConvPow h k n t) (∫ t in Ioi 0, z t) := by
    dsimp only [z]; rw [renewalSeriesSol_def]
    exact hasSum_integral_of_summable_integral_norm
      (fun n ↦ integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n) h_sum_int
  have hz_int_Ioi : IntegrableOn z (Ioi 0) volume := by
    refine ⟨hz_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have h_enorm : ∫⁻ t in Ioi (0 : ℝ), ‖z t‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (forcingConvPow h k n t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        have hzt := hz0 t ht
        rw [Real.eNorm_eq_ofReal hzt]
        dsimp only [z]
        rw [renewalSeriesSol_apply, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ forcingConvPow_nonneg hh0 hk0 n ht)
          (summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc t)]
    rw [h_enorm, lintegral_tsum
      (fun n ↦ (measurable_forcingConvPow hh_meas hk_meas n).ennreal_ofReal.aemeasurable)]
    have h_eq_ofReal : (∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (forcingConvPow h k n t)) =
        ∑' n : ℕ, ENNReal.ofReal ((∫ s in Ioi 0, h s) * ρ ^ n) := by
      congr 1; ext n
      have hfin := hasFiniteIntegral_iff_eNorm.mp
        (integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n).2
      rw [← hz_sum n, integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t ht ↦ forcingConvPow_nonneg hh0 hk0 n ht))
        (integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n).aestronglyMeasurable,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin.ne (setLIntegral_mono' measurableSet_Ioi
          fun t ht ↦ Real.eNorm_eq_ofReal (forcingConvPow_nonneg hh0 hk0 n ht) ▸ le_rfl))]
    rw [h_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (setIntegral_nonneg measurableSet_Ioi hh0) (pow_nonneg hρ_nn n))
      ((summable_geometric_of_lt_one hρ_nn hρ).mul_left _)]
    exact ENNReal.ofReal_lt_top
  have hz_int_eval : ∫ t in Ioi 0, z t = (∫ s in Ioi 0, h s) / (1 - ρ) := by
    rw [← h_fub.tsum_eq]; simp_rw [hz_sum]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_nn hρ, div_eq_mul_inv]
  have hz_eq : ∀ t > 0, z t = h t + posDensityConv z k t := fun t ht ↦ by
    obtain ⟨M, _, hM⟩ := hk_loc t ht
    have hsum_t := summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc t
    have hz_eq_sum : z t = h t + ∑' n : ℕ, forcingConvPow h k (n + 1) t := by
      dsimp only [z]; rw [renewalSeriesSol_apply, hsum_t.tsum_eq_zero_add, forcingConvPow_zero]
    have h_term_int : ∀ n : ℕ,
        IntegrableOn (fun s ↦ forcingConvPow h k n (t - s) * k s) (Ioo 0 t) volume := fun n ↦ by
      have h_sub : IntegrableOn (fun s ↦ forcingConvPow h k n (t - s)) (Ioo 0 t) volume :=
        integrableOn_Ioo_sub (by
          rw [sub_self, sub_zero]
          exact (integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n).mono_set
            Ioo_subset_Ioi_self)
      refine (h_sub.mul_const M).mono' (((measurable_forcingConvPow hh_meas hk_meas n).comp
        (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hfn0 := forcingConvPow_nonneg hh0 hk0 n (sub_pos.mpr hs.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfn0, abs_of_nonneg (hk0 s hs.1)]
      exact mul_le_mul_of_nonneg_left (hM s ⟨hs.1, hs.2.le⟩) hfn0
    have h_term_val : ∀ n : ℕ, (∫ s in Ioo 0 t, forcingConvPow h k n (t - s) * k s) =
        forcingConvPow h k (n + 1) t := fun n ↦ by
      rw [forcingConvPow_succ, posDensityConv_apply]
    have h_conv_eq := posDensityConv_tsum_eq ht (measurable_forcingConvPow hh_meas hk_meas) hk_meas
      (fun n _ hs ↦ forcingConvPow_nonneg hh0 hk0 n hs) hk0
      (summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc) h_term_int
      (by simp_rw [h_term_val]; exact (summable_nat_add_iff 1).mpr hsum_t)
    simp_rw [h_term_val] at h_conv_eq
    have h_zconv : posDensityConv z k t = ∑' n : ℕ, forcingConvPow h k (n + 1) t := by
      simpa only [z, renewalSeriesSol_def] using h_conv_eq
    linarith [hz_eq_sum, h_zconv]
  refine ⟨hz_eq, fun T _ ↦ hz_int_Ioi.mono_set Ioc_subset_Ioi_self, hz_int_Ioi, hz_int_eval, ?_⟩
  intro hh_loc T hT
  obtain ⟨Mh, hMh0, hMh⟩ := hh_loc T hT; obtain ⟨Mk, hMk0, hMk⟩ := hk_loc T hT
  refine ⟨Mh * Real.exp (Mk * T), by positivity, fun s hs ↦ ?_⟩
  have hind : ∀ n : ℕ, ∀ u ∈ Ioc 0 T, forcingConvPow h k n u ≤
      Mh * (Mk * u) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => intro u hu; simpa using hMh u hu
    | succ n ih =>
      intro u hu
      rw [forcingConvPow_succ]
      have hstep := factorial_conv_step hu.1.le
        (measurable_forcingConvPow hh_meas hk_meas n) hk_meas
        (fun _ hs ↦ forcingConvPow_nonneg hh0 hk0 n hs) hk0
        (fun v hv ↦ by
          refine (ih (u - v) ⟨sub_pos.mpr hv.2, by linarith [hu.2, hv.1]⟩).trans_eq ?_
          rw [mul_pow]; ring)
        (fun v hv ↦ hMk v ⟨hv.1, hv.2.le.trans hu.2⟩) (mul_nonneg hMh0 (pow_nonneg hMk0 n))
      exact hstep.trans_eq (by rw [mul_pow, pow_succ Mk n]; ring)
  have hz_s : z s = ∑' n : ℕ, forcingConvPow h k n s := renewalSeriesSol_apply h k s
  calc z s = ∑' n : ℕ, forcingConvPow h k n s := hz_s
    _ ≤ ∑' n : ℕ, Mh * ((Mk * T) ^ n / (n.factorial : ℝ)) :=
        (summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc s).tsum_le_tsum
          (fun n ↦ (hind n s hs).trans (by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg hMk0 hs.1.le)
                (mul_le_mul_of_nonneg_left hs.2 hMk0) n)
              (Nat.cast_nonneg _)) hMh0))
          ((Real.summable_pow_div_factorial (Mk * T)).mul_left Mh)
    _ = Mh * Real.exp (Mk * T) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Minimality of the Neumann renewal series solution $z$ among nonnegative measurable solutions
of $w = h + w \ast k$ on $(0, \infty)$. -/
theorem renewalSeriesSol_le_of_eq_add_posDensityConv {h k w : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (_hw_meas : Measurable w) (hh0 : ∀ t > 0, 0 ≤ h t)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hw0 : ∀ t > 0, 0 ≤ w t) (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M)
    (hw_int : ∀ t > 0, IntegrableOn (fun s ↦ w (t - s) * k s) (Ioo 0 t) volume)
    (hw_eq : ∀ t > 0, w t = h t + posDensityConv w k t) :
    ∀ t > 0, renewalSeriesSol h k t ≤ w t := by
  have h_part : ∀ (N : ℕ) {t : ℝ}, 0 < t → ∑ n ∈ Finset.range N, forcingConvPow h k n t ≤ w t := by
    intro N; induction N with
    | zero => intro t ht; simpa using hw0 t ht
    | succ N ih =>
      intro t ht; rw [Finset.sum_range_succ']
      have h_int_n : ∀ n ∈ Finset.range N,
          IntegrableOn (fun s ↦ forcingConvPow h k n (t - s) * k s) (Ioo 0 t) volume :=
        fun n hn ↦ by
        refine (hw_int t ht).mono'
          (((measurable_forcingConvPow hh_meas hk_meas n).comp
            (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpt_le : forcingConvPow h k n (t - s) ≤ w (t - s) :=
          (Finset.single_le_sum (fun m _ ↦ forcingConvPow_nonneg hh0 hk0 m (sub_pos.mpr hs.2))
            hn).trans (ih (sub_pos.mpr hs.2))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (forcingConvPow_nonneg hh0 hk0 n (sub_pos.mpr hs.2)) (hk0 s hs.1))]
        exact mul_le_mul_of_nonneg_right hpt_le (hk0 s hs.1)
      have hsum_eq : (∑ n ∈ Finset.range N, forcingConvPow h k (n + 1) t) =
          ∫ s in Ioo 0 t, (∑ n ∈ Finset.range N, forcingConvPow h k n (t - s)) * k s := by
        simp only [forcingConvPow_succ, posDensityConv_apply, Finset.sum_mul]
        exact (MeasureTheory.integral_finsetSum _ h_int_n).symm
      have h_int_sum : IntegrableOn
          (fun s ↦ (∑ n ∈ Finset.range N, forcingConvPow h k n (t - s)) * k s)
          (Ioo 0 t) volume := by
        simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ h_int_n
      have hmono := setIntegral_mono_on h_int_sum (hw_int t ht) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_right (ih (sub_pos.mpr hs.2)) (hk0 s hs.1)
      rw [forcingConvPow_zero, add_comm] at *
      rw [← hsum_eq, ← posDensityConv_apply] at hmono
      linarith [hw_eq t ht]
  intro t ht
  rw [renewalSeriesSol_apply]
  exact le_of_tendsto (f := fun N ↦ ∑ n ∈ Finset.range N, forcingConvPow h k n t)
    ((summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc t).hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ h_part N ht)

/-- Uniqueness of locally bounded Borel measurable solutions to $w = h + w \ast k$ on
$(0, \infty)$. -/
theorem eq_renewalSeriesSol_of_locallyBounded {h k w : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hw_meas : Measurable w) (hh0 : ∀ t > 0, 0 ≤ h t)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M)
    (hk_int : IntegrableOn k (Ioi 0) volume) (hρ : ∫ s in Ioi 0, k s < 1)
    (hw_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, |w s| ≤ M)
    (hw_eq : ∀ t > 0, w t = h t + posDensityConv w k t) :
    ∀ t > 0, w t = renewalSeriesSol h k t := by
  let z := renewalSeriesSol h k
  obtain ⟨hz_eq, hz_ioc, _, _, _⟩ :=
    renewalSeriesSol_eq_add_posDensityConv hh_meas hk_meas hh0 hk0 hh_int hk_loc hk_int hρ
  let d : ℝ → ℝ := fun t ↦ w t - z t
  have hz_meas := measurable_renewalSeriesSol hh_meas hk_meas hh0 hk0 hh_int hk_loc
  have hd_eq : ∀ t > 0, d t = posDensityConv d k t := fun t ht ↦ by
    obtain ⟨Mw, hMw0, hMw⟩ := hw_loc t ht; obtain ⟨Mk, _, hMk⟩ := hk_loc t ht
    have hint_w : IntegrableOn (fun s ↦ w (t - s) * k s) (Ioo 0 t) volume := by
      refine (integrableOn_const (C := Mw * Mk) (hs := measure_Ioo_lt_top.ne)).mono'
        ((hw_meas.comp (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 s hs.1)]
      exact mul_le_mul (hMw _ ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩) (hMk s ⟨hs.1, hs.2.le⟩)
        (hk0 s hs.1) hMw0
    have hint_z : IntegrableOn (fun s ↦ z (t - s) * k s) (Ioo 0 t) volume := by
      have hz_sub : IntegrableOn (fun s ↦ z (t - s)) (Ioo 0 t) volume :=
        integrableOn_Ioo_sub (by
          rw [sub_self, sub_zero]; exact (hz_ioc t ht).mono_set Ioo_subset_Ioc_self)
      refine (hz_sub.mul_const Mk).mono'
        ((hz_meas.comp (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hzs : 0 ≤ z (t - s) := by
        dsimp only [z]; rw [renewalSeriesSol_apply]
        exact tsum_nonneg fun n ↦ forcingConvPow_nonneg hh0 hk0 n (sub_pos.mpr hs.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hzs, abs_of_nonneg (hk0 s hs.1)]
      exact mul_le_mul_of_nonneg_left (hMk s ⟨hs.1, hs.2.le⟩) hzs
    have h_eq : posDensityConv d k t = posDensityConv w k t - posDensityConv z k t := by
      simp only [posDensityConv_apply, ← integral_sub hint_w hint_z]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp only [d]; ring
    dsimp only [d]; linarith [hw_eq t ht, hz_eq t ht, h_eq]
  have hd_zero : ∀ T > 0, ∀ t ∈ Ioc 0 T, |d t| = 0 := fun T hT ↦ by
    obtain ⟨Mw, _, hMw⟩ := hw_loc T hT; obtain ⟨Mk, hMk0, hMk⟩ := hk_loc T hT
    have hw_ioc : IntegrableOn w (Ioc 0 T) volume :=
      (integrableOn_const (C := Mw) (hs := measure_Ioc_lt_top.ne)).mono'
        hw_meas.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs]; exact hMw s hs)
    have hd_ioc : IntegrableOn (fun u ↦ |d u|) (Ioc 0 T) volume := (hw_ioc.sub (hz_ioc T hT)).norm
    let C₁ : ℝ := Mk * ∫ u in Ioc 0 T, |d u|
    have hC₁_nn : 0 ≤ C₁ :=
      mul_nonneg hMk0 (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
    have h_step0 : ∀ t ∈ Ioc 0 T, |d t| ≤ C₁ := fun t ht ↦ by
      have hd_sub_int : IntegrableOn (fun s ↦ |d (t - s)|) (Ioo 0 t) volume := by
        have h1 : IntegrableOn (fun u ↦ |d u|) (Ioo (t - t) (t - 0)) volume := by
          rw [sub_self, sub_zero]
          exact hd_ioc.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
        exact integrableOn_Ioo_sub h1
      have hint_dk : IntegrableOn (fun s ↦ d (t - s) * k s) (Ioo 0 t) volume := by
        refine (hd_sub_int.mul_const Mk).mono' (((hw_meas.sub hz_meas).comp
          (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 s hs.1)]
        exact mul_le_mul_of_nonneg_left (hMk s ⟨hs.1, hs.2.le.trans ht.2⟩) (abs_nonneg _)
      have hrefl := setIntegral_Ioo_sub (fun u ↦ |d u|) 0 t t
      rw [sub_self, sub_zero] at hrefl
      calc |d t| = ‖∫ s in Ioo 0 t, d (t - s) * k s‖ := by
              rw [hd_eq t ht.1, posDensityConv_apply, Real.norm_eq_abs]
        _ ≤ ∫ s in Ioo 0 t, |d (t - s) * k s| := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioo 0 t, |d (t - s)| * Mk := setIntegral_mono_on hint_dk.norm
            (hd_sub_int.mul_const Mk) measurableSet_Ioo fun s hs ↦ by
              rw [abs_mul, abs_of_nonneg (hk0 s hs.1)]
              exact mul_le_mul_of_nonneg_left (hMk s ⟨hs.1, hs.2.le.trans ht.2⟩) (abs_nonneg _)
        _ = Mk * ∫ u in Ioo 0 t, |d u| := by rw [integral_mul_const, hrefl]; ring
        _ ≤ C₁ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hd_ioc
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)).eventuallySubset) hMk0
    have h_ind : ∀ n : ℕ, ∀ t ∈ Ioc 0 T, |d t| ≤ C₁ * (Mk * t) ^ n / (n.factorial : ℝ) := by
      intro n; induction n with
      | zero => intro t ht; simpa using h_step0 t ht
      | succ n ih =>
        intro t ht
        have hstep := factorial_conv_step ht.1.le
          (continuous_abs.measurable.comp (hw_meas.sub hz_meas)) hk_meas
          (fun _ _ ↦ abs_nonneg _) hk0
          (fun s hs ↦ by
            refine (ih (t - s) ⟨sub_pos.mpr hs.2, by linarith [ht.2, hs.1]⟩).trans_eq ?_
            rw [mul_pow]; ring)
          (fun s hs ↦ hMk s ⟨hs.1, hs.2.le.trans ht.2⟩) (mul_nonneg hC₁_nn (pow_nonneg hMk0 n))
        have h_abs_le : |d t| ≤ posDensityConv (fun u ↦ |d u|) k t := by
          have hd_sub_int : IntegrableOn (fun s ↦ |d (t - s)|) (Ioo 0 t) volume := by
            have h1 : IntegrableOn (fun u ↦ |d u|) (Ioo (t - t) (t - 0)) volume := by
              rw [sub_self, sub_zero]
              exact hd_ioc.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
            exact integrableOn_Ioo_sub h1
          have hint : IntegrableOn (fun s ↦ d (t - s) * k s) (Ioo 0 t) volume := by
            refine (hd_sub_int.mul_const Mk).mono' (((hw_meas.sub hz_meas).comp
              (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 s hs.1)]
            exact mul_le_mul_of_nonneg_left (hMk s ⟨hs.1, hs.2.le.trans ht.2⟩) (abs_nonneg _)
          rw [hd_eq t ht.1, posDensityConv_apply, posDensityConv_apply, ← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioo
            fun s hs ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 s hs.1)])
        exact h_abs_le.trans (hstep.trans_eq (by rw [mul_pow, pow_succ Mk n]; ring))
    intro t ht
    have h_tend := ((Real.summable_pow_div_factorial (Mk * t)).tendsto_atTop_zero).const_mul C₁
    rw [mul_zero] at h_tend
    have hle0 : |d t| ≤ 0 :=
      le_of_tendsto_of_tendsto' (f := fun _ ↦ |d t|)
        (g := fun n ↦ C₁ * ((Mk * t) ^ n / (n.factorial : ℝ)))
        tendsto_const_nhds h_tend fun n ↦ by
          have hin := h_ind n t ht
          rw [mul_div_assoc] at hin
          exact hin
    exact le_antisymm hle0 (abs_nonneg _)
  intro t ht; exact sub_eq_zero.mp (abs_eq_zero.mp (hd_zero t ht t ⟨ht, le_rfl⟩))

/-- Defective renewal equation tail asymptotic: under the defective subexponential kernel
hypotheses and $h = o(k)$, $h \ast u \sim (\int_0^\infty h) u$, the Neumann series solution
satisfies $z(t) \sim (1 - \rho)^{-2} (\int_0^\infty h) k(t)$ as $t \to +\infty$. -/
theorem renewalSeriesSol_isEquivalent {h k : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t)
    (hh_int : IntegrableOn h (Ioi 0) volume) (hh_pos_int : 0 < ∫ s in Ioi 0, h s)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M)
    (hk_int : IntegrableOn k (Ioi 0) volume) (hρ : ∫ s in Ioi 0, k s ∈ Ioo 0 1)
    (hf_sub : IsSubexponentialDensity (fun s ↦ k s / ∫ u in Ioi 0, k u))
    (hf_kesten : ∀ ε ∈ Ioo 0 1, ∃ C > 0, ∃ t₀ > 0, ∀ n ≥ 1, ∀ t ≥ t₀,
      posDensityConvPow (fun s ↦ k s / ∫ u in Ioi 0, k u) n t ≤
        C * (1 + ε) ^ n * (k t / ∫ u in Ioi 0, k u))
    (hh_o : h =o[atTop] k)
    (hconv : posDensityConv h (defectiveRenewalDensity k) ~[atTop]
      fun t ↦ (∫ s in Ioi 0, h s) * defectiveRenewalDensity k t) :
    renewalSeriesSol h k ~[atTop]
      fun t ↦ ((1 - ∫ s in Ioi 0, k s) ^ 2)⁻¹ * (∫ s in Ioi 0, h s) * k t := by
  let ρ : ℝ := ∫ s in Ioi 0, k s
  let Ih : ℝ := ∫ s in Ioi 0, h s
  let u := defectiveRenewalDensity k
  have hu_eq := defectiveRenewalDensity_isEquivalent hk_meas hk0 hk_loc hk_int hρ hf_sub hf_kesten
  have hc_ne : ((1 - ρ) ^ 2)⁻¹ * Ih ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hρ.2.ne'))) hh_pos_int.ne'
  have hconv_k : posDensityConv h u ~[atTop] fun t ↦ ((1 - ρ) ^ 2)⁻¹ * Ih * k t := by
    have h1 : (fun t ↦ Ih * u t) ~[atTop] fun t ↦ Ih * (k t / (1 - ρ) ^ 2) :=
      Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl hu_eq
    exact hconv.trans (h1.congr_right (Eventually.of_forall fun t ↦ by dsimp only [ρ, Ih]; ring))
  have hz_eq_hu : ∀ t > 0, renewalSeriesSol h k t = h t + posDensityConv h u t := fun t ht ↦ by
    have hsum_t := summable_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_loc t
    rw [renewalSeriesSol_apply, hsum_t.tsum_eq_zero_add, forcingConvPow_zero]
    congr 1
    rw [posDensityConv_comm h u t]
    have h_term_int : ∀ n : ℕ,
        IntegrableOn (fun s ↦ posDensityConvPow k (n + 1) (t - s) * h s) (Ioo 0 t) volume := by
      intro n
      obtain ⟨M, hM0, hM⟩ := hk_loc t ht
      refine ((hh_int.mono_set Ioo_subset_Ioi_self).const_mul
        (M ^ (n + 1) * t ^ n / (n.factorial : ℝ))).mono'
        (((measurable_posDensityConvPow hk_meas (n + 1)).comp
          (measurable_const.sub measurable_id)).mul hh_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (posDensityConvPow_nonneg hk0 (n + 1) (sub_pos.mpr hs.2)) (hh0 s hs.1))]
      exact mul_le_mul_of_nonneg_right ((posDensityConvPow_le_pow_div_factorial hk_meas hk0 hM0 ht
        hM n ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hs.2).le (by linarith [hs.1]) n)
            (pow_nonneg hM0 _)) (Nat.cast_nonneg _))) (hh0 s hs.1)
    have h_rhs_eq : ∀ n : ℕ, (∫ s in Ioo 0 t, posDensityConvPow k (n + 1) (t - s) * h s) =
        forcingConvPow h k (n + 1) t := fun n ↦ by
      rw [forcingConvPow_succ_eq_posDensityConv hh_meas hk_meas hh0 hk0 hh_int hk_loc n t,
        posDensityConv_comm h (posDensityConvPow k (n + 1)) t, posDensityConv_apply]
    have h_eq := posDensityConv_tsum_eq ht (fun n ↦ measurable_posDensityConvPow hk_meas (n + 1))
      hh_meas (fun n _ hs ↦ posDensityConvPow_nonneg hk0 (n + 1) hs) hh0
      (summable_posDensityConvPow hk_meas hk0 hk_loc) h_term_int
      (by simp_rw [h_rhs_eq]; exact (summable_nat_add_iff 1).mpr hsum_t)
    simp_rw [h_rhs_eq] at h_eq
    dsimp only [u]; rw [defectiveRenewalDensity_def]; exact h_eq.symm
  have hh_o' : h =o[atTop] fun t ↦ ((1 - ρ) ^ 2)⁻¹ * Ih * k t := by
    have h_bg : k =O[atTop] fun t ↦ ((1 - ρ) ^ 2)⁻¹ * Ih * k t := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(((1 - ρ) ^ 2)⁻¹ * Ih)⁻¹‖, Eventually.of_forall fun t ↦ ?_⟩
      rw [norm_mul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ hc_ne, norm_one, one_mul]
    exact hh_o.trans_isBigO h_bg
  have h_all : (fun t ↦ h t + posDensityConv h u t) ~[atTop] fun t ↦ ((1 - ρ) ^ 2)⁻¹ * Ih * k t :=
    (hconv_k.add_isLittleO hh_o').congr_left (Eventually.of_forall fun t ↦ add_comm _ _)
  exact Asymptotics.IsEquivalent.congr_left h_all
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hz_eq_hu t ht).symm)

/-- Exponential kernel tail preservation under regular variation: if $u$ is nonnegative,
Borel measurable, locally bounded on $(0, \infty)$, and regularly varying of index
$\alpha \in \mathbb{R}$, and $q > 0$, then $(e^{-q \cdot} \ast u)(t) \sim q^{-1} u(t)$ as
$t \to +\infty$. -/
theorem isEquivalent_posDensityConv_exp_neg_of_isRegularlyVarying {u : ℝ → ℝ} {α q : ℝ}
    (hu_meas : Measurable u) (hu0 : ∀ t > 0, 0 ≤ u t)
    (hu_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, u s ≤ M)
    (hu_rv : Asymptotics.IsRegularlyVarying u α) (hq : 0 < q) :
    posDensityConv (fun s ↦ Real.exp (-q * s)) u ~[atTop] fun t ↦ q⁻¹ * u t := by
  have hu_lt := isLongTailedDensity_of_isRegularlyVarying hu_rv hu_meas
  obtain ⟨A_p, hA_p, T_p, hT_p, hpos_Tp, hpot⟩ := (hu_rv.hasPotterBound hu_meas) 1 zero_lt_one
  have h_uct := hu_rv.tendstoUniformlyOn_div hu_meas (by norm_num : (0 : ℝ) < 1 / 2) (b := 1)
  obtain ⟨T_u, hT_u⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_uct 1 zero_lt_one)
  let B : ℝ := max 1 ((1 / 2 : ℝ) ^ α) + 1
  let T₁ : ℝ := max 1 (max T_p T_u)
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hT₁_Tp : T_p ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁_Tu : T_u ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hu_low : ∃ c_l > 0, ∀ t ≥ T₁, c_l * t ^ (α - 1) ≤ u t := by
    let c_l : ℝ := u T_p * T_p ^ (1 - α) / (2 * A_p)
    have huTp : 0 < u T_p := hpos_Tp T_p le_rfl
    refine ⟨c_l, div_pos (mul_pos huTp (Real.rpow_pos_of_pos hT_p _)) (by positivity),
      fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := hT₁_pos.trans_le ht
    have hTp_le : T_p ≤ t := hT₁_Tp.trans ht
    have h_step := hpot t hTp_le T_p le_rfl
    rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT_p ht_pos) ((div_le_one ht_pos).mpr hTp_le)
        zero_lt_one,
      Real.rpow_neg (div_pos hT_p ht_pos).le, Real.rpow_one, Real.div_rpow hT_p.le ht_pos.le,
      inv_div] at h_step
    have hu_t : 0 < u t := hpos_Tp t hTp_le
    have h_le2 : u T_p ≤ (A_p * (t / T_p) ^ (1 - α)) * u t := by
      have h_mul := (div_le_iff₀ hu_t).mp h_step
      refine h_mul.trans_eq ?_
      rw [Real.div_rpow ht_pos.le hT_p.le, show (1 - α : ℝ) = -α + 1 by ring, Real.rpow_add ht_pos,
        Real.rpow_add hT_p, Real.rpow_neg ht_pos.le, Real.rpow_neg hT_p.le, Real.rpow_one,
        Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hT_p α).ne', (Real.rpow_pos_of_pos ht_pos α).ne']
    have h_id : t ^ (1 - α) * t ^ (α - 1) = 1 := by
      rw [← Real.rpow_add ht_pos, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    have h_le3 := mul_le_mul_of_nonneg_right h_le2 (Real.rpow_nonneg ht_pos.le (α - 1))
    rw [Real.div_rpow ht_pos.le hT_p.le] at h_le3
    have hTp1a_pos : 0 < T_p ^ (1 - α) := Real.rpow_pos_of_pos hT_p (1 - α)
    have h1 : u T_p * T_p ^ (1 - α) * t ^ (α - 1) ≤ A_p * u t := by
      calc u T_p * T_p ^ (1 - α) * t ^ (α - 1)
          = u T_p * t ^ (α - 1) * T_p ^ (1 - α) := by ring
        _ ≤ A_p * (t ^ (1 - α) / T_p ^ (1 - α)) * u t * t ^ (α - 1) * T_p ^ (1 - α) :=
            mul_le_mul_of_nonneg_right h_le3 hTp1a_pos.le
        _ = A_p * u t * (t ^ (1 - α) * t ^ (α - 1)) := by field_simp [hTp1a_pos.ne']
        _ = A_p * u t := by rw [h_id, mul_one]
    dsimp only [c_l]
    calc (u T_p * T_p ^ (1 - α) / (2 * A_p)) * t ^ (α - 1)
        = (u T_p * T_p ^ (1 - α) * t ^ (α - 1)) / (2 * A_p) := by ring
      _ ≤ (A_p * u t) / (2 * A_p) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ u t := by rw [show (A_p * u t) / (2 * A_p) = u t / 2 by field_simp [hA_p.ne']]; linarith
  obtain ⟨M₁, hM₁0, hM₁⟩ := hu_loc T₁ hT₁_pos
  have hu_poly : ∃ C_p > 0, ∀ t ≥ T_p, u t ≤ C_p * t ^ (α + 1) := by
    let C_p : ℝ := A_p * u T_p * T_p ^ (-(α + 1)) + 1
    have huTp : 0 < u T_p := hpos_Tp T_p le_rfl
    refine ⟨C_p, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := hT_p.trans_le ht
    have h_step := hpot T_p le_rfl t ht
    rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT_p).mpr ht) zero_lt_one, Real.rpow_one,
      Real.div_rpow ht_pos.le hT_p.le] at h_step
    have hu_t : u t ≤ A_p * u T_p * (t ^ α / T_p ^ α) * (t / T_p) :=
      ((div_le_iff₀ huTp).mp h_step).trans_eq (by ring)
    calc u t ≤ A_p * u T_p * T_p ^ (-(α + 1)) * t ^ (α + 1) := by
          refine hu_t.trans_eq ?_
          rw [Real.rpow_add_one ht_pos.ne', Real.rpow_neg hT_p.le,
            Real.rpow_add_one hT_p.ne']; ring
      _ ≤ C_p * t ^ (α + 1) := mul_le_mul_of_nonneg_right (by dsimp only [C_p]; linarith)
          (Real.rpow_nonneg ht_pos.le _)
  obtain ⟨c_l, hc_l, h_low⟩ := hu_low
  obtain ⟨C_p, hC_p, h_poly⟩ := hu_poly
  let β : ℝ := max 0 (α + 1)
  have h_u_all : ∀ {t s : ℝ}, max 1 T₁ ≤ t → s ∈ Ioo 0 t → u s ≤ M₁ + C_p * t ^ β := by
    intro t s ht hs
    rcases le_or_gt s T₁ with hs_le | hs_gt
    · have h0 : 0 ≤ C_p * t ^ β :=
        mul_nonneg hC_p.le
          (Real.rpow_nonneg (zero_lt_one.trans_le ((le_max_left _ _).trans ht)).le β)
      exact (hM₁ s ⟨hs.1, hs_le⟩).trans (le_add_of_nonneg_right h0)
    · have hs1 : 1 ≤ s := (le_max_left (1 : ℝ) (max T_p T_u)).trans hs_gt.le
      have h1 := h_poly s (hT₁_Tp.trans hs_gt.le)
      have h2 := Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right 0 (α + 1))
      have h3 := Real.rpow_le_rpow (by linarith) hs.2.le (le_max_left 0 (α + 1))
      have h4 : u s ≤ C_p * t ^ β := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hC_p.le)
      exact h4.trans (le_add_of_nonneg_left hM₁0)
  have h_head_lim : Tendsto (fun t ↦ (∫ s in Ioo 0 (t / 2), Real.exp (-q * (t - s)) * u s) / u t)
      atTop (𝓝 0) := by
    have h_exp_poly : Tendsto (fun t : ℝ ↦
        (M₁ * t + C_p * t ^ (β + 1)) * Real.exp (-(q / 2) * t) / (c_l * t ^ (α - 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (M₁ / c_l) * (t ^ (2 - α) * Real.exp (-(q / 2) * t)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (half_pos hq))
      have h2 : Tendsto
          (fun t : ℝ ↦ (C_p / c_l) * (t ^ (β + 1 - (α - 1)) * Real.exp (-(q / 2) * t)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (half_pos hq))
      rw [← add_zero (0 : ℝ)]
      refine (h1.add h2).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [show (2 - α : ℝ) = 1 - (α - 1) by ring, Real.rpow_sub ht, Real.rpow_sub ht,
        Real.rpow_one, Real.rpow_sub ht, Real.rpow_add_one ht.ne', Real.rpow_sub ht,
        Real.rpow_one]
      field_simp [hc_l.ne', (Real.rpow_pos_of_pos ht α).ne', ht.ne']
    refine squeeze_zero' ?_ ?_ h_exp_poly
    · filter_upwards [eventually_ge_atTop T₁] with t ht
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hu0 s hs.1)) (hpos_Tp t (hT₁_Tp.trans ht)).le
    · filter_upwards [eventually_ge_atTop (max 1 T₁)] with t ht
      have ht_T₁ : T₁ ≤ t := (le_max_right _ _).trans ht
      have ht_pos : 0 < t := hT₁_pos.trans_le ht_T₁
      have hint_h : IntegrableOn (fun s ↦ Real.exp (-q * (t - s)) * u s) (Ioo 0 (t / 2)) volume :=
        integrableOn_Ioo_of_nonneg_bound
          (((continuous_const.mul
            (continuous_const.sub continuous_id)).rexp.measurable).mul hu_meas)
          (fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (hu0 s hs.1))
          (fun s hs ↦ mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
            (h_u_all ht ⟨hs.1, hs.2.trans (half_lt_self ht_pos)⟩) (hu0 s hs.1) (Real.exp_nonneg _))
      have h_num : ∫ s in Ioo 0 (t / 2), Real.exp (-q * (t - s)) * u s ≤
          (M₁ * t + C_p * t ^ (β + 1)) * Real.exp (-(q / 2) * t) := by
        calc ∫ s in Ioo 0 (t / 2), Real.exp (-q * (t - s)) * u s
            ≤ ∫ _ in Ioo 0 (t / 2), Real.exp (-(q / 2) * t) * (M₁ + C_p * t ^ β) :=
              setIntegral_mono_on hint_h (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                measurableSet_Ioo fun s hs ↦ mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
                  (h_u_all ht ⟨hs.1, hs.2.trans (half_lt_self ht_pos)⟩) (hu0 s hs.1)
                  (Real.exp_nonneg _)
          _ = (t / 2) * (Real.exp (-(q / 2) * t) * (M₁ + C_p * t ^ β)) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (half_pos ht_pos).le,
                sub_zero]
          _ ≤ (M₁ * t + C_p * t ^ (β + 1)) * Real.exp (-(q / 2) * t) := by
              rw [Real.rpow_add_one ht_pos.ne']
              have : 0 ≤ Real.exp (-(q / 2) * t) := Real.exp_nonneg _
              nlinarith [mul_nonneg hM₁0 ht_pos.le, mul_nonneg hC_p.le
                (mul_nonneg (Real.rpow_nonneg ht_pos.le β) ht_pos.le)]
      exact div_le_div₀ (by positivity) h_num (mul_pos hc_l (Real.rpow_pos_of_pos ht_pos _))
        (h_low t ht_T₁)
  have h_pt_B : ∀ {t y : ℝ}, max 1 T₁ ≤ t → y ∈ Ioo 0 (t / 2) → u (t - y) / u t ≤ B := by
    intro t y ht hy
    have ht_pos : 0 < t := hT₁_pos.trans_le ((le_max_right _ _).trans ht)
    have hc : (t - y) / t ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨(le_div_iff₀ ht_pos).mpr (by linarith [hy.2]), (div_le_one ht_pos).mpr (by linarith [hy.1])⟩
    have hc_pos : 0 < (t - y) / t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.1
    have hd := hT_u t (hT₁_Tu.trans ((le_max_right _ _).trans ht)) ((t - y) / t) hc
    rw [div_mul_cancel₀ _ ht_pos.ne', dist_comm, Real.dist_eq] at hd
    have hpow_le : ((t - y) / t) ^ α ≤ max 1 ((1 / 2 : ℝ) ^ α) := by
      rcases le_total 0 α with hα0 | hα0
      · exact (Real.rpow_le_one hc_pos.le hc.2 hα0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hc.1 hα0).trans (le_max_right _ _)
    dsimp only [B]; linarith [le_of_abs_le hd.le]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t y ↦
    (Ioo 0 (t / 2)).indicator (fun y ↦ Real.exp (-q * y) * (u (t - y) / u t)) y
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      (((continuous_const.mul continuous_id).rexp.measurable).mul
        ((hu_meas.comp (measurable_const.sub measurable_id)).div_const (u t))).indicator
        measurableSet_Ioo |>.aestronglyMeasurable
  have hdom : Integrable (fun y ↦ B * Real.exp (-q * y)) μ :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).congr_fun
      (fun y _ ↦ by rw [neg_mul]) measurableSet_Ioi).const_mul B
  have hF_le : ∀ᶠ t in atTop, ∀ᵐ y ∂μ, ‖F t y‖ ≤ B * Real.exp (-q * y) := by
    filter_upwards [eventually_ge_atTop (max 1 T₁)] with t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ((le_max_right _ _).trans ht)
    have hut : 0 < u t := hpos_Tp t (hT₁_Tp.trans ((le_max_right _ _).trans ht))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    dsimp only [F]
    by_cases hmem : y ∈ Ioo 0 (t / 2)
    · have hty : 0 < t - y := sub_pos.mpr (hmem.2.trans (half_lt_self ht_pos))
      rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (div_nonneg (hu0 _ hty) hut.le)), mul_comm (Real.exp (-q * y))]
      exact mul_le_mul_of_nonneg_right (h_pt_B ht hmem) (Real.exp_nonneg _)
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (by dsimp only [B]; positivity) (Real.exp_nonneg _)
  have hF_lim : ∀ᵐ y ∂μ, Tendsto (fun t ↦ F t y) atTop (𝓝 (Real.exp (-q * y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hshift := ((isLongTailedDensity_iff.mp hu_lt).2 (-y)).const_mul (Real.exp (-q * y))
    rw [mul_one] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * y)] with t ht
    dsimp only [F]; rw [indicator_of_mem (s := Ioo 0 (t / 2)) ⟨hy, by linarith⟩, sub_eq_add_neg]
  have h_dct := tendsto_integral_filter_of_dominated_convergence _ hF_meas hF_le hdom hF_lim
  have h_exp_eval : ∫ y, Real.exp (-q * y) ∂μ = q⁻¹ := by
    change ∫ y in Ioi (0 : ℝ), Real.exp (-q * y) = q⁻¹
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0
    simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, inv_eq_one_div] at h ⊢
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]).trans h
  rw [h_exp_eval] at h_dct
  have h_tail_lim : Tendsto (fun t ↦ (∫ s in Ioo (t / 2) t, Real.exp (-q * (t - s)) * u s) / u t)
      atTop (𝓝 q⁻¹) := by
    refine h_dct.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 T₁)] with t ht
    change ∫ y in Ioi (0 : ℝ), F t y = _
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hrefl := setIntegral_Ioo_sub (fun y ↦ Real.exp (-q * y) * u (t - y)) (t / 2) t t
    rw [sub_self, show t - t / 2 = t / 2 by ring] at hrefl
    rw [show ∫ y in Ioo 0 (t / 2), Real.exp (-q * y) * (u (t - y) / u t) =
        (∫ y in Ioo 0 (t / 2), Real.exp (-q * y) * u (t - y)) / u t by
          rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      ← hrefl]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [sub_sub_cancel]
  have h_sum := h_head_lim.add h_tail_lim
  rw [zero_add] at h_sum
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq_mul := h_sum.mul_const q; rw [inv_mul_cancel₀ hq.ne'] at hq_mul
  refine hq_mul.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 T₁)] with t ht
  have ht_pos : 0 < t := hT₁_pos.trans_le ((le_max_right _ _).trans ht)
  have hut : 0 < u t := hpos_Tp t (hT₁_Tp.trans ((le_max_right _ _).trans ht))
  have hint_all : IntegrableOn (fun s ↦ Real.exp (-q * (t - s)) * u s) (Ioo 0 t) volume :=
    integrableOn_Ioo_of_nonneg_bound
      (((continuous_const.mul (continuous_const.sub continuous_id)).rexp.measurable).mul hu_meas)
      (fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (hu0 s hs.1))
      (fun s hs ↦ by
        calc Real.exp (-q * (t - s)) * u s ≤ 1 * (M₁ + C_p * t ^ β) :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (h_u_all ht hs)
                (hu0 s hs.1) zero_le_one
          _ = M₁ + C_p * t ^ β := one_mul _)
  dsimp only [Pi.div_apply]
  have hconv_sp : posDensityConv (fun s ↦ Real.exp (-q * s)) u t =
      (∫ s in Ioo 0 (t / 2), Real.exp (-q * (t - s)) * u s) +
        ∫ s in Ioo (t / 2) t, Real.exp (-q * (t - s)) * u s := by
    rw [posDensityConv_apply]
    exact setIntegral_Ioo_split (b := t / 2) (half_pos ht_pos).le (half_lt_self ht_pos) hint_all
  rw [hconv_sp]
  field_simp [hq.ne', hut.ne']

end ProbabilityTheory
