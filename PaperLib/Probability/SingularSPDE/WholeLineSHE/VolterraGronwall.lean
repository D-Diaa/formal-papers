module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Beta Integral and Double-Iteration Volterra–Gronwall Lemmas

standard Lean axioms Abel-kernel Tonelli swap and double-iteration Gronwall inequalities for
both standard
$(t - s)^{-1/2}$ and narrow-wedge $((t - s) s)^{-1/2}$ singular Volterra kernels.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 2. Beta Integral and Double-Iteration Volterra–Gronwall Lemmas -/

section VolterraGronwall

/-- Exact arcsine beta integral: $\int_{(r, t)} ((t - s)(s - r))^{-1/2}\,ds = \pi$ for $r < t$. -/
theorem integral_Ioo_inv_sqrt_mul_sqrt {r t : ℝ} (hrt : r < t) :
    (∫ s in Ioo r t, (√((t - s) * (s - r)))⁻¹) = Real.pi := by
  have htr : 0 < t - r := sub_pos.mpr hrt
  let F : ℝ → ℝ := fun s ↦ Real.arcsin ((2 * s - (t + r)) / (t - r))
  have hderiv : ∀ s ∈ Ioo r t, HasDerivAt F ((√((t - s) * (s - r)))⁻¹) s := fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsr : 0 < s - r := sub_pos.mpr hs.1
    have hu : HasDerivAt (fun x : ℝ ↦ (2 * x - (t + r)) / (t - r)) (2 / (t - r)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - (t + r)) 2 s := by
        simpa using ((hasDerivAt_id s).const_mul 2).sub_const (t + r)
      exact h1.div_const (t - r)
    have h1u : 1 - ((2 * s - (t + r)) / (t - r)) ^ 2 = 4 * ((t - s) * (s - r)) / (t - r) ^ 2 := by
      field_simp [htr.ne']; ring
    have hsq : √(1 - ((2 * s - (t + r)) / (t - r)) ^ 2) =
        2 * √((t - s) * (s - r)) / (t - r) := by
      rw [h1u, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)],
        Real.sqrt_sq htr.le]
    have hcomp := (Real.hasDerivAt_arcsin
      (by
        intro heq
        have : 1 - ((2 * s - (t + r)) / (t - r)) ^ 2 = 0 := by rw [heq]; norm_num
        rw [h1u] at this
        exact (by positivity : (0 : ℝ) < 4 * ((t - s) * (s - r)) / (t - r) ^ 2).ne' this)
      (by
        intro heq
        have : 1 - ((2 * s - (t + r)) / (t - r)) ^ 2 = 0 := by rw [heq]; norm_num
        rw [h1u] at this
        exact (by positivity : (0 : ℝ) < 4 * ((t - s) * (s - r)) / (t - r) ^ 2).ne' this)).comp s hu
    refine hcomp.congr_deriv ?_
    rw [hsq]
    have hne : √((t - s) * (s - r)) ≠ 0 := by positivity
    field_simp [htr.ne', hne]
  have hint_sub : ∀ a b : ℝ, r < a → a ≤ b → b < t →
      ∫ s in Ioo a b, (√((t - s) * (s - r)))⁻¹ = F b - F a := fun a b hra hab hbt ↦ by
    have hcont : ContinuousOn (fun s ↦ (√((t - s) * (s - r)))⁻¹) (Icc a b) := by
      refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun s hs ↦ ?_
      exact (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hs.2.trans_lt hbt))
        (sub_pos.mpr (hra.trans_le hs.1)))).ne'
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        exact hderiv s ⟨hra.trans_le hs.1, hs.2.trans_lt hbt⟩)
      (hcont.intervalIntegrable_of_Icc hab)
  let a : ℕ → ℝ := fun n ↦ r + (t - r) / (3 * (n + 1 : ℝ))
  let b : ℕ → ℝ := fun n ↦ t - (t - r) / (3 * (n + 1 : ℝ))
  have ha_gt : ∀ n, r < a n := fun n ↦ lt_add_of_pos_right r (by positivity)
  have hb_lt : ∀ n, b n < t := fun n ↦ sub_lt_self t (by positivity)
  have hab : ∀ n, a n ≤ b n := fun n ↦ by
    dsimp only [a, b]
    have h1 : (t - r) / (3 * (n + 1 : ℝ)) ≤ (t - r) / 3 :=
      div_le_div_of_nonneg_left htr.le (by positivity) (by linarith)
    linarith
  have hmono_set : Monotone (fun n ↦ Ioo (a n) (b n)) := fun m n hmn s hs ↦ by
    have hdec : (t - r) / (3 * (n + 1 : ℝ)) ≤ (t - r) / (3 * (m + 1 : ℝ)) :=
      div_le_div_of_nonneg_left htr.le (by positivity) (by gcongr)
    exact ⟨by dsimp [a] at hs ⊢; linarith [hs.1], by dsimp [b] at hs ⊢; linarith [hs.2]⟩
  have hunion : ⋃ n : ℕ, Ioo (a n) (b n) = Ioo r t := by
    ext s; simp only [mem_iUnion, mem_Ioo]; constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨(ha_gt n).trans h1, h2.trans (hb_lt n)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((t - r) / (3 * min (s - r) (t - s)))
      have hm : 0 < min (s - r) (t - s) := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      have hdiv : (t - r) / (3 * (n + 1 : ℝ)) < min (s - r) (t - s) := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt := (div_lt_iff₀ (by positivity : 0 < 3 * min (s - r) (t - s))).mp
          (hn.trans (lt_add_one (n : ℝ)))
        linarith
      exact ⟨n, by dsimp [a]; linarith [min_le_left (s - r) (t - s)],
        by dsimp [b]; linarith [min_le_right (s - r) (t - s)]⟩
  have hF_lim : Tendsto (fun n ↦ F (b n) - F (a n)) atTop (𝓝 Real.pi) := by
    have h0 : Tendsto (fun n : ℕ ↦ (t - r) / (3 * (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 3))
    have ha_lim : Tendsto a atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add h0
    have hb_lim : Tendsto b atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub h0
    have hF_cont : Continuous F := Real.continuous_arcsin.comp (by fun_prop)
    have hlim := (hF_cont.continuousAt.tendsto.comp hb_lim).sub
      (hF_cont.continuousAt.tendsto.comp ha_lim)
    have hFt : F t = Real.pi / 2 := by
      dsimp only [F]; rw [show (2 * t - (t + r)) / (t - r) = 1 by field_simp [htr.ne']; ring,
        Real.arcsin_one]
    have hFr : F r = -(Real.pi / 2) := by
      dsimp only [F]; rw [show (2 * r - (t + r)) / (t - r) = -1 by field_simp [htr.ne']; ring,
        Real.arcsin_neg_one]
    rw [hFt, hFr, sub_neg_eq_add, add_halves] at hlim
    exact hlim
  have hlint : ∫⁻ s in Ioo r t, ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹) =
      ENNReal.ofReal Real.pi := by
    have hseq : ∀ n, ∫⁻ s in Ioo (a n) (b n), ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹) =
        ENNReal.ofReal (F (b n) - F (a n)) := fun n ↦ by
      have hcont : ContinuousOn (fun s ↦ (√((t - s) * (s - r)))⁻¹) (Icc (a n) (b n)) := by
        refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun s hs ↦ ?_
        exact (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hs.2.trans_lt (hb_lt n)))
          (sub_pos.mpr ((ha_gt n).trans_le hs.1)))).ne'
      have hint_n : IntegrableOn (fun s ↦ (√((t - s) * (s - r)))⁻¹) (Ioo (a n) (b n)) :=
        (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall fun _ ↦ by positivity),
        hint_sub (a n) (b n) (ha_gt n) (hab n) (hb_lt n)]
    have hlim_lint : Tendsto (fun n ↦ ∫⁻ s in Ioo (a n) (b n),
        ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹)) atTop
        (𝓝 (∫⁻ s in Ioo r t, ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹))) := by
      let g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹)
      have hg_meas : Measurable g :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_sqrt.comp (by fun_prop : Continuous fun s : ℝ ↦
            (t - s) * (s - r))).measurable.inv)
      have hmono_int : Monotone (fun n ↦ ∫⁻ s in Ioo (a n) (b n), g s) :=
        fun m n hmn ↦ lintegral_mono_set (hmono_set hmn)
      have hsup_eq : (⨆ n, ∫⁻ s in Ioo (a n) (b n), g s) = ∫⁻ s in Ioo r t, g s := by
        simp_rw [← lintegral_indicator measurableSet_Ioo]
        rw [← lintegral_iSup
          (fun n ↦ hg_meas.indicator measurableSet_Ioo)
          (fun m n hmn s ↦ Set.indicator_le_indicator_of_subset (hmono_set hmn)
            (fun _ ↦ zero_le) s)]
        congr 1; ext s
        by_cases hs : s ∈ Ioo r t
        · rw [Set.indicator_of_mem hs]
          rw [← hunion, mem_iUnion] at hs
          obtain ⟨n₀, hn₀⟩ := hs
          refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ s) ?_
          exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
        · rw [Set.indicator_of_notMem hs]
          have hnot : ∀ n, s ∉ Ioo (a n) (b n) := fun n hmem ↦
            hs (hunion ▸ mem_iUnion.mpr ⟨n, hmem⟩)
          simp [Set.indicator_of_notMem (hnot _)]
      rw [← hsup_eq]
      exact tendsto_atTop_iSup hmono_int
    have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal (F (b n) - F (a n))) atTop
        (𝓝 (ENNReal.ofReal Real.pi)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF_lim
    exact tendsto_nhds_unique hlim_lint (by simpa only [hseq] using hlim_rhs)
  have hint_all : IntegrableOn (fun s : ℝ ↦ (√((t - s) * (s - r)))⁻¹) (Ioo r t) := by
    refine ⟨((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity), hlint]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
    Real.pi_pos.le, ofReal_integral_eq_lintegral_ofReal hint_all
    (.of_forall fun _ ↦ by positivity), hlint]

/-- Integrability of $((t - s)(s - r))^{-1/2}$ on $(r, t)$. -/
theorem integrableOn_inv_sqrt_mul_sqrt {r t : ℝ} (hrt : r < t) :
    IntegrableOn (fun s : ℝ ↦ (√((t - s) * (s - r)))⁻¹) (Ioo r t) := by
  have hpi := integral_Ioo_inv_sqrt_mul_sqrt hrt
  by_contra hnot
  rw [integral_undef hnot] at hpi
  exact Real.pi_pos.ne hpi

/-- Integrability of $r^{-1/2}$ on $(0, t)$. -/
theorem integrableOn_inv_sqrt {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r : ℝ ↦ (√r)⁻¹) (Ioo 0 t) := by
  refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2)
    (a := 0) (b := t) (by norm_num)).congr fun s hs ↦ ?_
  rw [uIoc_of_le ht] at hs
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]

/-- Integrability of $(t - s)^{-1/2}$ on $(0, t)$. -/
theorem integrableOn_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (√(t - s))⁻¹) (Ioo 0 t) := by
  refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2)
    (a := 0) (b := t) (by norm_num)).comp_sub_left t
  rw [sub_zero, sub_self] at h
  refine h.symm.congr fun s hs ↦ ?_
  rw [uIoc_of_le ht] at hs
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (sub_nonneg.mpr hs.2),
    ← Real.sqrt_eq_rpow]

/-- Exact value $\int_{(0, t)} (t - s)^{-1/2}\,ds = 2\sqrt{t}$ for $t \ge 0$. -/
theorem integral_Ioo_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, (√(t - s))⁻¹) = 2 * √t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  have hcongr : ∫ s in (0 : ℝ)..t, (√(t - s))⁻¹ =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 : ℝ) / 2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht] at hs
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (sub_nonneg.mpr hs.2),
      ← Real.sqrt_eq_rpow]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) t,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero]
  ring

/-- Triangle Tonelli swap for the Abel-1/2 kernel: for any nonnegative $w \in L^1(0, t)$,
$\int_0^t (t - s)^{-1/2} (\int_0^s w(r) (s - r)^{-1/2}\,dr)\,ds = \pi \int_0^t w(r)\,dr$. -/
theorem integral_Ioo_inv_sqrt_mul_integral_Ioo {t : ℝ} {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Ioo 0 t)) (hw_nn : ∀ r ∈ Ioo 0 t, 0 ≤ w r) :
    IntegrableOn (fun s : ℝ ↦ (√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹) =
        Real.pi * ∫ r in Ioo 0 t, w r := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 t)
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun s r ↦
    if r < s then ENNReal.ofReal (w r * (√((t - s) * (s - r)))⁻¹) else 0
  have hΦ_meas : AEMeasurable (Function.uncurry Φ) (ν.prod ν) := by
    have hw2 : AEMeasurable (fun p : ℝ × ℝ ↦ w p.2) (ν.prod ν) :=
      hw_int.aestronglyMeasurable.aemeasurable.comp_snd
    have hk : AEMeasurable (fun p : ℝ × ℝ ↦ (√((t - p.1) * (p.1 - p.2)))⁻¹) (ν.prod ν) :=
      ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv).aemeasurable
    have hΦ_eq : Function.uncurry Φ = ({p : ℝ × ℝ | p.2 < p.1}).indicator
        (fun p ↦ ENNReal.ofReal (w p.2 * (√((t - p.1) * (p.1 - p.2)))⁻¹)) := by
      ext ⟨s, r⟩; by_cases h : r < s <;> simp [Φ, h]
    rw [hΦ_eq]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable (hw2.mul hk)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hswap := lintegral_lintegral_swap hΦ_meas
  have hrhs : ∫⁻ r, ∫⁻ s, Φ s r ∂ν ∂ν = ENNReal.ofReal (Real.pi * ∫ r in Ioo 0 t, w r) := by
    have hinner : ∀ᵐ r ∂ν, ∫⁻ s, Φ s r ∂ν = ENNReal.ofReal (Real.pi * w r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have heq : (fun s : ℝ ↦ Φ s r) = (Ioo r t).indicator fun s ↦
          ENNReal.ofReal (w r) * ENNReal.ofReal ((√((t - s) * (s - r)))⁻¹) := by
        ext s; dsimp only [Φ]
        by_cases h1 : r < s
        · by_cases h2 : s < t
          · simp only [h1, ↓reduceIte]
            rw [Set.indicator_of_mem (show s ∈ Ioo r t from ⟨h1, h2⟩),
              ENNReal.ofReal_mul (hw_nn r hr)]
          · simp only [h1, ↓reduceIte]
            rw [Set.indicator_of_notMem (show s ∉ Ioo r t from fun hm ↦ h2 hm.2)]
            have hle : (t - s) * (s - r) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h2)) (sub_nonneg.mpr h1.le)
            rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero, mul_zero, ENNReal.ofReal_zero]
        · simp only [h1, ↓reduceIte]
          rw [Set.indicator_of_notMem (show s ∉ Ioo r t from fun hm ↦ h1 hm.1)]
      rw [heq, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hr.1.le),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_sqrt_mul_sqrt hr.2)
          (.of_forall fun _ ↦ by positivity),
        integral_Ioo_inv_sqrt_mul_sqrt hr.2, ← ENNReal.ofReal_mul (hw_nn r hr), mul_comm]
    rw [lintegral_congr_ae hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int.const_mul Real.pi)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg Real.pi_pos.le (hw_nn r hr)),
      MeasureTheory.integral_const_mul]
  have hlhs_fin : ∫⁻ s, ∫⁻ r, Φ s r ∂ν ∂ν < ⊤ := by
    rw [hswap, hrhs]; exact ENNReal.ofReal_lt_top
  have hinner_fin : ∀ᵐ s ∂ν, ∫⁻ r, Φ s r ∂ν < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hΦ_meas) hlhs_fin.ne
  have hlhs_eq : ∀ᵐ s ∂ν,
      ∫⁻ r, Φ s r ∂ν =
        ENNReal.ofReal ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hinner_fin] with s hs hfin
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hcongr : ∀ᵐ r ∂ν, Φ s r =
        ENNReal.ofReal ((√(t - s))⁻¹) *
          (Ioo 0 s).indicator (fun r ↦ ENNReal.ofReal (w r * (√(s - r))⁻¹)) r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp only [Φ]
      by_cases h1 : r < s
      · simp only [h1, ↓reduceIte]
        rw [Set.indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr.1, h1⟩), Real.sqrt_mul hts.le, mul_inv,
          ← mul_assoc, mul_comm (w r) _, mul_assoc, ENNReal.ofReal_mul (by positivity)]
      · simp only [h1, ↓reduceIte]
        rw [Set.indicator_of_notMem (show r ∉ Ioo 0 s from fun hm ↦ h1 hm.2), mul_zero]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hs.2.le)] at hfin ⊢
    have hfin_r : ∫⁻ r in Ioo 0 s, ENNReal.ofReal (w r * (√(s - r))⁻¹) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hfin
      exact lt_irrefl ⊤ hfin
    have hint_r : IntegrableOn (fun r : ℝ ↦ w r * (√(s - r))⁻¹) (Ioo 0 s) := by
      refine ⟨(hw_int.mono_set (Ioo_subset_Ioo_right hs.2.le)).aestronglyMeasurable.mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
          |>.aestronglyMeasurable), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (hw_nn r ⟨hr.1, hr.2.trans hs.2⟩) (by positivity))]
      exact hfin_r
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (hw_nn r ⟨hr.1, hr.2.trans hs.2⟩) (by positivity)),
      ← ENNReal.ofReal_mul (by positivity)]
  have hg_aem : AEStronglyMeasurable
      (fun s : ℝ ↦ (√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹) ν := by
    have h1 : AEMeasurable (fun s : ℝ ↦ (∫⁻ r, Φ s r ∂ν).toReal) ν :=
      (AEMeasurable.lintegral_prod_right' hΦ_meas).ennreal_toReal
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hlhs_eq] with s hs heq
    rw [heq, ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (hw_nn r ⟨hr.1, hr.2.trans hs.2⟩) (by positivity)))]
  have hg_nn : ∀ᵐ s ∂ν, 0 ≤ (√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (hw_nn r ⟨hr.1, hr.2.trans hs.2⟩) (by positivity))
  have hg_lint : ∫⁻ s in Ioo 0 t,
      ENNReal.ofReal ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹) =
      ENNReal.ofReal (Real.pi * ∫ r in Ioo 0 t, w r) := by
    rw [← lintegral_congr_ae hlhs_eq, hswap, hrhs]
  have hg_int : IntegrableOn (fun s : ℝ ↦ (√(t - s))⁻¹ * ∫ r in Ioo 0 s, w r * (√(s - r))⁻¹)
      (Ioo 0 t) :=
    ⟨hg_aem, by rw [hasFiniteIntegral_iff_ofReal hg_nn, hg_lint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn)
    (mul_nonneg Real.pi_pos.le (setIntegral_nonneg measurableSet_Ioo hw_nn)),
    ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_lint]

/-- Ordinary linear Gronwall inequality by factorial iteration: if $0 \le h(t) \le M$ on $(0, T]$
and $h(t) \le C_0 + K \int_0^t h(r)\,dr$, then $h(t) \le C_0 e^{K t}$. -/
theorem gronwall_linear_Ioc {T C₀ K M : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    {h : ℝ → ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hnn : ∀ t ∈ Ioc 0 T, 0 ≤ h t) (hbdd : ∀ t ∈ Ioc 0 T, h t ≤ M)
    (hineq : ∀ t ∈ Ioc 0 T, h t ≤ C₀ + K * ∫ r in Ioo 0 t, h r) :
    ∀ t ∈ Ioc 0 T, h t ≤ C₀ * Real.exp (K * t) := by
  have hint_t : ∀ t ∈ Ioc 0 T, IntegrableOn h (Ioo 0 t) := fun t ht ↦
    (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono'
      (hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (hnn r hr')]; exact hbdd r hr')
  have hiter : ∀ n : ℕ, ∀ t ∈ Ioc 0 T,
      h t ≤ C₀ * (∑ j ∈ Finset.range n, (K * t) ^ j / (j.factorial : ℝ)) +
        M * ((K * t) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => intro t ht; simp [hbdd t ht]
    | succ n ih =>
      intro t ht
      have hpoly : ∀ r ∈ Ioo 0 t, h r ≤
          C₀ * (∑ j ∈ Finset.range n, (K * r) ^ j / (j.factorial : ℝ)) +
            M * ((K * r) ^ n / (n.factorial : ℝ)) :=
        fun r hr ↦ ih r ⟨hr.1, hr.2.le.trans ht.2⟩
      have hpow_int : ∀ k : ℕ, ∫ r in Ioo 0 t, (K * r) ^ k / (k.factorial : ℝ) =
          (K ^ k * t ^ (k + 1)) / ((k + 1).factorial : ℝ) := fun k ↦ by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
        have hcongr : (fun r : ℝ ↦ (K * r) ^ k / (k.factorial : ℝ)) =
            fun r ↦ (K ^ k / (k.factorial : ℝ)) * r ^ k := funext fun r ↦ by rw [mul_pow]; ring
        rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
        push_cast; field_simp
      have hrhs_int : IntegrableOn (fun r : ℝ ↦
          C₀ * (∑ j ∈ Finset.range n, (K * r) ^ j / (j.factorial : ℝ)) +
            M * ((K * r) ^ n / (n.factorial : ℝ))) (Ioo 0 t) :=
        ((continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          ((continuous_const.mul continuous_id).pow j).div_const _)).add
          (continuous_const.mul (((continuous_const.mul continuous_id).pow n).div_const _)))
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on (hint_t t ht) hrhs_int measurableSet_Ioo hpoly
      have hsum_int : ∫ r in Ioo 0 t,
          (C₀ * (∑ j ∈ Finset.range n, (K * r) ^ j / (j.factorial : ℝ)) +
            M * ((K * r) ^ n / (n.factorial : ℝ))) =
          C₀ * (∑ j ∈ Finset.range n, K ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ)) +
            M * (K ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have hi1 : IntegrableOn (fun r : ℝ ↦
            C₀ * ∑ j ∈ Finset.range n, (K * r) ^ j / (j.factorial : ℝ)) (Ioo 0 t) :=
          (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
            ((continuous_const.mul continuous_id).pow j).div_const _))
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun r : ℝ ↦ M * ((K * r) ^ n / (n.factorial : ℝ))) (Ioo 0 t) :=
          (continuous_const.mul (((continuous_const.mul continuous_id).pow n).div_const _))
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hj_int : ∀ j ∈ Finset.range n,
            IntegrableOn (fun r : ℝ ↦ (K * r) ^ j / (j.factorial : ℝ)) (Ioo 0 t) := fun j _ ↦
          (((continuous_const.mul continuous_id).pow j).div_const _).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        rw [integral_add hi1 hi2, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, hpow_int n, integral_finsetSum _ hj_int]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ hpow_int j
      have hstep := (hineq t ht).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono.trans_eq hsum_int) hK))
      have hsum_shift : ∑ j ∈ Finset.range (n + 1), (K * t) ^ j / (j.factorial : ℝ) =
          1 + K * ∑ j ∈ Finset.range n, K ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, pow_succ']; ring
      have hrem : K * (M * (K ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ))) =
          M * ((K * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_pow, pow_succ']; ring
      calc h t
          ≤ C₀ + K * (C₀ * (∑ j ∈ Finset.range n,
              K ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ)) +
              M * (K ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ))) := hstep
        _ = C₀ * (1 + K * ∑ j ∈ Finset.range n,
              K ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ)) +
            K * (M * (K ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ))) := by ring
        _ = C₀ * (∑ j ∈ Finset.range (n + 1), (K * t) ^ j / (j.factorial : ℝ)) +
            M * ((K * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rw [← hsum_shift, hrem]
  intro t ht
  have hle_n : ∀ n : ℕ, h t ≤ C₀ * Real.exp (K * t) + M * ((K * t) ^ n / (n.factorial : ℝ)) :=
    fun n ↦ (hiter n t ht).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (mul_nonneg hK ht.1.le) n) hC₀) le_rfl)
  have hlim : Tendsto (fun n : ℕ ↦ C₀ * Real.exp (K * t) +
      M * ((K * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 (C₀ * Real.exp (K * t))) := by
    have h0 := (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero.const_mul M
    rw [mul_zero] at h0
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact ge_of_tendsto' hlim hle_n

/-- Square-root-kernel Gronwall inequality by factorial iteration in $2\sqrt{t}$: if
$0 \le h(t) \le M$ on $(0, T]$ and $h(t) \le C_0 + K \int_0^t h(r) r^{-1/2}\,dr$, then
$h(t) \le C_0 e^{2 K \sqrt{t}}$. -/
theorem gronwall_inv_sqrt_Ioc {T C₀ K M : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    {h : ℝ → ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Ioc 0 T)))
    (hnn : ∀ t ∈ Ioc 0 T, 0 ≤ h t) (hbdd : ∀ t ∈ Ioc 0 T, h t ≤ M)
    (hineq : ∀ t ∈ Ioc 0 T, h t ≤ C₀ + K * ∫ r in Ioo 0 t, h r * (√r)⁻¹) :
    ∀ t ∈ Ioc 0 T, h t ≤ C₀ * Real.exp (2 * K * √t) := by
  have hint_inv : ∀ t ∈ Ioc 0 T, IntegrableOn (fun r : ℝ ↦ (√r)⁻¹) (Ioo 0 t) := fun t ht ↦
    integrableOn_inv_sqrt ht.1.le
  have hint_t : ∀ t ∈ Ioc 0 T, IntegrableOn (fun r : ℝ ↦ h r * (√r)⁻¹) (Ioo 0 t) := fun t ht ↦
    ((hint_inv t ht).const_mul M).mono'
      ((hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
        (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (hnn r hr') (by positivity))]
        exact mul_le_mul_of_nonneg_right (hbdd r hr') (by positivity))
  have hpow_int : ∀ (k : ℕ) (t : ℝ), 0 < t →
      ∫ r in Ioo 0 t, ((2 * K * √r) ^ k / (k.factorial : ℝ)) * (√r)⁻¹ =
        (2 * K) ^ k * (2 * (√t) ^ (k + 1)) / ((k + 1).factorial : ℝ) := fun k t ht ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hcongr : ∫ r in (0 : ℝ)..t, ((2 * K * √r) ^ k / (k.factorial : ℝ)) * (√r)⁻¹ =
        ((2 * K) ^ k / (k.factorial : ℝ)) * ∫ r in (0 : ℝ)..t, r ^ (((k : ℝ) - 1) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
      rw [uIoc_of_le ht.le] at hr
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul hr.1.le, ← Real.rpow_neg hr.1.le, div_mul_eq_mul_div, mul_assoc,
        ← Real.rpow_add hr.1]
      have hexp : (1 / 2 : ℝ) * (k : ℝ) + -(1 / 2) = ((k : ℝ) - 1) / 2 := by ring
      rw [hexp]; ring
    rw [hcongr, integral_rpow (Or.inl (by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)),
      show ((k : ℝ) - 1) / 2 + 1 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      Real.zero_rpow (by positivity), sub_zero,
      show t ^ (((k + 1 : ℕ) : ℝ) / 2) = (√t) ^ (k + 1) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring,
      Nat.factorial_succ]
    push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hiter : ∀ n : ℕ, ∀ t ∈ Ioc 0 T,
      h t ≤ C₀ * (∑ j ∈ Finset.range n, (2 * K * √t) ^ j / (j.factorial : ℝ)) +
        M * ((2 * K * √t) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => intro t ht; simp [hbdd t ht]
    | succ n ih =>
      intro t ht
      have hterm_int : ∀ k : ℕ, IntegrableOn (fun r : ℝ ↦
          ((2 * K * √r) ^ k / (k.factorial : ℝ)) * (√r)⁻¹) (Ioo 0 t) := fun k ↦ by
        refine ((hint_inv t ht).const_mul ((2 * K * √t) ^ k / (k.factorial : ℝ))).mono'
          (((((continuous_const.mul Real.continuous_sqrt).pow k).div_const _).measurable.mul
            Real.continuous_sqrt.measurable.inv).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2.le) (by positivity)) k)
          (by positivity)) (by positivity)
      have hrhs_int : IntegrableOn (fun r : ℝ ↦
          (C₀ * (∑ j ∈ Finset.range n, (2 * K * √r) ^ j / (j.factorial : ℝ)) +
            M * ((2 * K * √r) ^ n / (n.factorial : ℝ))) * (√r)⁻¹) (Ioo 0 t) := by
        have hcongr : (fun r : ℝ ↦
            (C₀ * (∑ j ∈ Finset.range n, (2 * K * √r) ^ j / (j.factorial : ℝ)) +
              M * ((2 * K * √r) ^ n / (n.factorial : ℝ))) * (√r)⁻¹) =
            fun r ↦ C₀ * (∑ j ∈ Finset.range n,
                ((2 * K * √r) ^ j / (j.factorial : ℝ)) * (√r)⁻¹) +
              M * (((2 * K * √r) ^ n / (n.factorial : ℝ)) * (√r)⁻¹) := by
          ext r; rw [add_mul, mul_assoc C₀, Finset.sum_mul]; ring
        rw [hcongr]
        exact ((integrable_finsetSum _ fun j _ ↦ hterm_int j).const_mul C₀).add
          ((hterm_int n).const_mul M)
      have hmono := setIntegral_mono_on (hint_t t ht) hrhs_int measurableSet_Ioo fun r hr ↦
        mul_le_mul_of_nonneg_right (ih r ⟨hr.1, hr.2.le.trans ht.2⟩) (by positivity)
      have hsum_int : ∫ r in Ioo 0 t,
          (C₀ * (∑ j ∈ Finset.range n, (2 * K * √r) ^ j / (j.factorial : ℝ)) +
            M * ((2 * K * √r) ^ n / (n.factorial : ℝ))) * (√r)⁻¹ =
          C₀ * (∑ j ∈ Finset.range n,
              (2 * K) ^ j * (2 * (√t) ^ (j + 1)) / ((j + 1).factorial : ℝ)) +
            M * ((2 * K) ^ n * (2 * (√t) ^ (n + 1)) / ((n + 1).factorial : ℝ)) := by
        have hcongr : (fun r : ℝ ↦
            (C₀ * (∑ j ∈ Finset.range n, (2 * K * √r) ^ j / (j.factorial : ℝ)) +
              M * ((2 * K * √r) ^ n / (n.factorial : ℝ))) * (√r)⁻¹) =
            fun r ↦ C₀ * (∑ j ∈ Finset.range n,
                ((2 * K * √r) ^ j / (j.factorial : ℝ)) * (√r)⁻¹) +
              M * (((2 * K * √r) ^ n / (n.factorial : ℝ)) * (√r)⁻¹) := by
          ext r; rw [add_mul, mul_assoc C₀, Finset.sum_mul]; ring
        rw [hcongr, integral_add ((integrable_finsetSum _ fun j _ ↦ hterm_int j).const_mul C₀)
          ((hterm_int n).const_mul M), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, hpow_int n t ht.1,
          integral_finsetSum _ fun j _ ↦ hterm_int j]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ hpow_int j t ht.1
      have hstep := (hineq t ht).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono.trans_eq hsum_int) hK))
      have hsum_shift : ∑ j ∈ Finset.range (n + 1), (2 * K * √t) ^ j / (j.factorial : ℝ) =
          1 + K * ∑ j ∈ Finset.range n,
            (2 * K) ^ j * (2 * (√t) ^ (j + 1)) / ((j + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow (2 * K) (√t), pow_succ' (2 * K) j]; ring
      have hrem : K * (M * ((2 * K) ^ n * (2 * (√t) ^ (n + 1)) / ((n + 1).factorial : ℝ))) =
          M * ((2 * K * √t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_pow (2 * K) (√t), pow_succ' (2 * K) n]; ring
      calc h t
          ≤ C₀ + K * (C₀ * (∑ j ∈ Finset.range n,
              (2 * K) ^ j * (2 * (√t) ^ (j + 1)) / ((j + 1).factorial : ℝ)) +
              M * ((2 * K) ^ n * (2 * (√t) ^ (n + 1)) / ((n + 1).factorial : ℝ))) := hstep
        _ = C₀ * (1 + K * ∑ j ∈ Finset.range n,
              (2 * K) ^ j * (2 * (√t) ^ (j + 1)) / ((j + 1).factorial : ℝ)) +
            K * (M * ((2 * K) ^ n * (2 * (√t) ^ (n + 1)) / ((n + 1).factorial : ℝ))) := by ring
        _ = C₀ * (∑ j ∈ Finset.range (n + 1), (2 * K * √t) ^ j / (j.factorial : ℝ)) +
            M * ((2 * K * √t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rw [← hsum_shift, hrem]
  intro t ht
  have hle_n : ∀ n : ℕ, h t ≤ C₀ * Real.exp (2 * K * √t) +
      M * ((2 * K * √t) ^ n / (n.factorial : ℝ)) :=
    fun n ↦ (hiter n t ht).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by positivity) n) hC₀) le_rfl)
  have hlim : Tendsto (fun n : ℕ ↦ C₀ * Real.exp (2 * K * √t) +
      M * ((2 * K * √t) ^ n / (n.factorial : ℝ))) atTop (𝓝 (C₀ * Real.exp (2 * K * √t))) := by
    have h0 := (Real.summable_pow_div_factorial (2 * K * √t)).tendsto_atTop_zero.const_mul M
    rw [mul_zero] at h0
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact ge_of_tendsto' hlim hle_n

/-- Double-iteration Volterra–Gronwall inequality for the standard $(t - s)^{-1/2}$ kernel:
if $0 \le f(t) \le M$ on $(0, T]$ and $f(t) \le B + A \int_0^t f(s) (t - s)^{-1/2}\,ds$, then
$f(t) \le B (1 + 2 A \sqrt{T}) e^{\pi A^2 t}$. -/
theorem gronwall_volterra_half {T B A M : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hnn : ∀ t ∈ Ioc 0 T, 0 ≤ f t) (hbdd : ∀ t ∈ Ioc 0 T, f t ≤ M)
    (hineq : ∀ t ∈ Ioc 0 T, f t ≤ B + A * ∫ s in Ioo 0 t, f s * (√(t - s))⁻¹) :
    ∀ t ∈ Ioc 0 T, f t ≤ B * (1 + 2 * A * √T) * Real.exp (Real.pi * A ^ 2 * t) := by
  refine gronwall_linear_Ioc (by positivity) (by positivity) hm hnn hbdd fun t ht ↦ ?_
  have hf_int : IntegrableOn f (Ioo 0 t) :=
    (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono'
      (hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (hnn r hr')]; exact hbdd r hr')
  have hswap := integral_Ioo_inv_sqrt_mul_integral_Ioo hf_int
    (fun r hr ↦ hnn r ⟨hr.1, hr.2.le.trans ht.2⟩)
  have hint_s : IntegrableOn (fun s : ℝ ↦ f s * (√(t - s))⁻¹) (Ioo 0 t) :=
    ((integrableOn_inv_sqrt_sub ht.1.le).const_mul M).mono'
      ((hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
          |>.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (hnn s hs') (by positivity))]
        exact mul_le_mul_of_nonneg_right (hbdd s hs') (by positivity))
  have hrhs_int : IntegrableOn (fun s : ℝ ↦ B * (√(t - s))⁻¹ +
      A * ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, f r * (√(s - r))⁻¹)) (Ioo 0 t) :=
    ((integrableOn_inv_sqrt_sub ht.1.le).const_mul B).add (hswap.1.const_mul A)
  have hmono : ∫ s in Ioo 0 t, f s * (√(t - s))⁻¹ ≤
      ∫ s in Ioo 0 t, (B * (√(t - s))⁻¹ +
        A * ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, f r * (√(s - r))⁻¹)) := by
    refine setIntegral_mono_on hint_s hrhs_int measurableSet_Ioo fun s hs ↦ ?_
    have hfs := hineq s ⟨hs.1, hs.2.le.trans ht.2⟩
    calc f s * (√(t - s))⁻¹
        ≤ (B + A * ∫ r in Ioo 0 s, f r * (√(s - r))⁻¹) * (√(t - s))⁻¹ :=
          mul_le_mul_of_nonneg_right hfs (by positivity)
      _ = B * (√(t - s))⁻¹ + A * ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, f r * (√(s - r))⁻¹) := by ring
  rw [integral_add ((integrableOn_inv_sqrt_sub ht.1.le).const_mul B) (hswap.1.const_mul A),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioo_inv_sqrt_sub ht.1.le, hswap.2] at hmono
  have hstep := (hineq t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hA))
  have hsqt : √t ≤ √T := Real.sqrt_le_sqrt ht.2
  have hB_le : B + A * (B * (2 * √t)) ≤ B * (1 + 2 * A * √T) := by
    have hmul : B * A * (2 * √t) ≤ B * A * (2 * √T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  linarith [show A * (A * (Real.pi * ∫ r in Ioo 0 t, f r)) =
      Real.pi * A ^ 2 * ∫ r in Ioo 0 t, f r by ring]

/-- Double-iteration Volterra–Gronwall inequality for the narrow-wedge kernel:
if $0 \le f(t) \le M$ on $(0, T]$ and
$f(t) \le B + A \sqrt{t} \int_0^t f(s) ((t - s) s)^{-1/2}\,ds$, then
$f(t) \le B (1 + \pi A \sqrt{T}) e^{2 \pi A^2 \sqrt{T} \sqrt{t}}$. -/
theorem gronwall_volterra_narrowWedge {T B A M : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hnn : ∀ t ∈ Ioc 0 T, 0 ≤ f t) (hbdd : ∀ t ∈ Ioc 0 T, f t ≤ M)
    (hineq : ∀ t ∈ Ioc 0 T,
      f t ≤ B + A * √t * ∫ s in Ioo 0 t, f s * (√((t - s) * s))⁻¹) :
    ∀ t ∈ Ioc 0 T,
      f t ≤ B * (1 + Real.pi * A * √T) * Real.exp (2 * (Real.pi * A ^ 2 * √T) * √t) := by
  refine gronwall_inv_sqrt_Ioc (by positivity) (by positivity) hm hnn hbdd fun t ht ↦ ?_
  have hint_inv : IntegrableOn (fun r : ℝ ↦ (√r)⁻¹) (Ioo 0 t) := integrableOn_inv_sqrt ht.1.le
  have hw_int : IntegrableOn (fun r : ℝ ↦ f r * (√r)⁻¹) (Ioo 0 t) :=
    (hint_inv.const_mul M).mono'
      ((hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
        (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (hnn r hr') (by positivity))]
        exact mul_le_mul_of_nonneg_right (hbdd r hr') (by positivity))
  have hswap := integral_Ioo_inv_sqrt_mul_integral_Ioo hw_int
    (fun r hr ↦ mul_nonneg (hnn r ⟨hr.1, hr.2.le.trans ht.2⟩) (by positivity))
  have hbeta_int : IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt ht.1
  have hbeta_val : ∫ s in Ioo 0 t, (√((t - s) * s))⁻¹ = Real.pi := by
    simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt ht.1
  have hint_s : IntegrableOn (fun s : ℝ ↦ f s * (√((t - s) * s))⁻¹) (Ioo 0 t) :=
    (hbeta_int.const_mul M).mono'
      ((hm.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mul
        ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv.aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (hnn s hs') (by positivity))]
        exact mul_le_mul_of_nonneg_right (hbdd s hs') (by positivity))
  have hmono : ∫ s in Ioo 0 t, f s * (√((t - s) * s))⁻¹ ≤
      ∫ s in Ioo 0 t, (B * (√((t - s) * s))⁻¹ +
        A * ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, (f r * (√r)⁻¹) * (√(s - r))⁻¹)) := by
    refine setIntegral_mono_on hint_s ((hbeta_int.const_mul B).add (hswap.1.const_mul A))
      measurableSet_Ioo fun s hs ↦ ?_
    have hfs := hineq s ⟨hs.1, hs.2.le.trans ht.2⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hsplit : (√((t - s) * s))⁻¹ = (√(t - s))⁻¹ * (√s)⁻¹ := by
      rw [Real.sqrt_mul hts, mul_inv]
    have hcancel : A * √s * (∫ r in Ioo 0 s, f r * (√((s - r) * r))⁻¹) * (√((t - s) * s))⁻¹ =
        A * ((√(t - s))⁻¹ * ∫ r in Ioo 0 s, (f r * (√r)⁻¹) * (√(s - r))⁻¹) := by
      have hcongr : ∫ r in Ioo 0 s, f r * (√((s - r) * r))⁻¹ =
          ∫ r in Ioo 0 s, (f r * (√r)⁻¹) * (√(s - r))⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [Real.sqrt_mul (sub_nonneg.mpr hr.2.le), mul_inv]; ring
      rw [hsplit, hcongr]
      have hne : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hne]
    calc f s * (√((t - s) * s))⁻¹
        ≤ (B + A * √s * ∫ r in Ioo 0 s, f r * (√((s - r) * r))⁻¹) * (√((t - s) * s))⁻¹ :=
          mul_le_mul_of_nonneg_right hfs (by positivity)
      _ = B * (√((t - s) * s))⁻¹ +
            A * √s * (∫ r in Ioo 0 s, f r * (√((s - r) * r))⁻¹) * (√((t - s) * s))⁻¹ := by ring
      _ = _ := by rw [hcancel]
  rw [integral_add (hbeta_int.const_mul B) (hswap.1.const_mul A),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hbeta_val, hswap.2] at hmono
  have hstep := (hineq t ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity)))
  have hsqt : √t ≤ √T := Real.sqrt_le_sqrt ht.2
  have hI_nn : 0 ≤ ∫ r in Ioo 0 t, f r * (√r)⁻¹ :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (hnn r ⟨hr.1, hr.2.le.trans ht.2⟩) (by positivity)
  have h1 : B + A * √t * (B * Real.pi) ≤ B * (1 + Real.pi * A * √T) := by
    have hmul : Real.pi * B * A * √t ≤ Real.pi * B * A * √T :=
      mul_le_mul_of_nonneg_left hsqt (by positivity)
    linarith
  have h2 : A * √t * (A * (Real.pi * ∫ r in Ioo 0 t, f r * (√r)⁻¹)) ≤
      Real.pi * A ^ 2 * √T * ∫ r in Ioo 0 t, f r * (√r)⁻¹ := by
    have hcoeff : Real.pi * A ^ 2 * √t ≤ Real.pi * A ^ 2 * √T :=
      mul_le_mul_of_nonneg_left hsqt (by positivity)
    have heq : A * √t * (A * (Real.pi * ∫ r in Ioo 0 t, f r * (√r)⁻¹)) =
        (Real.pi * A ^ 2 * √t) * ∫ r in Ioo 0 t, f r * (√r)⁻¹ := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hcoeff hI_nn
  linarith

end VolterraGronwall


end ProbabilityTheory
