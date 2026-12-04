module

public import PaperLib.Statistics.Survival.LTRC.BilinearRemainder

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Window and Global LTRC Product-Limit Asymptotics

Uniform $O_{\mathbb{P}}(n^{-7/24})$ consistency and uniform $O_{\mathbb{P}}(n^{-7/12}) =
o_{\mathbb{P}}(n^{-1/2})$ Duhamel linear representations for window-restricted and global LTRC
product-limit estimators, together with specializations to right-censoring survival and reverse-time
Lynden–Bell left-truncation cumulative distribution estimators.

## Main declarations

- `ProbabilityTheory.ltrc_window_pl_asymptotics`,
  `ProbabilityTheory.tendsto_uniform_ltrcWindowProductLimit`,
  `ProbabilityTheory.tendsto_uniform_sqrt_mul_ltrcWindowPLRemainder`: uniform consistency and
  $o_{\mathbb{P}}(n^{-1/2})$ Duhamel linear representation on $[a, \tau]$.
- `ProbabilityTheory.ltrcGlobalPLRemainder`, `ProbabilityTheory.ltrc_global_pl_asymptotics`,
  `ProbabilityTheory.ltrc_censoring_pl_asymptotics`,
  `ProbabilityTheory.ltrc_lyndenBell_asymptotics`: global LTRC, right-censoring, and reverse-time
  Lynden–Bell linear representations when early events in `(-∞, a]` have probability zero.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section WindowAndGlobalPL

private lemma isUniformRateOn_ltrcSurvivalInfluence_avg {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k))
      (Set.Icc a τ) (7 / 24 : ℝ) := by
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hL_xi : 0 ≤ c⁻¹ * Mhaz := mul_nonneg (inv_nonneg.mpr hc.le) hMhaz
  let φ₁ : Ω → ℝ → ℝ := fun ω x ↦
    if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then (ltrcAtRiskProb E T P (T ω))⁻¹ else 0
  let φ₂ : Ω → ℝ → ℝ := fun ω x ↦
    ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0)
  have hset1 : ∀ x, MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true} := fun x ↦
    (measurableSet_lt hE hT).inter
      ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
  have h1 : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φ₁ (z k) x - ∫ ω, φ₁ ω x ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    refine isUniformRateOn_monotone_emp_avg haτ c⁻¹ hL_xi ?_ ?_ ?_ ?_
    · intro ω x hx
      dsimp only [φ₁]
      split_ifs with h
      · have hT_mem : T ω ∈ Set.Icc a τ := ⟨h.2.1.le, h.2.2.1.trans hx.2⟩
        rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb _ hT_mem)).le)]
        exact inv_anti₀ hc (hy_lb _ hT_mem)
      · rw [abs_zero]; exact inv_nonneg.mpr hc.le
    · intro ω x₁ _ x₂ hx₂ hle
      dsimp only [φ₁]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1.trans hle, h1.2.2.2⟩
      · exact inv_nonneg.mpr (hc.trans_le (hy_lb _ ⟨h2.2.1.le, h2.2.2.1.trans hx₂.2⟩)).le
      · exact le_rfl
    · intro x _
      exact Measurable.ite (hset1 x) (hy_meas.inv.comp hT) measurable_const
    · intro u v hu hv huv
      have hint1 : Integrable (fun ω ↦ φ₁ ω v) P :=
        Integrable.of_bound
          (Measurable.ite (hset1 v) (hy_meas.inv.comp hT) measurable_const).aestronglyMeasurable
          c⁻¹ (.of_forall fun ω ↦ by
            dsimp only [φ₁]; rw [Real.norm_eq_abs]
            split_ifs with h
            · have hT_mem : T ω ∈ Set.Icc a τ := ⟨h.2.1.le, h.2.2.1.trans hv.2⟩
              rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb _ hT_mem)).le)]
              exact inv_anti₀ hc (hy_lb _ hT_mem)
            · rw [abs_zero]; exact inv_nonneg.mpr hc.le)
      have hint2 : Integrable (fun ω ↦ φ₁ ω u) P :=
        Integrable.of_bound
          (Measurable.ite (hset1 u) (hy_meas.inv.comp hT) measurable_const).aestronglyMeasurable
          c⁻¹ (.of_forall fun ω ↦ by
            dsimp only [φ₁]; rw [Real.norm_eq_abs]
            split_ifs with h
            · have hT_mem : T ω ∈ Set.Icc a τ := ⟨h.2.1.le, h.2.2.1.trans hu.2⟩
              rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb _ hT_mem)).le)]
              exact inv_anti₀ hc (hy_lb _ hT_mem)
            · rw [abs_zero]; exact inv_nonneg.mpr hc.le)
      rw [← integral_sub hint1 hint2]
      have hdiff_le : (fun ω ↦ φ₁ ω v - φ₁ ω u) ≤
          ({ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true}).indicator (fun _ ↦ c⁻¹) := by
        intro ω
        dsimp only [φ₁]
        split_ifs with h1 h2 h2
        · rw [sub_self]
          exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hc.le) ω
        · have huT : u < T ω := by
            by_contra hnot
            exact h2 ⟨h1.1, h1.2.1, not_lt.mp hnot, h1.2.2.2⟩
          have hmem : ω ∈ ({ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true} : Set Ω) :=
            ⟨h1.1, huT, h1.2.2.1, h1.2.2.2⟩
          rw [sub_zero, Set.indicator_of_mem hmem]
          exact inv_anti₀ hc (hy_lb _ ⟨h1.2.1.le, h1.2.2.1.trans hv.2⟩)
        · exfalso
          exact h1 ⟨h2.1, h2.2.1, h2.2.2.1.trans huv, h2.2.2.2⟩
        · rw [sub_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hc.le) ω
      have hset_uv : MeasurableSet {ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true} :=
        (measurableSet_lt hE hT).inter
          ((measurableSet_lt measurable_const hT).inter
            ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
      refine (integral_mono (hint1.sub hint2) ((integrable_const c⁻¹).indicator hset_uv)
        hdiff_le).trans ?_
      rw [integral_indicator hset_uv, integral_const, smul_eq_mul,
        measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        hA3 u v hu.1 huv hv.2, mul_comm _ c⁻¹]
      have hbound : ∀ w ∈ Set.uIoc u v, ‖ltrcAtRiskProb E T P w * haz w‖ ≤ Mhaz := by
        intro w hw
        rw [Set.uIoc_of_le huv] at hw
        have hw_mem : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
        rw [ltrcAtRiskProb_def, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg measureReal_nonneg (hhaz_bd w hw_mem).1)]
        have hP1 : P.real {ω | E ω < w ∧ w ≤ T ω} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
        exact (mul_le_mul hP1 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
          zero_le_one).trans_eq (one_mul Mhaz)
      have hint_uv := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simp_rw [Real.norm_eq_abs] at hint_uv
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hint_uv
      calc c⁻¹ * ∫ w in u..v, ltrcAtRiskProb E T P w * haz w
          ≤ c⁻¹ * |∫ w in u..v, ltrcAtRiskProb E T P w * haz w| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hc.le)
        _ ≤ c⁻¹ * (Mhaz * (v - u)) := mul_le_mul_of_nonneg_left hint_uv (inv_nonneg.mpr hc.le)
        _ = c⁻¹ * Mhaz * (v - u) := by ring
  have hint_sub : ∀ ω u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      IntervalIntegrable
        (fun w ↦ if E ω < w ∧ w ≤ T ω then (ltrcAtRiskProb E T P w)⁻¹ * haz w else 0)
        volume u v :=
    fun ω u v hu hv huv ↦ intervalIntegrable_ltrc_indicator E T haz
      (fun w ↦ (ltrcAtRiskProb E T P w)⁻¹) (inv_nonneg.mpr hc.le) hMhaz hhaz_meas
      hy_meas.inv hhaz_bd
      (fun w hw ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb w hw)).le)]
        exact inv_anti₀ hc (hy_lb w hw))
      hu.1 huv hv.2 ω
  have hjoint : Measurable (fun p : Ω × ℝ ↦
      if E p.1 < p.2 ∧ p.2 ≤ T p.1 then (ltrcAtRiskProb E T P p.2)⁻¹ * haz p.2 else 0) :=
    Measurable.ite
      ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hT.comp measurable_fst)))
      ((hy_meas.inv.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
  have h2 : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φ₂ (z k) x - ∫ ω, φ₂ ω x ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    refine isUniformRateOn_monotone_emp_avg haτ (c⁻¹ * Mhaz * (τ - a))
      (mul_nonneg (inv_nonneg.mpr hc.le) hMhaz) ?_ ?_ ?_ ?_
    · intro ω x hx
      dsimp only [φ₂]
      have hnn : 0 ≤ ∫ u in a..x,
          (if E ω < u ∧ u ≤ T ω then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0) := by
        refine intervalIntegral.integral_nonneg hx.1 fun u hu ↦ ?_
        split_ifs
        · have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1, hu.2.trans hx.2⟩
          exact mul_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb u hu_mem)).le)
            (hhaz_bd u hu_mem).1
        · exact le_rfl
      have hle_b : (∫ u in a..x,
            (if E ω < u ∧ u ≤ T ω then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0)) ≤
          c⁻¹ * Mhaz * (τ - a) := by
        have hnorm : ∀ u ∈ Set.uIoc a x,
            ‖if E ω < u ∧ u ≤ T ω then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0‖ ≤
              c⁻¹ * Mhaz := by
          intro u hu
          rw [Set.uIoc_of_le hx.1] at hu
          have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb u hu_mem)).le),
              abs_of_nonneg (hhaz_bd u hu_mem).1]
            exact mul_le_mul (inv_anti₀ hc (hy_lb u hu_mem)) (hhaz_bd u hu_mem).2
              (hhaz_bd u hu_mem).1 (inv_nonneg.mpr hc.le)
          · rw [abs_zero]; positivity
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
        simp_rw [Real.norm_eq_abs] at hi
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
        exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (by positivity))
      exact (abs_of_nonneg hnn).trans_le hle_b
    · intro ω x₁ hx₁ x₂ hx₂ hle
      dsimp only [φ₂]
      have hsub_eq := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub ω a x₁ ⟨le_rfl, haτ⟩ hx₁ hx₁.1) (hint_sub ω x₁ x₂ hx₁ hx₂ hle)
      have hnn : 0 ≤ ∫ u in x₁..x₂,
          (if E ω < u ∧ u ≤ T ω then (ltrcAtRiskProb E T P u)⁻¹ * haz u else 0) := by
        refine intervalIntegral.integral_nonneg hle fun u hu ↦ ?_
        split_ifs
        · have hu_mem : u ∈ Set.Icc a τ := ⟨hx₁.1.trans hu.1, hu.2.trans hx₂.2⟩
          exact mul_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb u hu_mem)).le)
            (hhaz_bd u hu_mem).1
        · exact le_rfl
      linarith
    · intro x hx
      simp_rw [φ₂, intervalIntegral.integral_of_le hx.1]
      exact (hjoint.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc a x))).measurable
    · intro u v hu hv huv
      have hint_v : Integrable (fun ω ↦ φ₂ ω v) P := by
        refine Integrable.of_bound ?_ (c⁻¹ * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
        · simp_rw [φ₂, intervalIntegral.integral_of_le hv.1]
          exact (hjoint.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Set.Ioc a v))).aestronglyMeasurable
        · dsimp only [φ₂]
          have hnorm : ∀ w ∈ Set.uIoc a v,
              ‖if E ω < w ∧ w ≤ T ω then (ltrcAtRiskProb E T P w)⁻¹ * haz w else 0‖ ≤
                c⁻¹ * Mhaz := by
            intro w hw
            rw [Set.uIoc_of_le hv.1] at hw
            have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hv.2⟩
            rw [Real.norm_eq_abs]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb w hw_mem)).le),
                abs_of_nonneg (hhaz_bd w hw_mem).1]
              exact mul_le_mul (inv_anti₀ hc (hy_lb w hw_mem)) (hhaz_bd w hw_mem).2
                (hhaz_bd w hw_mem).1 (inv_nonneg.mpr hc.le)
            · rw [abs_zero]; positivity
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          simp_rw [Real.norm_eq_abs] at hi
          rw [abs_of_nonneg (sub_nonneg.mpr hv.1)] at hi
          exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 a) (by positivity))
      have hint_u : Integrable (fun ω ↦ φ₂ ω u) P := by
        refine Integrable.of_bound ?_ (c⁻¹ * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
        · simp_rw [φ₂, intervalIntegral.integral_of_le hu.1]
          exact (hjoint.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Set.Ioc a u))).aestronglyMeasurable
        · dsimp only [φ₂]
          have hnorm : ∀ w ∈ Set.uIoc a u,
              ‖if E ω < w ∧ w ≤ T ω then (ltrcAtRiskProb E T P w)⁻¹ * haz w else 0‖ ≤
                c⁻¹ * Mhaz := by
            intro w hw
            rw [Set.uIoc_of_le hu.1] at hw
            have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hu.2⟩
            rw [Real.norm_eq_abs]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb w hw_mem)).le),
                abs_of_nonneg (hhaz_bd w hw_mem).1]
              exact mul_le_mul (inv_anti₀ hc (hy_lb w hw_mem)) (hhaz_bd w hw_mem).2
                (hhaz_bd w hw_mem).1 (inv_nonneg.mpr hc.le)
            · rw [abs_zero]; positivity
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          simp_rw [Real.norm_eq_abs] at hi
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hi
          exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) (by positivity))
      rw [← integral_sub hint_v hint_u]
      have hle_pt : (fun ω ↦ φ₂ ω v - φ₂ ω u) ≤ fun _ ↦ c⁻¹ * Mhaz * (v - u) := by
        intro ω
        dsimp only [φ₂]
        have hsub_eq := intervalIntegral.integral_add_adjacent_intervals
          (hint_sub ω a u ⟨le_rfl, haτ⟩ hu hu.1) (hint_sub ω u v hu hv huv)
        have hnorm : ∀ w ∈ Set.uIoc u v,
            ‖if E ω < w ∧ w ≤ T ω then (ltrcAtRiskProb E T P w)⁻¹ * haz w else 0‖ ≤
              c⁻¹ * Mhaz := by
          intro w hw
          rw [Set.uIoc_of_le huv] at hw
          have hw_mem : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb w hw_mem)).le),
              abs_of_nonneg (hhaz_bd w hw_mem).1]
            exact mul_le_mul (inv_anti₀ hc (hy_lb w hw_mem)) (hhaz_bd w hw_mem).2
              (hhaz_bd w hw_mem).1 (inv_nonneg.mpr hc.le)
          · rw [abs_zero]; positivity
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
        simp_rw [Real.norm_eq_abs] at hi
        rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hi
        linarith [(le_abs_self _).trans hi]
      refine (integral_mono (hint_v.sub hint_u) (integrable_const _) hle_pt).trans ?_
      rw [integral_const, probReal_univ, one_smul]
  refine (h1.sub h2).congr_on fun n z x hx_mem ↦ ?_
  have hy_bd_inv : ∀ u ∈ Set.Icc a τ, |(ltrcAtRiskProb E T P u)⁻¹| ≤ c⁻¹ := fun u hu ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb u hu)).le)]
    exact inv_anti₀ hc (hy_lb u hu)
  have hzero := integral_ltrcCenteredIntegral_eq_zero haτ hE hT hδ hhaz_meas
    (f := fun u ↦ (ltrcAtRiskProb E T P u)⁻¹) hy_meas.inv hhaz_bd hy_bd_inv hA3 hx_mem
  have hint1 : Integrable (fun ω ↦ φ₁ ω x) P :=
    Integrable.of_bound
      (Measurable.ite (hset1 x) (hy_meas.inv.comp hT) measurable_const).aestronglyMeasurable
      c⁻¹ (.of_forall fun ω ↦ by
        dsimp only [φ₁]; rw [Real.norm_eq_abs]
        split_ifs with h
        · exact hy_bd_inv _ ⟨h.2.1.le, h.2.2.1.trans hx_mem.2⟩
        · rw [abs_zero]; exact inv_nonneg.mpr hc.le)
  have hint2 : Integrable (fun ω ↦ φ₂ ω x) P := by
    refine Integrable.of_bound ?_ (c⁻¹ * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
    · simp_rw [φ₂, intervalIntegral.integral_of_le hx_mem.1]
      exact (hjoint.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc a x))).aestronglyMeasurable
    · dsimp only [φ₂]
      have hnorm : ∀ w ∈ Set.uIoc a x,
          ‖if E ω < w ∧ w ≤ T ω then (ltrcAtRiskProb E T P w)⁻¹ * haz w else 0‖ ≤
            c⁻¹ * Mhaz := by
        intro w hw
        rw [Set.uIoc_of_le hx_mem.1] at hw
        have hw_mem : w ∈ Set.Icc a τ := ⟨hw.1.le, hw.2.trans hx_mem.2⟩
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc.trans_le (hy_lb w hw_mem)).le),
            abs_of_nonneg (hhaz_bd w hw_mem).1]
          exact mul_le_mul (inv_anti₀ hc (hy_lb w hw_mem)) (hhaz_bd w hw_mem).2
            (hhaz_bd w hw_mem).1 (inv_nonneg.mpr hc.le)
        · rw [abs_zero]; positivity
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      simp_rw [Real.norm_eq_abs] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr hx_mem.1)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx_mem.2 a) (by positivity))
  simp_rw [ltrcCenteredIntegral_def] at hzero
  rw [integral_sub hint1 hint2] at hzero
  simp only [ltrcSurvivalInfluence_def, ltrcCenteredIntegral_def, φ₁, φ₂,
    Finset.sum_sub_distrib, mul_sub]
  linarith

/-- Main Theorem (`\label{thm:ltrc_window_pl_asymptotics}`(i)--(ii)): under (A1)--(A3) on
`[a, τ]`, the window LTRC product-limit estimator `ltrcWindowProductLimit` converges at uniform rate
$O_{\mathbb{P}}(n^{-7/24})$ to `ltrcWindowSurvival`, and its Duhamel linear representation
remainder `ltrcWindowPLRemainder` has uniform rate
$O_{\mathbb{P}}(n^{-7/12}) = o_{\mathbb{P}}(n^{-1/2})$.
-/
theorem ltrc_window_pl_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcWindowSurvival a haz x)
        (Set.Icc a τ) (7 / 24 : ℝ) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcWindowPLRemainder E T P δ haz a x z)
        (Set.Icc a τ) (7 / 12 : ℝ) := by
  have hy_rate := isUniformRateOn_ltrcEmpAtRisk hE hT haτ hLy hLipE hLipT
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hxi_rate := isUniformRateOn_ltrcSurvivalInfluence_avg haτ hc hE hT hδ hhaz_meas
    hhaz_bd hy_lb hA3
  have hna_rate := isUniformRateOn_ltrc_nelsonAalen haτ hc hE hT hδ hhaz_meas hhaz_bd hy_lb
    hy_rate hxi_rate
  have hbreslow_rate := isUniformRateOn_ltrc_breslow_rem haτ hc hE hT hδ hhaz_bd hy_lb
    hy_rate hA3
  have hbil_rate := isUniformRateOn_ltrc_bilinear_remainder haτ hc hE hT hδ hhaz_meas hhaz_bd
    hy_lb hy_rate hA3
  have h712_eq : (7 / 24 + 7 / 24 : ℝ) = 7 / 12 := by norm_num
  rw [h712_eq] at hbil_rate
  have hpl_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcWindowSurvival a haz x)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    have hexp_na : IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x) -
          ltrcWindowSurvival a haz x)
        (Set.Icc a τ) (7 / 24 : ℝ) := by
      intro δ₀ hδ₀
      obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hna_rate δ₀ hδ₀
      refine ⟨M₁, hM₁, N₁, fun n hn ↦ ?_⟩
      have hsub :
          {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
            |Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
                (fun k ↦ δ (z k)) x) -
              ltrcWindowSurvival a haz x| ≤ M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))} ⊆
          {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
            |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
                (fun k ↦ δ (z k)) x -
              ltrcCumHazard a haz x| ≤ M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))} := by
        intro z hz hok
        refine hz fun x hx ↦ ?_
        have h1 : 0 ≤ ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x := by
          rw [ltrcWindowNelsonAalen_def]
          exact Finset.sum_nonneg fun u _ ↦ ltrcEventCountAt_div_nonneg _ _ _ u
        have h2 : 0 ≤ ltrcCumHazard a haz x := by
          rw [ltrcCumHazard_def]
          exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦
            (hhaz_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
        rw [ltrcWindowSurvival_def]
        exact (exp_neg_sub_le_of_nonneg h1 h2).trans (hok x hx)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hN₁ n hn)
    have hsplit_pl :
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcWindowSurvival a haz x) =
        fun n z x ↦
          (Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
              (fun k ↦ δ (z k)) x) - ltrcWindowSurvival a haz x) -
            (Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
              (fun k ↦ δ (z k)) x) -
              ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k))
                (fun k ↦ δ (z k)) x) := by
      ext n z x; ring
    rw [hsplit_pl]
    exact hexp_na.sub (hbreslow_rate.mono_exponent (by norm_num))
  refine ⟨hpl_rate, ?_⟩
  intro δ₀ hδ₀
  obtain ⟨M_na, hM_na, N_na, hN_na⟩ := hna_rate (δ₀ / 5) (by positivity)
  obtain ⟨M_br, hM_br, N_br, hN_br⟩ := hbreslow_rate (δ₀ / 5) (by positivity)
  obtain ⟨M_y, hM_y, N_y, hN_y⟩ := hy_rate (δ₀ / 5) (by positivity)
  obtain ⟨M_bil, hM_bil, N_bil, hN_bil⟩ := hbil_rate (δ₀ / 5) (by positivity)
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ u ∈ Set.Icc a τ,
          |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2} ≤ δ₀ / 10 :=
    hy_rate.eventually_measureReal_le_of_pos (by norm_num) (half_pos hc) (by positivity)
  have hev_na1 : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
          |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcCumHazard a haz x| ≤ 1} ≤ δ₀ / 10 :=
    hna_rate.eventually_measureReal_le_of_pos (by norm_num) zero_lt_one (by positivity)
  obtain ⟨N_lb, hN_lb⟩ := eventually_atTop.mp hev_lb
  obtain ⟨N_na1, hN_na1⟩ := eventually_atTop.mp hev_na1
  let C_q : ℝ := (2 / c ^ 3) * (1 + Mhaz * (τ - a))
  let M_tot : ℝ := M_br + M_na ^ 2 + M_bil + C_q * M_y ^ 2
  have hM_tot : 0 < M_tot := by positivity
  refine ⟨M_tot, hM_tot,
    max (max (max N_na N_br) (max N_y N_bil)) (max (max N_lb N_na1) 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let E₁ : Set (Fin n → Ω) :=
    {z | ¬ ∀ x ∈ Set.Icc a τ,
      |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
        ltrcCumHazard a haz x| ≤ M_na * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E₂ : Set (Fin n → Ω) :=
    {z | ¬ ∀ x ∈ Set.Icc a τ,
      |Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
          (fun k ↦ δ (z k)) x) -
        ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k))
          (fun k ↦ δ (z k)) x| ≤ M_br * (n : ℝ) ^ (-(1 : ℝ))}
  let E₃ : Set (Fin n → Ω) :=
    {z | ¬ ∀ u ∈ Set.Icc a τ,
      |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ M_y * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E₄ : Set (Fin n → Ω) :=
    {z | ¬ ∀ x ∈ Set.Icc a τ,
      |(n : ℝ)⁻¹ * ∑ k : Fin n,
        ltrcCenteredIntegral E T δ haz
          (fun u ↦ -(ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) /
            (ltrcAtRiskProb E T P u) ^ 2) a x (z k)| ≤
        M_bil * (n : ℝ) ^ (-(7 / 12 : ℝ))}
  let E₅ : Set (Fin n → Ω) :=
    {z | ¬ ∀ u ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2}
  let E₆ : Set (Fin n → Ω) :=
    {z | ¬ ∀ x ∈ Set.Icc a τ,
      |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
        ltrcCumHazard a haz x| ≤ 1}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
        |ltrcWindowPLRemainder E T P δ haz a x z| ≤ M_tot * (n : ℝ) ^ (-(7 / 12 : ℝ))} ⊆
        E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ (E₅ ∪ E₆)))) := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union,
      not_or, not_or, not_or, not_or, not_or] at hnot
    have hok1 : ∀ x ∈ Set.Icc a τ,
        |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcCumHazard a haz x| ≤ M_na * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hb; exact hnot.1 hb
    have hok2 : ∀ x ∈ Set.Icc a τ,
        |Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x) -
          ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x| ≤ M_br * (n : ℝ) ^ (-(1 : ℝ)) := by
      by_contra hb; exact hnot.2.1 hb
    have hok3 : ∀ u ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ M_y * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hb; exact hnot.2.2.1 hb
    have hok4 : ∀ x ∈ Set.Icc a τ,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
          ltrcCenteredIntegral E T δ haz
            (fun u ↦ -(ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) /
              (ltrcAtRiskProb E T P u) ^ 2) a x (z k)| ≤
          M_bil * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      by_contra hb; exact hnot.2.2.2.1 hb
    have hok5 : ∀ u ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2 := by
      by_contra hb; exact hnot.2.2.2.2.1 hb
    have hok6 : ∀ x ∈ Set.Icc a τ,
        |ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcCumHazard a haz x| ≤ 1 := by
      by_contra hb; exact hnot.2.2.2.2.2 hb
    have hyhat_lb : ∀ u ∈ Set.Icc a τ, c / 2 ≤ ltrcEmpAtRisk E T z u := fun u hu ↦ by
      linarith [(abs_le.mp (hok5 u hu)).1, hy_lb u hu]
    refine hz fun x hx ↦ ?_
    let E' : Fin n → ℝ := fun k ↦ E (z k)
    let T' : Fin n → ℝ := fun k ↦ T (z k)
    let δ' : Fin n → Bool := fun k ↦ δ (z k)
    have hna_sub := ltrcWindowNelsonAalen_sub_eq (δ := δ) haτ hc hE hT hhaz_meas hhaz_bd hy_lb hn1
      hyhat_lb hx
    have hS_nonneg : 0 ≤ ltrcWindowSurvival a haz x := Real.exp_pos _ |>.le
    have hS_le1 : ltrcWindowSurvival a haz x ≤ 1 := by
      rw [ltrcWindowSurvival_def, Real.exp_le_one_iff, neg_nonpos, ltrcCumHazard_def]
      exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦
        (hhaz_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
    have hcum_nonneg : 0 ≤ ltrcCumHazard a haz x := by
      rw [ltrcCumHazard_def]
      exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦
        (hhaz_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
    let g_diff : ℝ → ℝ := fun u ↦ (ltrcEmpAtRisk E T z u)⁻¹ - (ltrcAtRiskProb E T P u)⁻¹
    let g_lin : ℝ → ℝ := fun u ↦
      -(ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) / (ltrcAtRiskProb E T P u) ^ 2
    let g_quad : ℝ → ℝ := fun u ↦
      (ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) ^ 2 /
        (ltrcEmpAtRisk E T z u * (ltrcAtRiskProb E T P u) ^ 2)
    have hg_eq : ∀ u ∈ Set.Icc a τ, g_diff u = g_lin u + g_quad u := fun u hu ↦ by
      have hyu : ltrcAtRiskProb E T P u ≠ 0 := (hc.trans_le (hy_lb u hu)).ne'
      have hyhatu : ltrcEmpAtRisk E T z u ≠ 0 := ((half_pos hc).trans_le (hyhat_lb u hu)).ne'
      dsimp only [g_diff, g_lin, g_quad]
      field_simp [hyu, hyhatu]
      ring
    have hm_emp : Measurable (ltrcEmpAtRisk E T z) := measurable_ltrcEmpAtRisk_time E T z
    have hg_lin_m : Measurable g_lin := (hm_emp.sub hy_meas).neg.div (hy_meas.pow_const 2)
    have hg_quad_m : Measurable g_quad :=
      ((hm_emp.sub hy_meas).pow_const 2).div (hm_emp.mul (hy_meas.pow_const 2))
    have hg_lin_bd : ∀ u ∈ Set.Icc a τ,
        |g_lin u| ≤ (M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := fun u hu ↦ by
      have hyu : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
      have hden : c ^ 2 ≤ (ltrcAtRiskProb E T P u) ^ 2 :=
        pow_le_pow_left₀ hc.le (hy_lb u hu) 2
      dsimp only [g_lin]
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hyu)]
      calc |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| / (ltrcAtRiskProb E T P u) ^ 2
          ≤ (M_y * (n : ℝ) ^ (-(7 / 24 : ℝ))) / c ^ 2 :=
            div_le_div₀ (by positivity) (hok3 u hu) (sq_pos_of_pos hc) hden
        _ = (M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by ring
    have hg_quad_bd : ∀ u ∈ Set.Icc a τ,
        |g_quad u| ≤ (2 / c ^ 3) * (M_y ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ))) := fun u hu ↦ by
      have hyu : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
      have hyhatu : 0 < ltrcEmpAtRisk E T z u := (half_pos hc).trans_le (hyhat_lb u hu)
      have hden_pos : 0 < ltrcEmpAtRisk E T z u * (ltrcAtRiskProb E T P u) ^ 2 :=
        mul_pos hyhatu (sq_pos_of_pos hyu)
      have hden_ge : c ^ 3 / 2 ≤ ltrcEmpAtRisk E T z u * (ltrcAtRiskProb E T P u) ^ 2 := by
        have hsq_ge : c ^ 2 ≤ (ltrcAtRiskProb E T P u) ^ 2 :=
          pow_le_pow_left₀ hc.le (hy_lb u hu) 2
        calc c ^ 3 / 2 = (c / 2) * c ^ 2 := by ring
          _ ≤ ltrcEmpAtRisk E T z u * (ltrcAtRiskProb E T P u) ^ 2 :=
            mul_le_mul (hyhat_lb u hu) hsq_ge (sq_nonneg c) (by positivity)
      have hnum_sq : (ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) ^ 2 ≤
          M_y ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
        rw [← sq_abs]
        have hp := pow_le_pow_left₀ (abs_nonneg _) (hok3 u hu) 2
        rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ (-(7 / 24 : ℝ))), ← Real.rpow_mul hn_pos.le] at hp
        simpa only [show (-(7 / 24 : ℝ)) * 2 = -(7 / 12 : ℝ) by norm_num] using hp
      dsimp only [g_quad]
      rw [abs_div, abs_sq, abs_of_pos hden_pos]
      calc (ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) ^ 2 /
            (ltrcEmpAtRisk E T z u * (ltrcAtRiskProb E T P u) ^ 2)
          ≤ (M_y ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ))) / (c ^ 3 / 2) :=
            div_le_div₀ (by positivity) hnum_sq (by positivity) hden_ge
        _ = (2 / c ^ 3) * (M_y ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ))) := by ring
    have hsplit_I : ∀ k : Fin n,
        ltrcCenteredIntegral E T δ haz g_diff a x (z k) =
          ltrcCenteredIntegral E T δ haz g_lin a x (z k) +
            ltrcCenteredIntegral E T δ haz g_quad a x (z k) := fun k ↦ by
      simp_rw [ltrcCenteredIntegral_def]
      have hi1 := intervalIntegrable_ltrc_indicator E T haz g_lin (by positivity) hMhaz hhaz_meas
        hg_lin_m hhaz_bd hg_lin_bd le_rfl hx.1 hx.2 (z k)
      have hi2 := intervalIntegrable_ltrc_indicator E T haz g_quad (by positivity) hMhaz hhaz_meas
        hg_quad_m hhaz_bd hg_quad_bd le_rfl hx.1 hx.2 (z k)
      have hint_eq :
          ∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then g_diff u * haz u else 0) =
          (∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then g_lin u * haz u else 0)) +
            (∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then g_quad u * haz u else 0)) := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
        rw [Set.uIoc_of_le hx.1] at hu
        have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
        split_ifs
        · rw [hg_eq u hu_mem]; ring
        · ring
      rw [hint_eq]
      split_ifs with hk
      · rw [hg_eq (T (z k)) ⟨hk.2.1.le, hk.2.2.1.trans hx.2⟩]; ring
      · ring
    have hquad_pt := (measurable_and_abs_ltrcCenteredIntegral_le haτ hE hT hδ hhaz_meas
      hg_quad_m hhaz_bd hg_quad_bd hx).2
    have hquad_avg :
        |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k)| ≤
          (C_q * M_y ^ 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hsum_le : |∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k)| ≤
          (n : ℝ) * ((2 / c ^ 3) * (M_y ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ))) *
            (1 + Mhaz * (τ - a))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun k _ ↦ hquad_pt (z k)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      dsimp only [C_q]; ring
    have htaylor := exp_neg_quadratic_taylor hcum_nonneg (hok6 x hx)
    have hna_sq :
        (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x) ^ 2 ≤
          M_na ^ 2 * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      rw [← sq_abs]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hok1 x hx) 2
      rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ (-(7 / 24 : ℝ))), ← Real.rpow_mul hn_pos.le] at hp
      simpa only [show (-(7 / 24 : ℝ)) * 2 = -(7 / 12 : ℝ) by norm_num] using hp
    have hbr_le :
        |Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x| ≤
          M_br * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      have hp : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 12 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      exact (hok2 x hx).trans (mul_le_mul_of_nonneg_left hp hM_br.le)
    have hrem_decomp :
        ltrcWindowPLRemainder E T P δ haz a x z =
          -(Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x) +
          (Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
            Real.exp (-ltrcCumHazard a haz x) *
              (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x)) -
          ltrcWindowSurvival a haz x *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)) -
          ltrcWindowSurvival a haz x *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k)) := by
      have hsum_split :
          (∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_diff a x (z k)) =
            (∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)) +
              ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k) :=
        (Finset.sum_congr rfl fun k _ ↦ hsplit_I k).trans (Finset.sum_add_distrib)
      rw [ltrcWindowPLRemainder_def, ← ltrcWindowSurvival_def, hna_sub, hsum_split]
      ring
    rw [hrem_decomp]
    have hlin_scaled :
        |ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k))| ≤
          M_bil * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hS_nonneg]
      calc ltrcWindowSurvival a haz x *
            |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)|
          ≤ 1 * (M_bil * (n : ℝ) ^ (-(7 / 12 : ℝ))) :=
            mul_le_mul hS_le1 (hok4 x hx) (abs_nonneg _) zero_le_one
        _ = M_bil * (n : ℝ) ^ (-(7 / 12 : ℝ)) := one_mul _
    have hquad_scaled :
        |ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k))| ≤
          (C_q * M_y ^ 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hS_nonneg]
      calc ltrcWindowSurvival a haz x *
            |(n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k)|
          ≤ 1 * ((C_q * M_y ^ 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) :=
            mul_le_mul hS_le1 hquad_avg (abs_nonneg _) zero_le_one
        _ = (C_q * M_y ^ 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := one_mul _
    have htri :
        |-(Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x) +
            (Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
              Real.exp (-ltrcCumHazard a haz x) *
                (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x)) -
            ltrcWindowSurvival a haz x *
              ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)) -
            ltrcWindowSurvival a haz x *
              ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k))| ≤
          |Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x| +
          |Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
            Real.exp (-ltrcCumHazard a haz x) *
              (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x)| +
          |ltrcWindowSurvival a haz x *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k))| +
          |ltrcWindowSurvival a haz x *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k))| := by
      have ha1 := abs_sub
        (-(Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x) +
          (Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
            Real.exp (-ltrcCumHazard a haz x) *
              (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x)) -
          ltrcWindowSurvival a haz x *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)))
        (ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_quad a x (z k)))
      have ha2 := abs_sub
        (-(Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x) +
          (Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
            Real.exp (-ltrcCumHazard a haz x) *
              (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x)))
        (ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcCenteredIntegral E T δ haz g_lin a x (z k)))
      have ha3 := abs_add_le
        (-(Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x))
        (Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - Real.exp (-ltrcCumHazard a haz x) +
          Real.exp (-ltrcCumHazard a haz x) *
            (ltrcWindowNelsonAalen a E' T' δ' x - ltrcCumHazard a haz x))
      rw [abs_neg] at ha3
      linarith
    have hsum_all :=
      add_le_add (add_le_add (add_le_add hbr_le (htaylor.trans hna_sq)) hlin_scaled) hquad_scaled
    refine htri.trans (hsum_all.trans_eq ?_)
    dsimp only [M_tot]; ring
  let Pn := Measure.pi fun _ : Fin n ↦ P
  have hu1 := measureReal_union_le (μ := Pn) E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ (E₅ ∪ E₆))))
  have hu2 := measureReal_union_le (μ := Pn) E₂ (E₃ ∪ (E₄ ∪ (E₅ ∪ E₆)))
  have hu3 := measureReal_union_le (μ := Pn) E₃ (E₄ ∪ (E₅ ∪ E₆))
  have hu4 := measureReal_union_le (μ := Pn) E₄ (E₅ ∪ E₆)
  have hu5 := measureReal_union_le (μ := Pn) E₅ E₆
  have h1 := hN_na n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hn)
  have h2 := hN_br n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hn)
  have h3 := hN_y n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hn)
  have h4 := hN_bil n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hn)
  have h5 := hN_lb n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hn)
  have h6 := hN_na1 n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hn)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  linarith

/-- Uniform consistency in probability of `ltrcWindowProductLimit` on `[a, τ]`. -/
theorem tendsto_uniform_ltrcWindowProductLimit {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
          |ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcWindowSurvival a haz x| ≤ ε})
      atTop (𝓝 0) :=
  (ltrc_window_pl_asymptotics haτ hc hLy hE hT hδ hhaz_meas hhaz_bd hy_lb
    hLipE hLipT hA3).1.tendsto_uniform_in_prob (by norm_num) hε

/-- Uniform $o_{\mathbb{P}}(n^{-1/2})$ convergence of the Duhamel remainder `ltrcWindowPLRemainder`
on `[a, τ]`. -/
theorem tendsto_uniform_sqrt_mul_ltrcWindowPLRemainder {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
          √(n : ℝ) * |ltrcWindowPLRemainder E T P δ haz a x z| ≤ ε})
      atTop (𝓝 0) :=
  (ltrc_window_pl_asymptotics haτ hc hLy hE hT hδ hhaz_meas hhaz_bd hy_lb
    hLipE hLipT hA3).2.tendsto_sqrt_mul_uniform_in_prob (by norm_num) hε

/-- Global LTRC product-limit Duhamel remainder on `[a, τ]`. -/
noncomputable def ltrcGlobalPLRemainder {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) : ℝ :=
  (ltrcProductLimit (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
      ltrcWindowSurvival a haz x) +
    ltrcWindowSurvival a haz x *
      ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k))

/-- Definitional expansion of `ProbabilityTheory.ltrcGlobalPLRemainder`. -/
theorem ltrcGlobalPLRemainder_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) :
    ltrcGlobalPLRemainder E T P δ haz a x z =
      (ltrcProductLimit (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcWindowSurvival a haz x) +
        ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)) := rfl

@[simp]
theorem ltrcGlobalPLRemainder_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ) (z : Fin n → Ω) :
    ltrcGlobalPLRemainder E T P δ haz a x z =
      (ltrcProductLimit (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
          ltrcWindowSurvival a haz x) +
        ltrcWindowSurvival a haz x *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, ltrcSurvivalInfluence E T P δ haz a x (z k)) := rfl

/-- Global LTRC product-limit asymptotics (`\label{thm:ltrc_window_pl_asymptotics}`(iii)):
when early observed events `E < T ≤ a` have `P`-measure `0`, the unrestricted product-limit
estimator `ltrcProductLimit` agrees almost surely with `ltrcWindowProductLimit` on `[a, τ]`,
inheriting both uniform $O_{\mathbb{P}}(n^{-7/24})$ convergence and the uniform
$O_{\mathbb{P}}(n^{-7/12})$ Duhamel linear representation. -/
theorem ltrc_global_pl_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    (hEarly : P.real {ω | E ω < T ω ∧ T ω ≤ a ∧ δ ω = true} = 0) :
    IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcProductLimit (fun k ↦ E (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcWindowSurvival a haz x)
        (Set.Icc a τ) (7 / 24 : ℝ) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcGlobalPLRemainder E T P δ haz a x z)
        (Set.Icc a τ) (7 / 12 : ℝ) := by
  obtain ⟨hwin_pl, hwin_rem⟩ :=
    ltrc_window_pl_asymptotics haτ hc hLy hE hT hδ hhaz_meas hhaz_bd hy_lb hLipE hLipT hA3
  let E_early : Ω → Prop := fun ω ↦ E ω < T ω ∧ T ω ≤ a ∧ δ ω = true
  have hE_meas : MeasurableSet {ω | E_early ω} :=
    (measurableSet_lt hE hT).inter
      ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true)))
  have hP_early : P {ω | E_early ω} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P {ω | E_early ω})).mp hEarly
  have hpi_null : ∀ n : ℕ,
      (Measure.pi fun _ : Fin n ↦ P) {z : Fin n → Ω | ∃ k : Fin n, E_early (z k)} = 0 :=
    fun n ↦ by
      have hunion : {z : Fin n → Ω | ∃ k : Fin n, E_early (z k)} =
          ⋃ k : Fin n, (fun z : Fin n → Ω ↦ z k) ⁻¹' {ω | E_early ω} := by
        ext z; simp
      rw [hunion]
      refine measure_iUnion_null fun k ↦ ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) k).measure_preimage hE_meas.nullMeasurableSet,
        hP_early]
  have htransfer : ∀ {F G : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {α : ℝ},
      (∀ n z, (∀ k : Fin n, ¬ E_early (z k)) → ∀ x, F n z x = G n z x) →
      IsUniformRateOn P F (Set.Icc a τ) α →
      IsUniformRateOn P G (Set.Icc a τ) α := by
    intro F G α hFG hF δ₀ hδ₀
    obtain ⟨M, hM, N, hN⟩ := hF δ₀ hδ₀
    refine ⟨M, hM, N, fun n hn ↦ ?_⟩
    have hsub :
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |G n z x| ≤ M * (n : ℝ) ^ (-α)} ⊆
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |F n z x| ≤ M * (n : ℝ) ^ (-α)} ∪
          {z : Fin n → Ω | ∃ k : Fin n, E_early (z k)} := by
      intro z hz
      by_cases hex : ∃ k : Fin n, E_early (z k)
      · exact Or.inr hex
      · push Not at hex
        refine Or.inl fun hok ↦ hz fun x hx ↦ ?_
        rw [← hFG n z hex x]
        exact hok x hx
    have hu := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P)
      {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |F n z x| ≤ M * (n : ℝ) ^ (-α)}
      {z : Fin n → Ω | ∃ k : Fin n, E_early (z k)}
    have hnull_real :
        (Measure.pi fun _ : Fin n ↦ P).real {z : Fin n → Ω | ∃ k : Fin n, E_early (z k)} = 0 := by
      rw [measureReal_def, hpi_null n, ENNReal.toReal_zero]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    linarith [hN n hn]
  refine ⟨htransfer (fun n z hno x ↦ ?_) hwin_pl, htransfer (fun n z hno x ↦ ?_) hwin_rem⟩
  · have hgt : ∀ k : Fin n, E (z k) < T (z k) → δ (z k) = true → a < T (z k) :=
      fun k hET hδt ↦ not_le.mp fun hTa ↦ hno k ⟨hET, hTa, hδt⟩
    rw [ltrcWindowProductLimit_eq_ltrcProductLimit_of_forall_gt hgt x]
  · have hgt : ∀ k : Fin n, E (z k) < T (z k) → δ (z k) = true → a < T (z k) :=
      fun k hET hδt ↦ not_le.mp fun hTa ↦ hno k ⟨hET, hTa, hδt⟩
    rw [ltrcWindowPLRemainder_def, ltrcGlobalPLRemainder_def,
      ltrcWindowProductLimit_eq_ltrcProductLimit_of_forall_gt hgt x]

/-- Right-censoring survival specialization (`\label{thm:ltrc_window_pl_asymptotics}`(iii)):
applying `ltrc_global_pl_asymptotics` to `(L, T, !δ)` yields uniform $O_{\mathbb{P}}(n^{-7/24})$
consistency and $O_{\mathbb{P}}(n^{-7/12})$ Duhamel linear representation for
`ltrcCensoringProductLimit`. -/
theorem ltrc_censoring_pl_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    {L T : Ω → ℝ} {δ : Ω → Bool} {hazC : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable hazC)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ hazC u ∧ hazC u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb L T P u)
    (hLipL : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | L ω < v} - P.real {ω | L ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | L ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ (!δ ω) = true} =
        ∫ u in s..t, ltrcAtRiskProb L T P u * hazC u)
    (hEarly : P.real {ω | L ω < T ω ∧ T ω ≤ a ∧ (!δ ω) = true} = 0) :
    IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x -
            ltrcWindowSurvival a hazC x)
        (Set.Icc a τ) (7 / 24 : ℝ) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcGlobalPLRemainder L T P (fun ω ↦ !δ ω) hazC a x z)
        (Set.Icc a τ) (7 / 12 : ℝ) := by
  have hnot : Measurable (fun ω ↦ !δ ω) :=
    (measurable_of_countable (f := fun b : Bool ↦ !b)).comp hδ
  simpa only [ltrcCensoringProductLimit_def] using
    ltrc_global_pl_asymptotics haτ hc hLy hL hT hnot
      hhaz_meas hhaz_bd hy_lb hLipL hLipT hA3 hEarly

/-- Reverse-time Lynden–Bell truncation specialization
(`\label{thm:ltrc_window_pl_asymptotics}`(iii)): applying `ltrc_global_pl_asymptotics` to
`(-T, -L, true)` on `[-τ, -a]` yields uniform $O_{\mathbb{P}}(n^{-7/24})$ consistency and
$O_{\mathbb{P}}(n^{-7/12})$ Duhamel linear representation for `lyndenBellLeftLim` on `[a, τ]`. -/
theorem ltrc_lyndenBell_asymptotics {Ω : Type*} [MeasurableSpace Ω]
    {L T : Ω → ℝ} {hazRev : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz Ly : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hLy : 0 ≤ Ly)
    (hL : Measurable L) (hT : Measurable T)
    (hhaz_meas : Measurable hazRev)
    (hhaz_bd : ∀ u ∈ Set.Icc (-τ) (-a), 0 ≤ hazRev u ∧ hazRev u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc (-τ) (-a), c ≤ ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)
    (hLipT : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -T ω < v} - P.real {ω | -T ω < u} ≤ Ly * (v - u))
    (hLipL : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -L ω < v} - P.real {ω | -L ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, -τ ≤ s → s ≤ t → t ≤ -a →
      P.real {ω | -T ω < -L ω ∧ s < -L ω ∧ -L ω ≤ t ∧ (true : Bool) = true} =
        ∫ u in s..t, ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u * hazRev u)
    (hEarly : P.real {ω | -T ω < -L ω ∧ -L ω ≤ -τ ∧ (true : Bool) = true} = 0) :
    IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x -
            ltrcWindowSurvival (-τ) hazRev (-x))
        (Set.Icc a τ) (7 / 24 : ℝ) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
          ltrcGlobalPLRemainder (fun ω ↦ -T ω) (fun ω ↦ -L ω) P (fun _ ↦ true) hazRev (-τ) (-x) z)
        (Set.Icc a τ) (7 / 12 : ℝ) := by
  obtain ⟨hpl_rev, hrem_rev⟩ :=
    ltrc_global_pl_asymptotics (neg_le_neg haτ) hc hLy hT.neg hL.neg measurable_const
      hhaz_meas hhaz_bd hy_lb hLipT hLipL hA3 hEarly
  have hreflect : ∀ {F : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {α : ℝ},
      IsUniformRateOn P F (Set.Icc (-τ) (-a)) α →
      IsUniformRateOn P (fun n z x ↦ F n z (-x)) (Set.Icc a τ) α := by
    intro F α hF δ₀ hδ₀
    obtain ⟨M, hM, N, hN⟩ := hF δ₀ hδ₀
    refine ⟨M, hM, N, fun n hn ↦ ?_⟩
    have hsub :
        {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ, |F n z (-x)| ≤ M * (n : ℝ) ^ (-α)} ⊆
        {z : Fin n → Ω | ¬ ∀ u ∈ Set.Icc (-τ) (-a), |F n z u| ≤ M * (n : ℝ) ^ (-α)} := by
      intro z hz hok
      refine hz fun x hx ↦ hok (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hN n hn)
  exact ⟨hreflect hpl_rev, hreflect hrem_rev⟩

end WindowAndGlobalPL

end ProbabilityTheory
