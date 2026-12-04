module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import PaperLib.Analysis.SpecialFunctions.FractionalAdjoint
import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Fractional Integral Duality and Caputo Integration by Parts

Develops right-sided fractional regularity, $L^2$-duality between left- and right-sided
Riemann–Liouville fractional integrals, interior differentiability of order-$(1 - \alpha)$
fractional integrals, and Caputo fractional integration by parts on real inner product spaces:

- right-sided Riemann–Liouville integrability
  (`MeasureTheory.ContinuousOn.riemannLiouvilleIntegrableRight`) and continuity on compact
  intervals (`MeasureTheory.continuousOn_caputoDerivOrder`,
  `MeasureTheory.continuousOn_caputoDeriv`,
  `MeasureTheory.continuousOn_caputoDerivRightOrder`,
  `MeasureTheory.continuousOn_caputoDeriv_of_contDiffOn`,
  `MeasureTheory.continuousOn_caputoDerivRightOrder_one_of_contDiffOn`);
- Fubini duality (`MeasureTheory.integral_inner_riemannLiouvilleIntegral_eq`,
  `MeasureTheory.integral_mul_riemannLiouvilleIntegral_eq`) equating
  $\int_a^b \langle g(t), (I_{a^+}^\alpha f)(t) \rangle\,\mathrm{d}t$ with
  $\int_a^b \langle (I_{b^-}^\alpha g)(s), f(s) \rangle\,\mathrm{d}s$;
- interior differentiability (`MeasureTheory.hasDerivAt_riemannLiouvilleIntegral_one_sub`,
  `MeasureTheory.hasDerivAt_riemannLiouvilleIntegralRight_one_sub`,
  `MeasureTheory.hasDerivAt_riemannLiouvilleIntegralRight_one_sub_eq_neg_deriv`) with explicit
  boundary-defect terms;
- Caputo fractional integration by parts on $[a, b]$ for $\alpha < 1$
  (`MeasureTheory.integral_inner_caputoDeriv_eq_sub`,
  `MeasureTheory.integral_inner_caputoDeriv_eq_of_boundary`,
  `MeasureTheory.integral_mul_caputoDeriv_eq_of_boundary`).

## Main declarations

- `MeasureTheory.ContinuousOn.riemannLiouvilleIntegrableRight`,
  `MeasureTheory.continuousOn_caputoDerivRightOrder`
- `MeasureTheory.integral_inner_riemannLiouvilleIntegral_eq`,
  `MeasureTheory.integral_mul_riemannLiouvilleIntegral_eq`
- `MeasureTheory.hasDerivAt_riemannLiouvilleIntegral_one_sub`,
  `MeasureTheory.hasDerivAt_riemannLiouvilleIntegralRight_one_sub`
- `MeasureTheory.integral_inner_caputoDeriv_eq_sub`,
  `MeasureTheory.integral_inner_caputoDeriv_eq_of_boundary`,
  `MeasureTheory.integral_mul_caputoDeriv_eq_of_boundary`
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### Right-Sided Integrability and Continuity on Compact Intervals -/

section RightContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\alpha > 0$, every function $f : \mathbb{R} \to E$ continuous on $[x, b]$ is right-sided
Riemann–Liouville integrable at $(\alpha, b, x)$. -/
theorem ContinuousOn.riemannLiouvilleIntegrableRight {α b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn f (Icc x b)) :
    RiemannLiouvilleIntegrableRight α b f x := by
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α x b f x, add_sub_cancel_left]
  refine ContinuousOn.riemannLiouvilleIntegrable hα ?_
  refine hf.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ ?_
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- For $\nu < n$, $a \le b$, and $f^{(n)}$ continuous on $[a, b]$, the higher-order left-sided
Caputo derivative $x \mapsto ({}^C D_{a^+}^{n, \nu} f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_caputoDerivOrder {n : ℕ} {ν a b : ℝ} {f : ℝ → E}
    (hν : ν < (n : ℝ)) (hab : a ≤ b) (hf : ContinuousOn (iteratedDeriv n f) (Icc a b)) :
    ContinuousOn (caputoDerivOrder n ν a f) (Icc a b) := by
  have heq : caputoDerivOrder n ν a f =
      riemannLiouvilleIntegral ((n : ℝ) - ν) a (iteratedDeriv n f) :=
    funext (caputoDerivOrder_def n ν a f)
  rw [heq]
  exact continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hν) hab hf

/-- For $\nu < 1$, $a \le b$, and $f'$ continuous on $[a, b]$, the order-$1$ left-sided Caputo
derivative $x \mapsto ({}^C D_{a^+}^\nu f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_caputoDeriv {ν a b : ℝ} {f : ℝ → E}
    (hν : ν < 1) (hab : a ≤ b) (hf : ContinuousOn (deriv f) (Icc a b)) :
    ContinuousOn (caputoDeriv ν a f) (Icc a b) := by
  have heq : caputoDeriv ν a f = caputoDerivOrder 1 ν a f :=
    funext fun x ↦ (caputoDerivOrder_one ν a f x).symm
  rw [heq]
  exact continuousOn_caputoDerivOrder (n := 1) (by simpa using hν) hab
    (by simpa only [iteratedDeriv_one] using hf)

/-- For $\nu < n$, $a \le b$, and $f^{(n)}$ continuous on $[a, b]$, the higher-order right-sided
Caputo derivative $x \mapsto ({}^C D_{b^-}^{n, \nu} f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_caputoDerivRightOrder {n : ℕ} {ν a b : ℝ} {f : ℝ → E}
    (hν : ν < (n : ℝ)) (hab : a ≤ b) (hf : ContinuousOn (iteratedDeriv n f) (Icc a b)) :
    ContinuousOn (caputoDerivRightOrder n ν b f) (Icc a b) := by
  have heq : caputoDerivRightOrder n ν b f =
      fun x ↦ (-1 : ℝ) ^ n • riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (iteratedDeriv n f) x :=
    funext (caputoDerivRightOrder_def n ν b f)
  rw [heq]
  exact (continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hν) hab hf).const_smul _

/-- For $\alpha < 1$, $a < b$, and $f \in C^1([a, b])$, the order-$1$ left-sided Caputo
derivative $x \mapsto ({}^C D_{a^+}^\alpha f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_caputoDeriv_of_contDiffOn {α a b : ℝ} {f : ℝ → E}
    (hα : α < 1) (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (caputoDeriv α a f) (Icc a b) := by
  have hg_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf).2
  refine (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα) hab.le hg_cont).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [riemannLiouvilleIntegral_same, caputoDeriv_def]
  · rw [caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    exact (derivWithin_of_mem_nhds (f := f) (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).symm

/-- For $\alpha < 1$, $a < b$, and $p \in C^1([a, b])$, the order-$1$ right-sided Caputo
derivative $x \mapsto ({}^C D_{b^-}^{1, \alpha} p)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_caputoDerivRightOrder_one_of_contDiffOn {α a b : ℝ} {p : ℝ → E}
    (hα : α < 1) (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) :
    ContinuousOn (caputoDerivRightOrder 1 α b p) (Icc a b) := by
  have hg_cont : ContinuousOn (derivWithin p (Icc a b)) (Icc a b) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hp).2
  refine ((continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hα) hab.le hg_cont).const_smul
    (-1 : ℝ)).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · simp [caputoDerivRightOrder_same, riemannLiouvilleIntegralRight_same]
  · rw [caputoDerivRightOrder_def, pow_one, Nat.cast_one]
    refine congrArg ((-1 : ℝ) • ·) (riemannLiouvilleIntegralRight_congr fun t ht ↦ ?_)
    rw [iteratedDeriv_one (f := p)]
    exact (derivWithin_of_mem_nhds (f := p) (Icc_mem_nhds (hx.1.trans_lt ht.1) ht.2)).symm

end RightContinuity

/-! ### Fubini Duality for Left- and Right-Sided Riemann–Liouville Integrals -/

section FubiniDuality

private lemma exists_continuous_eqOn_Icc_bound {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ f (clamp t) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma integrableOn_sub_rpow_Ioo_left {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo_left {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]

/-- **Fractional Fubini duality** on a real Hilbert space $H$: for $\alpha > 0$, $a \le b$, and
continuous $f, g : [a, b] \to H$,
$\int_a^b \langle g(t), (I_{a^+}^\alpha f)(t) \rangle\,\mathrm{d}t =
\int_a^b \langle (I_{b^-}^\alpha g)(s), f(s) \rangle\,\mathrm{d}s$. -/
theorem integral_inner_riemannLiouvilleIntegral_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) {f g : ℝ → H}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, inner ℝ (g t) (riemannLiouvilleIntegral α a f t)) =
      ∫ s in a..b, inner ℝ (riemannLiouvilleIntegralRight α b g s) (f s) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨fext, hfext_cont, hfext_eq, Mf, -, hfext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hab hf
    obtain ⟨gext, hgext_cont, hgext_eq, Mg, hMg_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hab hg
    let μ : Measure ℝ := volume.restrict (Ioo a b)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
      ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * inner ℝ (gext p.1) (fext p.2)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1) / Real.Gamma α :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      have hm2 : Continuous fun p : ℝ × ℝ ↦ inner ℝ (gext p.1) (fext p.2) :=
        (hgext_cont.comp continuous_fst).inner (hfext_cont.comp continuous_snd)
      exact (hm1.aestronglyMeasurable).mul hm2.aestronglyMeasurable
    have hK_slice_t : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, K (t, s) = (Ioo a t).indicator
        (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) s := by
      intro t ht s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo a t := ⟨hs.1, hst⟩
        simp [K, S, hst, indicator_of_mem hmem, hgext_eq (Ioo_subset_Icc_self ht),
          hfext_eq (Ioo_subset_Icc_self hs)]
      · simp [K, S, hst]
    have hK_slice_s : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, K (t, s) = (Ioo s b).indicator
        (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) t := by
      intro s hs t ht
      by_cases hst : s < t
      · have hmem : t ∈ Ioo s b := ⟨hst, ht.2⟩
        simp [K, S, hst, indicator_of_mem hmem, hgext_eq (Ioo_subset_Icc_self ht),
          hfext_eq (Ioo_subset_Icc_self hs)]
      · simp [K, S, hst]
    have hK_int : IntegrableOn K (Ioo a b ×ˢ Ioo a b) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      have hslice_int : ∀ t ∈ Ioo a b, Integrable (fun s ↦ K (t, s)) μ := fun t ht ↦ by
        have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
        have hint_f : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s)
            (Ioo a t) :=
          ContinuousOn.riemannLiouvilleIntegrable hα (hf.mono (Icc_subset_Icc_right ht.2.le))
        have hint : Integrable
            ((Ioo a t).indicator fun s ↦
              ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          have heq : (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) =
              fun s ↦ (innerSL ℝ (g t)) (((t - s) ^ (α - 1) / Real.Gamma α) • f s) := by
            ext s; simp [innerSL_apply_apply]
          rw [heq]
          exact (innerSL ℝ (g t)).integrable_comp hint_f
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_t t ht s hs).symm)
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hslice_int t ht
      · have hconst_int :
            Integrable (fun _ : ℝ ↦ (Mg * Mf) * (b - a) ^ α / Real.Gamma (α + 1)) μ :=
          integrableOn_const (by simp [Real.volume_Ioo])
        refine hconst_int.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
        have hnn : 0 ≤ ∫ s, ‖K (t, s)‖ ∂μ := integral_nonneg fun s ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        let D : ℝ → ℝ := (Ioo a t).indicator
          (fun s ↦ ((Mg * Mf) / Real.Gamma α) * (t - s) ^ (α - 1))
        have hD_int : Integrable D μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact (integrableOn_sub_rpow_Ioo_left hα ht.1.le).const_mul _
        have hle_pt : ∀ᵐ s ∂μ, ‖K (t, s)‖ ≤ D s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [hK_slice_t t ht s hs]
          by_cases hst : s ∈ Ioo a t
          · have hts : 0 < t - s := sub_pos.mpr hst.2
            have hgf : ‖inner ℝ (g t) (f s)‖ ≤ Mg * Mf := by
              calc ‖inner ℝ (g t) (f s)‖ ≤ ‖g t‖ * ‖f s‖ := norm_inner_le_norm (g t) (f s)
                _ ≤ Mg * Mf := by
                  refine mul_le_mul ?_ ?_ (norm_nonneg _) hMg_nn
                  · rw [← hgext_eq (Ioo_subset_Icc_self ht)]; exact hgext_le t
                  · rw [← hfext_eq (Ioo_subset_Icc_self hs)]; exact hfext_le s
            simp only [D, indicator_of_mem hst, norm_mul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
            calc (t - s) ^ (α - 1) / Real.Gamma α * ‖inner ℝ (g t) (f s)‖
                ≤ (t - s) ^ (α - 1) / Real.Gamma α * (Mg * Mf) :=
                  mul_le_mul_of_nonneg_left hgf (by positivity)
              _ = Mg * Mf / Real.Gamma α * (t - s) ^ (α - 1) := by ring
          · simp [D, indicator_of_notMem hst]
        have hMf_nn : 0 ≤ Mf := (norm_nonneg (f t)).trans (by
          rw [← hfext_eq (Ioo_subset_Icc_self ht)]; exact hfext_le t)
        calc ∫ s, ‖K (t, s)‖ ∂μ ≤ ∫ s, D s ∂μ :=
              integral_mono_ae (hslice_int t ht).norm hD_int hle_pt
          _ = (Mg * Mf) * (t - a) ^ α / Real.Gamma (α + 1) := by
              simp only [D]
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
                integral_const_mul, integral_sub_rpow_Ioo_left hα ht.1.le,
                Real.Gamma_add_one hα.ne']
              field_simp [hα.ne', hG.ne']
          _ ≤ (Mg * Mf) * (b - a) ^ α / Real.Gamma (α + 1) := by
              have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
              have hrpow_le : (t - a) ^ α ≤ (b - a) ^ α :=
                Real.rpow_le_rpow (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]) hα.le
              have hMgf_nn : 0 ≤ Mg * Mf := mul_nonneg hMg_nn hMf_nn
              gcongr
    have hlhs : (∫ t in a..b, inner ℝ (g t) (riemannLiouvilleIntegral α a f t)) =
        ∫ t in Ioo a b, ∫ s in Ioo a b, K (t, s) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
      have hint_f : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s) (Ioo a t) :=
        ContinuousOn.riemannLiouvilleIntegrable hα (hf.mono (Icc_subset_Icc_right ht.2.le))
      have hslice : ∫ s in Ioo a b, K (t, s) = ∫ s in Ioo a b, (Ioo a t).indicator
          (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_t t ht s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        riemannLiouvilleIntegral_def]
      have hcomm := (innerSL ℝ (g t)).integral_comp_comm hint_f
      simp only [innerSL_apply_apply] at hcomm
      rw [← hcomm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [inner_smul_right]
    have hrhs : (∫ s in Ioo a b, ∫ t in Ioo a b, K (t, s)) =
        ∫ s in a..b, inner ℝ (riemannLiouvilleIntegralRight α b g s) (f s) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
      have hint_g : IntegrableOn (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g t) (Ioo s b) :=
        (riemannLiouvilleIntegrableRight_iff).mp
          (ContinuousOn.riemannLiouvilleIntegrableRight hα (hg.mono (Icc_subset_Icc_left hs.1.le)))
      have hslice : ∫ t in Ioo a b, K (t, s) = ∫ t in Ioo a b, (Ioo s b).indicator
          (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * inner ℝ (g t) (f s)) t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hK_slice_s s hs t ht
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        riemannLiouvilleIntegralRight_def, real_inner_comm]
      have hcomm := (innerSL ℝ (f s)).integral_comp_comm hint_g
      simp only [innerSL_apply_apply] at hcomm
      rw [← hcomm]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
    exact hrhs

/-- Scalar Fubini duality for left- and right-sided Riemann–Liouville fractional integrals:
$\int_a^b g(t) (I_{a^+}^\alpha f)(t)\,\mathrm{d}t =
\int_a^b (I_{b^-}^\alpha g)(s) f(s)\,\mathrm{d}s$. -/
theorem integral_mul_riemannLiouvilleIntegral_eq {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t * riemannLiouvilleIntegral α a f t) =
      ∫ s in a..b, riemannLiouvilleIntegralRight α b g s * f s := by
  have h := integral_inner_riemannLiouvilleIntegral_eq hα hab hf hg
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

end FubiniDuality

/-! ### Interior Differentiability of Order-$(1 - \alpha)$ Fractional Integrals -/

section InteriorDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma contDiffOn_Icc_derivWithin_helpers {a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) ∧
      (∀ t ∈ Ioo a b, derivWithin f (Icc a b) t = deriv f t) ∧
      (∀ y ∈ Icc a b, ∫ t in Ioo a y, derivWithin f (Icc a b) t = f y - f a) := by
  refine ⟨((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf).2,
    fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), fun y hy ↦ ?_⟩
  have hcongr : ∫ t in Ioo a y, derivWithin f (Icc a b) t = ∫ t in Ioo a y, deriv f t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc_right hy.2)) hy.1

private lemma hasDerivAt_setIntegral_Ioo_of_cont {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  obtain ⟨fext, hfext, hfext_eq, -⟩ :=
    exists_continuous_eqOn_Icc_bound (hx.1.le.trans hx.2.le) hf
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

/-- For $\alpha < 1$, $f \in C^1([a, b])$, and $x \in (a, b)$, the left-sided fractional integral
$I_{a^+}^{1 - \alpha} f$ is differentiable at $x$ with derivative
$({}^C D_{a^+}^\alpha f)(x) + \frac{(x - a)^{-\alpha}}{\Gamma(1 - \alpha)} f(a)$. -/
theorem hasDerivAt_riemannLiouvilleIntegral_one_sub {α a b x : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral (1 - α) a f)
      (caputoDeriv α a f x + ((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a) x := by
  have hab : a < b := hx.1.trans hx.2
  let g : ℝ → E := derivWithin f (Icc a b)
  obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_derivWithin_helpers hab hf
  have hcap_x : riemannLiouvilleIntegral (1 - α) a g x = caputoDeriv α a f x := by
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun t ht ↦ hg_eq t ⟨ht.1, ht.2.trans hx.2⟩
  have hev : riemannLiouvilleIntegral (1 - α) a f =ᶠ[𝓝 x] fun y ↦
      (∫ t in Ioo a y, riemannLiouvilleIntegral (1 - α) a g t) +
        ((y - a) ^ (1 - α) / Real.Gamma (2 - α)) • f a := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsplit : riemannLiouvilleIntegral (1 - α) a f y =
        riemannLiouvilleIntegral (1 - α) a ((fun _ ↦ f a) + riemannLiouvilleIntegral 1 a g) y := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      dsimp only [Pi.add_apply]
      rw [riemannLiouvilleIntegral_one, hg_int t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩, add_sub_cancel]
    have hint1 : RiemannLiouvilleIntegrable (1 - α) a (fun _ : ℝ ↦ f a) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable (1 - α) a (riemannLiouvilleIntegral 1 a g) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        ((continuousOn_riemannLiouvilleIntegral one_pos hab.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const (by linarith) hy.1.le (f a),
      show 1 - α + 1 = 2 - α by ring,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos hg_cont
        (Ioo_subset_Icc_self hy),
      add_comm (1 - α) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith) hg_cont
        (Ioo_subset_Icc_self hy),
      riemannLiouvilleIntegral_one, add_comm]
  have hd1 : HasDerivAt (fun y ↦ ∫ t in Ioo a y, riemannLiouvilleIntegral (1 - α) a g t)
      (caputoDeriv α a f x) x := by
    rw [← hcap_x]
    exact hasDerivAt_setIntegral_Ioo_of_cont
      (continuousOn_riemannLiouvilleIntegral (by linarith) hab.le hg_cont) hx
  have hd2 : HasDerivAt (fun y ↦ ((y - a) ^ (1 - α) / Real.Gamma (2 - α)) • f a)
      (((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a) x := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - α)) (1 * (x - a) ^ (-α) * (1 - α)) x :=
      (((hasDerivAt_id' x).sub_const a).rpow_const (p := 1 - α) (Or.inl hxa.ne')).congr_deriv
        (by rw [show 1 - α - 1 = -α by ring]; ring)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - α) / Real.Gamma (2 - α))
        ((x - a) ^ (-α) / Real.Gamma (1 - α)) x := by
      refine (hpow.div_const (Real.Gamma (2 - α))).congr_deriv ?_
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
      field_simp [h1α, hG.ne']
    exact hdiv.smul_const (f a)
  exact (hd1.add hd2).congr_of_eventuallyEq hev

/-- For $\alpha < 1$, $p \in C^1([a, b])$, and $x \in (a, b)$, the right-sided fractional integral
$I_{b^-}^{1 - \alpha} p$ is differentiable at $x$ with derivative
$-({}^C D_{b^-}^{1, \alpha} p)(x) - \frac{(b - x)^{-\alpha}}{\Gamma(1 - \alpha)} p(b)$. -/
theorem hasDerivAt_riemannLiouvilleIntegralRight_one_sub {α a b x : ℝ} {p : ℝ → E}
    (hα1 : α < 1) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegralRight (1 - α) b p)
      (-caputoDerivRightOrder 1 α b p x - ((b - x) ^ (-α) / Real.Gamma (1 - α)) • p b) x := by
  let q : ℝ → E := fun s ↦ p (a + b - s)
  have hq : ContDiffOn ℝ 1 q (Icc a b) :=
    hp.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd_q := hasDerivAt_riemannLiouvilleIntegral_one_sub hα1 hq hx'
  have hd_sub : HasDerivAt (fun y : ℝ ↦ a + b - y) (-1 : ℝ) x :=
    ((hasDerivAt_id' x).const_sub (a + b)).congr_deriv (by ring)
  have hev : (fun y ↦ riemannLiouvilleIntegral (1 - α) a q (a + b - y)) =ᶠ[𝓝 x]
      riemannLiouvilleIntegralRight (1 - α) b p :=
    Eventually.of_forall fun y ↦
      (riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) a b p y).symm
  have hd_comp := (hd_q.scomp x hd_sub).congr_of_eventuallyEq hev.symm
  have hcap_eq : caputoDeriv α a q (a + b - x) = caputoDerivRightOrder 1 α b p x := by
    rw [caputoDerivRightOrder_eq_left_comp_sub 1 α a b p x, caputoDerivOrder_one]
  refine hd_comp.congr_deriv ?_
  rw [smul_add, neg_one_smul, hcap_eq, show (a + b - x) - a = b - x by ring,
    show q a = p b by simp [q]]
  module

/-- For $0 < \alpha < 1$, $p \in C^1([a, b])$, and $x \in (a, b)$,
$\frac{\mathrm{d}}{\mathrm{d}x}(I_{b^-}^{1 - \alpha} p)(x) = -(D_{b^-}^{1, \alpha} p)(x)$. -/
theorem hasDerivAt_riemannLiouvilleIntegralRight_one_sub_eq_neg_deriv {α a b x : ℝ} {p : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegralRight (1 - α) b p)
      (-riemannLiouvilleDerivRightOrder 1 α b p x) x := by
  refine (hasDerivAt_riemannLiouvilleIntegralRight_one_sub hα1 hp hx).congr_deriv ?_
  have hbd := riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within
    (n := 1) le_rfl (by simp only [Nat.cast_one, sub_self]; exact hα0)
    (by simp only [Nat.cast_one]; exact hα1) hx hp
  simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, zero_sub, zero_add,
    iteratedDerivWithin_zero] at hbd
  rw [hbd]
  abel

end InteriorDifferentiability

/-! ### Caputo Fractional Integration by Parts -/

section CaputoIntegrationByParts

/-- **Caputo fractional integration by parts** on $[a, b]$ in a real Hilbert space $H$: for
$\alpha < 1$, $a < b$, and $p, \eta \in C^1([a, b])$,
$\int_a^b \langle p(t), ({}^C D_{a^+}^\alpha \eta)(t) \rangle\,\mathrm{d}t =
-\langle (I_{b^-}^{1 - \alpha} p)(a), \eta(a) \rangle +
\int_a^b \langle ({}^C D_{b^-}^{1, \alpha} p)(t) +
\frac{(b - t)^{-\alpha}}{\Gamma(1 - \alpha)} p(b), \eta(t) \rangle\,\mathrm{d}t$. -/
theorem integral_inner_caputoDeriv_eq_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α a b : ℝ} (hα1 : α < 1) (hab : a < b) {p η : ℝ → H}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, inner ℝ (p t) (caputoDeriv α a η t)) =
      -inner ℝ (riemannLiouvilleIntegralRight (1 - α) b p a) (η a) +
        ∫ t in a..b, inner ℝ
          (caputoDerivRightOrder 1 α b p t +
            ((b - t) ^ (-α) / Real.Gamma (1 - α)) • p b) (η t) := by
  let gη : ℝ → H := derivWithin η (Icc a b)
  have hgη_cont : ContinuousOn gη (Icc a b) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hη).2
  have hcap_eq : ∀ t ∈ Icc a b,
      caputoDeriv α a η t = riemannLiouvilleIntegral (1 - α) a gη t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp [caputoDeriv_def, riemannLiouvilleIntegral_same]
    · rw [caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).symm
  have hcongr_lhs :
      (∫ t in a..b, inner ℝ (p t) (caputoDeriv α a η t)) =
        ∫ t in a..b, inner ℝ (p t) (riemannLiouvilleIntegral (1 - α) a gη t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    rw [hcap_eq t ht]
  have hfub := integral_inner_riemannLiouvilleIntegral_eq (by linarith : 0 < 1 - α) hab.le
    hgη_cont hp.continuousOn
  let q : ℝ → H := riemannLiouvilleIntegralRight (1 - α) b p
  let w : ℝ → H := fun t ↦
    -caputoDerivRightOrder 1 α b p t - ((b - t) ^ (-α) / Real.Gamma (1 - α)) • p b
  have hq_cont : ContinuousOn q (Icc a b) :=
    continuousOn_riemannLiouvilleIntegralRight (by linarith) hab.le hp.continuousOn
  have hcap_p_cont : ContinuousOn (caputoDerivRightOrder 1 α b p) (Icc a b) :=
    continuousOn_caputoDerivRightOrder_one_of_contDiffOn hα1 hab hp
  have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ (-α) / Real.Gamma (1 - α))
      volume a b := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ (-α)) volume a b := by
      simpa [sub_self] using (h0.comp_sub_left b).symm
    exact h1.div_const (Real.Gamma (1 - α))
  have hw_int : IntervalIntegrable w volume a b :=
    (hcap_p_cont.intervalIntegrable_of_Icc hab.le).neg.sub
      ⟨hrpow_int.1.smul_const (p b), hrpow_int.2.smul_const (p b)⟩
  have hgη_int : IntervalIntegrable gη volume a b :=
    hgη_cont.intervalIntegrable_of_Icc hab.le
  have hdx : ∀ t ∈ Ioo a b \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt η (gη t) t := by
    intro t ht
    have ht_eq : gη t = deriv η t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1.1 ht.1.2)
    rw [ht_eq]
    exact ((hη.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1.1 ht.1.2)).hasDerivAt
  have hdp : ∀ t ∈ Ioo a b \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt q (w t) t := fun t ht ↦
    hasDerivAt_riemannLiouvilleIntegralRight_one_sub hα1 hp ht.1
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := (∅ : Finset ℝ)) hab.le hη.continuousOn hq_cont hgη_int hw_int hdx hdp
  have hqb : q b = 0 := riemannLiouvilleIntegralRight_same (1 - α) b p
  rw [hqb, inner_zero_left, zero_sub] at hibp
  have hint_lhs : IntervalIntegrable (fun t ↦ inner ℝ (q t) (gη t)) volume a b := by
    have hcont : ContinuousOn (fun t ↦ inner ℝ (q t) (gη t)) (Icc a b) :=
      hq_cont.inner hgη_cont
    exact hcont.intervalIntegrable_of_Icc hab.le
  have hint_rhs : IntervalIntegrable (fun t ↦ inner ℝ (w t) (η t)) volume a b := by
    have h1 : IntervalIntegrable (fun t ↦ inner ℝ (-caputoDerivRightOrder 1 α b p t) (η t))
        volume a b :=
      (hcap_p_cont.neg.inner hη.continuousOn).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable
        (fun t ↦ inner ℝ (((b - t) ^ (-α) / Real.Gamma (1 - α)) • p b) (η t)) volume a b := by
      have heq : (fun t ↦ inner ℝ (((b - t) ^ (-α) / Real.Gamma (1 - α)) • p b) (η t)) =
          fun t ↦ ((b - t) ^ (-α) / Real.Gamma (1 - α)) * inner ℝ (p b) (η t) := by
        ext t; rw [inner_smul_left, RCLike.conj_to_real]
      rw [heq]
      exact hrpow_int.mul_continuousOn
        ((uIcc_of_le hab.le).symm ▸ (continuousOn_const.inner hη.continuousOn))
    simpa [w, inner_sub_left] using h1.sub h2
  rw [intervalIntegral.integral_add hint_lhs hint_rhs] at hibp
  have hneg_w : (∫ t in a..b, inner ℝ (w t) (η t)) =
      -∫ t in a..b, inner ℝ
        (caputoDerivRightOrder 1 α b p t + ((b - t) ^ (-α) / Real.Gamma (1 - α)) • p b) (η t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← inner_neg_left]
    congr 1
    dsimp only [w]
    abel
  rw [hcongr_lhs, hfub]
  linarith [hibp, hneg_w]

/-- **Homogeneous Caputo fractional integration by parts** on $[a, b]$ in a real Hilbert space
$H$: when $\alpha < 1$, $a < b$, $p, \eta \in C^1([a, b])$, $\eta(a) = 0$, and $p(b) = 0$,
$\int_a^b \langle p(t), ({}^C D_{a^+}^\alpha \eta)(t) \rangle\,\mathrm{d}t =
\int_a^b \langle ({}^C D_{b^-}^{1, \alpha} p)(t), \eta(t) \rangle\,\mathrm{d}t$. -/
theorem integral_inner_caputoDeriv_eq_of_boundary {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α a b : ℝ} (hα1 : α < 1) (hab : a < b) {p η : ℝ → H}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hηa : η a = 0) (hpb : p b = 0) :
    (∫ t in a..b, inner ℝ (p t) (caputoDeriv α a η t)) =
      ∫ t in a..b, inner ℝ (caputoDerivRightOrder 1 α b p t) (η t) := by
  rw [integral_inner_caputoDeriv_eq_sub hα1 hab hp hη, hηa, hpb]
  simp

/-- Scalar homogeneous Caputo fractional integration by parts on $[a, b]$:
when $\alpha < 1$, $a < b$, $p, \eta \in C^1([a, b])$, $\eta(a) = 0$, and $p(b) = 0$,
$\int_a^b p(t) ({}^C D_{a^+}^\alpha \eta)(t)\,\mathrm{d}t =
\int_a^b ({}^C D_{b^-}^{1, \alpha} p)(t) \eta(t)\,\mathrm{d}t$. -/
theorem integral_mul_caputoDeriv_eq_of_boundary {α a b : ℝ}
    (hα1 : α < 1) (hab : a < b) {p η : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hηa : η a = 0) (hpb : p b = 0) :
    (∫ t in a..b, p t * caputoDeriv α a η t) =
      ∫ t in a..b, caputoDerivRightOrder 1 α b p t * η t := by
  have h := integral_inner_caputoDeriv_eq_of_boundary hα1 hab hp hη hηa hpb
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

end CaputoIntegrationByParts

end MeasureTheory
