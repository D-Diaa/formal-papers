module

public import PaperLib.Analysis.SpecialFunctions.RieszFractional.Adjoint

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini Adjoint Identities and Integration by Parts for Riesz Fractional Derivatives

Establishes variable-horizon and symmetric-horizon Fubini / integration-by-parts duality for
`MeasureTheory.rieszCaputoDeriv` and `MeasureTheory.rieszRiemannLiouvilleDeriv`:

- `MeasureTheory.integral_mul_rieszCaputoDeriv_variable_eq`: variable-horizon Fubini adjoint
  identity $\int_0^L g(x)(D_{l_A(x), l_B(x)}^\alpha u)(x)\,\mathrm{d}x =
  \int_0^L (\mathcal{T}_{\alpha, L}^{l_A, l_B} g)(s) u'(s)\,\mathrm{d}s$ for measurable horizons
  $0 \le l_A(x) \le x$ and $0 \le l_B(x) \le L - x$ inside $(0, L)$;
- `MeasureTheory.integral_mul_rieszCaputoDeriv_eq_symmetric` and
  `MeasureTheory.integral_mul_rieszCaputoDeriv_eq_symmetric_of_supp_right`: symmetric-horizon
  Fubini duality when either the multiplier $g$ or the state $u$ vanishes outside $(l_f, L - l_f)$;
- `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_eq_neg`,
  `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_symm`, and
  `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_nonpos`: integration by parts,
  symmetry (self-adjointness), and negative semidefiniteness of the composite operator
  $u \mapsto D_{\mathrm{RRL}, l_f, l_f}^\alpha D_{l_f, l_f}^\alpha u$ on $C^2(\mathbb{R})$
  states vanishing outside $(l_f, L - l_f)$.

## Main declarations

- `MeasureTheory.integral_mul_rieszCaputoDeriv_variable_eq`
- `MeasureTheory.integral_mul_rieszCaputoDeriv_eq_symmetric`
- `MeasureTheory.integral_mul_rieszCaputoDeriv_eq_symmetric_of_supp_right`
- `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_eq_neg`
- `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_symm`
- `MeasureTheory.integral_mul_rieszRiemannLiouvilleDeriv_nonpos`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

private lemma integral_Ioo_sub_rpow_const_eq {α a x : ℝ} (hα : α < 1) (hax : a ≤ x) :
    ∫ s in Ioo a x, (x - s) ^ (-α) = (x - a) ^ (1 - α) / (1 - α) := by
  rcases eq_or_lt_of_le hax with rfl | _
  · simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), show (-α : ℝ) + 1 = 1 - α by ring,
      Real.zero_rpow (sub_pos.mpr hα).ne', sub_zero]

private lemma integrable_left_slice_kernel {α a x M L C c : ℝ} (hα : α < 1) (hax : a ≤ x)
    (hsub : Ioo a x ⊆ Ioo 0 L) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hf_bd : ∀ s ∈ Ioo 0 L, ‖f s‖ ≤ M) (hc_nonneg : 0 ≤ c) (hM : 0 ≤ M)
    (hc_scale : c * ((x - a) ^ (1 - α) / (1 - α)) ≤ C) :
    IntegrableOn (fun s ↦ if a < s ∧ s < x then c * (x - s) ^ (-α) * f s else 0) (Ioo 0 L) ∧
      (∫ s in Ioo 0 L, ‖if a < s ∧ s < x then c * (x - s) ^ (-α) * f s else 0‖) ≤
        C * M := by
  let K : ℝ → ℝ := fun s ↦ if a < s ∧ s < x then c * (x - s) ^ (-α) * f s else 0
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 L)) := by
    have hm : AEStronglyMeasurable (fun s ↦ c * (x - s) ^ (-α) * f s)
        (volume.restrict (Ioo 0 L)) :=
      ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const
        (-α))).aemeasurable.aestronglyMeasurable.mul hf_meas)
    exact (hm.indicator (measurableSet_Ioo (a := a) (b := x))).congr
      (Eventually.of_forall fun s ↦ by simp [K, Set.indicator_apply, mem_Ioo])
  have hbound_int : IntegrableOn (fun s ↦ if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0)
      (Ioo 0 L) := by
    have hrpow : IntegrableOn (fun s ↦ c * M * (x - s) ^ (-α)) (Ioo a x) := by
      have h0 : IntegrableOn (fun s ↦ (x - s) ^ (-α)) (Ioo a x) := by
        rcases eq_or_lt_of_le hax with rfl | hlt
        · simp
        · have h_int := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
            (r := -α) (by linarith)).comp_sub_left x
          rw [sub_sub_cancel, sub_zero] at h_int
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h_int.symm
      exact h0.const_mul (c * M)
    have h1 : IntegrableOn ((Ioo a x).indicator (fun s ↦ c * M * (x - s) ^ (-α))) (Ioo 0 L) :=
      (hrpow.integrable_indicator measurableSet_Ioo).integrableOn
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    by_cases hs : s ∈ Ioo a x
    · simp [hs]
    · simp [hs]
  have hK_le : ∀ s ∈ Ioo 0 L, ‖K s‖ ≤ if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0 := by
    intro s hs
    dsimp [K]
    by_cases h1 : s ∈ Ioo a x
    · have hxs : 0 ≤ (x - s) ^ (-α) := (Real.rpow_pos_of_pos (sub_pos.mpr h1.2) _).le
      have h1a : a < s ∧ s < x := h1
      have hL : (if a < s ∧ s < x then c * (x - s) ^ (-α) * f s else 0) =
          c * (x - s) ^ (-α) * f s := by simp [h1a]
      have hR : (if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0) =
          c * M * (x - s) ^ (-α) := by simp [h1]
      rw [hL, hR]
      have hbd : |f s| ≤ M := by simpa [Real.norm_eq_abs] using hf_bd s hs
      calc ‖c * (x - s) ^ (-α) * f s‖
          = |c| * |(x - s) ^ (-α)| * |f s| := by rw [Real.norm_eq_abs, abs_mul, abs_mul]
        _ = c * (x - s) ^ (-α) * |f s| := by rw [abs_of_nonneg hc_nonneg, abs_of_nonneg hxs]
        _ ≤ c * (x - s) ^ (-α) * M := by gcongr
        _ = c * M * (x - s) ^ (-α) := by ring
    · have h1a : ¬(a < s ∧ s < x) := fun h ↦ h1 h
      have hL : (if a < s ∧ s < x then c * (x - s) ^ (-α) * f s else 0) = 0 := by simp [h1a]
      have hR : (if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0) = 0 := by simp [h1]
      rw [hL, hR, abs_zero]
  have hK_int : IntegrableOn K (Ioo 0 L) :=
    hbound_int.mono' hK_meas
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hK_le s hs)
  refine ⟨hK_int, ?_⟩
  calc ∫ s in Ioo 0 L, ‖K s‖
      ≤ ∫ s in Ioo 0 L, (if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0) :=
        setIntegral_mono_on hK_int.norm hbound_int measurableSet_Ioo hK_le
    _ = ∫ s in Ioo a x, c * M * (x - s) ^ (-α) := by
        rw [← integral_indicator measurableSet_Ioo]
        have heq : (Ioo 0 L).indicator
            (fun s ↦ if s ∈ Ioo a x then c * M * (x - s) ^ (-α) else 0) =
            (Ioo a x).indicator (fun s ↦ c * M * (x - s) ^ (-α)) := by
          ext s
          by_cases h1 : s ∈ Ioo a x
          · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
          · rw [Set.indicator_of_notMem h1]
            by_cases h0 : s ∈ Ioo 0 L
            · rw [Set.indicator_of_mem h0, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
            · rw [Set.indicator_of_notMem h0]
        rw [heq, integral_indicator measurableSet_Ioo]
    _ = c * M * ((x - a) ^ (1 - α) / (1 - α)) := by
        rw [integral_const_mul, integral_Ioo_sub_rpow_const_eq hα hax]
    _ = M * (c * ((x - a) ^ (1 - α) / (1 - α))) := by ring
    _ ≤ M * C := mul_le_mul_of_nonneg_left hc_scale hM
    _ = C * M := mul_comm M C

private lemma fubini_left_rpow_kernel {α L C : ℝ} (hL : 0 < L) (hα : α < 1) (hC : 0 ≤ C)
    {a c g w : ℝ → ℝ}
    (ha_meas : AEMeasurable a (volume.restrict (Ioo 0 L)))
    (hc_meas : AEMeasurable c (volume.restrict (Ioo 0 L)))
    (ha_bd : ∀ x ∈ Ioo 0 L, 0 ≤ a x ∧ a x ≤ x)
    (hc_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ c x)
    (hc_scale : ∀ x ∈ Ioo 0 L, c x * ((x - a x) ^ (1 - α) / (1 - α)) ≤ C)
    (hg : ContinuousOn g (Icc 0 L)) (hw : ContinuousOn w (Icc 0 L)) :
    IntegrableOn (fun x ↦ g x * (c x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * w s)) (Ioo 0 L) ∧
      IntegrableOn (fun s ↦
        (∫ x in Ioo s L, if a x < s then c x * (x - s) ^ (-α) * g x else 0) * w s)
        (Ioo 0 L) ∧
      ∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * w s) =
        ∫ s in Ioo 0 L,
          (∫ x in Ioo s L, if a x < s then c x * (x - s) ^ (-α) * g x else 0) * w s := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 L)
  let clampL : ℝ → ℝ := fun x ↦ max 0 (min L x)
  have hclamp_mem : ∀ x, clampL x ∈ Icc 0 L := fun x ↦
    ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc 0 L, clampL x = x := fun x hx ↦ by
    dsimp [clampL]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hclamp_cont : Continuous clampL := continuous_const.max (continuous_const.min continuous_id)
  let g_ext : ℝ → ℝ := g ∘ clampL
  let w_ext : ℝ → ℝ := w ∘ clampL
  have hg_ext : Continuous g_ext := hg.comp_continuous hclamp_cont hclamp_mem
  have hw_ext : Continuous w_ext := hw.comp_continuous hclamp_cont hclamp_mem
  obtain ⟨Mg, hMg_nonneg, hMg⟩ : ∃ M ≥ 0, ∀ x, ‖g_ext x‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _,
      fun x ↦ (hM (clampL x) (hclamp_mem x)).trans (le_max_left _ _)⟩
  obtain ⟨Mw, hMw_nonneg, hMw⟩ : ∃ M ≥ 0, ∀ s, ‖w_ext s‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    exact ⟨max M 0, le_max_right _ _,
      fun s ↦ (hM (clampL s) (hclamp_mem s)).trans (le_max_left _ _)⟩
  let K : ℝ → ℝ → ℝ := fun x s ↦
    if a x < s ∧ s < x then c x * (x - s) ^ (-α) * g x * w s else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    let am := ha_meas.mk a
    let cm := hc_meas.mk c
    let Km : ℝ × ℝ → ℝ := fun p ↦
      if am p.1 < p.2 ∧ p.2 < p.1 then
        cm p.1 * (p.1 - p.2) ^ (-α) * g_ext p.1 * w_ext p.2 else 0
    have hset : MeasurableSet {p : ℝ × ℝ | am p.1 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt (ha_meas.measurable_mk.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hm : Measurable Km :=
      Measurable.ite hset
        ((((hc_meas.measurable_mk.comp measurable_fst).mul
          ((measurable_fst.sub measurable_snd).pow_const (-α))).mul
          (hg_ext.measurable.comp measurable_fst)).mul
          (hw_ext.measurable.comp measurable_snd))
        measurable_const
    refine hm.aestronglyMeasurable.congr ?_
    have hae_a : (fun p : ℝ × ℝ ↦ a p.1) =ᵐ[μ.prod μ] (fun p ↦ am p.1) :=
      Measure.quasiMeasurePreserving_fst.ae ha_meas.ae_eq_mk
    have hae_c : (fun p : ℝ × ℝ ↦ c p.1) =ᵐ[μ.prod μ] (fun p ↦ cm p.1) :=
      Measure.quasiMeasurePreserving_fst.ae hc_meas.ae_eq_mk
    have hae1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioo 0 L :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hae2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioo 0 L :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae_a, hae_c, hae1, hae2] with p hap hcp hp1 hp2
    dsimp [Km, Function.uncurry, K, g_ext, w_ext]
    rw [hap, hcp, hclamp_eq p.1 ⟨hp1.1.le, hp1.2.le⟩, hclamp_eq p.2 ⟨hp2.1.le, hp2.2.le⟩]
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas]
    have hslice : ∀ x ∈ Ioo 0 L, IntegrableOn (fun s ↦ K x s) (Ioo 0 L) ∧
        (∫ s in Ioo 0 L, ‖K x s‖) ≤ (C * Mg) * Mw := by
      intro x hx
      obtain ⟨ha0, hax⟩ := ha_bd x hx
      have hsub : Ioo (a x) x ⊆ Ioo 0 L := fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans hx.2⟩
      have hMg_x : ‖g x‖ ≤ Mg := by
        have hx' := hMg x
        dsimp [g_ext] at hx'
        rwa [hclamp_eq x ⟨hx.1.le, hx.2.le⟩] at hx'
      have hscale' : c x * |g x| * ((x - a x) ^ (1 - α) / (1 - α)) ≤ C * Mg := by
        rw [mul_assoc, mul_comm |g x|, ← mul_assoc]
        calc c x * ((x - a x) ^ (1 - α) / (1 - α)) * |g x| ≤ C * |g x| :=
              mul_le_mul_of_nonneg_right (hc_scale x hx) (abs_nonneg _)
          _ ≤ C * Mg := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMg_x) hC
      have hMw_s : ∀ s ∈ Ioo 0 L, ‖w s‖ ≤ Mw := fun s hs ↦ by
        have hs' := hMw s
        dsimp [w_ext] at hs'
        rwa [hclamp_eq s ⟨hs.1.le, hs.2.le⟩] at hs'
      have hsl := integrable_left_slice_kernel hα hax hsub
        ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        hMw_s (mul_nonneg (hc_nonneg x hx) (abs_nonneg (g x))) hMw_nonneg hscale'
      have heq_s : (fun s ↦ K x s) = fun s ↦
          (if g x = 0 then 0 else g x / |g x|) *
            (if a x < s ∧ s < x then c x * |g x| * (x - s) ^ (-α) * w s else 0) := by
        ext s
        by_cases hg0 : g x = 0
        · dsimp [K]; simp [hg0]
        · have habs : |g x| ≠ 0 := abs_ne_zero.mpr hg0
          by_cases h1 : a x < s ∧ s < x
          · dsimp [K]; simp only [hg0, h1.1, h1.2, and_self, ↓reduceIte]; field_simp [habs]
          · dsimp [K]; simp only [h1, ↓reduceIte, mul_zero]
      refine ⟨heq_s ▸ hsl.1.const_mul _, ?_⟩
      have hnorm : (fun s ↦ ‖K x s‖) = fun s ↦
          ‖if a x < s ∧ s < x then c x * |g x| * (x - s) ^ (-α) * w s else 0‖ := by
        ext s; dsimp [K]
        split_ifs with h1
        · simp only [abs_mul, abs_abs, abs_of_nonneg (hc_nonneg x hx),
            abs_of_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr h1.2) _).le]
          ring_nf
        · rfl
      rw [hnorm]
      exact hsl.2
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hslice x hx).1, ?_⟩
    have hmeas : AEStronglyMeasurable (fun x ↦ ∫ s, ‖K x s‖ ∂μ) μ :=
      hK_meas.norm.integral_prod_right'
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (C * Mg) * Mw)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hslice x hx).2
  have hLHS_congr : EqOn (fun x ↦ ∫ s in Ioo 0 L, K x s)
      (fun x ↦ g x * (c x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * w s)) (Ioo 0 L) := by
    intro x hx
    obtain ⟨ha0, _⟩ := ha_bd x hx
    have hsub : Ioo (a x) x ⊆ Ioo 0 L := fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans hx.2⟩
    have heq : (Ioo 0 L).indicator (fun s ↦ K x s) =
        (Ioo (a x) x).indicator (fun s ↦ c x * g x * ((x - s) ^ (-α) * w s)) := by
      ext s
      dsimp [K]
      by_cases hs : s ∈ Ioo (a x) x
      · rw [Set.indicator_of_mem (hsub hs), Set.indicator_of_mem hs]
        simp only [hs.1, hs.2, and_self, ↓reduceIte]
        ring
      · have hns : ¬(a x < s ∧ s < x) := fun h ↦ hs h
        rw [Set.indicator_of_notMem hs]
        by_cases hs0 : s ∈ Ioo 0 L
        · rw [Set.indicator_of_mem hs0, ite_eq_right_iff.mpr fun h ↦ absurd h hns]
        · rw [Set.indicator_of_notMem hs0]
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
      integral_const_mul]
    ring
  have hRHS_congr : EqOn (fun s ↦ ∫ x in Ioo 0 L, K x s)
      (fun s ↦ (∫ x in Ioo s L, if a x < s then c x * (x - s) ^ (-α) * g x else 0) * w s)
      (Ioo 0 L) := by
    intro s hs
    have hsub : Ioo s L ⊆ Ioo 0 L := Ioo_subset_Ioo_left hs.1.le
    have heq : (Ioo 0 L).indicator (fun x ↦ K x s) =
        (Ioo s L).indicator (fun x ↦
          (if a x < s then c x * (x - s) ^ (-α) * g x else 0) * w s) := by
      ext x
      dsimp [K]
      by_cases hx0 : x ∈ Ioo 0 L
      · rw [Set.indicator_of_mem hx0]
        by_cases hxs : s < x
        · have hxL : x ∈ Ioo s L := ⟨hxs, hx0.2⟩
          rw [Set.indicator_of_mem hxL]
          by_cases hax : a x < s
          · simp only [hax, hxs, and_self, ↓reduceIte]
          · simp only [hax, false_and, ↓reduceIte, zero_mul]
        · have hnot : ¬(a x < s ∧ s < x) := fun h ↦ hxs h.2
          have hxL : x ∉ Ioo s L := fun h ↦ hxs h.1
          rw [Set.indicator_of_notMem hxL, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      · have hxL : x ∉ Ioo s L := fun h ↦ hx0 (hsub h)
        rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hxL]
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
      integral_mul_const]
  refine ⟨hK_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hLHS_congr hx),
    hK_int.integral_prod_right.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hRHS_congr hs), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hLHS_congr,
    ← setIntegral_congr_fun measurableSet_Ioo hRHS_congr, integral_integral_swap hK_int]

private lemma aemeasurable_comp_sub_left {L : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioo 0 L))) :
    AEMeasurable (fun x ↦ f (L - x)) (volume.restrict (Ioo 0 L)) := by
  let m := hf.mk f
  refine ⟨fun x ↦ m (L - x), hf.measurable_mk.comp (measurable_const.sub measurable_id), ?_⟩
  have hnull : volume {x | x ∈ Ioo 0 L ∧ f x ≠ m x} = 0 := by
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp hf.ae_eq_mk
    rw [ae_iff] at hae
    convert hae using 2
    ext x
    simp only [Set.mem_ofPred_eq, mem_Ioo, not_imp]
    tauto
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hpre : {x | ¬(x ∈ Ioo 0 L → f (L - x) = m (L - x))} =
      (fun x ↦ L - x) ⁻¹' {y | y ∈ Ioo 0 L ∧ f y ≠ m y} := by
    ext x
    simp only [mem_ofPred_eq, not_imp, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, h2⟩
    · exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, h2⟩
  rw [hpre]
  exact (Measure.measurePreserving_sub_left volume L).quasiMeasurePreserving.preimage_null hnull

private lemma integral_Ioo_comp_sub_left {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    ∫ x in Ioo 0 L, f (L - x) = ∫ x in Ioo 0 L, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_sub_left f L]
  simp

private lemma integrableOn_Ioo_comp_sub_left {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 L)) :
    IntegrableOn (fun x ↦ f (L - x)) (Ioo 0 L) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hL] at hf ⊢
  simpa using (hf.comp_sub_left L).symm

private lemma fubini_right_rpow_kernel {α L C : ℝ} (hL : 0 < L) (hα : α < 1) (hC : 0 ≤ C)
    {b c g w : ℝ → ℝ}
    (hb_meas : AEMeasurable b (volume.restrict (Ioo 0 L)))
    (hc_meas : AEMeasurable c (volume.restrict (Ioo 0 L)))
    (hb_bd : ∀ x ∈ Ioo 0 L, x ≤ b x ∧ b x ≤ L)
    (hc_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ c x)
    (hc_scale : ∀ x ∈ Ioo 0 L, c x * ((b x - x) ^ (1 - α) / (1 - α)) ≤ C)
    (hg : ContinuousOn g (Icc 0 L)) (hw : ContinuousOn w (Icc 0 L)) :
    IntegrableOn (fun x ↦ g x * (c x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * w s)) (Ioo 0 L) ∧
      IntegrableOn (fun s ↦
        (∫ x in Ioo 0 s, if s < b x then c x * (s - x) ^ (-α) * g x else 0) * w s)
        (Ioo 0 L) ∧
      ∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * w s) =
        ∫ s in Ioo 0 L,
          (∫ x in Ioo 0 s, if s < b x then c x * (s - x) ^ (-α) * g x else 0) * w s := by
  let a' : ℝ → ℝ := fun x ↦ L - b (L - x)
  let c' : ℝ → ℝ := fun x ↦ c (L - x)
  let g' : ℝ → ℝ := fun x ↦ g (L - x)
  let w' : ℝ → ℝ := fun s ↦ w (L - s)
  have ha'_meas : AEMeasurable a' (volume.restrict (Ioo 0 L)) :=
    aemeasurable_const.sub (aemeasurable_comp_sub_left hb_meas)
  have hc'_meas : AEMeasurable c' (volume.restrict (Ioo 0 L)) :=
    aemeasurable_comp_sub_left hc_meas
  have hmem : ∀ x ∈ Ioo 0 L, L - x ∈ Ioo 0 L := fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ha'_bd : ∀ x ∈ Ioo 0 L, 0 ≤ a' x ∧ a' x ≤ x := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hb_bd (L - x) (hmem x hx)
    exact ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
  have hc'_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ c' x := fun x hx ↦ hc_nonneg (L - x) (hmem x hx)
  have hc'_scale : ∀ x ∈ Ioo 0 L, c' x * ((x - a' x) ^ (1 - α) / (1 - α)) ≤ C := fun x hx ↦ by
    dsimp [c', a']
    rw [show x - (L - b (L - x)) = b (L - x) - (L - x) by ring]
    exact hc_scale (L - x) (hmem x hx)
  have hg' : ContinuousOn g' (Icc 0 L) :=
    hg.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hw' : ContinuousOn w' (Icc 0 L) :=
    hw.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨hL_int, hR_int, heq⟩ := fubini_left_rpow_kernel hL hα hC ha'_meas hc'_meas ha'_bd
    hc'_nonneg hc'_scale hg' hw'
  have hLHS_congr : EqOn (fun x ↦ g (L - x) * (c (L - x) *
        ∫ s in Ioo (L - x) (b (L - x)), (s - (L - x)) ^ (-α) * w s))
      (fun x ↦ g' x * (c' x * ∫ s in Ioo (a' x) x, (x - s) ^ (-α) * w' s)) (Ioo 0 L) := by
    intro x hx
    obtain ⟨h1, _⟩ := hb_bd (L - x) (hmem x hx)
    have hint : ∫ s in Ioo (L - x) (b (L - x)), (s - (L - x)) ^ (-α) * w s =
        ∫ s in Ioo (a' x) x, (x - s) ^ (-α) * w' s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h1,
        ← intervalIntegral.integral_of_le (ha'_bd x hx).2,
        show b (L - x) = L - a' x by dsimp [a']; ring,
        ← intervalIntegral.integral_comp_sub_left (fun t ↦ (t - (L - x)) ^ (-α) * w t) L]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [w']
      rw [show L - s - (L - x) = x - s by ring]
    dsimp only [g', c']
    rw [hint]
  have hRHS_congr : EqOn (fun s ↦ (∫ x in Ioo 0 (L - s),
        if L - s < b x then c x * (L - s - x) ^ (-α) * g x else 0) * w (L - s))
      (fun s ↦ (∫ x in Ioo s L, if a' x < s then c' x * (x - s) ^ (-α) * g' x else 0) * w' s)
      (Ioo 0 L) := by
    intro s hs
    have hint : ∫ x in Ioo 0 (L - s),
          (if L - s < b x then c x * (L - s - x) ^ (-α) * g x else 0) =
        ∫ x in Ioo s L, (if a' x < s then c' x * (x - s) ^ (-α) * g' x else 0) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hs.2] : 0 ≤ L - s),
        ← intervalIntegral.integral_of_le hs.2.le]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t ↦ if L - s < b t then c t * (L - s - t) ^ (-α) * g t else 0) L
        (a := s) (b := L)
      rw [sub_self] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [a', c', g']
      have hcond : L - s < b (L - x) ↔ L - b (L - x) < s := by constructor <;> intro h <;> linarith
      simp_rw [hcond, show L - s - (L - x) = x - s by ring]
    dsimp only [w']
    rw [hint]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := integrableOn_Ioo_comp_sub_left hL.le
      (hL_int.congr_fun hLHS_congr.symm measurableSet_Ioo)
    refine h1.congr_fun (fun x _ ↦ by simp [sub_sub_cancel]) measurableSet_Ioo
  · have h2 := integrableOn_Ioo_comp_sub_left hL.le
      (hR_int.congr_fun hRHS_congr.symm measurableSet_Ioo)
    refine h2.congr_fun (fun s _ ↦ by simp [sub_sub_cancel]) measurableSet_Ioo
  · rw [← integral_Ioo_comp_sub_left hL.le
        (fun x ↦ g x * (c x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * w s)),
      ← integral_Ioo_comp_sub_left hL.le (fun s ↦
        (∫ x in Ioo 0 s, if s < b x then c x * (s - x) ^ (-α) * g x else 0) * w s),
      setIntegral_congr_fun measurableSet_Ioo hLHS_congr,
      setIntegral_congr_fun measurableSet_Ioo hRHS_congr, heq]

/-- **Variable-horizon Fubini adjoint identity**: for $0 \le L$, $\alpha < 1$, measurable horizons
$l_A, l_B$ satisfying $0 \le l_A(x) \le x$ and $0 \le l_B(x) \le L - x$ on $(0, L)$,
$g \in C([0, L])$, and $u' \in C([0, L])$,
$\int_0^L g(x)\,(D_{l_A(x), l_B(x)}^\alpha u)(x)\,\mathrm{d}x =
\int_0^L \bigl(\mathcal{T}_{\alpha, L}^{l_A, l_B} g\bigr)(s)\,u'(s)\,\mathrm{d}s$. -/
theorem integral_mul_rieszCaputoDeriv_variable_eq {α L : ℝ} {lA lB g u : ℝ → ℝ}
    (hL : 0 ≤ L) (hα : α < 1)
    (hlA_meas : AEMeasurable lA (volume.restrict (Ioo 0 L)))
    (hlB_meas : AEMeasurable lB (volume.restrict (Ioo 0 L)))
    (hlA_bd : ∀ x ∈ Ioo 0 L, 0 ≤ lA x ∧ lA x ≤ x)
    (hlB_bd : ∀ x ∈ Ioo 0 L, 0 ≤ lB x ∧ x + lB x ≤ L)
    (hg : ContinuousOn g (Icc 0 L)) (hu : ContinuousOn (deriv u) (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, g x * rieszCaputoDeriv α (lA x) (lB x) u x =
      ∫ s in (0 : ℝ)..L, rieszTruncatedAdjointIntegral α L lA lB g s * deriv u s := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hC : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
  let a : ℝ → ℝ := fun x ↦ x - lA x
  let cA : ℝ → ℝ := fun x ↦ (lA x) ^ (α - 1)
  have ha_meas : AEMeasurable a (volume.restrict (Ioo 0 L)) :=
    measurable_id.aemeasurable.sub hlA_meas
  have hcA_meas : AEMeasurable cA (volume.restrict (Ioo 0 L)) := hlA_meas.pow_const _
  have hcA_scale : ∀ x ∈ Ioo 0 L, cA x * ((x - a x) ^ (1 - α) / (1 - α)) ≤ 1 / (1 - α) := by
    intro x hx
    obtain ⟨hlA0, _⟩ := hlA_bd x hx
    dsimp [cA, a]
    rw [show x - (x - lA x) = lA x by ring]
    rcases eq_or_lt_of_le hlA0 with h0 | hlA_pos
    · rw [← h0, Real.zero_rpow h1α.ne', zero_div, mul_zero]; exact hC
    · exact le_of_eq <| by
        calc lA x ^ (α - 1) * (lA x ^ (1 - α) / (1 - α))
            = (lA x ^ (α - 1) * lA x ^ (1 - α)) / (1 - α) := by ring
          _ = 1 / (1 - α) := by
            rw [← Real.rpow_add hlA_pos, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  let b : ℝ → ℝ := fun x ↦ x + lB x
  let cB : ℝ → ℝ := fun x ↦ (lB x) ^ (α - 1)
  have hb_meas : AEMeasurable b (volume.restrict (Ioo 0 L)) :=
    measurable_id.aemeasurable.add hlB_meas
  have hcB_meas : AEMeasurable cB (volume.restrict (Ioo 0 L)) := hlB_meas.pow_const _
  have hcB_scale : ∀ x ∈ Ioo 0 L, cB x * ((b x - x) ^ (1 - α) / (1 - α)) ≤ 1 / (1 - α) := by
    intro x hx
    obtain ⟨hlB0, _⟩ := hlB_bd x hx
    dsimp [cB, b]
    rw [add_sub_cancel_left]
    rcases eq_or_lt_of_le hlB0 with h0 | hlB_pos
    · rw [← h0, Real.zero_rpow h1α.ne', zero_div, mul_zero]; exact hC
    · exact le_of_eq <| by
        calc lB x ^ (α - 1) * (lB x ^ (1 - α) / (1 - α))
            = (lB x ^ (α - 1) * lB x ^ (1 - α)) / (1 - α) := by ring
          _ = 1 / (1 - α) := by
            rw [← Real.rpow_add hlB_pos, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  obtain ⟨hL1, hL2, hLeq⟩ := fubini_left_rpow_kernel hL_pos hα hC ha_meas hcA_meas
    (fun x hx ↦
      ⟨by dsimp [a]; linarith [(hlA_bd x hx).2], by dsimp [a]; linarith [(hlA_bd x hx).1]⟩)
    (fun x hx ↦ Real.rpow_nonneg (hlA_bd x hx).1 _) hcA_scale hg hu
  obtain ⟨hR1, hR2, hReq⟩ := fubini_right_rpow_kernel hL_pos hα hC hb_meas hcB_meas
    (fun x hx ↦ ⟨by dsimp [b]; linarith [(hlB_bd x hx).1], (hlB_bd x hx).2⟩)
    (fun x hx ↦ Real.rpow_nonneg (hlB_bd x hx).1 _) hcB_scale hg hu
  rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hLHS : ∫ x in Ioo 0 L, g x * rieszCaputoDeriv α (lA x) (lB x) u x =
      ((1 - α) / 2) *
        ((∫ x in Ioo 0 L, g x * (cA x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * deriv u s)) +
          ∫ x in Ioo 0 L, g x * (cB x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * deriv u s)) := by
    rw [← integral_add hL1 hR1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [rieszCaputoDeriv_eq_integral hα]
    simp only [smul_eq_mul, a, b, cA, cB]
    ring
  have hRHS : ∫ s in Ioo 0 L, rieszTruncatedAdjointIntegral α L lA lB g s * deriv u s =
      ((1 - α) / 2) * ((∫ s in Ioo 0 L,
        (∫ x in Ioo s L, if a x < s then cA x * (x - s) ^ (-α) * g x else 0) * deriv u s) +
        ∫ s in Ioo 0 L,
        (∫ x in Ioo 0 s, if s < b x then cB x * (s - x) ^ (-α) * g x else 0) * deriv u s) := by
    rw [← integral_add hL2 hR2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [rieszTruncatedAdjointIntegral_def]
    simp only [a, b, cA, cB]
    ring
  rw [hLHS, hRHS, hLeq, hReq]

private lemma trunc_scale_left {α lf L : ℝ} (hα : α < 1) (hlf : 0 < lf) :
    ∀ x ∈ Ioo 0 L, lf ^ (α - 1) * ((x - max 0 (x - lf)) ^ (1 - α) / (1 - α)) ≤
      1 / (1 - α) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hxa : x - max 0 (x - lf) ≤ lf := by linarith [le_max_right 0 (x - lf)]
  have hxa0 : 0 ≤ x - max 0 (x - lf) := sub_nonneg.mpr (max_le hx.1.le (by linarith))
  have hrpow : (x - max 0 (x - lf)) ^ (1 - α) ≤ lf ^ (1 - α) :=
    Real.rpow_le_rpow hxa0 hxa h1α.le
  calc lf ^ (α - 1) * ((x - max 0 (x - lf)) ^ (1 - α) / (1 - α))
      ≤ lf ^ (α - 1) * (lf ^ (1 - α) / (1 - α)) := by gcongr
    _ = (lf ^ (α - 1) * lf ^ (1 - α)) / (1 - α) := by ring
    _ = 1 / (1 - α) := by
        rw [← Real.rpow_add hlf, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]

private lemma trunc_scale_right {α lf L : ℝ} (hα : α < 1) (hlf : 0 < lf) :
    ∀ x ∈ Ioo 0 L, lf ^ (α - 1) * ((min L (x + lf) - x) ^ (1 - α) / (1 - α)) ≤
      1 / (1 - α) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hbx : min L (x + lf) - x ≤ lf := by linarith [min_le_right L (x + lf)]
  have hbx0 : 0 ≤ min L (x + lf) - x := sub_nonneg.mpr (le_min hx.2.le (by linarith))
  have hrpow : (min L (x + lf) - x) ^ (1 - α) ≤ lf ^ (1 - α) :=
    Real.rpow_le_rpow hbx0 hbx h1α.le
  calc lf ^ (α - 1) * ((min L (x + lf) - x) ^ (1 - α) / (1 - α))
      ≤ lf ^ (α - 1) * (lf ^ (1 - α) / (1 - α)) := by gcongr
    _ = (lf ^ (α - 1) * lf ^ (1 - α)) / (1 - α) := by ring
    _ = 1 / (1 - α) := by
        rw [← Real.rpow_add hlf, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]

private lemma integral_mul_rieszKernel_eq_symmetric {α lf L : ℝ} {g w : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hg : ContinuousOn g (Icc 0 L)) (hw : ContinuousOn w (Icc 0 L))
    (hg_supp : ∀ x ∉ Ioo lf (L - lf), g x = 0) :
    ∫ x in (0 : ℝ)..L, g x * (((1 - α) / 2 * lf ^ (α - 1)) *
        ((∫ s in Ioo (x - lf) x, (x - s) ^ (-α) * w s) +
          (∫ s in Ioo x (x + lf), (s - x) ^ (-α) * w s))) =
      ∫ s in (0 : ℝ)..L, rieszSymmetricAdjointKernel α lf g s * w s := by
  have hL0 : 0 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hC : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
  let a : ℝ → ℝ := fun x ↦ max 0 (x - lf)
  let b : ℝ → ℝ := fun x ↦ min L (x + lf)
  let c : ℝ → ℝ := fun _ ↦ lf ^ (α - 1)
  have ha_cont : Continuous a := continuous_const.max (continuous_id.sub continuous_const)
  have hb_cont : Continuous b := continuous_const.min (continuous_id.add continuous_const)
  obtain ⟨hL1, hL2, hLeq⟩ := fubini_left_rpow_kernel hL_pos hα hC ha_cont.aemeasurable
    aemeasurable_const (fun x hx ↦ ⟨le_max_left _ _, max_le hx.1.le (by linarith)⟩)
    (fun _ _ ↦ Real.rpow_nonneg hlf.le _) (trunc_scale_left hα hlf) hg hw
  obtain ⟨hR1, hR2, hReq⟩ := fubini_right_rpow_kernel hL_pos hα hC hb_cont.aemeasurable
    aemeasurable_const (fun x hx ↦ ⟨le_min hx.2.le (by linarith), min_le_left _ _⟩)
    (fun _ _ ↦ Real.rpow_nonneg hlf.le _) (trunc_scale_right hα hlf) hg hw
  rw [intervalIntegral.integral_of_le hL0, intervalIntegral.integral_of_le hL0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hLHS : ∫ x in Ioo 0 L, g x * (((1 - α) / 2 * lf ^ (α - 1)) *
        ((∫ s in Ioo (x - lf) x, (x - s) ^ (-α) * w s) +
          (∫ s in Ioo x (x + lf), (s - x) ^ (-α) * w s))) =
      ((1 - α) / 2) * ((∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * w s)) +
        ∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * w s)) := by
    rw [← integral_add hL1 hR1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hxi : x ∈ Ioo lf (L - lf)
    · rw [show a x = x - lf from max_eq_right (by linarith [hxi.1]),
        show b x = x + lf from min_eq_right (by linarith [hxi.2])]
      ring
    · rw [hg_supp x hxi]; ring
  have hRHS : ∫ s in Ioo 0 L, rieszSymmetricAdjointKernel α lf g s * w s =
      ((1 - α) / 2) * ((∫ s in Ioo 0 L,
        (∫ x in Ioo s L, if a x < s then c x * (x - s) ^ (-α) * g x else 0) * w s) +
        ∫ s in Ioo 0 L,
        (∫ x in Ioo 0 s, if s < b x then c x * (s - x) ^ (-α) * g x else 0) * w s) := by
    rw [← integral_add hL2 hR2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hL_int : ∫ x in Ioo s L, (if a x < s then c x * (x - s) ^ (-α) * g x else 0) =
        lf ^ (α - 1) * ∫ x in Ioo s (s + lf), (x - s) ^ (-α) * g x := by
      have heq : (Ioo s L).indicator (fun x ↦ if a x < s then c x * (x - s) ^ (-α) * g x else 0) =
          (Ioo s (s + lf)).indicator (fun x ↦ lf ^ (α - 1) * ((x - s) ^ (-α) * g x)) := by
        ext x
        simp only [Set.indicator_apply]
        dsimp only [a, c]
        by_cases hxi : x ∈ Ioo lf (L - lf)
        · have hxL : x < L := hxi.2.trans (by linarith)
          have hax : max 0 (x - lf) = x - lf := max_eq_right (by linarith [hxi.1])
          by_cases hxs : s < x
          · by_cases h1 : x < s + lf
            · have hcond : max 0 (x - lf) < s := by rw [hax]; linarith
              simp [hxs, hxL, h1, hcond]; ring
            · have hcond : ¬(max 0 (x - lf) < s) := by rw [hax]; linarith
              simp [h1, hcond]
          · simp [hxs]
        · simp [hg_supp x hxi]
      rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
        integral_const_mul]
    have hR_int : ∫ x in Ioo 0 s, (if s < b x then c x * (s - x) ^ (-α) * g x else 0) =
        lf ^ (α - 1) * ∫ x in Ioo (s - lf) s, (s - x) ^ (-α) * g x := by
      have heq : (Ioo 0 s).indicator (fun x ↦ if s < b x then c x * (s - x) ^ (-α) * g x else 0) =
          (Ioo (s - lf) s).indicator (fun x ↦ lf ^ (α - 1) * ((s - x) ^ (-α) * g x)) := by
        ext x
        simp only [Set.indicator_apply]
        dsimp only [b, c]
        by_cases hxi : x ∈ Ioo lf (L - lf)
        · have hx0 : 0 < x := hlf.trans hxi.1
          have hbx : min L (x + lf) = x + lf := min_eq_right (by linarith [hxi.2])
          by_cases hxs : x < s
          · by_cases h1 : s - lf < x
            · have hcond : s < min L (x + lf) := by rw [hbx]; linarith
              simp [hx0, hxs, h1, hcond]; ring
            · have hcond : ¬(s < min L (x + lf)) := by rw [hbx]; linarith
              simp [h1, hcond]
          · simp [hxs]
        · simp [hg_supp x hxi]
      rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
        integral_const_mul]
    rw [hL_int, hR_int, rieszSymmetricAdjointKernel_def]
    ring
  rw [hLHS, hRHS, hLeq, hReq]

/-- **Symmetric-horizon Fubini duality (left support)**: for $\alpha < 1$, $l_f > 0$,
$2 l_f < L$, $g \in C([0, L])$ vanishing outside $(l_f, L - l_f)$, and $u' \in C([0, L])$,
$\int_0^L g(x)\,(D_{l_f, l_f}^\alpha u)(x)\,\mathrm{d}x =
\int_0^L \bigl(\mathcal{K}_{\alpha, l_f}^* g\bigr)(s)\,u'(s)\,\mathrm{d}s$. -/
theorem integral_mul_rieszCaputoDeriv_eq_symmetric {α lf L : ℝ} {g u : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hg : ContinuousOn g (Icc 0 L)) (hu : ContinuousOn (deriv u) (Icc 0 L))
    (hg_supp : ∀ x ∉ Ioo lf (L - lf), g x = 0) :
    ∫ x in (0 : ℝ)..L, g x * rieszCaputoDeriv α lf lf u x =
      ∫ s in (0 : ℝ)..L, rieszSymmetricAdjointKernel α lf g s * deriv u s := by
  have h1 := integral_mul_rieszKernel_eq_symmetric hα hlf hL hg hu hg_supp
  refine Eq.trans ?_ h1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [rieszCaputoDeriv_eq_integral hα]
  simp only [smul_eq_mul]
  ring

private lemma deriv_eq_zero_of_eq_zero_outside {a b : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hsupp : ∀ x ∉ Ioo a b, v x = 0) :
    ∀ x ∉ Ioo a b, deriv v x = 0 := by
  intro x hx
  have hcont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  by_cases hlt : x < a
  · have hzero : v =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦
      hsupp t fun h ↦ not_lt_of_gt h.1 ht
    simpa using hzero.deriv_eq
  · by_cases hgt : b < x
    · have hzero : v =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦
        hsupp t fun h ↦ not_lt_of_gt h.2 ht
      simpa using hzero.deriv_eq
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with hax | hxa
      · rw [← hax]
        have htend : Tendsto (deriv v) (𝓝[<] a) (𝓝 (deriv v a)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hzero : ∀ᶠ t in 𝓝[<] a, deriv v t = 0 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t < a)
          have hz : v =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Iio_mem_nhds ht) fun y hy ↦
            hsupp y fun h ↦ not_lt_of_gt h.1 hy
          simpa using hz.deriv_eq
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))
      · have hxb : x = b := by
          by_contra hne
          exact hx ⟨hxa, lt_of_le_of_ne (not_lt.mp hgt) hne⟩
        rw [hxb]
        have htend : Tendsto (deriv v) (𝓝[>] b) (𝓝 (deriv v b)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hzero : ∀ᶠ t in 𝓝[>] b, deriv v t = 0 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : b < t)
          have hz : v =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy ↦
            hsupp y fun h ↦ not_lt_of_gt h.2 hy
          simpa using hz.deriv_eq
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

/-- **Symmetric-horizon Fubini duality (right support)**: for $\alpha < 1$, $l_f > 0$,
$2 l_f < L$, $g \in C([0, L])$, and $u \in C^1(\mathbb{R})$ vanishing outside $(l_f, L - l_f)$,
$\int_0^L g(x)\,(D_{l_f, l_f}^\alpha u)(x)\,\mathrm{d}x =
\int_0^L \bigl(\mathcal{K}_{\alpha, l_f}^* g\bigr)(s)\,u'(s)\,\mathrm{d}s$. -/
theorem integral_mul_rieszCaputoDeriv_eq_symmetric_of_supp_right {α lf L : ℝ} {g u : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hg : ContinuousOn g (Icc 0 L)) (hu : ContDiff ℝ 1 u)
    (hu_supp : ∀ s ∉ Ioo lf (L - lf), u s = 0) :
    ∫ x in (0 : ℝ)..L, g x * rieszCaputoDeriv α lf lf u x =
      ∫ s in (0 : ℝ)..L, rieszSymmetricAdjointKernel α lf g s * deriv u s := by
  have hL0 : 0 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hC : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
  have hdu_supp : ∀ s ∉ Ioo lf (L - lf), deriv u s = 0 :=
    deriv_eq_zero_of_eq_zero_outside hu hu_supp
  have hdu_cont : ContinuousOn (deriv u) (Icc 0 L) := (hu.continuous_deriv le_rfl).continuousOn
  let a : ℝ → ℝ := fun x ↦ max 0 (x - lf)
  let b : ℝ → ℝ := fun x ↦ min L (x + lf)
  let c : ℝ → ℝ := fun _ ↦ lf ^ (α - 1)
  have ha_cont : Continuous a := continuous_const.max (continuous_id.sub continuous_const)
  have hb_cont : Continuous b := continuous_const.min (continuous_id.add continuous_const)
  obtain ⟨hL1, hL2, hLeq⟩ := fubini_left_rpow_kernel hL_pos hα hC ha_cont.aemeasurable
    aemeasurable_const (fun x hx ↦ ⟨le_max_left _ _, max_le hx.1.le (by linarith)⟩)
    (fun _ _ ↦ Real.rpow_nonneg hlf.le _) (trunc_scale_left hα hlf) hg hdu_cont
  obtain ⟨hR1, hR2, hReq⟩ := fubini_right_rpow_kernel hL_pos hα hC hb_cont.aemeasurable
    aemeasurable_const (fun x hx ↦ ⟨le_min hx.2.le (by linarith), min_le_left _ _⟩)
    (fun _ _ ↦ Real.rpow_nonneg hlf.le _) (trunc_scale_right hα hlf) hg hdu_cont
  rw [intervalIntegral.integral_of_le hL0, intervalIntegral.integral_of_le hL0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hLHS : ∫ x in Ioo 0 L, g x * rieszCaputoDeriv α lf lf u x =
      ((1 - α) / 2) *
        ((∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo (a x) x, (x - s) ^ (-α) * deriv u s)) +
          ∫ x in Ioo 0 L, g x * (c x * ∫ s in Ioo x (b x), (s - x) ^ (-α) * deriv u s)) := by
    rw [← integral_add hL1 hR1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hL_ind : ∫ s in Ioo (x - lf) x, (x - s) ^ (-α) * deriv u s =
        ∫ s in Ioo (a x) x, (x - s) ^ (-α) * deriv u s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      simp only [Set.indicator_apply]
      dsimp only [a]
      by_cases hs : s ∈ Ioo lf (L - lf)
      · have hiff : s ∈ Ioo (x - lf) x ↔ s ∈ Ioo (max 0 (x - lf)) x :=
          ⟨fun h ↦ ⟨max_lt (hlf.trans hs.1) h.1, h.2⟩,
           fun h ↦ ⟨(le_max_right 0 (x - lf)).trans_lt h.1, h.2⟩⟩
        simp [hiff]
      · simp [hdu_supp s hs]
    have hR_ind : ∫ s in Ioo x (x + lf), (s - x) ^ (-α) * deriv u s =
        ∫ s in Ioo x (b x), (s - x) ^ (-α) * deriv u s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      simp only [Set.indicator_apply]
      dsimp only [b]
      by_cases hs : s ∈ Ioo lf (L - lf)
      · have hiff : s ∈ Ioo x (x + lf) ↔ s ∈ Ioo x (min L (x + lf)) :=
          ⟨fun h ↦ ⟨h.1, lt_min (hs.2.trans (by linarith)) h.2⟩,
           fun h ↦ ⟨h.1, h.2.trans_le (min_le_right L (x + lf))⟩⟩
        simp [hiff]
      · simp [hdu_supp s hs]
    rw [rieszCaputoDeriv_eq_integral hα]
    simp only [smul_eq_mul, hL_ind, hR_ind]
    ring
  have hRHS : ∫ s in Ioo 0 L, rieszSymmetricAdjointKernel α lf g s * deriv u s =
      ((1 - α) / 2) * ((∫ s in Ioo 0 L,
        (∫ x in Ioo s L, if a x < s then c x * (x - s) ^ (-α) * g x else 0) * deriv u s) +
        ∫ s in Ioo 0 L,
        (∫ x in Ioo 0 s, if s < b x then c x * (s - x) ^ (-α) * g x else 0) * deriv u s) := by
    rw [← integral_add hL2 hR2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    by_cases hsi : s ∈ Ioo lf (L - lf)
    · have hL_int : ∫ x in Ioo s L, (if a x < s then c x * (x - s) ^ (-α) * g x else 0) =
          lf ^ (α - 1) * ∫ x in Ioo s (s + lf), (x - s) ^ (-α) * g x := by
        have heq : (Ioo s L).indicator (fun x ↦ if a x < s then c x * (x - s) ^ (-α) * g x else 0) =
            (Ioo s (s + lf)).indicator (fun x ↦ lf ^ (α - 1) * ((x - s) ^ (-α) * g x)) := by
          ext x
          simp only [Set.indicator_apply]
          dsimp only [a, c]
          by_cases hxs : s < x
          · have hax : max 0 (x - lf) = x - lf := max_eq_right (by linarith [hsi.1])
            by_cases h1 : x < s + lf
            · have hxL : x < L := by linarith [hsi.2]
              have hcond : max 0 (x - lf) < s := by rw [hax]; linarith
              simp [hxs, hxL, h1, hcond]; ring
            · have hcond : ¬(max 0 (x - lf) < s) := by rw [hax]; linarith
              simp [h1, hcond]
          · simp [hxs]
        rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
          integral_const_mul]
      have hR_int : ∫ x in Ioo 0 s, (if s < b x then c x * (s - x) ^ (-α) * g x else 0) =
          lf ^ (α - 1) * ∫ x in Ioo (s - lf) s, (s - x) ^ (-α) * g x := by
        have heq : (Ioo 0 s).indicator (fun x ↦ if s < b x then c x * (s - x) ^ (-α) * g x else 0) =
            (Ioo (s - lf) s).indicator (fun x ↦ lf ^ (α - 1) * ((s - x) ^ (-α) * g x)) := by
          ext x
          simp only [Set.indicator_apply]
          dsimp only [b, c]
          by_cases hxs : x < s
          · have hbx : min L (x + lf) = x + lf := min_eq_right (by linarith [hsi.2])
            by_cases h1 : s - lf < x
            · have hx0 : 0 < x := by linarith [hsi.1]
              have hcond : s < min L (x + lf) := by rw [hbx]; linarith
              simp [hx0, hxs, h1, hcond]; ring
            · have hcond : ¬(s < min L (x + lf)) := by rw [hbx]; linarith
              simp [h1, hcond]
          · simp [hxs]
        rw [← integral_indicator measurableSet_Ioo, heq, integral_indicator measurableSet_Ioo,
          integral_const_mul]
      rw [hL_int, hR_int, rieszSymmetricAdjointKernel_def]; ring
    · simp [hdu_supp s hsi]
  rw [hLHS, hRHS, hLeq, hReq]

/-- **Integration by parts for $D_{\mathrm{RRL}}^\alpha D_{\mathrm{RC}}^\alpha$**: for
$\alpha < 1$, $l_f > 0$, $2 l_f < L$, $u \in C^2(\mathbb{R})$, and $v \in C^1(\mathbb{R})$
vanishing outside $(l_f, L - l_f)$,
$\int_0^L v(x)\,\bigl(D_{\mathrm{RRL}, l_f, l_f}^\alpha D_{l_f, l_f}^\alpha u\bigr)(x)\,
\mathrm{d}x = -\int_0^L (D_{l_f, l_f}^\alpha u)(x)\,(D_{l_f, l_f}^\alpha v)(x)\,\mathrm{d}x$. -/
theorem integral_mul_rieszRiemannLiouvilleDeriv_eq_neg {α lf L : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hv_supp : ∀ x ∉ Ioo lf (L - lf), v x = 0) :
    ∫ x in (0 : ℝ)..L,
        v x * rieszRiemannLiouvilleDeriv α lf lf (rieszCaputoDeriv α lf lf u) x =
      -∫ x in (0 : ℝ)..L, rieszCaputoDeriv α lf lf u x * rieszCaputoDeriv α lf lf v x := by
  let w : ℝ → ℝ := rieszCaputoDeriv α lf lf u
  have hw : ContDiff ℝ 1 w := contDiff_one_rieszCaputoDeriv hα hlf.le hlf.le hu
  let F : ℝ → ℝ := fun y ↦
    ((1 - α) / 2 * lf ^ (α - 1)) *
      ((∫ s in Ioo (y - lf) y, (y - s) ^ (-α) * w s) +
        (∫ s in Ioo y (y + lf), (s - y) ^ (-α) * w s))
  have hF_deriv : ∀ x, HasDerivAt F (rieszRiemannLiouvilleDeriv α lf lf w x) x := fun x ↦ by
    have h1 := hasDerivAt_leftRieszIntegral hα hlf.le hw (x := x)
    have h2 := hasDerivAt_rightRieszIntegral hα hlf.le hw (x := x)
    have htot := (h1.add h2).const_smul ((1 - α) / 2 * lf ^ (α - 1))
    refine htot.congr_deriv ?_
    rw [rieszRiemannLiouvilleDeriv_def, h1.deriv, h2.deriv]
    simp only [smul_eq_mul]
    ring
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hF'_eq : ∀ x, rieszRiemannLiouvilleDeriv α lf lf w x = rieszCaputoDeriv α lf lf w x :=
    fun x ↦ rieszRiemannLiouvilleDeriv_eq_rieszCaputoDeriv hα hlf.le hlf.le hw x
  have hF'_cont : Continuous (fun x ↦ rieszRiemannLiouvilleDeriv α lf lf w x) := by
    simp_rw [hF'_eq]
    exact continuous_rieszCaputoDeriv hα hlf.le hlf.le hw
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := v) (v := F) (u' := deriv v) (v' := fun x ↦ rieszRiemannLiouvilleDeriv α lf lf w x)
    (a := 0) (b := L) hv.continuous.continuousOn hF_cont.continuousOn
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt) (fun x _ ↦ hF_deriv x)
    ((hv.continuous_deriv le_rfl).intervalIntegrable 0 L) (hF'_cont.intervalIntegrable 0 L)
  have hv0 : v 0 = 0 := hv_supp 0 fun h ↦ by linarith [h.1]
  have hvL : v L = 0 := hv_supp L fun h ↦ by linarith [h.2]
  rw [hv0, hvL, zero_mul, zero_mul, sub_self, zero_sub] at hIBP
  have hdv_supp : ∀ x ∉ Ioo lf (L - lf), deriv v x = 0 :=
    deriv_eq_zero_of_eq_zero_outside hv hv_supp
  have hswap := integral_mul_rieszKernel_eq_symmetric hα hlf hL
    (hv.continuous_deriv le_rfl).continuousOn hw.continuous.continuousOn hdv_supp
  have hadj_eq : ∀ s, rieszSymmetricAdjointKernel α lf (deriv v) s = rieszCaputoDeriv α lf lf v s :=
    fun s ↦ by
      rw [rieszSymmetricAdjointKernel_def, rieszCaputoDeriv_eq_integral hα]
      simp only [smul_eq_mul]
      ring
  have hRHS_eq : ∫ x in (0 : ℝ)..L, deriv v x * F x =
      ∫ s in (0 : ℝ)..L, w s * rieszCaputoDeriv α lf lf v s := by
    refine hswap.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    rw [hadj_eq s, mul_comm]
  exact hIBP.trans (congrArg Neg.neg hRHS_eq)

/-- **Self-adjointness** of $u \mapsto D_{\mathrm{RRL}, l_f, l_f}^\alpha D_{l_f, l_f}^\alpha u$
on $C^2(\mathbb{R})$ functions vanishing outside $(l_f, L - l_f)$. -/
theorem integral_mul_rieszRiemannLiouvilleDeriv_symm {α lf L : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_supp : ∀ x ∉ Ioo lf (L - lf), u x = 0)
    (hv_supp : ∀ x ∉ Ioo lf (L - lf), v x = 0) :
    ∫ x in (0 : ℝ)..L,
        v x * rieszRiemannLiouvilleDeriv α lf lf (rieszCaputoDeriv α lf lf u) x =
      ∫ x in (0 : ℝ)..L,
        u x * rieszRiemannLiouvilleDeriv α lf lf (rieszCaputoDeriv α lf lf v) x := by
  rw [integral_mul_rieszRiemannLiouvilleDeriv_eq_neg hα hlf hL hu (hv.of_le one_le_two) hv_supp,
    integral_mul_rieszRiemannLiouvilleDeriv_eq_neg hα hlf hL hv (hu.of_le one_le_two) hu_supp]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _

/-- **Negative semidefiniteness** of
$u \mapsto D_{\mathrm{RRL}, l_f, l_f}^\alpha D_{l_f, l_f}^\alpha u$ on $C^2(\mathbb{R})$ functions
vanishing outside $(l_f, L - l_f)$ (hence positive semidefiniteness of $-D_{\mathrm{RRL}}^\alpha
D_{\mathrm{RC}}^\alpha$). -/
theorem integral_mul_rieszRiemannLiouvilleDeriv_nonpos {α lf L : ℝ} {u : ℝ → ℝ}
    (hα : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L)
    (hu : ContDiff ℝ 2 u) (hu_supp : ∀ x ∉ Ioo lf (L - lf), u x = 0) :
    ∫ x in (0 : ℝ)..L,
        u x * rieszRiemannLiouvilleDeriv α lf lf (rieszCaputoDeriv α lf lf u) x ≤ 0 := by
  rw [integral_mul_rieszRiemannLiouvilleDeriv_eq_neg hα hlf hL hu (hu.of_le one_le_two) hu_supp]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ mul_self_nonneg _)

end MeasureTheory
