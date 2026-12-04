/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Joint $C^1$ Regularity of Parameter-Dependent Cauchy Integrals

Establishes joint `ContDiffOn ℝ 1` regularity on `U ×ˢ W` for the parameter-dependent Cauchy
integral `(t, w) ↦ ∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z`, where `U` is an open subset of a
real normed space `E`, `hLp : E → Lp ℂ p (volume : Measure ℂ)` (`1 ≤ p ≤ ∞`) is `C¹` on `U`,
`K : Set ℂ` is measurable of finite Lebesgue measure (in particular, compact), and `W : Set ℂ`
is open and disjoint from `K`. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Dynamics.contDiffOn_cauchyIntegral_of_hasFDerivAt`: joint `C¹` regularity on
  `U ×ˢ W` given continuously varying Fréchet derivatives `L t` of `hLp` on `U`.
* `PaperLib.Dynamics.contDiffOn_cauchyIntegral`: joint `C¹` regularity on `U ×ˢ W` from
  `ContDiffOn ℝ 1 hLp U`.
* `PaperLib.Dynamics.contDiffOn_cauchyIntegral_of_isCompact`: specialization to compact `K`.

## References

* L. V. Ahlfors and L. Bers, "Riemann's mapping theorem for variable metrics",
  *Annals of Mathematics* (2) **72** (1960), no. 2, 385–404, DOI `10.2307/1970141`.
* D. Sullivan, "Quasiconformal homeomorphisms and dynamics I. Solution of the Fatou–Julia
  problem on wandering domains", *Annals of Mathematics* (2) **122** (1985), no. 3, 401–418,
  DOI `10.2307/1971308`.
-/

public section

namespace PaperLib.Dynamics

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section CauchyParameterC1

/-! ### Bounded `L¹` pairing on finite-measure sets for `Lp` -/

private lemma norm_setIntegral_mul_le_of_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℝ}
    (hM : 0 ≤ M) {K : Set ℂ} (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    {φ : ℂ → ℂ} (hφm : AEStronglyMeasurable φ (volume.restrict K))
    (hφb : ∀ z ∈ K, ‖φ z‖ ≤ M) (h : Lp ℂ p (volume : Measure ℂ)) :
    IntegrableOn (fun z ↦ φ z * (h : ℂ → ℂ) z) K volume ∧
      ‖∫ z in K, φ z * (h : ℂ → ℂ) z‖ ≤
        M * ((volume K) ^ (1 - 1 / p.toReal)).toReal * ‖h‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hfinite : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
  have hh_K : MemLp (h : ℂ → ℂ) p (volume.restrict K) := (Lp.memLp h).restrict K
  have hh_int : IntegrableOn (h : ℂ → ℂ) K volume := hh_K.integrable hp1
  have hφh_int : IntegrableOn (fun z ↦ φ z * (h : ℂ → ℂ) z) K volume := by
    refine hh_int.norm.const_mul M |>.mono' (hφm.mul hh_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK_meas] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφb z hz) (norm_nonneg _)
  refine ⟨hφh_int, ?_⟩
  have h1 : ‖∫ z in K, φ z * (h : ℂ → ℂ) z‖ ≤ M * ∫ z in K, ‖(h : ℂ → ℂ) z‖ := by
    calc ‖∫ z in K, φ z * (h : ℂ → ℂ) z‖
        ≤ ∫ z in K, ‖φ z * (h : ℂ → ℂ) z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in K, M * ‖(h : ℂ → ℂ) z‖ := by
          refine integral_mono_ae hφh_int.norm (hh_int.norm.const_mul M) ?_
          filter_upwards [ae_restrict_mem hK_meas] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hφb z hz) (norm_nonneg _)
      _ = M * ∫ z in K, ‖(h : ℂ → ℂ) z‖ := integral_const_mul M _
  have h2 : ∫ z in K, ‖(h : ℂ → ℂ) z‖ ≤ ((volume K) ^ (1 - 1 / p.toReal)).toReal * ‖h‖ := by
    have hL1 : ∫ z in K, ‖(h : ℂ → ℂ) z‖ =
        (eLpNorm (h : ℂ → ℂ) 1 (volume.restrict K)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hh_K.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z ↦ norm_nonneg _) hh_int.norm.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun z ↦ ofReal_norm _
    rw [hL1, Lp.norm_def]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
      (f := (h : ℂ → ℂ)) hp1 hh_K.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one] at hle
    have hexp : 0 ≤ 1 - 1 / p.toReal := by
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · have hp1r : (1 : ℝ) ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top hp1
        have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1r (by positivity)
        linarith
    have hle2 : eLpNorm (h : ℂ → ℂ) 1 (volume.restrict K) ≤
        eLpNorm (h : ℂ → ℂ) p volume * (volume K) ^ (1 - 1 / p.toReal) :=
      hle.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
    have hfin : eLpNorm (h : ℂ → ℂ) p volume * (volume K) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.memLp h).eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hexp hK_fin.ne)
    have hto := ENNReal.toReal_mono hfin hle2
    rw [ENNReal.toReal_mul, mul_comm] at hto
    exact hto
  calc ‖∫ z in K, φ z * (h : ℂ → ℂ) z‖
      ≤ M * ∫ z in K, ‖(h : ℂ → ℂ) z‖ := h1
    _ ≤ M * (((volume K) ^ (1 - 1 / p.toReal)).toReal * ‖h‖) :=
        mul_le_mul_of_nonneg_left h2 hM
    _ = M * ((volume K) ^ (1 - 1 / p.toReal)).toReal * ‖h‖ := by ring

/-! ### Kernel difference and Taylor estimates -/

private lemma exists_pos_dist_le_of_disjoint {K W : Set ℂ}
    (hW : IsOpen W) (hWK : Disjoint W K) {w : ℂ} (hw : w ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ball w δ ⊆ W ∧ ∀ z ∈ K, δ ≤ ‖z - w‖ := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW w hw
  refine ⟨δ, hδ_pos, hball, fun z hzK ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : z ∈ ball w δ := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
  exact Set.disjoint_left.mp hWK (hball hmem) hzK

private lemma norm_inv_sub_inv_le {δ : ℝ} (hδ : 0 < δ) {z w w' : ℂ}
    (hw : δ ≤ ‖z - w‖) (hw' : δ / 2 ≤ ‖z - w'‖) :
    ‖(z - w')⁻¹ - (z - w)⁻¹‖ ≤ 2 / δ ^ 2 * ‖w' - w‖ := by
  have h1 : z - w' ≠ 0 := by intro h0; rw [h0, norm_zero] at hw'; linarith
  have h2 : z - w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  have halg : (z - w')⁻¹ - (z - w)⁻¹ = (w' - w) * ((z - w')⁻¹ * (z - w)⁻¹) := by
    field_simp [h1, h2]; ring
  rw [halg, norm_mul, norm_mul, norm_inv, norm_inv]
  have hb1 : ‖z - w'‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (half_pos hδ) hw'
  have hb2 : ‖z - w‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hw
  calc ‖w' - w‖ * (‖z - w'‖⁻¹ * ‖z - w‖⁻¹)
      ≤ ‖w' - w‖ * ((δ / 2)⁻¹ * δ⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (by positivity) (by positivity))
          (norm_nonneg _)
    _ = 2 / δ ^ 2 * ‖w' - w‖ := by field_simp [hδ.ne']

private lemma norm_inv_sub_inv_sub_sq_le {δ : ℝ} (hδ : 0 < δ) {z w dw : ℂ}
    (hw : δ ≤ ‖z - w‖) (hdw : δ / 2 ≤ ‖z - (w + dw)‖) :
    ‖(z - (w + dw))⁻¹ - (z - w)⁻¹ - dw * ((z - w) ^ 2)⁻¹‖ ≤ 2 / δ ^ 3 * ‖dw‖ ^ 2 := by
  have h1 : z - (w + dw) ≠ 0 := by intro h0; rw [h0, norm_zero] at hdw; linarith
  have h2 : z - w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  have halg : (z - (w + dw))⁻¹ - (z - w)⁻¹ - dw * ((z - w) ^ 2)⁻¹ =
      dw ^ 2 * ((z - (w + dw))⁻¹ * ((z - w) ^ 2)⁻¹) := by
    field_simp [h1, h2]; ring
  rw [halg, norm_mul, norm_mul, norm_pow, norm_inv, norm_inv, norm_pow]
  have hb1 : ‖z - (w + dw)‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (half_pos hδ) hdw
  have hb2 : (‖z - w‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hw 2)
  calc ‖dw‖ ^ 2 * (‖z - (w + dw)‖⁻¹ * (‖z - w‖ ^ 2)⁻¹)
      ≤ ‖dw‖ ^ 2 * ((δ / 2)⁻¹ * (δ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (by positivity) (by positivity))
          (sq_nonneg _)
    _ = 2 / δ ^ 3 * ‖dw‖ ^ 2 := by field_simp [hδ.ne']

private lemma norm_sq_inv_sub_sq_inv_le {δ : ℝ} (hδ : 0 < δ) {z w w' : ℂ}
    (hw : δ ≤ ‖z - w‖) (hw' : δ / 2 ≤ ‖z - w'‖) :
    ‖((z - w') ^ 2)⁻¹ - ((z - w) ^ 2)⁻¹‖ ≤ 6 / δ ^ 3 * ‖w' - w‖ := by
  have h1 : z - w' ≠ 0 := by intro h0; rw [h0, norm_zero] at hw'; linarith
  have h2 : z - w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  have halg : ((z - w') ^ 2)⁻¹ - ((z - w) ^ 2)⁻¹ =
      (w' - w) * ((z - w')⁻¹ * ((z - w) ^ 2)⁻¹ + ((z - w') ^ 2)⁻¹ * (z - w)⁻¹) := by
    field_simp [h1, h2]; ring
  rw [halg, norm_mul]
  have hb1 : ‖z - w'‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (half_pos hδ) hw'
  have hb2 : ‖z - w‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hw
  have hb12 : (‖z - w'‖ ^ 2)⁻¹ ≤ ((δ / 2) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (half_pos hδ).le hw' 2)
  have hb22 : (‖z - w‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hw 2)
  have hsum : ‖(z - w')⁻¹ * ((z - w) ^ 2)⁻¹ + ((z - w') ^ 2)⁻¹ * (z - w)⁻¹‖ ≤ 6 / δ ^ 3 := by
    calc _ ≤ ‖(z - w')⁻¹ * ((z - w) ^ 2)⁻¹‖ + ‖((z - w') ^ 2)⁻¹ * (z - w)⁻¹‖ :=
          norm_add_le _ _
      _ = ‖z - w'‖⁻¹ * (‖z - w‖ ^ 2)⁻¹ + (‖z - w'‖ ^ 2)⁻¹ * ‖z - w‖⁻¹ := by
          simp only [norm_mul, norm_inv, norm_pow]
      _ ≤ (δ / 2)⁻¹ * (δ ^ 2)⁻¹ + ((δ / 2) ^ 2)⁻¹ * δ⁻¹ :=
          add_le_add (mul_le_mul hb1 hb22 (by positivity) (by positivity))
            (mul_le_mul hb12 hb2 (by positivity) (by positivity))
      _ = 6 / δ ^ 3 := by field_simp [hδ.ne']; ring
  calc ‖w' - w‖ * _ ≤ ‖w' - w‖ * (6 / δ ^ 3) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 6 / δ ^ 3 * ‖w' - w‖ := by ring

/-! ### Joint differential and `C¹` regularity of parameter-dependent Cauchy integrals -/

private noncomputable def cauchyIntegralDF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set ℂ} (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hLp : E → Lp ℂ p (volume : Measure ℂ))
    (L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ)))
    (q : E × ℂ) : (E × ℂ) →L[ℝ] ℂ :=
  let V_K : ℝ := ((volume K) ^ (1 - 1 / p.toReal)).toReal
  @dite _ (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ ‖z - q.2‖) (Classical.propDecidable _) (fun hq ↦
    let δ : ℝ := hq.choose
    have hδ : 0 < δ := hq.choose_spec.1
    have hdist : ∀ z ∈ K, δ ≤ ‖z - q.2‖ := hq.choose_spec.2
    have hker1m : AEStronglyMeasurable (fun z : ℂ ↦ (z - q.2)⁻¹) (volume.restrict K) :=
      ((measurable_id.sub measurable_const).inv).aestronglyMeasurable
    have hker1b : ∀ z ∈ K, ‖(z - q.2)⁻¹‖ ≤ δ⁻¹ := fun z hz ↦ by
      rw [norm_inv]; exact inv_anti₀ hδ (hdist z hz)
    let I_t : Lp ℂ p (volume : Measure ℂ) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun h ↦ ∫ z in K, (z - q.2)⁻¹ * (h : ℂ → ℂ) z
          map_add' := fun h₁ h₂ ↦ by
            have hi1 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ.le) hK_meas hK_fin
              hker1m hker1b h₁).1
            have hi2 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ.le) hK_meas hK_fin
              hker1m hker1b h₂).1
            rw [← integral_add hi1 hi2]
            refine setIntegral_congr_ae hK_meas ?_
            filter_upwards [Lp.coeFn_add h₁ h₂] with z hz _
            rw [hz, Pi.add_apply, mul_add]
          map_smul' := fun c h ↦ by
            dsimp only [RingHom.id_apply]
            have hceq : (∫ z in K, (z - q.2)⁻¹ *
                  ((c • h : Lp ℂ p (volume : Measure ℂ)) : ℂ → ℂ) z) =
                ∫ z in K, c • ((z - q.2)⁻¹ * (h : ℂ → ℂ) z) := by
              refine setIntegral_congr_ae hK_meas ?_
              filter_upwards [Lp.coeFn_smul c h] with z hz _
              rw [hz, Pi.smul_apply, mul_smul_comm]
            rw [hceq, integral_smul] }
        (δ⁻¹ * V_K)
        (fun h ↦ (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ.le) hK_meas hK_fin
          hker1m hker1b h).2)
    let c_w : ℂ := ∫ z in K, ((z - q.2) ^ 2)⁻¹ * (hLp q.1 : ℂ → ℂ) z
    let D_w : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ c_w 1
    (I_t.comp (L q.1)).comp (ContinuousLinearMap.fst ℝ E ℂ) +
      D_w.comp (ContinuousLinearMap.snd ℝ E ℂ)) (fun _ ↦ 0)

private lemma cauchyIntegralDF_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set ℂ} (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)}
    {L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ))}
    {q : E × ℂ} (hq : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ ‖z - q.2‖) (dp : E × ℂ) :
    cauchyIntegralDF hK_meas hK_fin hLp L q dp =
      (∫ z in K, (z - q.2)⁻¹ * (L q.1 dp.1 : ℂ → ℂ) z) +
        dp.2 * ∫ z in K, ((z - q.2) ^ 2)⁻¹ * (hLp q.1 : ℂ → ℂ) z := by
  dsimp only [cauchyIntegralDF]
  simp only [hq, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.mulLeftRight_apply, mul_one, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_apply]
  rw [mul_comm dp.2]

private lemma hasFDerivAt_cauchyIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K W : Set ℂ}
    (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)}
    {L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ))}
    {t : E} {w : ℂ} (hw : w ∈ W) (hhLp_fderiv : HasFDerivAt hLp (L t) t) :
    HasFDerivAt (fun x : E × ℂ ↦ ∫ z in K, (z - x.2)⁻¹ * (hLp x.1 : ℂ → ℂ) z)
      (cauchyIntegralDF hK_meas hK_fin hLp L (t, w)) (t, w) := by
  obtain ⟨δ, hδ_pos, _hball, hdist⟩ := exists_pos_dist_le_of_disjoint hW hWK hw
  let V_K : ℝ := ((volume K) ^ (1 - 1 / p.toReal)).toReal
  have hVK_nn : 0 ≤ V_K := ENNReal.toReal_nonneg
  have hker1 : ∀ {w₀ : ℂ} {δ₀ : ℝ}, 0 < δ₀ → (∀ z ∈ K, δ₀ ≤ ‖z - w₀‖) →
      AEStronglyMeasurable (fun z : ℂ ↦ (z - w₀)⁻¹) (volume.restrict K) ∧
        ∀ z ∈ K, ‖(z - w₀)⁻¹‖ ≤ δ₀⁻¹ := fun {w₀ δ₀} hδ₀ hd₀ ↦
    ⟨((measurable_id.sub measurable_const).inv).aestronglyMeasurable, fun z hz ↦ by
      rw [norm_inv]; exact inv_anti₀ hδ₀ (hd₀ z hz)⟩
  have hker2 : AEStronglyMeasurable (fun z : ℂ ↦ ((z - w) ^ 2)⁻¹) (volume.restrict K) ∧
      ∀ z ∈ K, ‖((z - w) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := by
    refine ⟨(((measurable_id.sub measurable_const).pow_const 2).inv).aestronglyMeasurable,
      fun z hz ↦ ?_⟩
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ_pos.le (hdist z hz) 2)
  let DF := cauchyIntegralDF hK_meas hK_fin hLp L
  have hq_sep : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z ∈ K, δ₀ ≤ ‖z - w‖ := ⟨δ, hδ_pos, hdist⟩
  have hDF_apply : ∀ dp : E × ℂ,
      DF (t, w) dp = (∫ z in K, (z - w)⁻¹ * (L t dp.1 : ℂ → ℂ) z) +
        dp.2 * ∫ z in K, ((z - w) ^ 2)⁻¹ * (hLp t : ℂ → ℂ) z := fun dp ↦
    cauchyIntegralDF_apply hK_meas hK_fin hq_sep dp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := ε / (3 * (δ⁻¹ * V_K + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have h_o1 := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    hhLp_fderiv) hη_pos
  have h_o2 := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    hhLp_fderiv) zero_lt_one
  let C_h : ℝ := 1 + ‖L t‖
  let M_h : ℝ := ‖hLp t‖
  let C₂ : ℝ := (2 / δ ^ 2) * V_K * C_h + (2 / δ ^ 3) * V_K * M_h
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hsmall : Metric.ball (0 : E × ℂ) (min (δ / 2) (ε / (3 * (C₂ + 1)))) ∈ 𝓝 (0 : E × ℂ) :=
    Metric.ball_mem_nhds _ (lt_min (half_pos hδ_pos) (div_pos hε (by positivity)))
  have hprod_nbhd :
      ({dt : E | ‖hLp (t + dt) - hLp t - L t dt‖ ≤ η * ‖dt‖} ∩
        {dt : E | ‖hLp (t + dt) - hLp t - L t dt‖ ≤ 1 * ‖dt‖}) ×ˢ (Set.univ : Set ℂ) ∈
        𝓝 (0 : E × ℂ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Filter.inter_mem h_o1 h_o2) Filter.univ_mem
  filter_upwards [Filter.inter_mem hprod_nbhd hsmall] with ⟨dt, dw⟩
    ⟨⟨⟨hdt_o1, hdt_o2⟩, _⟩, hsm⟩
  have hdp_lt : ‖(dt, dw)‖ < min (δ / 2) (ε / (3 * (C₂ + 1))) := by
    simpa [Metric.mem_ball, dist_zero_right] using hsm
  have hdw_le_half : ‖dw‖ ≤ δ / 2 :=
    (le_max_right ‖dt‖ ‖dw‖).trans (hdp_lt.le.trans (min_le_left _ _))
  have hdp_lt_ε : ‖(dt, dw)‖ < ε / (3 * (C₂ + 1)) := hdp_lt.trans_le (min_le_right _ _)
  have hdt_le : ‖dt‖ ≤ ‖(dt, dw)‖ := le_max_left _ _
  have hdw_le : ‖dw‖ ≤ ‖(dt, dw)‖ := le_max_right _ _
  have hzw_dw : ∀ z ∈ K, δ / 2 ≤ ‖z - (w + dw)‖ := fun z hz ↦ by
    have h1 := hdist z hz
    have h2 : z - w = (z - (w + dw)) + dw := by ring
    have h3 : ‖z - w‖ ≤ ‖z - (w + dw)‖ + ‖dw‖ := by rw [h2]; exact norm_add_le _ _
    linarith
  have hk1_w := hker1 hδ_pos hdist
  have hk1_wdw := hker1 (half_pos hδ_pos) hzw_dw
  have hkd_m : AEStronglyMeasurable (fun z : ℂ ↦ (z - (w + dw))⁻¹ - (z - w)⁻¹)
      (volume.restrict K) := hk1_wdw.1.sub hk1_w.1
  have hkd_b : ∀ z ∈ K, ‖(z - (w + dw))⁻¹ - (z - w)⁻¹‖ ≤ 2 / δ ^ 2 * ‖dw‖ := fun z hz ↦ by
    simpa [add_sub_cancel_left] using norm_inv_sub_inv_le hδ_pos (hdist z hz) (hzw_dw z hz)
  have hkr_m : AEStronglyMeasurable
      (fun z : ℂ ↦ (z - (w + dw))⁻¹ - (z - w)⁻¹ - dw * ((z - w) ^ 2)⁻¹)
      (volume.restrict K) := hkd_m.sub (hker2.1.const_mul dw)
  have hkr_b : ∀ z ∈ K,
      ‖(z - (w + dw))⁻¹ - (z - w)⁻¹ - dw * ((z - w) ^ 2)⁻¹‖ ≤ 2 / δ ^ 3 * ‖dw‖ ^ 2 :=
    fun z hz ↦ norm_inv_sub_inv_sub_sq_le hδ_pos (hdist z hz) (hzw_dw z hz)
  let u₁ : Lp ℂ p (volume : Measure ℂ) := hLp (t + dt) - hLp t - L t dt
  let u₂ : Lp ℂ p (volume : Measure ℂ) := hLp (t + dt) - hLp t
  set I₁ := ∫ z in K, (z - w)⁻¹ * (u₁ : ℂ → ℂ) z
  set I₂ := ∫ z in K, ((z - (w + dw))⁻¹ - (z - w)⁻¹) * (u₂ : ℂ → ℂ) z
  set I₃ := ∫ z in K, ((z - (w + dw))⁻¹ - (z - w)⁻¹ - dw * ((z - w) ^ 2)⁻¹) *
    (hLp t : ℂ → ℂ) z
  have herr_eq : (∫ z in K, (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z) -
      (∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z) - DF (t, w) (dt, dw) = I₁ + I₂ + I₃ := by
    have hi_a := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr (half_pos hδ_pos).le)
      hK_meas hK_fin hk1_wdw.1 hk1_wdw.2 (hLp (t + dt))).1
    have hi_b := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
      hK_meas hK_fin hk1_w.1 hk1_w.2 (hLp t)).1
    have hi_c := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
      hK_meas hK_fin hk1_w.1 hk1_w.2 (L t dt)).1
    have hi_d := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr (by positivity : 0 ≤ δ ^ 2))
      hK_meas hK_fin hker2.1 hker2.2 (hLp t)).1
    have hi_1 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
      hK_meas hK_fin hk1_w.1 hk1_w.2 u₁).1
    have hi_2 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 2 / δ ^ 2 * ‖dw‖)
      hK_meas hK_fin hkd_m hkd_b u₂).1
    have hi_3 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 2 / δ ^ 3 * ‖dw‖ ^ 2)
      hK_meas hK_fin hkr_m hkr_b (hLp t)).1
    have hi_ab : IntegrableOn (fun z ↦ (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z -
        (z - w)⁻¹ * (hLp t : ℂ → ℂ) z) K volume := hi_a.sub hi_b
    have hi_abc : IntegrableOn (fun z ↦ (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z -
        (z - w)⁻¹ * (hLp t : ℂ → ℂ) z - (z - w)⁻¹ * (L t dt : ℂ → ℂ) z) K volume :=
      hi_ab.sub hi_c
    have hi_12 : IntegrableOn (fun z ↦ (z - w)⁻¹ * (u₁ : ℂ → ℂ) z +
        ((z - (w + dw))⁻¹ - (z - w)⁻¹) * (u₂ : ℂ → ℂ) z) K volume := hi_1.add hi_2
    rw [hDF_apply (dt, dw)]
    have hlin : (∫ z in K, (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z) -
        (∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z) -
        ((∫ z in K, (z - w)⁻¹ * (L t dt : ℂ → ℂ) z) +
          dw * ∫ z in K, ((z - w) ^ 2)⁻¹ * (hLp t : ℂ → ℂ) z) =
        (∫ z in K, (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z) -
          (∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z) -
          (∫ z in K, (z - w)⁻¹ * (L t dt : ℂ → ℂ) z) -
          dw * (∫ z in K, ((z - w) ^ 2)⁻¹ * (hLp t : ℂ → ℂ) z) := by ring
    rw [hlin]
    dsimp only [I₁, I₂, I₃]
    rw [← integral_const_mul, ← integral_sub hi_a hi_b, ← integral_sub hi_ab hi_c,
      ← integral_sub hi_abc (hi_d.const_mul dw),
      ← integral_add hi_1 hi_2, ← integral_add hi_12 hi_3]
    refine setIntegral_congr_ae hK_meas ?_
    filter_upwards [Lp.coeFn_sub (hLp (t + dt) - hLp t) (L t dt),
      Lp.coeFn_sub (hLp (t + dt)) (hLp t)] with z hz1 hz2 _
    dsimp only [u₁, u₂]
    rw [hz1, Pi.sub_apply, hz2, Pi.sub_apply]; ring
  have hI1 : ‖I₁‖ ≤ δ⁻¹ * V_K * (η * ‖(dt, dw)‖) := by
    have h1 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
      hK_meas hK_fin hk1_w.1 hk1_w.2 u₁).2
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hdt_o1.trans (mul_le_mul_of_nonneg_left hdt_le hη_pos.le)) (by positivity))
  have hI2 : ‖I₂‖ ≤ (2 / δ ^ 2) * V_K * C_h * ‖(dt, dw)‖ ^ 2 := by
    have h1 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 2 / δ ^ 2 * ‖dw‖)
      hK_meas hK_fin hkd_m hkd_b u₂).2
    have h2 : ‖u₂‖ ≤ C_h * ‖dt‖ := by
      have hu1_le : ‖u₁‖ ≤ 1 * ‖dt‖ := hdt_o2
      have htri : ‖u₂‖ ≤ ‖u₁‖ + ‖L t dt‖ := by
        have hu : u₂ = u₁ + L t dt := by simp [u₁, u₂]
        rw [hu]
        exact norm_add_le u₁ (L t dt)
      have hLdt : ‖L t dt‖ ≤ ‖L t‖ * ‖dt‖ := (L t).le_opNorm dt
      calc ‖u₂‖ ≤ ‖u₁‖ + ‖L t dt‖ := htri
        _ ≤ 1 * ‖dt‖ + ‖L t‖ * ‖dt‖ := add_le_add hu1_le hLdt
        _ = C_h * ‖dt‖ := by dsimp only [C_h]; ring
    have hmul : ‖dw‖ * ‖dt‖ ≤ ‖(dt, dw)‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hdw_le hdt_le (norm_nonneg _) (norm_nonneg _)
    calc ‖I₂‖ ≤ 2 / δ ^ 2 * ‖dw‖ * V_K * (C_h * ‖dt‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (2 / δ ^ 2 * V_K * C_h) * (‖dw‖ * ‖dt‖) := by ring
      _ ≤ (2 / δ ^ 2 * V_K * C_h) * ‖(dt, dw)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 / δ ^ 2 * V_K * C_h * ‖(dt, dw)‖ ^ 2 := by ring
  have hI3 : ‖I₃‖ ≤ (2 / δ ^ 3) * V_K * M_h * ‖(dt, dw)‖ ^ 2 := by
    have h1 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 2 / δ ^ 3 * ‖dw‖ ^ 2)
      hK_meas hK_fin hkr_m hkr_b (hLp t)).2
    have hsq : ‖dw‖ ^ 2 ≤ ‖(dt, dw)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdw_le 2
    calc ‖I₃‖ ≤ 2 / δ ^ 3 * ‖dw‖ ^ 2 * V_K * M_h := h1
      _ = (2 / δ ^ 3 * V_K * M_h) * ‖dw‖ ^ 2 := by ring
      _ ≤ (2 / δ ^ 3 * V_K * M_h) * ‖(dt, dw)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 / δ ^ 3 * V_K * M_h * ‖(dt, dw)‖ ^ 2 := by ring
  change ‖(∫ z in K, (z - (w + dw))⁻¹ * (hLp (t + dt) : ℂ → ℂ) z) -
      (∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z) - DF (t, w) (dt, dw)‖ ≤ ε * ‖(dt, dw)‖
  rw [herr_eq]
  have htri : ‖I₁ + I₂ + I₃‖ ≤ δ⁻¹ * V_K * (η * ‖(dt, dw)‖) +
      (2 / δ ^ 2) * V_K * C_h * ‖(dt, dw)‖ ^ 2 + (2 / δ ^ 3) * V_K * M_h * ‖(dt, dw)‖ ^ 2 := by
    linarith [norm_add_le (I₁ + I₂) I₃, norm_add_le I₁ I₂, hI1, hI2, hI3]
  have hterm1 : δ⁻¹ * V_K * η ≤ ε / 3 := by
    have hpos : (0 : ℝ) < 3 * (δ⁻¹ * V_K + 1) := by positivity
    have h1 : (δ⁻¹ * V_K) * η ≤ (δ⁻¹ * V_K + 1) * η := by nlinarith [hη_pos]
    have h2 : (δ⁻¹ * V_K + 1) * η = ε / 3 := by dsimp only [η]; field_simp [hpos.ne']
    linarith
  have hterm2 : C₂ * ‖(dt, dw)‖ ≤ ε / 3 := by
    have h1 : (C₂ + 1) * ‖(dt, dw)‖ < ε / 3 := by
      have hlt := (lt_div_iff₀' (by positivity : 0 < 3 * (C₂ + 1))).mp hdp_lt_ε
      linarith
    nlinarith [norm_nonneg (dt, dw)]
  calc ‖I₁ + I₂ + I₃‖
      ≤ δ⁻¹ * V_K * (η * ‖(dt, dw)‖) + (2 / δ ^ 2) * V_K * C_h * ‖(dt, dw)‖ ^ 2 +
          (2 / δ ^ 3) * V_K * M_h * ‖(dt, dw)‖ ^ 2 := htri
    _ = (δ⁻¹ * V_K * η + C₂ * ‖(dt, dw)‖) * ‖(dt, dw)‖ := by dsimp only [C₂]; ring
    _ ≤ (ε / 3 + ε / 3) * ‖(dt, dw)‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (norm_nonneg _)
    _ ≤ ε * ‖(dt, dw)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma continuousOn_cauchyIntegralDF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} {K W : Set ℂ}
    (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)}
    {L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ))}
    (hhLp_cont : ContinuousOn hLp U)
    (hL_cont : ContinuousOn L U) :
    ContinuousOn (cauchyIntegralDF hK_meas hK_fin hLp L) (U ×ˢ W) := by
  let V_K : ℝ := ((volume K) ^ (1 - 1 / p.toReal)).toReal
  have hVK_nn : 0 ≤ V_K := ENNReal.toReal_nonneg
  have hker1 : ∀ {w₀ : ℂ} {δ₀ : ℝ}, 0 < δ₀ → (∀ z ∈ K, δ₀ ≤ ‖z - w₀‖) →
      AEStronglyMeasurable (fun z : ℂ ↦ (z - w₀)⁻¹) (volume.restrict K) ∧
        ∀ z ∈ K, ‖(z - w₀)⁻¹‖ ≤ δ₀⁻¹ := fun {w₀ δ₀} hδ₀ hd₀ ↦
    ⟨((measurable_id.sub measurable_const).inv).aestronglyMeasurable, fun z hz ↦ by
      rw [norm_inv]; exact inv_anti₀ hδ₀ (hd₀ z hz)⟩
  have hker2 : ∀ {w₀ : ℂ} {δ₀ : ℝ}, 0 < δ₀ → (∀ z ∈ K, δ₀ ≤ ‖z - w₀‖) →
      AEStronglyMeasurable (fun z : ℂ ↦ ((z - w₀) ^ 2)⁻¹) (volume.restrict K) ∧
        ∀ z ∈ K, ‖((z - w₀) ^ 2)⁻¹‖ ≤ (δ₀ ^ 2)⁻¹ := fun {w₀ δ₀} hδ₀ hd₀ ↦ by
    refine ⟨(((measurable_id.sub measurable_const).pow_const 2).inv).aestronglyMeasurable,
      fun z hz ↦ ?_⟩
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ₀.le (hd₀ z hz) 2)
  let DF := cauchyIntegralDF hK_meas hK_fin hLp L
  change ContinuousOn DF (U ×ˢ W)
  intro ⟨t, w⟩ ⟨ht, hw⟩
  obtain ⟨δ, hδ_pos, _hball, hdist⟩ := exists_pos_dist_le_of_disjoint hW hWK hw
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hL_c := Metric.continuousWithinAt_iff.mp (hL_cont t ht)
  have hh_c := Metric.continuousWithinAt_iff.mp (hhLp_cont t ht)
  let ηL : ℝ := ε / (8 * (δ⁻¹ * V_K + 1))
  let ηh : ℝ := ε / (8 * ((δ ^ 2)⁻¹ * V_K + 1))
  obtain ⟨rL, hrL_pos, hrL⟩ := hL_c (min ηL 1) (lt_min (div_pos hε (by positivity)) zero_lt_one)
  obtain ⟨rh, hrh_pos, hrh⟩ := hh_c (min ηh 1) (lt_min (div_pos hε (by positivity)) zero_lt_one)
  let M_L : ℝ := ‖L t‖ + 1
  let M_h : ℝ := ‖hLp t‖ + 1
  have hM_L_nn : 0 ≤ M_L := by positivity
  have hM_h_nn : 0 ≤ M_h := by positivity
  let C_w : ℝ := (2 / δ ^ 2) * V_K * M_L + (6 / δ ^ 3) * V_K * M_h
  have hC_w_nn : 0 ≤ C_w := by positivity
  let r₀ : ℝ := min rL (min rh (min (δ / 2) (ε / (4 * (C_w + 1)))))
  refine ⟨r₀, lt_min hrL_pos (lt_min hrh_pos (lt_min (half_pos hδ_pos)
    (div_pos hε (by positivity)))), ?_⟩
  rintro ⟨s, w'⟩ ⟨hs, hw'⟩ hdist_sw
  have hdist_rL : dist s t < rL :=
    (le_max_left (dist s t) (dist w' w)).trans_lt (hdist_sw.trans_le (min_le_left _ _))
  have hdist_rh : dist s t < rh :=
    (le_max_left (dist s t) (dist w' w)).trans_lt
      (hdist_sw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_half : ‖w' - w‖ ≤ δ / 2 := by
    have hw_le : dist w' w ≤ δ / 2 :=
      (le_max_right (dist s t) (dist w' w)).trans
        (hdist_sw.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))))
    simpa [dist_eq_norm] using hw_le
  have hdist_C : dist (s, w') (t, w) < ε / (4 * (C_w + 1)) :=
    hdist_sw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL_diff_min : ‖L s - L t‖ < min ηL 1 := by simpa [dist_eq_norm] using hrL hs hdist_rL
  have hL_diff : ‖L s - L t‖ < ηL := hL_diff_min.trans_le (min_le_left _ _)
  have hL_norm : ‖L s‖ ≤ M_L := by
    have htri : ‖L s‖ ≤ ‖L t‖ + ‖L s - L t‖ := by
      have hls : L s = L t + (L s - L t) := by abel
      nth_rw 1 [hls]; exact norm_add_le (L t) (L s - L t)
    have hlt1 : ‖L s - L t‖ ≤ 1 := (hL_diff_min.trans_le (min_le_right _ _)).le
    dsimp only [M_L]; linarith
  have hh_diff_min : ‖hLp s - hLp t‖ < min ηh 1 := by
    simpa [dist_eq_norm] using hrh hs hdist_rh
  have hh_diff : ‖hLp s - hLp t‖ < ηh := hh_diff_min.trans_le (min_le_left _ _)
  have hh_norm : ‖hLp s‖ ≤ M_h := by
    have htri : ‖hLp s‖ ≤ ‖hLp t‖ + ‖hLp s - hLp t‖ := by
      have hhs : hLp s = hLp t + (hLp s - hLp t) := by abel
      nth_rw 1 [hhs]; exact norm_add_le (hLp t) (hLp s - hLp t)
    have hlt1 : ‖hLp s - hLp t‖ ≤ 1 := (hh_diff_min.trans_le (min_le_right _ _)).le
    dsimp only [M_h]; linarith
  have hzw' : ∀ z ∈ K, δ / 2 ≤ ‖z - w'‖ := fun z hz ↦ by
    have h1 := hdist z hz
    have h2 : z - w = (z - w') + (w' - w) := by ring
    have h3 : ‖z - w‖ ≤ ‖z - w'‖ + ‖w' - w‖ := by rw [h2]; exact norm_add_le _ _
    linarith
  have hq_t : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z ∈ K, δ₀ ≤ ‖z - w‖ := ⟨δ, hδ_pos, hdist⟩
  have hq_s : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z ∈ K, δ₀ ≤ ‖z - w'‖ := ⟨δ / 2, half_pos hδ_pos, hzw'⟩
  have hk1_w := hker1 hδ_pos hdist
  have hk1_w' := hker1 (half_pos hδ_pos) hzw'
  have hk2_w := hker2 hδ_pos hdist
  have hk2_w' := hker2 (half_pos hδ_pos) hzw'
  rw [dist_eq_norm]
  have hnorm_le : ‖DF (s, w') - DF (t, w)‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨dt, dw⟩ ↦ ?_
    have hdt_le : ‖dt‖ ≤ ‖(dt, dw)‖ := le_max_left _ _
    have hdw_le : ‖dw‖ ≤ ‖(dt, dw)‖ := le_max_right _ _
    have hww'_le : ‖w' - w‖ ≤ dist (s, w') (t, w) := by simp [dist_eq_norm]
    change ‖DF (s, w') (dt, dw) - DF (t, w) (dt, dw)‖ ≤ ε / 2 * ‖(dt, dw)‖
    rw [cauchyIntegralDF_apply hK_meas hK_fin hq_s (dt, dw),
      cauchyIntegralDF_apply hK_meas hK_fin hq_t (dt, dw)]
    let dL : Lp ℂ p (volume : Measure ℂ) := L s dt - L t dt
    let dh : Lp ℂ p (volume : Measure ℂ) := hLp s - hLp t
    set J₁ := ∫ z in K, (z - w)⁻¹ * (dL : ℂ → ℂ) z
    set J₂ := ∫ z in K, ((z - w')⁻¹ - (z - w)⁻¹) * (L s dt : ℂ → ℂ) z
    set J₃ := ∫ z in K, ((z - w) ^ 2)⁻¹ * (dh : ℂ → ℂ) z
    set J₄ := ∫ z in K, (((z - w') ^ 2)⁻¹ - ((z - w) ^ 2)⁻¹) * (hLp s : ℂ → ℂ) z
    have hsub_eq :
        ((∫ z in K, (z - w')⁻¹ * (L s dt : ℂ → ℂ) z) +
          dw * ∫ z in K, ((z - w') ^ 2)⁻¹ * (hLp s : ℂ → ℂ) z) -
        ((∫ z in K, (z - w)⁻¹ * (L t dt : ℂ → ℂ) z) +
          dw * ∫ z in K, ((z - w) ^ 2)⁻¹ * (hLp t : ℂ → ℂ) z) =
        (J₁ + J₂) + dw * (J₃ + J₄) := by
      have hia := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr (half_pos hδ_pos).le)
        hK_meas hK_fin hk1_w'.1 hk1_w'.2 (L s dt)).1
      have hib := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
        hK_meas hK_fin hk1_w.1 hk1_w.2 (L t dt)).1
      have hic := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
        hK_meas hK_fin hk1_w.1 hk1_w.2 dL).1
      have hid := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
        hK_meas hK_fin hk1_w.1 hk1_w.2 (L s dt)).1
      have hi_ad : IntegrableOn (fun z ↦ ((z - w')⁻¹ - (z - w)⁻¹) * (L s dt : ℂ → ℂ) z)
          K volume := by
        have hsub := hia.sub hid
        refine hsub.congr (Eventually.of_forall fun z ↦ ?_)
        dsimp only [Pi.sub_apply]; ring
      have h1eq : (∫ z in K, (z - w')⁻¹ * (L s dt : ℂ → ℂ) z) -
          (∫ z in K, (z - w)⁻¹ * (L t dt : ℂ → ℂ) z) = J₁ + J₂ := by
        dsimp only [J₁, J₂]
        rw [← integral_sub hia hib, ← integral_add hic hi_ad]
        refine setIntegral_congr_ae hK_meas ?_
        filter_upwards [Lp.coeFn_sub (L s dt) (L t dt)] with z hz _
        dsimp only [dL]; rw [hz, Pi.sub_apply]; ring
      have hie := (norm_setIntegral_mul_le_of_Lp
        (inv_nonneg.mpr (by positivity : 0 ≤ (δ / 2) ^ 2))
        hK_meas hK_fin hk2_w'.1 hk2_w'.2 (hLp s)).1
      have hif := (norm_setIntegral_mul_le_of_Lp
        (inv_nonneg.mpr (by positivity : 0 ≤ δ ^ 2))
        hK_meas hK_fin hk2_w.1 hk2_w.2 (hLp t)).1
      have hig := (norm_setIntegral_mul_le_of_Lp
        (inv_nonneg.mpr (by positivity : 0 ≤ δ ^ 2))
        hK_meas hK_fin hk2_w.1 hk2_w.2 dh).1
      have hih := (norm_setIntegral_mul_le_of_Lp
        (inv_nonneg.mpr (by positivity : 0 ≤ δ ^ 2))
        hK_meas hK_fin hk2_w.1 hk2_w.2 (hLp s)).1
      have hi_eh : IntegrableOn (fun z ↦ (((z - w') ^ 2)⁻¹ - ((z - w) ^ 2)⁻¹) *
          (hLp s : ℂ → ℂ) z) K volume := by
        have hsub := hie.sub hih
        refine hsub.congr (Eventually.of_forall fun z ↦ ?_)
        dsimp only [Pi.sub_apply]; ring
      have h2eq : (∫ z in K, ((z - w') ^ 2)⁻¹ * (hLp s : ℂ → ℂ) z) -
          (∫ z in K, ((z - w) ^ 2)⁻¹ * (hLp t : ℂ → ℂ) z) = J₃ + J₄ := by
        dsimp only [J₃, J₄]
        rw [← integral_sub hie hif, ← integral_add hig hi_eh]
        refine setIntegral_congr_ae hK_meas ?_
        filter_upwards [Lp.coeFn_sub (hLp s) (hLp t)] with z hz _
        dsimp only [dh]; rw [hz, Pi.sub_apply]; ring
      linear_combination h1eq + dw * h2eq
    rw [hsub_eq]
    have hJ1 : ‖J₁‖ ≤ δ⁻¹ * V_K * ηL * ‖(dt, dw)‖ := by
      have h1 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr hδ_pos.le)
        hK_meas hK_fin hk1_w.1 hk1_w.2 dL).2
      have h2 : ‖dL‖ ≤ ηL * ‖(dt, dw)‖ := by
        calc ‖dL‖ = ‖(L s - L t) dt‖ := rfl
          _ ≤ ‖L s - L t‖ * ‖dt‖ := (L s - L t).le_opNorm dt
          _ ≤ ηL * ‖(dt, dw)‖ := mul_le_mul hL_diff.le hdt_le (norm_nonneg _) (by positivity)
      calc ‖J₁‖ ≤ δ⁻¹ * V_K * (ηL * ‖(dt, dw)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = δ⁻¹ * V_K * ηL * ‖(dt, dw)‖ := by ring
    have hJ2 : ‖J₂‖ ≤ (2 / δ ^ 2) * V_K * M_L * dist (s, w') (t, w) * ‖(dt, dw)‖ := by
      have hkb : ∀ z ∈ K, ‖(z - w')⁻¹ - (z - w)⁻¹‖ ≤ 2 / δ ^ 2 * ‖w' - w‖ :=
        fun z hz ↦ norm_inv_sub_inv_le hδ_pos (hdist z hz) (hzw' z hz)
      have h1 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 2 / δ ^ 2 * ‖w' - w‖)
        hK_meas hK_fin (hk1_w'.1.sub hk1_w.1) hkb (L s dt)).2
      have h2 : ‖L s dt‖ ≤ M_L * ‖(dt, dw)‖ :=
        ((L s).le_opNorm dt).trans (mul_le_mul hL_norm hdt_le (norm_nonneg _) hM_L_nn)
      calc ‖J₂‖ ≤ 2 / δ ^ 2 * ‖w' - w‖ * V_K * (M_L * ‖(dt, dw)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 2 / δ ^ 2 * dist (s, w') (t, w) * V_K * (M_L * ‖(dt, dw)‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hww'_le (by positivity)) hVK_nn) (by positivity)
        _ = 2 / δ ^ 2 * V_K * M_L * dist (s, w') (t, w) * ‖(dt, dw)‖ := by ring
    have hJ3 : ‖J₃‖ ≤ (δ ^ 2)⁻¹ * V_K * ηh := by
      have h1 := (norm_setIntegral_mul_le_of_Lp (inv_nonneg.mpr (by positivity : 0 ≤ δ ^ 2))
        hK_meas hK_fin hk2_w.1 hk2_w.2 dh).2
      exact h1.trans (mul_le_mul_of_nonneg_left hh_diff.le (by positivity))
    have hJ4 : ‖J₄‖ ≤ (6 / δ ^ 3) * V_K * M_h * dist (s, w') (t, w) := by
      have hkb : ∀ z ∈ K, ‖((z - w') ^ 2)⁻¹ - ((z - w) ^ 2)⁻¹‖ ≤ 6 / δ ^ 3 * ‖w' - w‖ :=
        fun z hz ↦ norm_sq_inv_sub_sq_inv_le hδ_pos (hdist z hz) (hzw' z hz)
      have h1 := (norm_setIntegral_mul_le_of_Lp (by positivity : 0 ≤ 6 / δ ^ 3 * ‖w' - w‖)
        hK_meas hK_fin (hk2_w'.1.sub hk2_w.1) hkb (hLp s)).2
      calc ‖J₄‖ ≤ 6 / δ ^ 3 * ‖w' - w‖ * V_K * M_h :=
            h1.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity))
        _ ≤ 6 / δ ^ 3 * dist (s, w') (t, w) * V_K * M_h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hww'_le (by positivity)) hVK_nn) hM_h_nn
        _ = 6 / δ ^ 3 * V_K * M_h * dist (s, w') (t, w) := by ring
    have hdw_part : ‖dw * (J₃ + J₄)‖ ≤
        ((δ ^ 2)⁻¹ * V_K * ηh + (6 / δ ^ 3) * V_K * M_h * dist (s, w') (t, w)) *
          ‖(dt, dw)‖ := by
      rw [norm_mul]
      calc ‖dw‖ * ‖J₃ + J₄‖
          ≤ ‖(dt, dw)‖ * ((δ ^ 2)⁻¹ * V_K * ηh +
              (6 / δ ^ 3) * V_K * M_h * dist (s, w') (t, w)) :=
            mul_le_mul hdw_le ((norm_add_le _ _).trans (add_le_add hJ3 hJ4))
              (norm_nonneg _) (norm_nonneg _)
        _ = ((δ ^ 2)⁻¹ * V_K * ηh + (6 / δ ^ 3) * V_K * M_h * dist (s, w') (t, w)) *
              ‖(dt, dw)‖ := by ring
    have htri : ‖(J₁ + J₂) + dw * (J₃ + J₄)‖ ≤
        (δ⁻¹ * V_K * ηL + (δ ^ 2)⁻¹ * V_K * ηh + C_w * dist (s, w') (t, w)) * ‖(dt, dw)‖ := by
      have hadd : ‖(J₁ + J₂) + dw * (J₃ + J₄)‖ ≤ ‖J₁‖ + ‖J₂‖ + ‖dw * (J₃ + J₄)‖ :=
        (norm_add_le (J₁ + J₂) (dw * (J₃ + J₄))).trans (add_le_add (norm_add_le J₁ J₂) le_rfl)
      calc ‖(J₁ + J₂) + dw * (J₃ + J₄)‖
          ≤ δ⁻¹ * V_K * ηL * ‖(dt, dw)‖ +
              (2 / δ ^ 2) * V_K * M_L * dist (s, w') (t, w) * ‖(dt, dw)‖ +
              ((δ ^ 2)⁻¹ * V_K * ηh +
                (6 / δ ^ 3) * V_K * M_h * dist (s, w') (t, w)) * ‖(dt, dw)‖ :=
            hadd.trans (add_le_add (add_le_add hJ1 hJ2) hdw_part)
        _ = (δ⁻¹ * V_K * ηL + (δ ^ 2)⁻¹ * V_K * ηh + C_w * dist (s, w') (t, w)) *
              ‖(dt, dw)‖ := by
            dsimp only [C_w]; ring
    have ht1 : δ⁻¹ * V_K * ηL ≤ ε / 8 := by
      have hpos : (0 : ℝ) < 8 * (δ⁻¹ * V_K + 1) := by positivity
      have h1 : (δ⁻¹ * V_K) * ηL ≤ (δ⁻¹ * V_K + 1) * ηL := by nlinarith [div_pos hε hpos]
      have h2 : (δ⁻¹ * V_K + 1) * ηL = ε / 8 := by dsimp only [ηL]; field_simp [hpos.ne']
      linarith
    have ht2 : (δ ^ 2)⁻¹ * V_K * ηh ≤ ε / 8 := by
      have hpos : (0 : ℝ) < 8 * ((δ ^ 2)⁻¹ * V_K + 1) := by positivity
      have h1 : ((δ ^ 2)⁻¹ * V_K) * ηh ≤ ((δ ^ 2)⁻¹ * V_K + 1) * ηh := by
        nlinarith [div_pos hε hpos]
      have h2 : ((δ ^ 2)⁻¹ * V_K + 1) * ηh = ε / 8 := by dsimp only [ηh]; field_simp [hpos.ne']
      linarith
    have ht3 : C_w * dist (s, w') (t, w) ≤ ε / 4 := by
      have h1 : (C_w + 1) * dist (s, w') (t, w) < ε / 4 := by
        calc (C_w + 1) * dist (s, w') (t, w)
            < (C_w + 1) * (ε / (4 * (C_w + 1))) := mul_lt_mul_of_pos_left hdist_C (by positivity)
          _ = ε / 4 := by field_simp [(by positivity : 0 < C_w + 1).ne']
      have hle : C_w * dist (s, w') (t, w) ≤ (C_w + 1) * dist (s, w') (t, w) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      exact hle.trans h1.le
    calc ‖(J₁ + J₂) + dw * (J₃ + J₄)‖
        ≤ (δ⁻¹ * V_K * ηL + (δ ^ 2)⁻¹ * V_K * ηh + C_w * dist (s, w') (t, w)) * ‖(dt, dw)‖ :=
          htri
      _ ≤ (ε / 8 + ε / 8 + ε / 4) * ‖(dt, dw)‖ :=
          mul_le_mul_of_nonneg_right (add_le_add (add_le_add ht1 ht2) ht3) (norm_nonneg _)
      _ = ε / 2 * ‖(dt, dw)‖ := by ring
  exact hnorm_le.trans_lt (half_lt_self hε)

/-- Joint `C¹` regularity of the parameter-dependent Cauchy integral
`(t, w) ↦ ∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z` on `U ×ˢ W`, where `U` is open, `K` has
finite Lebesgue measure, `W` is open and disjoint from `K`, and `hLp` has continuous Fréchet
derivatives `L t` on `U`. -/
theorem contDiffOn_cauchyIntegral_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} {K W : Set ℂ}
    (hU : IsOpen U) (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)}
    {L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ))}
    (hhLp_fderiv : ∀ t ∈ U, HasFDerivAt hLp (L t) t)
    (hL_cont : ContinuousOn L U) :
    ContDiffOn ℝ 1
      (fun q : E × ℂ ↦ ∫ z in K, (z - q.2)⁻¹ * (hLp q.1 : ℂ → ℂ) z) (U ×ˢ W) := by
  have hhLp_cont : ContinuousOn hLp U := fun t ht ↦
    (hhLp_fderiv t ht).continuousAt.continuousWithinAt
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro q hq
  refine ⟨U ×ˢ W, by
      rw [insert_eq_of_mem hq]
      exact mem_nhdsWithin_of_mem_nhds ((hU.prod hW).mem_nhds hq),
    fun h ↦ by simp at h,
    cauchyIntegralDF hK_meas hK_fin hLp L,
    fun x hx ↦ (hasFDerivAt_cauchyIntegral hK_meas hK_fin hW hWK hx.2
      (hhLp_fderiv x.1 hx.1)).hasFDerivWithinAt,
    contDiffOn_zero.mpr (continuousOn_cauchyIntegralDF hK_meas hK_fin hW hWK hhLp_cont hL_cont)⟩

/-- Joint `C¹` regularity of the parameter-dependent Cauchy integral
`(t, w) ↦ ∫ z in K, (z - w)⁻¹ * (hLp t : ℂ → ℂ) z` on `U ×ˢ W`, where `U` is open, `K` has
finite Lebesgue measure, `W` is open and disjoint from `K`, and `hLp` is `C¹` on `U`. -/
theorem contDiffOn_cauchyIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} {K W : Set ℂ}
    (hU : IsOpen U) (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)} (hhLp : ContDiffOn ℝ 1 hLp U) :
    ContDiffOn ℝ 1
      (fun q : E × ℂ ↦ ∫ z in K, (z - q.2)⁻¹ * (hLp q.1 : ℂ → ℂ) z) (U ×ˢ W) := by
  have hfd : ∀ t ∈ U, HasFDerivAt hLp (fderiv ℝ hLp t) t := fun t ht ↦
    ((hhLp.differentiableOn one_ne_zero t ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have hcont : ContinuousOn (fderiv ℝ hLp) U :=
    (hhLp.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun t ht ↦
      (fderivWithin_of_isOpen hU ht).symm
  exact contDiffOn_cauchyIntegral_of_hasFDerivAt hU hK_meas hK_fin hW hWK hfd hcont

/-- Joint `C¹` regularity of the parameter-dependent Cauchy integral over a compact set `K` on
`U ×ˢ W` for an open set `U`, an open set `W` disjoint from `K`, and a `C¹` family `hLp` on
`U`. -/
theorem contDiffOn_cauchyIntegral_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} {K W : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)} (hhLp : ContDiffOn ℝ 1 hLp U) :
    ContDiffOn ℝ 1
      (fun q : E × ℂ ↦ ∫ z in K, (z - q.2)⁻¹ * (hLp q.1 : ℂ → ℂ) z) (U ×ˢ W) :=
  contDiffOn_cauchyIntegral hU hK.measurableSet hK.measure_lt_top hW hWK hhLp

end CauchyParameterC1

end PaperLib.Dynamics
