module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicSteklov
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise-in-Time Weak Parabolic Neumann Equation

Establishes Steklov-average integrability and convergence on parabolic cylinders, identifies the
Bochner time integral of `W1p.value (uH1 s)` with the pointwise time integral of `u`, and derives
the `ψ`-independent pointwise-in-time integrated weak equation for bounded `W^{1,2}(Ω)` spatial
test functions.

## Main declarations

* `TauCeti.PDE.isFiniteMeasure_restrict_Ioo`, `TauCeti.PDE.integrable_cyl_steklov`,
  `TauCeti.PDE.tendsto_integral_steklov_mul_comp`: finiteness of `(0, T)`, Steklov-average `L¹`
  integrability, and dominated-convergence limits on parabolic cylinders.
* `TauCeti.PDE.integrableOn_value_uH1`, `TauCeti.PDE.memLp_norm_gradient_uH1`,
  `TauCeti.PDE.integrableOn_gradient_uH1`, `TauCeti.PDE.intervalIntegral_gradient_uH1`,
  `TauCeti.PDE.coeFn_intervalIntegral_value_ae`, `TauCeti.PDE.w1p_value_steklov_ae`: Bochner
  integrability and pointwise identification of `W^{1,2}(Ω)` time integrals and Steklov averages.
* `TauCeti.PDE.exists_ae_pointwise_weak_eq_contDiff`,
  `TauCeti.PDE.pointwise_weak_eq_of_W1p_bounded`: `ψ`-independent pointwise-in-time weak parabolic
  equation for `C¹(ℝ^N)` and bounded `W^{1,2}(Ω)` test functions.
* `TauCeti.PDE.continuousOn_steklov_uH1`, `TauCeti.PDE.continuous_primitive`,
  `TauCeti.PDE.integral_truncDeriv_mul_norm_sq_le`,
  `TauCeti.PDE.norm_integral_truncDeriv_mul_norm_sq_le`,
  `TauCeti.PDE.norm_integral_deriv_mul_norm_sq_le`,
  `TauCeti.PDE.continuous_integral_deriv_mul_norm_sq_W1p`,
  `TauCeti.PDE.tendsto_setIntegral_Ioo_zero`, `TauCeti.PDE.abs_integral_primitive_sub_le`:
  auxiliary `W^{1,2}(Ω)`, Steklov, truncation-energy, and primitive estimates.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

/-! ### Steklov-average integrability and Bochner-integral helpers -/

/-- Lebesgue measure restricted to `(0, T)` is a finite measure for every `T : ℝ`. -/
theorem isFiniteMeasure_restrict_Ioo (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Forward Steklov time-averaging preserves `L¹` integrability on a shorter parabolic cylinder. -/
theorem integrable_cyl_steklov {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : MeasurableSet Ω) {t₁ T h : ℝ} (hh : 0 < h) (ht₁h : t₁ + h < T)
    {H : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hH : Integrable H (parabolicCylinderMeasure Ω T)) :
    Integrable (fun z ↦ h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s))
      (parabolicCylinderMeasure Ω t₁) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Q : Set (E × ℝ) := Ω ×ˢ Ioo 0 T
  let H₀ : E × ℝ → ℝ := Q.indicator H
  have hQ_meas : MeasurableSet Q := hΩ.prod measurableSet_Ioo
  have hcyl_eq : parabolicCylinderMeasure Ω T =
      ((volume : Measure E).prod (volume : Measure ℝ)).restrict Q := by
    rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
  have hH₀_int : Integrable H₀ ((volume : Measure E).prod (volume : Measure ℝ)) := by
    rw [integrable_indicator_iff hQ_meas]; change Integrable H _; rwa [← hcyl_eq]
  have hadd (z : E × ℝ) (s : ℝ) : z + ((0 : E), s) = (z.1, z.2 + s) :=
    Prod.ext (add_zero z.1) rfl
  have hfin_h : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) h)) :=
    isFiniteMeasure_restrict_Ioo h
  have hmp : MeasurePreserving (fun p : (E × ℝ) × ℝ ↦ (p.1 + ((0 : E), p.2), p.2))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h)))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    have hm : Measurable (fun p : (E × ℝ) × ℝ ↦ (p.1 + ((0 : E), p.2), p.2)) :=
      (measurable_fst.add (measurable_const.prodMk measurable_snd)).prodMk measurable_snd
    refine ⟨hm, ?_⟩
    ext S hS
    rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
    refine lintegral_congr fun s ↦ ?_
    have hpre : (fun x : E × ℝ ↦ (x, s)) ⁻¹'
          ((fun p : (E × ℝ) × ℝ ↦ (p.1 + ((0 : E), p.2), p.2)) ⁻¹' S) =
        (fun x : E × ℝ ↦ x + ((0 : E), s)) ⁻¹' ((fun x : E × ℝ ↦ (x, s)) ⁻¹' S) := rfl
    rw [hpre]
    exact measure_preimage_add_right ((volume : Measure E).prod (volume : Measure ℝ))
      ((0 : E), s) _
  have hshift_meas : AEStronglyMeasurable (fun p : (E × ℝ) × ℝ ↦ H₀ (p.1.1, p.1.2 + p.2))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    have h1 := hH₀_int.1.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving)
    simpa only [Function.comp_def, hadd] using h1
  have hshift_int : Integrable (fun p : (E × ℝ) × ℝ ↦ H₀ (p.1.1, p.1.2 + p.2))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    rw [integrable_prod_iff' hshift_meas]
    refine ⟨.of_forall fun s ↦ by simpa only [hadd] using hH₀_int.comp_add_right ((0 : E), s), ?_⟩
    have hnorm_eq : ∀ s : ℝ, ∫ z : E × ℝ, ‖H₀ (z.1, z.2 + s)‖
          ∂((volume : Measure E).prod (volume : Measure ℝ)) =
        ∫ z : E × ℝ, ‖H₀ z‖ ∂((volume : Measure E).prod (volume : Measure ℝ)) := fun s ↦ by
      simpa only [hadd] using integral_add_right_eq_self
        (μ := (volume : Measure E).prod (volume : Measure ℝ))
        (fun z : E × ℝ ↦ ‖H₀ z‖) ((0 : E), s)
    simp_rw [hnorm_eq]
    exact integrable_const _
  have hshift_μ₁ : Integrable (fun p : (E × ℝ) × ℝ ↦ H₀ (p.1.1, p.1.2 + p.2))
      (((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))).prod
        (volume.restrict (Ioo 0 h))) :=
    hshift_int.mono_measure (Measure.prod_mono
      (by rw [Measure.prod_restrict]; exact Measure.restrict_le_self) le_rfl)
  rw [parabolicCylinderMeasure_def]
  refine (hshift_μ₁.integral_prod_left.const_mul h⁻¹).congr ?_
  have hmem : ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))),
      z ∈ Ω ×ˢ Ioo 0 t₁ := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (hΩ.prod measurableSet_Ioo)
  filter_upwards [hmem] with z hz
  congr 1
  have hc := intervalIntegral.integral_comp_add_left (fun s ↦ H (z.1, s)) z.2
    (a := (0 : ℝ)) (b := h)
  rw [add_zero] at hc
  rw [← hc, intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hmemQ : (z.1, z.2 + s) ∈ Q :=
    ⟨hz.1, by linarith [hz.2.1, hs.1], by linarith [hz.2.2, hs.2]⟩
  simp [H₀, hmemQ]

/-- Convergence of `∫_{Q_{t₁}} H_{h_n} · Φ(u_{h_n})` to `∫_{Q_{t₁}} H · Φ(u)` when `Φ` is
continuous and bounded and `u_{h_n} → u` a.e. -/
theorem tendsto_integral_steklov_mul_comp {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : MeasurableSet Ω) {t₁ T : ℝ} (ht₁T : t₁ < T)
    {H u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hH : Integrable H (parabolicCylinderMeasure Ω T))
    (hu : Integrable u (parabolicCylinderMeasure Ω T))
    {hseq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hseq n) (hh_lt : ∀ n, t₁ + hseq n < T)
    (hh_zero : Tendsto hseq atTop (𝓝[>] 0))
    (hu_ae : ∀ᵐ z ∂parabolicCylinderMeasure Ω t₁,
      Tendsto (fun n ↦ (hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
        atTop (𝓝 (u z)))
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hΦ_bdd : ∀ r, |Φ r| ≤ M) :
    Tendsto (fun n ↦ ∫ z,
        ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) *
          Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
        ∂parabolicCylinderMeasure Ω t₁)
      atTop (𝓝 (∫ z, H z * Φ (u z) ∂parabolicCylinderMeasure Ω t₁)) := by
  have hH_t₁ : Integrable H (parabolicCylinderMeasure Ω t₁) :=
    hH.mono_measure (by
      rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl))
  have hu_t₁ : Integrable u (parabolicCylinderMeasure Ω t₁) :=
    hu.mono_measure (by
      rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl))
  have hH_avg : ∀ n, Integrable (fun z ↦ (hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s))
      (parabolicCylinderMeasure Ω t₁) :=
    fun n ↦ integrable_cyl_steklov hΩ (hh_pos n) (hh_lt n) hH
  have hu_avg : ∀ n, Integrable (fun z ↦ (hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
      (parabolicCylinderMeasure Ω t₁) :=
    fun n ↦ integrable_cyl_steklov hΩ (hh_pos n) (hh_lt n) hu
  have hΦu_int : Integrable (fun z ↦ H z * Φ (u z)) (parabolicCylinderMeasure Ω t₁) :=
    (hH_t₁.norm.const_mul M).mono'
      (hH_t₁.1.mul (hΦ_cont.comp_aestronglyMeasurable hu_t₁.1))
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
  have hterm_int : ∀ n, Integrable (fun z ↦
      ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) *
        Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)))
      (parabolicCylinderMeasure Ω t₁) := fun n ↦
    ((hH_avg n).norm.const_mul M).mono'
      ((hH_avg n).1.mul (hΦ_cont.comp_aestronglyMeasurable (hu_avg n).1))
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
  have hpart1 : Tendsto (fun n ↦ M * ∫ z,
      |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) - H z|
      ∂parabolicCylinderMeasure Ω t₁) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((steklov_tendsto_L1_cyl hΩ ht₁T hH).comp hh_zero).const_mul M
  have hpart2 : Tendsto (fun n ↦ ∫ z,
      |H z| * |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|
      ∂parabolicCylinderMeasure Ω t₁) atTop (𝓝 0) := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin N) × ℝ) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ (2 * M) * |H z|)
      (fun n ↦ hH_t₁.1.norm.mul
        (((hΦ_cont.comp_aestronglyMeasurable (hu_avg n).1).sub
          (hΦ_cont.comp_aestronglyMeasurable hu_t₁.1)).norm))
      (hH_t₁.abs.const_mul (2 * M))
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          mul_comm (2 * M)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|
            ≤ |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))| + |Φ (u z)| :=
              abs_sub _ _
          _ ≤ M + M := add_le_add (hΦ_bdd _) (hΦ_bdd _)
          _ = 2 * M := by ring) ?_
    filter_upwards [hu_ae] with z hz
    have h1 := ((hΦ_cont.tendsto (u z)).comp hz).sub (tendsto_const_nhds (x := Φ (u z)))
    rw [sub_self] at h1
    simpa [mul_zero] using h1.abs.const_mul |H z|
  have hsum : Tendsto (fun n ↦
      M * (∫ z, |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) - H z|
        ∂parabolicCylinderMeasure Ω t₁) +
      ∫ z, |H z| * |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|
        ∂parabolicCylinderMeasure Ω t₁) atTop (𝓝 0) := by
    simpa using hpart1.add hpart2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  rw [← integral_sub (hterm_int n) hΦu_int]
  have h2_int : Integrable (fun z ↦
      |H z| * |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|)
      (parabolicCylinderMeasure Ω t₁) :=
    (hH_t₁.abs.const_mul (2 * M)).mono'
      (hH_t₁.1.norm.mul (((hΦ_cont.comp_aestronglyMeasurable (hu_avg n).1).sub
        (hΦ_cont.comp_aestronglyMeasurable hu_t₁.1)).norm))
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          mul_comm (2 * M)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|
            ≤ |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))| + |Φ (u z)| :=
              abs_sub _ _
          _ ≤ M + M := add_le_add (hΦ_bdd _) (hΦ_bdd _)
          _ = 2 * M := by ring)
  calc ‖∫ z, (((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) *
          Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - H z * Φ (u z))
          ∂parabolicCylinderMeasure Ω t₁‖
      ≤ ∫ z, |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) *
          Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - H z * Φ (u z)|
          ∂parabolicCylinderMeasure Ω t₁ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (M * |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) - H z| +
          |H z| * |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|)
          ∂parabolicCylinderMeasure Ω t₁ := by
        refine integral_mono ((hterm_int n).sub hΦu_int).abs
          ((((hH_avg n).sub hH_t₁).abs.const_mul M).add h2_int) fun z ↦ ?_
        set a := (hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)
        set b := Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
        have hsplit : a * b - H z * Φ (u z) = (a - H z) * b + H z * (b - Φ (u z)) := by ring
        rw [hsplit]
        calc |(a - H z) * b + H z * (b - Φ (u z))|
            ≤ |(a - H z) * b| + |H z * (b - Φ (u z))| := abs_add_le _ _
          _ = |a - H z| * |b| + |H z| * |b - Φ (u z)| := by rw [abs_mul, abs_mul]
          _ ≤ M * |a - H z| + |H z| * |b - Φ (u z)| := by
              rw [mul_comm M]
              exact add_le_add_left (mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _)) _
    _ = M * (∫ z, |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) - H z|
          ∂parabolicCylinderMeasure Ω t₁) +
        ∫ z, |H z| * |Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s)) - Φ (u z)|
          ∂parabolicCylinderMeasure Ω t₁ := by
        have h1_int : Integrable
            (fun z ↦ M * |((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), H (z.1, s)) - H z|)
            (parabolicCylinderMeasure Ω t₁) := ((hH_avg n).sub hH_t₁).abs.const_mul M
        rw [integral_add h1_int h2_int, integral_const_mul]

/-- The `L²(Ω)` value projection `s ↦ W1p.value (uH1 s)` is Bochner integrable on `(0, T)`. -/
theorem integrableOn_value_uH1 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntegrableOn (fun s ↦ TauCeti.W1p.value (uH1 s)) (Ioo 0 T) volume := by
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have huH1_int : Integrable (fun s ↦ uH1 s) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp uH1).integrable one_le_two
  change Integrable _ _
  have h := (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).integrable_comp huH1_int
  simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using h

/-- The spatial gradient norm `s ↦ ‖W1p.gradient (uH1 s)‖` lies in `L²(0, T)`. -/
theorem memLp_norm_gradient_uH1 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun s ↦ ‖TauCeti.W1p.gradient (uH1 s)‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have h := ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp'
    (Lp.memLp uH1)).norm
  simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using h

/-- The spatial gradient projection `s ↦ W1p.gradient (uH1 s)` is Bochner integrable on `(0, T)`. -/
theorem integrableOn_gradient_uH1 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntegrableOn (fun s ↦ TauCeti.W1p.gradient (uH1 s)) (Ioo 0 T) volume := by
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have huH1_int : Integrable (fun s ↦ uH1 s) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp uH1).integrable one_le_two
  change Integrable _ _
  have h := (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).integrable_comp huH1_int
  simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using h

/-- Commutation of `W1p.gradient` with Bochner interval integrals on `(0, t)`. -/
theorem intervalIntegral_gradient_uH1 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (uH1 s) =
      TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) := by
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have huH1_ii : IntervalIntegrable (fun s ↦ uH1 s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (((Lp.memLp uH1).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
  simpa only [TauCeti.W1p.gradientL_apply] using
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).intervalIntegral_comp_comm
      huH1_ii

/-- The `L²(Ω)` Bochner integral `∫ s in a..b, W1p.value (uH1 s)` agrees a.e. on `Ω` with the
pointwise time integral `x ↦ ∫ s in a..b, u (x, s)`. -/
theorem coeFn_intervalIntegral_value_ae {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T))
    (huH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ((∫ s in a..b, TauCeti.W1p.value (uH1 s) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ ∫ s in a..b, u (x, s) := by
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded (isSmoothBoundedDomain_iff.mp hΩ).2.1
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have huH1_int : IntegrableOn (fun s ↦ TauCeti.W1p.value (uH1 s)) (Ioo 0 T) volume :=
    integrableOn_value_uH1 uH1
  have hV_ii : IntervalIntegrable (fun s ↦ TauCeti.W1p.value (uH1 s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (huH1_int.mono_set (Ioo_subset_Ioo ha hb))
  have hu_ab : Integrable u (μΩ.prod (volume.restrict (Ioo a b))) :=
    hu_int.mono_measure (by
      rw [parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl))
  have hrhs_int : Integrable (fun x ↦ ∫ s in a..b, u (x, s)) μΩ := by
    refine hu_ab.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hlhs_int : Integrable ((∫ s in a..b, TauCeti.W1p.value (uH1 s) :
      Lp ℝ 2 μΩ) : _ → ℝ) μΩ :=
    (Lp.memLp _).integrable one_le_two
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ hlhs_int.integrableOn) (fun _ _ _ ↦ hrhs_int.integrableOn)
  intro A hA _
  have h1A_mem : MemLp (A.indicator (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ))) 2 μΩ :=
    (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  let gA : Lp ℝ 2 μΩ := h1A_mem.toLp _
  have hpair : ∀ w : Lp ℝ 2 μΩ,
      innerSL ℝ gA w = ∫ x in A, (w : _ → ℝ) x ∂μΩ := fun w ↦ by
    change inner ℝ gA w = _
    rw [L2.inner_def (𝕜 := ℝ)]
    have hae : (fun x ↦ inner ℝ (gA x) (w x)) =ᵐ[μΩ]
        A.indicator (fun x ↦ (w : _ → ℝ) x) := by
      filter_upwards [h1A_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      by_cases hxA : x ∈ A <;> simp [hxA]
    rw [integral_congr_ae hae, integral_indicator hA]
  rw [← hpair, ← (innerSL ℝ gA).intervalIntegral_comp_comm hV_ii]
  simp_rw [hpair]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hcongr_t : (fun s ↦ ∫ x in A, (TauCeti.W1p.value (uH1 s) : _ → ℝ) x ∂μΩ)
      =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ ∫ x in A, u (x, s) ∂μΩ := by
    have hsub := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl) huH1_val
    filter_upwards [hsub] with s hs
    exact setIntegral_congr_ae hA (hs.mono fun x hx _ ↦ hx)
  rw [integral_congr_ae hcongr_t]
  have hu_A : Integrable u ((μΩ.restrict A).prod (volume.restrict (Ioo a b))) :=
    hu_ab.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [← integral_integral_swap (f := fun x s ↦ u (x, s)) hu_A]
  refine setIntegral_congr_fun hA fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The `W^{1,2}(Ω)` value of the Steklov average `h⁻¹ • ∫_{t}^{t+h} uH1` agrees a.e. on `Ω` with
the pointwise Steklov average of `u`. -/
theorem w1p_value_steklov_ae {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T))
    (huH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hth : t + h ≤ T) :
    (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ h⁻¹ * ∫ s in t..(t + h), u (x, s) := by
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have huH1_int : IntegrableOn (fun s ↦ uH1 s) (Ioo 0 T) volume :=
    (Lp.memLp uH1).integrable one_le_two
  have huH1_ii : IntervalIntegrable (fun s ↦ uH1 s) volume t (t + h) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (huH1_int.mono_set (Ioo_subset_Ioo ht hth))
  have hval_eq : TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) =
      h⁻¹ • ∫ s in t..(t + h), TauCeti.W1p.value (uH1 s) := by
    let valL := TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
    have h1 : valL (h⁻¹ • ∫ s in t..(t + h), uH1 s) = h⁻¹ • valL (∫ s in t..(t + h), uH1 s) :=
      map_smul valL h⁻¹ _
    have h2 : valL (∫ s in t..(t + h), uH1 s) = ∫ s in t..(t + h), valL (uH1 s) :=
      (valL.intervalIntegral_comp_comm huH1_ii).symm
    simpa only [valL, TauCeti.W1p.valueL_apply] using h1.trans (congrArg (h⁻¹ • ·) h2)
  rw [hval_eq]
  filter_upwards [Lp.coeFn_smul h⁻¹ (∫ s in t..(t + h), TauCeti.W1p.value (uH1 s)),
    coeFn_intervalIntegral_value_ae hΩ hu_int huH1_val ht (by linarith) hth] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-! ### Pointwise-in-time integrated weak equation for bounded `W^{1,2}(Ω)` tests -/

private lemma contDiff_memLp_two_smooth {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    MemLp ψ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
    MemLp (gradient ψ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.1.isCompact_closure
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hgrad_cont : Continuous (gradient ψ) := by
    have hf : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp hf
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hmem_cl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx
  exact ⟨MemLp.of_bound hψ.continuous.aestronglyMeasurable B₁
      (hmem_cl.mono fun x hx ↦ hB₁ x hx),
    MemLp.of_bound hgrad_cont.aestronglyMeasurable B₂
      (hmem_cl.mono fun x hx ↦ hB₂ x hx)⟩

private lemma integrable_cyl_mul_fst {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Integrable g (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hψ : Continuous ψ)
    (hψ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ψ x| ≤ M) :
    Integrable (fun z ↦ g z * ψ z.1)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) := by
  have hqmp : QuasiMeasurePreserving Prod.fst
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  refine (hg.abs.const_mul M).mono'
    (hg.1.mul (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)) ?_
  filter_upwards [hqmp.ae hψ_bd] with z hz
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private lemma integral_cyl_mul_snd {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {η : ℝ → ℝ}
    (hg : Integrable g (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hη : Continuous η) :
    ∫ z, g z * η z.2 ∂parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T =
      ∫ s in Ioo 0 T, (∫ x in ↑Ω, g (x, s)) * η s := by
  obtain ⟨Mη, hMη⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hη.continuousOn
  have hqmp : QuasiMeasurePreserving Prod.snd
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_snd
  have hprod : Integrable (fun z ↦ g z * η z.2)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) := by
    refine (hg.abs.const_mul (max Mη 0)).mono'
      (hg.1.mul (hη.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)) ?_
    filter_upwards [hqmp.ae (ae_restrict_mem measurableSet_Ioo)] with z hz
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mη 0)]
    exact mul_le_mul_of_nonneg_left
      ((hMη z.2 (Ioo_subset_Icc_self hz)).trans (le_max_left _ _)) (abs_nonneg _)
  rw [parabolicCylinderMeasure_def] at hprod
  rw [parabolicCylinderMeasure_def, integral_prod_symm _ hprod]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  exact integral_mul_const (η s) (fun x ↦ g (x, s))

private lemma integrableOn_Ioo_mul_continuous {T : ℝ} {f φ : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hφ : Continuous φ) :
    IntegrableOn (fun s ↦ f s * φ s) (Ioo 0 T) volume := by
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hφ.continuousOn
  refine ((hf.abs).const_mul (max Mφ 0)).mono'
    (hf.1.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mφ 0)]
  exact mul_le_mul_of_nonneg_left
    ((hMφ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)) (abs_nonneg _)

private lemma ae_weak_time_integral_contDiff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ Mψ' : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {V : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {G : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hV_int : IntegrableOn V (Ioo 0 T) volume)
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hβu_int : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T))
    (hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T))
    (hV_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (V t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
          κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) +
          (∫ t in Ioo 0 T, φ t *
            (∫ x in ↑Ω, inner ℝ (G t x) (gradient ψ x))) +
          (∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
        ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bd' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ψ x| ≤ Mψ')
    (Lψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ] ℝ)
    (hLψ_eq : ∀ w, Lψ w = ∫ x in ↑Ω, (w : _ → ℝ) x * ψ x)
    (Gψ : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ] ℝ)
    (hGψ_eq : ∀ g, Gψ g = ∫ x in ↑Ω, inner ℝ (g x) (gradient ψ x)) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      κ * Lψ (V s) =
        (κ * ∫ x in ↑Ω, u₀ x * ψ x) -
          ∫ r in (0 : ℝ)..s, (Gψ (G r) +
            ∫ x in ↑Ω, (β (x, r) * u (x, r) - F (x, r)) * ψ x) := by
  have hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T) :=
    hβu_int.sub hF_int
  have hHψ_int : Integrable (fun z ↦ (β z * u z - F z) * ψ z.1)
      (parabolicCylinderMeasure ↑Ω T) :=
    integrable_cyl_mul_fst hH_int hψ.continuous hψ_bd'
  have hHψ_slice_int : IntegrableOn (fun s ↦ ∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x)
      (Ioo 0 T) volume := by
    rw [parabolicCylinderMeasure_def] at hHψ_int
    exact hHψ_int.integral_prod_right
  let A : ℝ → ℝ := fun s ↦ κ * Lψ (V s)
  let A₀ : ℝ := κ * ∫ x in ↑Ω, u₀ x * ψ x
  let B : ℝ → ℝ := fun s ↦ Gψ (G s) +
    ∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x
  have hA_int : IntegrableOn A (Ioo 0 T) volume := (Lψ.integrable_comp hV_int).const_mul κ
  have hB_int : IntegrableOn B (Ioo 0 T) volume :=
    (Gψ.integrable_comp hG_int).add hHψ_slice_int
  refine ae_eq_sub_integral_of_weak_time_eq hT hA_int hB_int fun φ hφ hφT ↦ ?_
  have hwk := hweak φ hφ hφT ψ hψ
  have huψ_int := integrable_cyl_mul_fst hu_int hψ.continuous hψ_bd'
  have hβuψ_int := integrable_cyl_mul_fst hβu_int hψ.continuous hψ_bd'
  have hFψ_int := integrable_cyl_mul_fst hF_int hψ.continuous hψ_bd'
  have hI1 : κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
      ∫ s in Ioo 0 T, A s * deriv φ s := by
    rw [integral_cyl_mul_snd huψ_int (hφ.continuous_deriv le_rfl), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hV_val] with s hs
    dsimp only [A]
    rw [hLψ_eq, ← mul_assoc]
    congr 2
    exact (integral_congr_ae (hs.mono fun x hx ↦ by rw [hx])).symm
  have hI2 : ∫ s in Ioo 0 T, φ s * (∫ x in ↑Ω, inner ℝ (G s x) (gradient ψ x)) =
      ∫ s in Ioo 0 T, Gψ (G s) * φ s := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    exact (congrArg (φ s * ·) (hGψ_eq (G s)).symm).trans (mul_comm _ _)
  have hI3 : (∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
        (∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
      ∫ s in Ioo 0 T, (∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x) * φ s := by
    rw [integral_cyl_mul_snd hβuψ_int hφ.continuous, integral_cyl_mul_snd hFψ_int hφ.continuous]
    rw [parabolicCylinderMeasure_def] at hβuψ_int hFψ_int
    have h1_int := integrableOn_Ioo_mul_continuous hβuψ_int.integral_prod_right hφ.continuous
    have h2_int := integrableOn_Ioo_mul_continuous hFψ_int.integral_prod_right hφ.continuous
    rw [← integral_sub h1_int h2_int]
    refine integral_congr_ae ?_
    filter_upwards [hβuψ_int.prod_left_ae, hFψ_int.prod_left_ae] with s h1s h2s
    rw [← sub_mul, ← integral_sub h1s h2s]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hBφ_eq : ∫ s in Ioo 0 T, B s * φ s =
      (∫ s in Ioo 0 T, Gψ (G s) * φ s) +
      ∫ s in Ioo 0 T, (∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x) * φ s := by
    have hGφ_int := integrableOn_Ioo_mul_continuous (Gψ.integrable_comp hG_int) hφ.continuous
    have hHφ_int := integrableOn_Ioo_mul_continuous hHψ_slice_int hφ.continuous
    rw [← integral_add hGφ_int hHφ_int]
    exact integral_congr_ae (.of_forall fun s ↦ add_mul _ _ _)
  have hA₀_eq : φ 0 * A₀ = κ * φ 0 * ∫ x in ↑Ω, u₀ x * ψ x := by dsimp only [A₀]; ring
  rw [hBφ_eq, hA₀_eq, ← hI1, ← hI2, ← hI3]
  linarith [hwk]

private lemma pointwise_weak_eq_of_ae_time_integral {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ Mψ' : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {V : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {G : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {Gt : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hV_int : IntegrableOn V (Ioo 0 T) volume)
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T))
    (hu₀_int : Integrable u₀ (volume.restrict ↑Ω))
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hdt : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, V s) (V t) t)
    (hvt : (V t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hGt : ∫ s in (0 : ℝ)..t, G s = Gt)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_mem : MemLp ψ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hψ_bd' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ψ x| ≤ Mψ')
    (Lψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ] ℝ)
    (hLψ_eq : ∀ w, Lψ w = ∫ x in ↑Ω, (w : _ → ℝ) x * ψ x)
    (Gψ : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ] ℝ)
    (hGψ_eq : ∀ g, Gψ g = ∫ x in ↑Ω, inner ℝ (g x) (gradient ψ x))
    (hae_AB : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      κ * Lψ (V s) =
        (κ * ∫ x in ↑Ω, u₀ x * ψ x) -
          ∫ r in (0 : ℝ)..s, (Gψ (G r) +
            ∫ x in ↑Ω, (β (x, r) * u (x, r) - F (x, r)) * ψ x)) :
    κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x) +
      (∫ x in ↑Ω, inner ℝ (Gt x) (gradient ψ x)) +
      (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0 := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hV_ii : IntervalIntegrable V volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hV_int
  have hHψ_int : Integrable (fun z ↦ (β z * u z - F z) * ψ z.1)
      (parabolicCylinderMeasure ↑Ω T) :=
    integrable_cyl_mul_fst hH_int hψ.continuous hψ_bd'
  have hHψ_slice_int : IntegrableOn (fun s ↦ ∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x)
      (Ioo 0 T) volume := by
    rw [parabolicCylinderMeasure_def] at hHψ_int
    exact hHψ_int.integral_prod_right
  let A₀ : ℝ := κ * ∫ x in ↑Ω, u₀ x * ψ x
  let B : ℝ → ℝ := fun s ↦ Gψ (G s) +
    ∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x
  let R : ℝ → ℝ := fun s ↦ A₀ - ∫ r in (0 : ℝ)..s, B r
  have hB_ii : IntervalIntegrable B volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      ((Gψ.integrable_comp hG_int).add hHψ_slice_int)
  have hR_cont : ContinuousOn R (Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hB_ii (a := (0 : ℝ))
      (by simp [hT.le])
    rw [uIcc_of_le hT.le] at hprim
    exact continuousOn_const.sub hprim
  have hEq_int : ∀ τ ∈ Ioo 0 T,
      κ * Lψ (∫ s in (0 : ℝ)..τ, V s) = ∫ s in (0 : ℝ)..τ, R s := by
    intro τ hτ
    have hV_ii_τ : IntervalIntegrable V volume 0 τ :=
      hV_ii.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)
    rw [← Lψ.intervalIntegral_comp_comm hV_ii_τ, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hτ.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hτ.2.le) le_rfl) hae_AB)
  have hderiv_lhs : HasDerivAt (fun τ ↦ κ * Lψ (∫ s in (0 : ℝ)..τ, V s)) (κ * Lψ (V t)) t :=
    (Lψ.hasFDerivAt.comp_hasDerivAt t hdt).const_mul κ
  have hderiv_rhs : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, R s) (R t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hR_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hR_cont.mono Ioo_subset_Icc_self) t ht)
      (hR_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hderiv_lhs' : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, R s) (κ * Lψ (V t)) t :=
    hderiv_lhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ (hEq_int τ hτ).symm)
  have hAt_eq : κ * Lψ (V t) = R t := hderiv_lhs'.unique hderiv_rhs
  have hLHS_t : κ * Lψ (V t) - A₀ = κ * ∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x := by
    have hut_int : Integrable (fun x ↦ u (x, t) * ψ x) μΩ :=
      ((Lp.memLp (V t)).ae_eq hvt).integrable_mul hψ_mem
    have hu₀ψ_int : Integrable (fun x ↦ u₀ x * ψ x) μΩ := by
      refine (hu₀_int.abs.const_mul Mψ').mono'
        (hu₀_int.1.mul hψ.continuous.aestronglyMeasurable) ?_
      filter_upwards [hψ_bd'] with x hx
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mψ']
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    dsimp only [A₀]
    rw [hLψ_eq, integral_congr_ae (hvt.mono fun x hx ↦ by rw [hx]), ← mul_sub,
      ← integral_sub hut_int hu₀ψ_int]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hGrad_ii_t : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (hG_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
  have hG_int_t : ∫ s in (0 : ℝ)..t, Gψ (G s) =
      ∫ x in ↑Ω, inner ℝ (Gt x) (gradient ψ x) := by
    rw [Gψ.intervalIntegral_comp_comm hGrad_ii_t, hGt, hGψ_eq]
  have hH_int_t : ∫ s in (0 : ℝ)..t, (∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x) =
      ∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x := by
    have hHψ_t : Integrable (fun z ↦ (β z * u z - F z) * ψ z.1)
        (μΩ.prod (volume.restrict (Ioo 0 t))) :=
      hHψ_int.mono_measure (by
        rw [parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_integral_swap (f := fun x s ↦ (β (x, s) * u (x, s) - F (x, s)) * ψ x) hHψ_t]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_mul_const]
  have hB_split : ∫ s in (0 : ℝ)..t, B s =
      (∫ s in (0 : ℝ)..t, Gψ (G s)) +
      ∫ s in (0 : ℝ)..t, (∫ x in ↑Ω, (β (x, s) * u (x, s) - F (x, s)) * ψ x) :=
    intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        ((Gψ.integrable_comp hG_int).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        (hHψ_slice_int.mono_set (Ioo_subset_Ioo_right ht.2.le)))
  dsimp only [R] at hAt_eq
  rw [hB_split, hG_int_t, hH_int_t] at hAt_eq
  linarith [hAt_eq, hLHS_t]

private lemma pointwise_weak_eq_for_fixed_contDiff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {V : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {G : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {Gt : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hV_int : IntegrableOn V (Ioo 0 T) volume)
    (hG_int : IntegrableOn G (Ioo 0 T) volume)
    (hβu_int : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T))
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (hV_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (V t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hu₀_int : Integrable u₀ (volume.restrict ↑Ω))
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
          κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) +
          (∫ t in Ioo 0 T, φ t *
            (∫ x in ↑Ω, inner ℝ (G t x) (gradient ψ x))) +
          (∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
        ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T)
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hdt : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, V s) (V t) t)
    (hvt : (V t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hGt : ∫ s in (0 : ℝ)..t, G s = Gt)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x) +
      (∫ x in ↑Ω, inner ℝ (Gt x) (gradient ψ x)) +
      (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0 := by
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T) := hu_l2.integrable one_le_two
  obtain ⟨hψ_mem, hGradψ_mem⟩ := contDiff_memLp_two_smooth hΩ hψ
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let ψ_lp : Lp ℝ 2 μΩ := hψ_mem.toLp ψ
  let gradψ_lp : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ := hGradψ_mem.toLp (gradient ψ)
  obtain ⟨Mψ, hMψ⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hψ_bd' : ∀ᵐ x ∂μΩ, |ψ x| ≤ max Mψ 0 :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
      (hMψ x (subset_closure hx)).trans (le_max_left _ _)
  obtain ⟨Lψ, hLψ_eq⟩ : ∃ Lψ : Lp ℝ 2 μΩ →L[ℝ] ℝ,
      ∀ w : Lp ℝ 2 μΩ, Lψ w = ∫ x in ↑Ω, (w : _ → ℝ) x * ψ x := by
    refine ⟨innerSL ℝ ψ_lp, fun w ↦ ?_⟩
    change inner ℝ ψ_lp w = _
    rw [L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  obtain ⟨Gψ, hGψ_eq⟩ : ∃ Gψ : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ →L[ℝ] ℝ,
      ∀ g : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ,
        Gψ g = ∫ x in ↑Ω, inner ℝ (g x) (gradient ψ x) := by
    refine ⟨innerSL ℝ gradψ_lp, fun g ↦ ?_⟩
    change inner ℝ gradψ_lp g = _
    rw [real_inner_comm, L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [hGradψ_mem.coeFn_toLp] with x hx
    rw [hx]
  exact pointwise_weak_eq_of_ae_time_integral hT hV_int hG_int (hβu_int.sub hF_int) hu₀_int ht
    hdt hvt hGt hψ hψ_mem hψ_bd' Lψ hLψ_eq Gψ hGψ_eq
    (ae_weak_time_integral_contDiff hT hV_int hG_int hβu_int hu_int hV_val hF_int hweak hψ hψ_bd'
      Lψ hLψ_eq Gψ hGψ_eq)

/-- For a.e. `t ∈ (0, T)` (independently of `ψ`), `t` is a Bochner Lebesgue point of
`τ ↦ ∫_0^τ W1p.value (uH1 s)`, `W1p.value (uH1 t) = u(·, t)` a.e., and the time-integrated weak
equation holds for every `ψ ∈ C¹(ℝ^N)`. -/
theorem exists_ae_pointwise_weak_eq_contDiff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      t ∈ Ioo 0 T ∧
      HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, TauCeti.W1p.value (uH1 s))
        (TauCeti.W1p.value (uH1 t)) t ∧
      ((TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) x)
            (gradient ψ x)) +
          (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0 := by
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hβu_int := hsol'.2.2.2.1
  have hu_l2 := hsol'.2.2.2.2.1
  have huH1_val := hsol'.2.2.2.2.2.2.1
  have hu₀_int := hsol'.2.2.2.2.2.2.2.1
  have hF_int := hsol'.2.2.2.2.2.2.2.2.1
  have hweak := hsol'.2.2.2.2.2.2.2.2.2
  have hV_int : IntegrableOn (fun s ↦ TauCeti.W1p.value (uH1 s)) (Ioo 0 T) volume :=
    integrableOn_value_uH1 uH1
  have hG_int : IntegrableOn (fun s ↦ TauCeti.W1p.gradient (uH1 s)) (Ioo 0 T) volume :=
    integrableOn_gradient_uH1 uH1
  have hV_ii : IntervalIntegrable (fun s ↦ TauCeti.W1p.value (uH1 s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hV_int
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, TauCeti.W1p.value (uH1 s))
        (TauCeti.W1p.value (uH1 t)) t := by
    have h1 := ae_mono (Measure.restrict_le_self (μ := volume) (s := Ioo (0 : ℝ) T))
      hV_ii.ae_hasDerivAt_integral
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    exact ht (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self htIoo) 0
      (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.mpr hT.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_ae, huH1_val] with t ht hdt hvt
  exact ⟨ht, hdt, hvt, fun ψ hψ ↦
    pointwise_weak_eq_for_fixed_contDiff hΩ hT hV_int hG_int hβu_int hu_l2 huH1_val hu₀_int
      hF_int hweak ht hdt hvt (intervalIntegral_gradient_uH1 ht uH1) ψ hψ⟩

/-- Extends the pointwise-in-time weak equation from `C¹(ℝ^N)` test functions to every bounded
`v ∈ W^{1,2}(Ω)` via `exists_seq_contDiff_bounded_tendsto_W1p`. -/
theorem pointwise_weak_eq_of_W1p_bounded {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hβu_int : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T))
    (hu₀_int : Integrable u₀ (volume.restrict ↑Ω))
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hvt : (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hcd : ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
      κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x) +
        (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) x)
          (gradient ψ x)) +
        (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0)
    (v : TauCeti.W1p volume Ω 2) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value v x| ≤ M) :
    κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value v x) +
      (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) x)
        (TauCeti.W1p.gradient v x)) +
      (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
        TauCeti.W1p.value v x) = 0 := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded (isSmoothBoundedDomain_iff.mp hΩ).2.1
  refine (exists_seq_contDiff_bounded_tendsto_W1p hN hΩ v hM hv).elim fun ψ hψ_all ↦ ?_
  have hψ_cd := hψ_all.1
  have hψ_bd := hψ_all.2.1
  have hψ_ae := hψ_all.2.2.1
  have hGradψ_L2 := hψ_all.2.2.2
  have hut_int : Integrable (fun x ↦ u (x, t) - u₀ x) μΩ :=
    (((Lp.memLp (TauCeti.W1p.value (uH1 t))).ae_eq hvt).integrable one_le_two).sub hu₀_int
  have hH_t : Integrable (fun z ↦ β z * u z - F z) (μΩ.prod (volume.restrict (Ioo 0 t))) :=
    (hβu_int.sub hF_int).mono_measure (by
      rw [parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
  have hHt_int : Integrable (fun x ↦ ∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) μΩ := by
    refine hH_t.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hlim1 : Tendsto (fun j ↦ κ * ∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ j x) atTop
      (𝓝 (κ * ∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value v x)) := by
    refine (tendsto_integral_of_dominated_convergence (fun x ↦ M * |u (x, t) - u₀ x|)
      (fun j ↦ hut_int.1.mul (hψ_cd j).continuous.aestronglyMeasurable)
      (hut_int.abs.const_mul M)
      (fun j ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hψ_bd j x) (abs_nonneg _)) ?_).const_mul κ
    filter_upwards [hψ_ae] with x hx
    exact hx.const_mul _
  have hlim3 : Tendsto (fun j ↦ ∫ x in ↑Ω,
        (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ j x) atTop
      (𝓝 (∫ x in ↑Ω,
        (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * TauCeti.W1p.value v x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ M * |∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))|)
      (fun j ↦ hHt_int.1.mul (hψ_cd j).continuous.aestronglyMeasurable)
      (hHt_int.abs.const_mul M)
      (fun j ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hψ_bd j x) (abs_nonneg _)) ?_
    filter_upwards [hψ_ae] with x hx
    exact hx.const_mul _
  let G : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
    TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s)
  have hlim2 : Tendsto (fun j ↦ ∫ x in ↑Ω, inner ℝ (G x) (gradient (ψ j) x)) atTop
      (𝓝 (∫ x in ↑Ω, inner ℝ (G x) (TauCeti.W1p.gradient v x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hRHS : Tendsto (fun j ↦ ‖G‖ * √(∫ x in ↑Ω,
        ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hGradψ_L2).const_mul ‖G‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hRHS
    have hGradψj_mem : MemLp (gradient (ψ j)) 2 μΩ :=
      (contDiff_memLp_two_smooth hΩ (hψ_cd j)).2
    have hdiff_mem : MemLp (fun x ↦ gradient (ψ j) x - TauCeti.W1p.gradient v x) 2 μΩ :=
      hGradψj_mem.sub (Lp.memLp (TauCeti.W1p.gradient v))
    have h1_int : Integrable (fun x ↦ inner ℝ (G x) (gradient (ψ j) x)) μΩ :=
      ((Lp.memLp G).norm.integrable_mul hGradψj_mem.norm).mono'
        ((Lp.aestronglyMeasurable G).inner hGradψj_mem.aestronglyMeasurable)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have h2_int : Integrable (fun x ↦ inner ℝ (G x) (TauCeti.W1p.gradient v x)) μΩ :=
      L2.integrable_inner (𝕜 := ℝ) G (TauCeti.W1p.gradient v)
    rw [← integral_sub h1_int h2_int]
    have hsub_eq : (fun x ↦ inner ℝ (G x) (gradient (ψ j) x) -
        inner ℝ (G x) (TauCeti.W1p.gradient v x)) =
        fun x ↦ inner ℝ (G x) (gradient (ψ j) x - TauCeti.W1p.gradient v x) :=
      funext fun x ↦ (inner_sub_right _ _ _).symm
    rw [hsub_eq]
    have hsub_norm_int : Integrable
        (fun x ↦ ‖inner ℝ (G x) (gradient (ψ j) x - TauCeti.W1p.gradient v x)‖) μΩ :=
      (h1_int.sub h2_int).norm.congr (.of_forall fun x ↦ by
        dsimp only; rw [Pi.sub_apply, ← inner_sub_right])
    have hcs := integral_mul_le_L2_sqrt (Lp.memLp G).norm hdiff_mem.norm
    have hG_norm : √(∫ x in ↑Ω, ‖G x‖ ^ 2) = ‖G‖ := by
      have hsq : ∫ x in ↑Ω, ‖G x‖ ^ 2 = ‖G‖ ^ 2 := by
        simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) G G).symm
      rw [hsq, Real.sqrt_sq (norm_nonneg G)]
    calc ‖∫ x in ↑Ω, inner ℝ (G x) (gradient (ψ j) x - TauCeti.W1p.gradient v x)‖
        ≤ ∫ x in ↑Ω, ‖inner ℝ (G x) (gradient (ψ j) x - TauCeti.W1p.gradient v x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in ↑Ω, ‖G x‖ * ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ :=
          integral_mono hsub_norm_int
            ((Lp.memLp G).norm.integrable_mul hdiff_mem.norm)
            fun x ↦ abs_real_inner_le_norm _ _
      _ ≤ √(∫ x in ↑Ω, ‖G x‖ ^ 2) *
            √(∫ x in ↑Ω, ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2) := hcs
      _ = ‖G‖ * √(∫ x in ↑Ω, ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2) := by
          rw [hG_norm]
  have hsum := (hlim1.add hlim2).add hlim3
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun j ↦ (hcd (ψ j) (hψ_cd j)).symm)

/-! ### Auxiliary `W^{1,2}`, Steklov, and primitive estimates -/

/-- Forward Steklov averages of an `L²((0, T); W^{1,2}(Ω))` curve are continuous on `[0, t₁]`. -/
theorem continuousOn_steklov_uH1 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T t₁ h : ℝ} (hT : 0 < T)
    (ht₁T : t₁ ≤ T) (hh : 0 < h) (ht₁h : t₁ + h ≤ T)
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ContinuousOn (fun t ↦ h⁻¹ • ∫ s in t..(t + h), uH1 s) (Icc 0 t₁) := by
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have huH1_int : IntegrableOn (fun s ↦ uH1 s) (Ioo 0 T) volume :=
    (Lp.memLp uH1).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr huH1_int)
    (a := (0 : ℝ)) (by simp [hT.le])
  rw [uIcc_of_le hT.le] at hprim
  have hcomp : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..(t + h), uH1 s) (Icc 0 t₁) :=
    hprim.comp (continuousOn_id.add continuousOn_const) fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ((continuousOn_const (c := h⁻¹)).smul
    (hcomp.sub (hprim.mono (Icc_subset_Icc_right ht₁T)))).congr fun t ht ↦ ?_
  congr 1
  exact (intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht.1])).mpr
      (huH1_int.mono_set (Ioo_subset_Ioo_right (by linarith [ht.2]))))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (huH1_int.mono_set (Ioo_subset_Ioo_right (ht.2.trans ht₁T))))).symm

/-- The primitive `primitive Φ` of a continuous function `Φ : ℝ → ℝ` is continuous. -/
theorem continuous_primitive {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Continuous (primitive Φ) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_primitive hΦ r).continuousAt

/-- Pointwise truncation derivative weighted gradient energy is bounded by `‖∇w‖_{L²(Ω)}²`. -/
theorem integral_truncDeriv_mul_norm_sq_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {k : ℝ} (m : ℕ)
    (w : TauCeti.W1p volume Ω 2) :
    ∫ x in ↑Ω, truncDeriv k m (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  let gw := TauCeti.W1p.gradient w
  have hsq : ‖gw‖ ^ 2 = ∫ x in ↑Ω, ‖gw x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) gw gw
  rw [hsq]
  refine integral_mono
    (((Lp.memLp gw).norm.integrable_sq).mono'
      (((continuous_truncDeriv k m).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value w))).mul
        ((Lp.aestronglyMeasurable gw).norm.pow 2))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (truncDeriv_nonneg k m _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (truncDeriv_le_one k m _)))
    (Lp.memLp gw).norm.integrable_sq
    fun x ↦ mul_le_of_le_one_left (sq_nonneg _) (truncDeriv_le_one k m _)

/-- Norm bound for the truncation-derivative weighted gradient energy of `w ∈ W^{1,2}(Ω)`. -/
theorem norm_integral_truncDeriv_mul_norm_sq_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {k : ℝ} (m : ℕ)
    (w : TauCeti.W1p volume Ω 2) :
    ‖∫ x in ↑Ω, truncDeriv k m (TauCeti.W1p.value w x) *
        ‖TauCeti.W1p.gradient w x‖ ^ 2‖ ≤
      ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (truncDeriv_nonneg k m _) (sq_nonneg _))]
  exact integral_truncDeriv_mul_norm_sq_le m w

/-- Norm bound for the `Φ'(w) |∇w|²` energy integral of `w ∈ W^{1,2}(Ω)`. -/
theorem norm_integral_deriv_mul_norm_sq_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {Φ : ℝ → ℝ} {L : ℝ}
    (hΦ'_cont : Continuous (deriv Φ))
    (hΦ'_nn : ∀ r, 0 ≤ deriv Φ r) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    (w : TauCeti.W1p volume Ω 2) :
    ‖∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2‖ ≤
      L * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (hΦ'_nn _) (sq_nonneg _))]
  have hsq : ‖TauCeti.W1p.gradient w‖ ^ 2 = ∫ x in ↑Ω, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      L2.inner_def (𝕜 := ℝ) (TauCeti.W1p.gradient w) (TauCeti.W1p.gradient w)
  rw [hsq, ← integral_const_mul]
  refine integral_mono
    ((((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul L).mono'
      ((hΦ'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
        ((Lp.aestronglyMeasurable _).norm.pow 2))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ'_nn _), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΦ'_bdd _)) (sq_nonneg _)))
    (((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul L)
    fun x ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΦ'_bdd _)) (sq_nonneg _)

/-- Continuity of `w ↦ ∫_Ω Φ'(w) |∇w|²` on `W^{1,2}(Ω)` for bounded continuous `Φ'`. -/
theorem continuous_integral_deriv_mul_norm_sq_W1p {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {Φ : ℝ → ℝ} {L : ℝ}
    (hΦ'_cont : Continuous (deriv Φ)) (hL : 0 ≤ L) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L) :
    Continuous (fun w : TauCeti.W1p volume Ω 2 ↦
      ∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2) := by
  have h := (continuous_integral_mul_norm_sq (N := N)
    (Ω := (Ω : Set (EuclideanSpace ℝ (Fin N)))) hΦ'_cont hL hΦ'_bdd).comp
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.prodMk
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous)
  simpa only [Function.comp_def, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using h

/-- Dominated convergence to `0` for integrals over shrinking intervals `(0, h_n)` as `h_n → 0⁺`. -/
theorem tendsto_setIntegral_Ioo_zero {T : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hf_nn : ∀ s, 0 ≤ f s)
    {hseq : ℕ → ℝ} (hh_le : ∀ n, hseq n ≤ T) (hh_zero : Tendsto hseq atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ ∫ s in Ioo 0 (hseq n), f s) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ ∫ s in Ioo 0 T, (Ioo 0 (hseq n)).indicator f s) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ ∫ s in Ioo 0 T, (Ioo 0 (hseq n)).indicator f s)
        atTop (𝓝 (∫ _ in Ioo (0 : ℝ) T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun n ↦ hf.1.indicator measurableSet_Ioo) hf
        (fun n ↦ .of_forall fun s ↦ by
          by_cases hs : s ∈ Ioo 0 (hseq n)
          · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]
          · rw [indicator_of_notMem hs, norm_zero]; exact hf_nn s) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ n in atTop, hseq n < s :=
        (hh_zero.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hs.1)
      filter_upwards [hev] with n hn
      have hnot : s ∉ Ioo 0 (hseq n) := fun hmem ↦ not_lt.mpr hmem.2.le hn
      exact (indicator_of_notMem hnot f).symm
    rwa [integral_zero] at ht
  refine h0.congr fun n ↦ ?_
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (hh_le n))]

/-- Lipschitz bound on `V ↦ ∫_Ω primitive Φ (V x)` in `L²(Ω)` for bounded continuous `Φ`. -/
theorem abs_integral_primitive_sub_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hM : 0 ≤ M) (hΦ_bdd : ∀ r, |Φ r| ≤ M)
    (V₁ V₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    |(∫ x in ↑Ω, primitive Φ (V₁ x)) - ∫ x in ↑Ω, primitive Φ (V₂ x)| ≤
      M * √(volume.real (Ω : Set (EuclideanSpace ℝ (Fin N)))) * ‖V₁ - V₂‖ := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hΨ_cont : Continuous (primitive Φ) := continuous_primitive hΦ_cont
  have hΨ_bd : ∀ r : ℝ, |primitive Φ r| ≤ M * |r| := fun r ↦ by
    simpa [primitive_zero, sub_zero] using abs_primitive_sub_le hΦ_cont hΦ_bdd r 0
  have h1_int : Integrable (fun x ↦ primitive Φ (V₁ x)) μΩ :=
    (((Lp.memLp V₁).integrable one_le_two).abs.const_mul M).mono'
      (hΨ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V₁))
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
  have h2_int : Integrable (fun x ↦ primitive Φ (V₂ x)) μΩ :=
    (((Lp.memLp V₂).integrable one_le_two).abs.const_mul M).mono'
      (hΨ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V₂))
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
  rw [← integral_sub h1_int h2_int]
  have hcs := integral_mul_le_L2_sqrt (memLp_const (1 : ℝ)) (Lp.memLp (V₁ - V₂)).norm
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
  have hdiff_norm : √(∫ x in ↑Ω, ‖(V₁ - V₂) x‖ ^ 2) = ‖V₁ - V₂‖ := by
    have hsq : ∫ x in ↑Ω, ‖(V₁ - V₂) x‖ ^ 2 = ‖V₁ - V₂‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (L2.inner_def (𝕜 := ℝ) (V₁ - V₂) (V₁ - V₂)).symm
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  calc |∫ x in ↑Ω, (primitive Φ (V₁ x) - primitive Φ (V₂ x))|
      ≤ ∫ x in ↑Ω, |primitive Φ (V₁ x) - primitive Φ (V₂ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x in ↑Ω, M * ‖(V₁ - V₂) x‖ := by
        refine integral_mono_ae (h1_int.sub h2_int).abs
          (((Lp.memLp (V₁ - V₂)).integrable one_le_two).norm.const_mul M) ?_
        filter_upwards [Lp.coeFn_sub V₁ V₂] with x hx
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
        exact abs_primitive_sub_le hΦ_cont hΦ_bdd _ _
    _ = M * ∫ x in ↑Ω, ‖(V₁ - V₂) x‖ := integral_const_mul M _
    _ ≤ M * (√(volume.real (Ω : Set (EuclideanSpace ℝ (Fin N)))) * ‖V₁ - V₂‖) := by
        rw [← hdiff_norm]; exact mul_le_mul_of_nonneg_left hcs hM
    _ = M * √(volume.real (Ω : Set (EuclideanSpace ℝ (Fin N)))) * ‖V₁ - V₂‖ := by ring

end TauCeti.PDE
