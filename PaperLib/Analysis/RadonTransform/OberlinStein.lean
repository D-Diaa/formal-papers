module

public import PaperLib.Analysis.RadonTransform.OberlinStein.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Oberlin–Stein Inequalities, Bounded Radon Operators, and Radial Abel Formulas

This module completes the planar Oberlin–Stein $L^{3/2}(\mathbb{R}^2) \to L^3(\mathbb{S}^1
\times \mathbb{R})$ mapping theorem under standard Lean axioms, constructs the bounded continuous
linear
operators `MeasureTheory.realRadonCLM` and `MeasureTheory.realDualRadonCLM`, and establishes the
radial Abel integral reductions for the real planar Radon and dual Radon transforms:
1. Dual and primal planar Oberlin–Stein `eLpNorm` inequalities, a.e. slice/backprojection
   integrability, `MemLp` mapping theorems, and $L^{3/2}$–$L^{3/2}$ adjoint duality.
2. Bounded operators `MeasureTheory.realRadonCLM` and `MeasureTheory.realDualRadonCLM`,
   exact operator-norm equality $\|R\|_{L^{3/2}\to L^3} = \|R^*\|_{L^{3/2}\to L^3}$,
   and strict positivity via the unit-disk indicator witness.
3. Radial Abel integral formulas for $R(f_{\mathrm{rad}} \circ \|\cdot\|)$ and $R^*(g)$.

## Main declarations

- `MeasureTheory.exists_eLpNorm_realDualRadonTransform_oberlinStein`,
  `MeasureTheory.exists_eLpNorm_realRadonTransform_oberlinStein`,
  `MeasureTheory.ae_integrable_slice_of_memLp_three_halves`,
  `MeasureTheory.ae_integrable_dual_of_memLp_three_halves`,
  `MeasureTheory.memLp_realRadonTransform_of_memLp_three_halves`,
  `MeasureTheory.memLp_realDualRadonTransform_of_memLp_three_halves`,
  `MeasureTheory.integral_mul_realDualRadonTransform_of_memLp`.
- `MeasureTheory.realRadonCLM`, `MeasureTheory.realDualRadonCLM`,
  `MeasureTheory.realRadonCLM_ae_eq`, `MeasureTheory.realDualRadonCLM_ae_eq`,
  `MeasureTheory.integral_mul_realDualRadonCLM`,
  `MeasureTheory.norm_realRadonCLM_eq_norm_realDualRadonCLM`,
  `MeasureTheory.realRadonTransform_indicator_unitBall_two`,
  `MeasureTheory.norm_realRadonCLM_pos`, `MeasureTheory.norm_realDualRadonCLM_pos`.
- `MeasureTheory.realRadonTransform_radial_eq_integral`,
  `MeasureTheory.realRadonTransform_radial_eq_abel`,
  `MeasureTheory.realDualRadonTransform_radial_eq_cos`,
  `MeasureTheory.realDualRadonTransform_radial_even_eq_cos`,
  `MeasureTheory.realDualRadonTransform_radial_even_eq_abel`.
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal

section PlanarOberlinStein

/-- Planar dual Oberlin–Stein inequality: $\|R^* g\|_{L^3(\mathbb{R}^2)} \le C
\|g\|_{L^{3/2}(\mathbb{S}^1 \times \mathbb{R})}$, proved under standard Lean axioms. -/
theorem exists_eLpNorm_realDualRadonTransform_oberlinStein :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ,
      AEStronglyMeasurable (Function.uncurry g) radonMeasure2 →
      eLpNorm (realDualRadonTransform g) 3 volume ≤
        (C : ℝ≥0∞) * eLpNorm (Function.uncurry g) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2 := by
  obtain ⟨C, hC_pos, hdual⟩ := lintegral_cube_dualRadon_le
  refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
  let g₀ := Function.curry (hg.mk (Function.uncurry g))
  have hg₀_eq : Function.uncurry g₀ =ᵐ[radonMeasure2] Function.uncurry g := by
    simpa [g₀] using hg.ae_eq_mk.symm
  have hg₀_sm : AEStronglyMeasurable (Function.uncurry g₀) radonMeasure2 := by
    simpa [g₀] using hg.stronglyMeasurable_mk.aestronglyMeasurable
  have hg₀_meas : Measurable (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) := by
    simpa [g₀] using hg.stronglyMeasurable_mk.measurable.eNorm
  rw [← eLpNorm_congr_ae (ae_realDualRadonTransform_congr hg₀_eq), ← eLpNorm_congr_ae hg₀_eq,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (aestronglyMeasurable_realDualRadonTransform hg₀_sm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top hg₀_sm]
  simp only [ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat, one_div]
  have h_pt : (∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖realDualRadonTransform g₀ x‖ₑ ^ (3 : ℝ)) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂Measure.toSphere volume) ^ (3 : ℝ) :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (by
      simpa [realDualRadonTransform_apply] using eNorm_integral_le_lintegral_eNorm
        (μ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (fun ω ↦ g₀ ω ⟪x, ω.1⟫_ℝ)) (by norm_num)
  refine (ENNReal.rpow_le_rpow h_pt (by norm_num)).trans ?_
  simpa only [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using
    hdual (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) hg₀_meas

/-- Planar primal Oberlin–Stein inequality: $\|R f\|_{L^3(\mathbb{S}^1 \times \mathbb{R})} \le C
\|f\|_{L^{3/2}(\mathbb{R}^2)}$, proved under standard Lean axioms. -/
theorem exists_eLpNorm_realRadonTransform_oberlinStein :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      AEStronglyMeasurable f volume →
      eLpNorm (Function.uncurry (realRadonTransform f)) 3 radonMeasure2 ≤
        (C : ℝ≥0∞) * eLpNorm f ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume := by
  obtain ⟨C, hC_pos, hprimal⟩ := lintegral_cube_radon_le
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let f₀ := hf.mk f
  have hf₀_sm : AEStronglyMeasurable f₀ volume := hf.stronglyMeasurable_mk.aestronglyMeasurable
  have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) := hf.stronglyMeasurable_mk.measurable.eNorm
  rw [eLpNorm_congr_ae (ae_realRadonTransform_congr hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (aestronglyMeasurable_realRadonTransform hf₀_sm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top hf₀_sm]
  simp only [ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat, one_div]
  have h_pt : (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
      ‖Function.uncurry (realRadonTransform f₀) p‖ₑ ^ (3 : ℝ) ∂radonMeasure2) ≤
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, ‖f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) ^ (3 : ℝ) ∂radonMeasure2 :=
    lintegral_mono fun p ↦ ENNReal.rpow_le_rpow (by
      simpa [Function.uncurry, realRadonTransform_apply] using
        eNorm_integral_le_lintegral_eNorm (fun t : ℝ ↦ f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)))
      (by norm_num)
  refine (ENNReal.rpow_le_rpow h_pt (by norm_num)).trans ?_
  simpa only [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using
    hprimal (fun x ↦ ‖f₀ x‖ₑ) hf₀_meas

/-- Every $f \in L^{3/2}(\mathbb{R}^2)$ belongs to $L^1$ along almost every line in
$\mathbb{S}^1 \times \mathbb{R}$. -/
theorem ae_integrable_slice_of_memLp_three_halves {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume) :
    ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonMeasure2,
      Integrable (fun t : ℝ ↦ f (p.2 • p.1.1 + t • perpUnit2 p.1.1)) volume := by
  obtain ⟨C, _, hprimal⟩ := lintegral_cube_radon_le
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  have hfin : (∫⁻ p, (∫⁻ t : ℝ, ‖f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) ^ (3 : ℝ)
      ∂radonMeasure2) < ⊤ := by
    have hb := hprimal (fun x ↦ ‖f₀ x‖ₑ) hf₀_meas
    have hlt : (C : ℝ≥0∞) * (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) < ⊤ := by
      have hlp : (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
          eLpNorm f ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume := by
        rw [eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
            hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable]
        norm_num; rfl
      rw [hlp]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top
    have hlt3 := hb.trans_lt hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt3; exact lt_irrefl ⊤ hlt3
  have hTF_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, ‖f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) :=
    (hf₀_meas.comp ((measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_fst.fst)).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp
        (measurable_subtype_coe.comp measurable_fst.fst))))).lintegral_prod_right'
  have h_ae_lt : ∀ᵐ p ∂radonMeasure2,
      (∫⁻ t : ℝ, ‖f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)‖ₑ) < ⊤ :=
    (ae_lt_top (hTF_meas.pow_const (3 : ℝ)) hfin.ne).mono fun p hp ↦ by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hp; exact lt_irrefl ⊤ hp
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null hf.aestronglyMeasurable.ae_eq_mk
  have h_ae_eq : ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonMeasure2,
      (fun t : ℝ ↦ f (p.2 • p.1.1 + t • perpUnit2 p.1.1)) =ᵐ[volume]
        fun t : ℝ ↦ f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1) := by
    let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
    have hindN : Measurable indN := measurable_const.indicator hN_meas
    have h_l : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) :=
      (hindN.comp ((measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_fst.fst)).add
        (measurable_snd.smul (continuous_perpUnit2.measurable.comp
          (measurable_subtype_coe.comp measurable_fst.fst))))).lintegral_prod_right'
    have hz : ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • p.1.1 + t • perpUnit2 p.1.1)) ∂radonMeasure2 = 0 := by
      rw [radonMeasure2_def, lintegral_prod _ h_l.aemeasurable]
      refine (lintegral_eq_zero_iff h_l.lintegral_prod_right').mpr (.of_forall fun ω ↦ ?_)
      have hm : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv ω q)) :=
        hindN.comp (planarFrameEquiv ω).measurable
      change ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
      rw [← lintegral_prod _ hm.aemeasurable,
        (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
          (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
    refine ((lintegral_eq_zero_iff h_l).mp hz).mono fun p hp ↦ ?_
    exact ((lintegral_eq_zero_iff (hindN.comp (measurable_const.add
      (measurable_id.smul_const (perpUnit2 p.1.1))))).mp hp).mono fun t ht ↦ by_contra fun hne ↦ by
        simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht
  refine (h_ae_lt.and h_ae_eq).mono fun p ⟨hp_lt, hp_eq⟩ ↦ ?_
  have hsm : AEStronglyMeasurable (fun t : ℝ ↦ f₀ (p.2 • p.1.1 + t • perpUnit2 p.1.1)) volume :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.1)))).aestronglyMeasurable
  exact Integrable.congr ⟨hsm, hp_lt⟩ hp_eq.symm

/-- Every $g \in L^{3/2}(\mathbb{S}^1 \times \mathbb{R})$ is integrable along almost every
backprojection circle $\omega \mapsto g(\omega, \langle x, \omega \rangle)$. -/
theorem ae_integrable_dual_of_memLp_three_halves
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g ω ⟪x, ω.1⟫_ℝ)
        (Measure.toSphere volume) := by
  obtain ⟨C, _, hdual⟩ := lintegral_cube_dualRadon_le
  let g₀ := Function.curry (hg.aestronglyMeasurable.mk (Function.uncurry g))
  have hg₀_eq : Function.uncurry g₀ =ᵐ[radonMeasure2] Function.uncurry g := by
    simpa [g₀] using hg.aestronglyMeasurable.ae_eq_mk.symm
  have hg₀_meas : Measurable (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) := by
    simpa [g₀] using hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  have hfin : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) ^ (3 : ℝ)) < ⊤ := by
    have hb := hdual (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) hg₀_meas
    have hlt : (C : ℝ≥0∞) * (∫⁻ p, ‖Function.uncurry g₀ p‖ₑ ^ (3 / 2 : ℝ) ∂radonMeasure2) ^
        (2 / 3 : ℝ) < ⊤ := by
      have hlp : (∫⁻ p, ‖Function.uncurry g₀ p‖ₑ ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) =
          eLpNorm (Function.uncurry g) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2 := by
        rw [← eLpNorm_congr_ae hg₀_eq,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
            (by simpa [g₀] using
              hg.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable)]
        norm_num
      rw [hlp]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top
    have hlt3 := hb.trans_lt hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have htop' : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖Function.uncurry g₀ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂Measure.toSphere volume) ^ (3 : ℝ)) = ⊤ := htop
    rw [htop', ENNReal.top_rpow_of_pos (by norm_num)] at hlt3; exact lt_irrefl ⊤ hlt3
  have hinner_c : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ⟪q.1, q.2.1⟫_ℝ) :=
    continuous_fst.inner (continuous_subtype_val.comp continuous_snd)
  have hT_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) :=
    (hg₀_meas.comp (measurable_snd.prodMk hinner_c.measurable)).lintegral_prod_right'
  have h_ae_lt : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) < ⊤ :=
    (ae_lt_top (hT_meas.pow_const (3 : ℝ)) hfin.ne).mono fun x hx ↦ by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx; exact lt_irrefl ⊤ hx
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg₀_eq
  have h_ae_eq : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g₀ ω ⟪x, ω.1⟫_ℝ) =ᵐ[
          Measure.toSphere volume]
        fun ω ↦ g ω ⟪x, ω.1⟫_ℝ := by
    let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N.indicator 1
    have hindN : Measurable indN := measurable_const.indicator hN_meas
    have h_ind_meas : Measurable
        (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          indN (q.2, ⟪q.1, q.2.1⟫_ℝ)) :=
      hindN.comp (measurable_snd.prodMk hinner_c.measurable)
    have hz : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          indN (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) = 0 := by
      have h1 := lintegral_mul_dualRadon_eq (F := fun _ ↦ 1) measurable_const hindN
      simp only [one_mul] at h1
      rw [h1]
      have hN_slices : ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonMeasure2,
          indN p = 0 :=
        (lintegral_eq_zero_iff hindN).mp (by rw [lintegral_indicator_one hN_meas, hN_zero])
      exact (lintegral_eq_zero_iff ((measurable_const.lintegral_prod_right').mul hindN)).mpr
        (hN_slices.mono fun p hp ↦ by simp [hp])
    refine ((lintegral_eq_zero_iff h_ind_meas.lintegral_prod_right').mp hz).mono fun x hx ↦ ?_
    have hm_x : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        indN (ω, ⟪x, ω.1⟫_ℝ)) :=
      hindN.comp (measurable_id.prodMk (Continuous.measurable
        (continuous_const.inner continuous_subtype_val)))
    exact ((lintegral_eq_zero_iff hm_x).mp hx).mono fun ω hω ↦ by_contra fun hne ↦ by
      have hmem : (ω, ⟪x, ω.1⟫_ℝ) ∈ N := hN_sub hne
      simp [indN, Set.indicator_of_mem hmem] at hω
  refine (h_ae_lt.and h_ae_eq).mono fun x ⟨hx_lt, hx_eq⟩ ↦ ?_
  have hsm : AEStronglyMeasurable
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g₀ ω ⟪x, ω.1⟫_ℝ)
      (Measure.toSphere volume) :=
    (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_id.prodMk (Continuous.measurable
        (continuous_const.inner continuous_subtype_val)))).aestronglyMeasurable
  exact Integrable.congr ⟨hsm, hx_lt⟩ hx_eq

theorem memLp_realRadonTransform_of_memLp_three_halves {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume) :
    MemLp (Function.uncurry (realRadonTransform f)) 3 radonMeasure2 := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_realRadonTransform_oberlinStein
  exact (hC f hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

theorem memLp_realDualRadonTransform_of_memLp_three_halves
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
    MemLp (realDualRadonTransform g) 3 volume := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_realDualRadonTransform_oberlinStein
  exact (hC g hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

/-- Adjoint duality for $f \in L^{3/2}(\mathbb{R}^2)$ and
$g \in L^{3/2}(\mathbb{S}^1 \times \mathbb{R})$. -/
theorem integral_mul_realDualRadonTransform_of_memLp
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
    ∫ x, f x * realDualRadonTransform g x =
      ∫ p, realRadonTransform f p.1 p.2 * g p.1 p.2 ∂radonMeasure2 := by
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ := Function.curry (hg.aestronglyMeasurable.mk (Function.uncurry g))
  have hf₀_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hg₀_eq : Function.uncurry g =ᵐ[radonMeasure2] Function.uncurry g₀ := by
    simpa [g₀] using hg.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume := hf.ae_eq hf₀_eq
  have hg₀_mem : MemLp (Function.uncurry g₀) ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2 :=
    hg.ae_eq hg₀_eq
  have hlhs_eq : ∫ x, f x * realDualRadonTransform g x = ∫ x, f₀ x * realDualRadonTransform g₀ x :=
    integral_congr_ae (hf₀_eq.mul (ae_realDualRadonTransform_congr hg₀_eq))
  have hrhs_eq : ∫ p, realRadonTransform f p.1 p.2 * g p.1 p.2 ∂radonMeasure2 =
      ∫ p, realRadonTransform f₀ p.1 p.2 * g₀ p.1 p.2 ∂radonMeasure2 :=
    integral_congr_ae ((ae_realRadonTransform_congr hf₀_eq).mul hg₀_eq)
  rw [hlhs_eq, hrhs_eq]
  apply integral_mul_realDualRadonTransform
  · have hmap : Measurable
        (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (p.2, ⟪p.1, p.2.1⟫_ℝ)) :=
      measurable_snd.prodMk (Continuous.measurable (by fun_prop))
    have hsm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          f₀ p.1 * g₀ p.2 ⟪p.1, p.2.1⟫_ℝ) (volume.prod (Measure.toSphere volume)) :=
      ((hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_fst).mul
        (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable hmap)).aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    obtain ⟨C, _, hdual⟩ := lintegral_cube_dualRadon_le
    have hf₀_m : Measurable (fun x ↦ ‖f₀ x‖ₑ) :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
    have hg₀_m : Measurable (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) := by
      simpa [g₀] using hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
    have hprod_eq : (∫⁻ p : EuclideanSpace ℝ (Fin 2) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖f₀ p.1 * g₀ p.2 ⟪p.1, p.2.1⟫_ℝ‖ₑ ∂(volume.prod (Measure.toSphere volume))) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖f₀ x‖ₑ *
          ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume := by
      simp_rw [eNorm_mul]
      have h_int_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖f₀ p.1‖ₑ * ‖g₀ p.2 ⟪p.1, p.2.1⟫_ℝ‖ₑ) :=
        (hf₀_m.comp measurable_fst).mul (hg₀_m.comp hmap)
      rw [lintegral_prod _ h_int_m.aemeasurable]
      exact lintegral_congr fun x ↦ by
        dsimp only
        exact lintegral_const_mul _ (hg₀_m.comp (measurable_id.prodMk (Continuous.measurable
          (continuous_const.inner continuous_subtype_val))))
    rw [HasFiniteIntegral, hprod_eq]
    have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hdual_m : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) :=
      (hg₀_m.comp hmap).lintegral_prod_right'
    have h_h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      hf₀_m.aemeasurable hdual_m.aemeasurable
    change (∫⁻ x, ‖f₀ x‖ₑ * ∫⁻ ω, ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) ≤
        (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
          (∫⁻ x, (∫⁻ ω, ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      at h_h
    rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h_h
    calc
      (∫⁻ x, ‖f₀ x‖ₑ * ∫⁻ ω, ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume)
        ≤ (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
            (∫⁻ x, (∫⁻ ω, ‖g₀ ω ⟪x, ω.1⟫_ℝ‖ₑ ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
            h_h
      _ ≤ (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
            ((C : ℝ≥0∞) * (∫⁻ p, ‖Function.uncurry g₀ p‖ₑ ^ (3 / 2 : ℝ) ∂radonMeasure2) ^
              (2 / 3 : ℝ)) := by
          gcongr; exact hdual (fun p ↦ ‖Function.uncurry g₀ p‖ₑ) hg₀_m
      _ < ⊤ := by
          have h1 : (∫⁻ x, ‖f₀ x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) < ⊤ := by
            have := hf₀_mem.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
              hf₀_mem.aestronglyMeasurable] at this
            simpa using this
          have h2 : (∫⁻ p, ‖Function.uncurry g₀ p‖ₑ ^ (3 / 2 : ℝ) ∂radonMeasure2) ^
              (2 / 3 : ℝ) < ⊤ := by
            have := hg₀_mem.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
              hg₀_mem.aestronglyMeasurable] at this
            simpa using this
          exact ENNReal.mul_lt_top h1 (ENNReal.mul_lt_top ENNReal.coe_lt_top h2)
  · have hRf₀ := memLp_realRadonTransform_of_memLp_three_halves hf₀_mem
    have : ENNReal.HolderTriple 3 ((3 / 2 : ℝ≥0) : ℝ≥0∞) 1 := ⟨by
      rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) from rfl,
        show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
      norm_num⟩
    exact hRf₀.integrable_mul hg₀_mem

end PlanarOberlinStein

section RealPlanarRadonCLM

/-- Canonical `Fact (1 ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞))` instance supporting `Lp` normed space
structure for exponent $3/2$. -/
instance instFactOneLeThreeHalvesENNReal : Fact (1 ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num⟩

/-- Canonical `Fact (1 ≤ (3 : ℝ≥0∞))` instance supporting `Lp` normed space structure for
exponent $3$. -/
instance instFactOneLeThreeENNReal : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The planar Radon transform as a bounded continuous linear operator
$R : L^{3/2}(\mathbb{R}^2) \to L^3(\mathbb{S}^1 \times \mathbb{R})$. -/
noncomputable def realRadonCLM :
    Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℝ 3 radonMeasure2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f)).toLp
        (Function.uncurry (realRadonTransform f))
      map_add' := fun f₁ f₂ ↦ by
        have hm₁ := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f₁)
        have hm₂ := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f₂)
        have hm₁₂ := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp (f₁ + f₂))
        rw [← MemLp.toLp_add hm₁ hm₂]
        refine MemLp.toLp_congr hm₁₂ (hm₁.add hm₂) ?_
        have hadd := ae_realRadonTransform_congr (Lp.coeFn_add f₁ f₂)
        have h1 := ae_integrable_slice_of_memLp_three_halves (Lp.memLp f₁)
        have h2 := ae_integrable_slice_of_memLp_three_halves (Lp.memLp f₂)
        filter_upwards [hadd, h1, h2] with p hp hp₁ hp₂
        simpa [Function.uncurry, Pi.add_apply] using
          hp.trans (realRadonTransform_add p.1 p.2 hp₁ hp₂)
      map_smul' := fun c f ↦ by
        have hm := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f)
        have hmc := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp (c • f))
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c hm]
        refine MemLp.toLp_congr hmc (hm.const_smul c) ?_
        have hsmul := ae_realRadonTransform_congr (Lp.coeFn_smul c f)
        filter_upwards [hsmul] with p hp
        simpa [Function.uncurry, Pi.smul_apply, smul_eq_mul] using
          hp.trans (realRadonTransform_smul c f p.1 p.2) }
    (exists_eLpNorm_realRadonTransform_oberlinStein.choose : ℝ)
    (fun f ↦ by
      have hmem := memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f)
      change ‖hmem.toLp (Function.uncurry (realRadonTransform f))‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
      have hle := exists_eLpNorm_realRadonTransform_oberlinStein.choose_spec.2 f
        (Lp.memLp f).aestronglyMeasurable
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f).eLpNorm_ne_top) hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at htoReal)

/-- Almost-everywhere evaluation of `realRadonCLM`. -/
theorem realRadonCLM_ae_eq
    (f : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (realRadonCLM f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[radonMeasure2]
      Function.uncurry (realRadonTransform f) :=
  (memLp_realRadonTransform_of_memLp_three_halves (Lp.memLp f)).coeFn_toLp

/-- The planar dual Radon transform as a bounded continuous linear operator
$R^* : L^{3/2}(\mathbb{S}^1 \times \mathbb{R}) \to L^3(\mathbb{R}^2)$. -/
noncomputable def realDualRadonCLM :
    Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2 →L[ℝ]
      Lp ℝ 3 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g)
          (by simpa using Lp.memLp g)).toLp (realDualRadonTransform (Function.curry g))
      map_add' := fun g₁ g₂ ↦ by
        have hm₁ := memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g₁)
          (by simpa using Lp.memLp g₁)
        have hm₂ := memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g₂)
          (by simpa using Lp.memLp g₂)
        have hm₁₂ := memLp_realDualRadonTransform_of_memLp_three_halves
          (g := Function.curry ((g₁ + g₂ : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ))
          (by simpa only [Function.uncurry_curry] using Lp.memLp (g₁ + g₂))
        rw [← MemLp.toLp_add hm₁ hm₂]
        refine MemLp.toLp_congr hm₁₂ (hm₁.add hm₂) ?_
        have hadd := ae_realDualRadonTransform_congr
          (g₁ := Function.curry ((g₁ + g₂ : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ))
          (g₂ := fun ω s ↦ g₁ (ω, s) + g₂ (ω, s))
          ((Lp.coeFn_add g₁ g₂).mono fun p hp ↦ by simpa [Function.uncurry] using hp)
        have h1 := ae_integrable_dual_of_memLp_three_halves (g := Function.curry g₁)
          (by simpa using Lp.memLp g₁)
        have h2 := ae_integrable_dual_of_memLp_three_halves (g := Function.curry g₂)
          (by simpa using Lp.memLp g₂)
        filter_upwards [hadd, h1, h2] with x hx hx₁ hx₂
        simpa [Pi.add_apply] using hx.trans (realDualRadonTransform_add x hx₁ hx₂)
      map_smul' := fun c g ↦ by
        have hm := memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g)
          (by simpa using Lp.memLp g)
        have hmc := memLp_realDualRadonTransform_of_memLp_three_halves
          (g := Function.curry ((c • g : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ))
          (by simpa only [Function.uncurry_curry] using Lp.memLp (c • g))
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c hm]
        refine MemLp.toLp_congr hmc (hm.const_smul c) ?_
        have hsmul := ae_realDualRadonTransform_congr
          (g₁ := Function.curry ((c • g : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ))
          (g₂ := fun ω s ↦ c * g (ω, s))
          ((Lp.coeFn_smul c g).mono fun p hp ↦ by
            simpa [Function.uncurry, smul_eq_mul] using hp)
        filter_upwards [hsmul] with x hx
        simpa [Pi.smul_apply, smul_eq_mul] using
          hx.trans (realDualRadonTransform_smul c (Function.curry g) x) }
    (exists_eLpNorm_realDualRadonTransform_oberlinStein.choose : ℝ)
    (fun g ↦ by
      have hmem := memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g)
        (by simpa using Lp.memLp g)
      change ‖hmem.toLp (realDualRadonTransform (Function.curry g))‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
      have hle := exists_eLpNorm_realDualRadonTransform_oberlinStein.choose_spec.2
        (Function.curry g) (by simpa using (Lp.memLp g).aestronglyMeasurable)
      simp only [Function.uncurry_curry] at hle
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp g).eLpNorm_ne_top) hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at htoReal)

/-- Almost-everywhere evaluation of `realDualRadonCLM`. -/
theorem realDualRadonCLM_ae_eq (g : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
    (realDualRadonCLM g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      realDualRadonTransform (Function.curry g) :=
  (memLp_realDualRadonTransform_of_memLp_three_halves (g := Function.curry g)
    (by simpa using Lp.memLp g)).coeFn_toLp

/-- Operator-level adjoint duality between `realRadonCLM` and `realDualRadonCLM`:
$\int_{\mathbb{R}^2} f(x) (R^* g)(x)\,dx =
\int_{\mathbb{S}^1 \times \mathbb{R}} (R f)(\omega, s) g(\omega, s)\,d\sigma\,ds$. -/
theorem integral_mul_realDualRadonCLM
    (f : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (g : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) radonMeasure2) :
    ∫ x, f x * realDualRadonCLM g x =
      ∫ p, realRadonCLM f p * g p ∂radonMeasure2 := by
  have hl : ∫ x, f x * realDualRadonCLM g x =
      ∫ x, f x * realDualRadonTransform (Function.curry g) x :=
    integral_congr_ae (Filter.EventuallyEq.rfl.mul (realDualRadonCLM_ae_eq g))
  have hr : ∫ p, realRadonCLM f p * g p ∂radonMeasure2 =
      ∫ p, realRadonTransform f p.1 p.2 * Function.curry g p.1 p.2 ∂radonMeasure2 :=
    integral_congr_ae ((realRadonCLM_ae_eq f).mul Filter.EventuallyEq.rfl)
  rw [hl, hr]
  exact integral_mul_realDualRadonTransform_of_memLp (Lp.memLp f) (by simpa using Lp.memLp g)

private lemma lp_norm_cube_pairing {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 3 μ) :
    ∃ v : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) μ,
      ‖v‖ = ‖u‖ ^ 2 ∧ ∫ a, u a * v a ∂μ = ‖u‖ ^ 3 := by
  let g : α → ℝ := fun a ↦ u a * |u a|
  have hg_sm : AEStronglyMeasurable g μ :=
    (Lp.memLp u).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)
  have hg_enorm : ∀ a, ‖g a‖ₑ ^ (3 / 2 : ℝ) = ‖u a‖ₑ ^ (3 : ℝ) := fun a ↦ by
    have h1 : ‖g a‖ₑ = ‖u a‖ₑ ^ (2 : ℝ) := by
      simp only [g, eNorm_mul, eNorm_abs, ENNReal.rpow_two, sq]
    rw [h1, ← ENNReal.rpow_mul]; norm_num
  have hg_lp : eLpNorm g ((3 / 2 : ℝ≥0) : ℝ≥0∞) μ = (eLpNorm u 3 μ) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top hg_sm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.memLp u).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat,
      ← ENNReal.rpow_mul]
    rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
    simp_rw [hg_enorm]
  have hg_mem : MemLp g ((3 / 2 : ℝ≥0) : ℝ≥0∞) μ := by
    rw [MemLp, hg_lp]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.memLp u).eLpNorm_ne_top
  refine ⟨hg_mem.toLp g, ?_, ?_⟩
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_mem.coeFn_toLp, hg_lp,
      ENNReal.rpow_two, ENNReal.toReal_pow]
  · have hint_eq : ∫ a, u a * (hg_mem.toLp g) a ∂μ = ∫ a, |u a| ^ (3 : ℝ) ∂μ := by
      refine integral_congr_ae (hg_mem.coeFn_toLp.mono fun a ha ↦ ?_)
      dsimp only
      rw [ha]; dsimp only [g]
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rcases le_or_gt 0 (u a) with h | h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg h]; ring
    rw [hint_eq, Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.memLp u).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlt : (∫⁻ a, ‖u a‖ₑ ^ (3 : ℝ) ∂μ) < ⊤ := by
      have := (Lp.memLp u).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.memLp u).aestronglyMeasurable] at this
      simp only [ENNReal.toReal_ofNat] at this
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this; exact lt_irrefl ⊤ this
    have hcube : ((∫⁻ a, ‖u a‖ₑ ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)).toReal ^ 3 =
        (∫⁻ a, ‖u a‖ₑ ^ (3 : ℝ) ∂μ).toReal := by
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [hcube, ← integral_toReal ((Lp.memLp u).aestronglyMeasurable.eNorm.pow_const (3 : ℝ))
      (ae_lt_top' ((Lp.memLp u).aestronglyMeasurable.eNorm.pow_const (3 : ℝ)) hlt.ne)]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma integral_mul_le_norm_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 3 μ) (v : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) μ) :
    ∫ a, u a * v a ∂μ ≤ ‖u‖ * ‖v‖ := by
  have hconj : Real.HolderConjugate 3 (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : ∫ a, u a * v a ∂μ ≤ ∫ a, |u a| * |v a| ∂μ := by
    have htri : ENNReal.HolderTriple 3 ((3 / 2 : ℝ≥0) : ℝ≥0∞) 1 := ⟨by
      rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) from rfl,
        show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]; norm_num⟩
    refine integral_mono ((Lp.memLp u).integrable_mul (Lp.memLp v))
      ((Lp.memLp u).abs.integrable_mul (Lp.memLp v).abs) fun a ↦ ?_
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  have h3_ofReal : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  have h32_ofReal : ENNReal.ofReal (3 / 2 : ℝ) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    rfl
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun a ↦ abs_nonneg (u a)) (.of_forall fun a ↦ abs_nonneg (v a))
    (by rw [h3_ofReal]; exact (Lp.memLp u).abs)
    (by rw [h32_ofReal]; exact (Lp.memLp v).abs)
  refine h1.trans (h2.trans_eq ?_)
  congr 1
  · rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.memLp u).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlt : (∫⁻ a, ‖u a‖ₑ ^ (3 : ℝ) ∂μ) < ⊤ := by
      have := (Lp.memLp u).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.memLp u).aestronglyMeasurable] at this
      simp only [ENNReal.toReal_ofNat] at this
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this; exact lt_irrefl ⊤ this
    rw [← ENNReal.toReal_rpow, ← integral_toReal
      ((Lp.memLp u).aestronglyMeasurable.eNorm.pow_const (3 : ℝ))
      (ae_lt_top' ((Lp.memLp u).aestronglyMeasurable.eNorm.pow_const (3 : ℝ)) hlt.ne)]
    congr 1; refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  · rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
      (Lp.memLp v).aestronglyMeasurable]
    simp only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat]
    have hlt : (∫⁻ a, ‖v a‖ₑ ^ (3 / 2 : ℝ) ∂μ) < ⊤ := by
      have := (Lp.memLp v).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
        (Lp.memLp v).aestronglyMeasurable] at this
      simp only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat] at this
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this; exact lt_irrefl ⊤ this
    rw [← ENNReal.toReal_rpow, ← integral_toReal
      ((Lp.memLp v).aestronglyMeasurable.eNorm.pow_const (3 / 2 : ℝ))
      (ae_lt_top' ((Lp.memLp v).aestronglyMeasurable.eNorm.pow_const (3 / 2 : ℝ)) hlt.ne)]
    congr 1; refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Exact equality of operator norms $\|R\|_{L^{3/2} \to L^3} = \|R^*\|_{L^{3/2} \to L^3}$. -/
theorem norm_realRadonCLM_eq_norm_realDualRadonCLM :
    ‖realRadonCLM‖ = ‖realDualRadonCLM‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound realRadonCLM (norm_nonneg _) fun f ↦ ?_
    by_cases h0 : ‖realRadonCLM f‖ = 0
    · rw [h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpos : 0 < ‖realRadonCLM f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨v, hv_norm, hv_int⟩ := lp_norm_cube_pairing (realRadonCLM f)
    have hbound : ‖realRadonCLM f‖ ^ 3 ≤ ‖realDualRadonCLM‖ * ‖f‖ * ‖realRadonCLM f‖ ^ 2 := by
      calc
        ‖realRadonCLM f‖ ^ 3 = ∫ p, realRadonCLM f p * v p ∂radonMeasure2 := hv_int.symm
        _ = ∫ x, f x * realDualRadonCLM v x := (integral_mul_realDualRadonCLM f v).symm
        _ = ∫ x, realDualRadonCLM v x * f x := integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
        _ ≤ ‖realDualRadonCLM v‖ * ‖f‖ := integral_mul_le_norm_mul_norm (realDualRadonCLM v) f
        _ ≤ (‖realDualRadonCLM‖ * ‖v‖) * ‖f‖ := by gcongr; exact realDualRadonCLM.le_opNorm v
        _ = ‖realDualRadonCLM‖ * ‖f‖ * ‖realRadonCLM f‖ ^ 2 := by rw [hv_norm]; ring
    nlinarith [sq_pos_of_pos hpos]
  · refine ContinuousLinearMap.opNorm_le_bound realDualRadonCLM (norm_nonneg _) fun g ↦ ?_
    by_cases h0 : ‖realDualRadonCLM g‖ = 0
    · rw [h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpos : 0 < ‖realDualRadonCLM g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨v, hv_norm, hv_int⟩ := lp_norm_cube_pairing (realDualRadonCLM g)
    have hbound : ‖realDualRadonCLM g‖ ^ 3 ≤ ‖realRadonCLM‖ * ‖g‖ * ‖realDualRadonCLM g‖ ^ 2 := by
      calc
        ‖realDualRadonCLM g‖ ^ 3 = ∫ x, realDualRadonCLM g x * v x := hv_int.symm
        _ = ∫ x, v x * realDualRadonCLM g x := integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
        _ = ∫ p, realRadonCLM v p * g p ∂radonMeasure2 := integral_mul_realDualRadonCLM v g
        _ ≤ ‖realRadonCLM v‖ * ‖g‖ := integral_mul_le_norm_mul_norm (realRadonCLM v) g
        _ ≤ (‖realRadonCLM‖ * ‖v‖) * ‖g‖ := by gcongr; exact realRadonCLM.le_opNorm v
        _ = ‖realRadonCLM‖ * ‖g‖ * ‖realDualRadonCLM g‖ ^ 2 := by rw [hv_norm]; ring
    nlinarith [sq_pos_of_pos hpos]

/-- Explicit real planar Radon transform of the open unit-disk indicator $\mathbf{1}_{B(0, 1)}$:
$R(\mathbf{1}_{B(0, 1)})(\omega, s) = 2 \sqrt{1 - s^2}$ for $|s| \le 1$ and $0$ otherwise. -/
theorem realRadonTransform_indicator_unitBall_two
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform
        (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))) ω s =
      if |s| ≤ 1 then 2 * Real.sqrt (1 - s ^ 2) else 0 := by
  rw [realRadonTransform_eq_re_radonTransform]
  have hind : (fun x ↦
      ((Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)) x : ℝ) :
        ℂ)) = Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℂ)) := by
    ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hx]
  rw [hind, radonTransform_indicator_unitBall_two ω.1 (by simp) s]
  split_ifs <;> simp

/-- Non-vacuity witness: the planar Radon operator $R : L^{3/2}(\mathbb{R}^2) \to
L^3(\mathbb{S}^1 \times \mathbb{R})$ has strictly positive operator norm. -/
theorem norm_realRadonCLM_pos : 0 < ‖realRadonCLM‖ := by
  let ind : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))
  have hmem : MemLp ind ((3 / 2 : ℝ≥0) : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1
      (Or.inr measure_ball_lt_top.ne)
  let f : Lp ℝ ((3 / 2 : ℝ≥0) : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    hmem.toLp ind
  have hRf_ne : realRadonCLM f ≠ 0 := by
    intro hz
    have hae : (realRadonCLM f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[
        radonMeasure2] 0 := by
      rw [hz]; exact Lp.coeFn_zero _ _ _
    have hcon := (realRadonCLM_ae_eq f).symm.trans hae
    have hind_ae := ae_realRadonTransform_congr hmem.coeFn_toLp
    have hzero : Function.uncurry (realRadonTransform ind) =ᵐ[radonMeasure2] 0 :=
      hind_ae.symm.trans hcon
    have hint_eq : ∫⁻ p, ‖Function.uncurry (realRadonTransform ind) p‖ₑ ∂radonMeasure2 = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (hzero.mono fun p hp ↦ by simp [hp])]
      simp
    have hint_pos : 0 < ∫⁻ p, ‖Function.uncurry (realRadonTransform ind) p‖ₑ ∂radonMeasure2 := by
      let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) :=
        Set.univ ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
      have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
      have hS_pos : 0 < radonMeasure2 S := by
        rw [radonMeasure2_def, Measure.prod_prod, toSphere_volume_two_univ, Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      calc
        0 < 1 * radonMeasure2 S := ENNReal.mul_pos one_ne_zero hS_pos.ne'
        _ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂radonMeasure2 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ p in S, ‖Function.uncurry (realRadonTransform ind) p‖ₑ ∂radonMeasure2 := by
            refine setLIntegral_mono_ae' hS_meas (.of_forall fun p hp ↦ ?_)
            have hs : |p.2| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]
            have hval := realRadonTransform_indicator_unitBall_two p.1 p.2
            dsimp only [Function.uncurry, ind]
            rw [hval]
            simp only [hs, ↓reduceIte]
            rw [Real.eNorm_eq_ofReal (by positivity)]
            have hge : (1 : ℝ) ≤ 2 * Real.sqrt (1 - p.2 ^ 2) := by
              have hsq : (1 / 4 : ℝ) ≤ 1 - p.2 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
              have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - p.2 ^ 2) := by
                have := Real.sqrt_le_sqrt hsq
                rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
                  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                  at this
              linarith
            simpa using ENNReal.ofReal_le_ofReal hge
        _ ≤ ∫⁻ p, ‖Function.uncurry (realRadonTransform ind) p‖ₑ ∂radonMeasure2 :=
            setLIntegral_le_lintegral S _
    exact hint_pos.ne' hint_eq
  have hnorm_pos : 0 < ‖realRadonCLM f‖ := norm_pos_iff.mpr hRf_ne
  by_contra hle
  push Not at hle
  have h0 : ‖realRadonCLM‖ = 0 := le_antisymm hle (norm_nonneg _)
  have := realRadonCLM.le_opNorm f
  rw [h0, zero_mul] at this
  linarith

/-- Non-vacuity witness: the planar dual Radon operator $R^* : L^{3/2}(\mathbb{S}^1 \times
\mathbb{R}) \to L^3(\mathbb{R}^2)$ has strictly positive operator norm. -/
theorem norm_realDualRadonCLM_pos : 0 < ‖realDualRadonCLM‖ := by
  rw [← norm_realRadonCLM_eq_norm_realDualRadonCLM]
  exact norm_realRadonCLM_pos

end RealPlanarRadonCLM

section RadialAbelFormulas

/-- For a radial function $x \mapsto f_{\mathrm{rad}}(\|x\|)$ on $\mathbb{R}^2$, its planar Radon
transform depends only on $s$ via $R(f_{\mathrm{rad}} \circ \|\cdot\|)(\omega, s) =
\int_{\mathbb{R}} f_{\mathrm{rad}}(\sqrt{s^2 + t^2})\,dt$. -/
theorem realRadonTransform_radial_eq_integral (f_rad : ℝ → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ f_rad ‖x‖) ω s =
      ∫ t : ℝ, f_rad (Real.sqrt (s ^ 2 + t ^ 2)) := by
  rw [realRadonTransform_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  have hω : ‖ω.1‖ = 1 := by simp
  have hperp_norm : ‖perpUnit2 ω.1‖ = 1 := by
    rw [norm_perpUnit2, hω]
  have hperp_inner : ⟪ω.1, perpUnit2 ω.1⟫_ℝ = 0 := inner_perpUnit2_right ω.1
  have hsq : ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hω, hperp_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, hperp_inner]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Abel integral representation of the planar Radon transform of a radial function:
$R(f_{\mathrm{rad}} \circ \|\cdot\|)(\omega, s) =
2 \int_{|s|}^\infty \frac{r f_{\mathrm{rad}}(r)}{\sqrt{r^2 - s^2}}\,dr$. -/
theorem realRadonTransform_radial_eq_abel (f_rad : ℝ → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ f_rad ‖x‖) ω s =
      2 * ∫ r in Set.Ioi |s|, r * f_rad r / Real.sqrt (r ^ 2 - s ^ 2) := by
  rw [realRadonTransform_radial_eq_integral]
  have heven : ∫ t : ℝ, f_rad (Real.sqrt (s ^ 2 + t ^ 2)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), f_rad (Real.sqrt (s ^ 2 + t ^ 2)) := by
    let F : ℝ → ℝ := fun t ↦ f_rad (Real.sqrt (s ^ 2 + t ^ 2))
    by_cases hint : IntegrableOn F (Set.Ioi 0)
    · have hint_neg : IntegrableOn F (Set.Iic 0) := by
        have hcomp :=
          (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ici (0 : ℝ)) (f := F)
        have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
        rw [hpre] at hcomp
        have hIci : IntegrableOn F (Set.Ici 0) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
        have heq : F ∘ (fun t : ℝ ↦ -t) = F := by ext t; simp [F]
        rw [heq] at hcomp
        exact hcomp.mpr hIci
      have hval_neg : (∫ t in Set.Iic (0 : ℝ), F t) = ∫ t in Set.Ioi (0 : ℝ), F t := by
        have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext t; simp
        have h1 : (∫ t in Set.Iic (0 : ℝ), F t) = ∫ t in Set.Ici (0 : ℝ), F (-t) := by
          rw [← hpre,
            ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              (Homeomorph.neg ℝ).measurableEmbedding]
        rw [h1]
        have heq : (fun t : ℝ ↦ F (-t)) = F := by ext t; simp [F]
        rw [heq, integral_Ici_eq_integral_Ioi]
      have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) := Set.Iic_disjoint_Ioi le_rfl
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union hdisj measurableSet_Ioi hint_neg hint, hval_neg, two_mul]
    · have hnot : ¬ Integrable F := fun h ↦ hint h.integrableOn
      rw [integral_undef hnot, integral_undef hint, mul_zero]
  rw [heven]
  congr 1
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (s ^ 2 + t ^ 2)
  have hφ_im : φ '' Set.Ioi (0 : ℝ) = Set.Ioi |s| := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith)
    · intro hr
      have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hr
      have hdiff : 0 < r ^ 2 - s ^ 2 := by
        have h1 : s ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr_pos]; exact hr)
        linarith
      refine ⟨Real.sqrt (r ^ 2 - s ^ 2), Real.sqrt_pos.mpr hdiff, ?_⟩
      rw [Real.sq_sqrt hdiff.le, add_sub_cancel, Real.sqrt_sq hr_pos.le]
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hsq : s ^ 2 + t₁ ^ 2 = s ^ 2 + t₂ ^ 2 := by
      have := congrArg (· ^ 2) heq
      dsimp only [φ] at this
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    have ht_sq : t₁ ^ 2 = t₂ ^ 2 := by linarith
    nlinarith [Set.mem_Ioi.mp ht₁, Set.mem_Ioi.mp ht₂]
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (t / φ t) (Set.Ioi 0) t := by
    intro t ht
    have hpos : 0 < s ^ 2 + t ^ 2 := by nlinarith [Set.mem_Ioi.mp ht]
    have hd : HasDerivAt (fun x : ℝ ↦ s ^ 2 + x ^ 2) (2 * t) t := by
      have h1 := (hasDerivAt_const t (s ^ 2)).add (hasDerivAt_pow 2 t)
      have h2 : (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t := by norm_num
      exact h2 ▸ h1
    have hsq : HasDerivAt φ (1 / (2 * Real.sqrt (s ^ 2 + t ^ 2)) * (2 * t)) t :=
      (hasDerivAt_sqrt hpos.ne').comp t hd
    refine hsq.hasDerivWithinAt.congr_deriv ?_
    dsimp only [φ]; field_simp
  rw [← hφ_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hφ_pos : 0 < φ t := Real.sqrt_pos.mpr (by nlinarith)
  have hsub : φ t ^ 2 - s ^ 2 = t ^ 2 := by
    dsimp only [φ]; rw [Real.sq_sqrt (by positivity)]; ring
  simp only [smul_eq_mul, abs_of_pos (div_pos ht_pos hφ_pos), hsub, Real.sqrt_sq ht_pos.le]
  have hcancel : t / φ t * (φ t * f_rad (φ t) / t) = f_rad (φ t) := by
    field_simp
  exact hcancel.symm

/-- For an angle-independent profile $g(\omega, s) = g_0(s)$, the planar dual Radon transform
depends only on $\|x\|$ via $R^* g(x) = \int_0^{2\pi} g_0(\|x\| \cos \theta)\,d\theta$. -/
theorem realDualRadonTransform_radial_eq_cos (g₀ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (fun _ s ↦ g₀ s) x =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g₀ (‖x‖ * Real.cos θ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hrot : ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), U x = ‖x‖ • e₀ := by
    by_cases hx : x = 0
    · refine ⟨LinearIsometryEquiv.refl ℝ _, by simp [hx]⟩
    · let u : EuclideanSpace ℝ (Fin 2) := (‖x‖⁻¹) • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hpu_inner : ⟪u, perpUnit2 u⟫_ℝ = 0 := inner_perpUnit2_right u
      have hu1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu_norm
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      let Ulin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun v ↦ WithLp.toLp 2 ![⟪v, u⟫_ℝ, ⟪v, perpUnit2 u⟫_ℝ]
          map_add' := fun v w ↦ by
            ext i; fin_cases i <;> simp [inner_add_left]
          map_smul' := fun c v ↦ by
            ext i; fin_cases i <;> simp [inner_smul_left] }
      have hU_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖Ulin v‖ = ‖v‖ := fun v ↦ by
        have hnorm_sq : ⟪v, u⟫_ℝ ^ 2 + ⟪v, perpUnit2 u⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
          have hv_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hv_sq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            star_trivial, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
          nlinarith [hu1]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Ulin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
      let Uli : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := ⟨Ulin, hU_norm⟩
      let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        Uli.toLinearIsometryEquiv rfl
      refine ⟨U, ?_⟩
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      conv_lhs => rw [hx_eq]
      rw [map_smul]
      congr 1
      apply PiLp.ext
      intro i
      fin_cases i
      · simp [U, Uli, Ulin, e₀, hu_norm]
      · simp [U, Uli, Ulin, e₀, hpu_inner]
  obtain ⟨U, hUx⟩ := hrot
  have hcomp := realDualRadonTransform_comp_linearIsometryEquiv U (fun _ s ↦ g₀ s) x
  rw [hcomp, hUx, realDualRadonTransform_apply, integral_toSphere_two_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  rw [inner_smul_left, RCLike.conj_to_real]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e₀, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]

/-- For an even profile $g_0$, the planar dual Radon transform folds to the first quadrant:
$R^* g(x) = 4 \int_0^{\pi/2} g_0(\|x\| \cos \theta)\,d\theta$. -/
theorem realDualRadonTransform_radial_even_eq_cos {g₀ : ℝ → ℝ} (hg₀ : Function.Even g₀)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (fun _ s ↦ g₀ s) x =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g₀ (‖x‖ * Real.cos θ) := by
  rw [realDualRadonTransform_radial_eq_cos]
  let h : ℝ → ℝ := fun θ ↦ g₀ (‖x‖ * Real.cos θ)
  have h_sub_pi : ∀ θ, h (θ + Real.pi) = h θ := fun θ ↦ by
    simp only [h, Real.cos_add_pi, mul_neg]; exact hg₀ _
  have h_pi_sub : ∀ θ, h (Real.pi - θ) = h θ := fun θ ↦ by
    simp only [h, Real.cos_pi_sub, mul_neg]; exact hg₀ _
  have h_q2 : (∫ θ in (Real.pi / 2)..Real.pi, h θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    have := intervalIntegral.integral_comp_sub_left h Real.pi (a := 0) (b := Real.pi / 2)
    have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), h (Real.pi - θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ :=
      intervalIntegral.integral_congr fun θ _ ↦ h_pi_sub θ
    rw [h1] at this
    have h2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, h2] at this
    exact this.symm
  have h_half2 : (∫ θ in Real.pi..(2 * Real.pi), h θ) = ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    have := intervalIntegral.integral_comp_add_right h Real.pi (a := 0) (b := Real.pi)
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, h (θ + Real.pi)) = ∫ θ in (0 : ℝ)..Real.pi, h θ :=
      intervalIntegral.integral_congr fun θ _ ↦ h_sub_pi θ
    rw [h1, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at this
    exact this.symm
  by_cases hint : IntervalIntegrable h volume 0 (Real.pi / 2)
  · have hint2 : IntervalIntegrable h volume (Real.pi / 2) Real.pi := by
      have := hint.comp_sub_left Real.pi
      have heq : (fun θ ↦ h (Real.pi - θ)) = h := funext h_pi_sub
      rw [heq, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at this
      exact this.symm
    have hint_pi : IntervalIntegrable h volume 0 Real.pi := hint.trans hint2
    have hint_2pi : IntervalIntegrable h volume Real.pi (2 * Real.pi) := by
      have := hint_pi.comp_sub_right Real.pi
      have heq : (fun θ ↦ h (θ - Real.pi)) = h := funext fun θ ↦ by
        have := h_sub_pi (θ - Real.pi); simpa using this.symm
      rw [heq, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at this
      exact this
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi, h θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint hint2, h_q2, two_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_pi hint_2pi, h_half2, h0pi]
    ring
  · have hnot : ¬ IntervalIntegrable h volume 0 (2 * Real.pi) := fun hall ↦ by
      exact hint (hall.mono_set (Set.uIcc_subset_uIcc_left (by
        rw [Set.mem_uIcc]; left; constructor <;> linarith [Real.pi_pos])))
    rw [intervalIntegral.integral_undef hnot, intervalIntegral.integral_undef hint, mul_zero]

/-- Abel integral representation of the planar dual Radon transform of an even angle-independent
profile: for $x \neq 0$,
$R^* g(x) = 4 \int_0^{\|x\|} \frac{g_0(s)}{\sqrt{\|x\|^2 - s^2}}\,ds$. -/
theorem realDualRadonTransform_radial_even_eq_abel {g₀ : ℝ → ℝ} (hg₀ : Function.Even g₀)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    realDualRadonTransform (fun _ s ↦ g₀ s) x =
      4 * ∫ s in (0 : ℝ)..‖x‖, g₀ s / Real.sqrt (‖x‖ ^ 2 - s ^ 2) := by
  rw [realDualRadonTransform_radial_even_eq_cos hg₀]
  congr 1
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hr.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
  let φ : ℝ → ℝ := fun θ ↦ ‖x‖ * Real.cos θ
  have hφ_im : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo 0 ‖x‖ := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
      refine ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩), ?_⟩
      have hlt : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
          ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
      nlinarith
    · rintro ⟨hs0, hsr⟩
      have hdiv_pos : 0 < s / ‖x‖ := div_pos hs0 hr
      have hdiv_lt : s / ‖x‖ < 1 := (div_lt_one hr).mpr hsr
      refine ⟨Real.arccos (s / ‖x‖), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arccos_pos.mpr hdiv_lt
      · exact Real.arccos_lt_pi_div_two.mpr hdiv_pos
      · rw [Real.cos_arccos (by linarith) hdiv_lt.le, mul_div_cancel₀ _ hr.ne']
  have hφ_inj : Set.InjOn φ (Set.Ioo 0 (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr.ne' heq
    exact Real.injOn_cos ⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩
      ⟨hθ₂.1.le, by linarith [hθ₂.2, Real.pi_pos]⟩ hcos
  have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (-(‖x‖ * Real.sin θ)) (Set.Ioo 0 (Real.pi / 2)) θ := fun θ _ ↦ by
    simpa [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul ‖x‖).hasDerivWithinAt
  rw [← hφ_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hprod : 0 < ‖x‖ * Real.sin θ := mul_pos hr hsin
  have hsub : ‖x‖ ^ 2 - (‖x‖ * Real.cos θ) ^ 2 = (‖x‖ * Real.sin θ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  simp only [smul_eq_mul, abs_neg, abs_of_pos hprod, φ, hsub, Real.sqrt_sq hprod.le]
  field_simp

end RadialAbelFormulas

end MeasureTheory
