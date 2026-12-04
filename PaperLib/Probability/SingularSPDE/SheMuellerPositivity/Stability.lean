/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.TimeShift

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# $L^2(\mu)$ Volterra Stability for Random-Initial-Data Whole-Line Mild SHE Solutions

Establishes the uniform $L^2(\mu)$ Volterra–Gamma stability estimate `randomInit_l2_stability`
for any two `IsWholeLineMildSheSolutionRandomInit` solutions driven by the same causal whole-line
Walsh integral, together with reusable $L^2(\mu)$-to-pathwise-nonnegativity lifting lemmas.

## Main declarations

* `ProbabilityTheory.SheCore.sheStabilityConst`, `ProbabilityTheory.SheCore.sheStabilityConst_def`,
  `ProbabilityTheory.SheCore.randomInit_l2_stability`.
* `ProbabilityTheory.SheCore.ae_nonneg_of_tendsto_sq_integral_atTop`,
  `ProbabilityTheory.SheCore.nonneg_ae_of_forall_pointwise_Icc`,
  `ProbabilityTheory.SheCore.norm_integral_sq_le_mul_integral_norm_sq`,
  `ProbabilityTheory.SheCore.hasSubexpGrowth_sub`,
  `ProbabilityTheory.SheCore.isWholeLineMildSheSolutionRandomInit_zero`,
  `ProbabilityTheory.SheCore.abs_caloricFlow_sub_le_of_lip`,
  `ProbabilityTheory.SheCore.integral_lineHeatKernel_time_diff_sq_le`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory.SheCore

section StabilityHelpers

/-- Weighted Bochner Cauchy–Schwarz inequality
`‖∫ y, w y • v y‖ ^ 2 ≤ (∫ y, w y) * ∫ y, w y * ‖v y‖ ^ 2` for `w ≥ 0`. -/
lemma norm_integral_sq_le_mul_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ → ℝ} {v : ℝ → E} (hw_nn : ∀ y, 0 ≤ w y) (hw_int : Integrable w)
    (hv_asm : AEStronglyMeasurable v) (hwv_int : Integrable (fun y ↦ w y * ‖v y‖ ^ 2)) :
    ‖∫ y, w y • v y‖ ^ 2 ≤ (∫ y, w y) * ∫ y, w y * ‖v y‖ ^ 2 := by
  have hint_wn : Integrable (fun y ↦ w y * ‖v y‖) :=
    (hw_int.add hwv_int).mono' (hw_int.aestronglyMeasurable.mul hv_asm.norm) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn y) (norm_nonneg _)), Pi.add_apply]
      nlinarith [hw_nn y, sq_nonneg (‖v y‖ - 1)])
  have hnorm_le : ‖∫ y, w y • v y‖ ≤ ∫ y, w y * ‖v y‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (hw_nn y)]))
  rcases eq_or_lt_of_le (integral_nonneg hw_nn : 0 ≤ ∫ y, w y) with hA0 | hApos
  · have h0 : ∫ y, w y • v y = 0 := (integral_congr_ae
      (((integral_eq_zero_iff_of_nonneg hw_nn hw_int).mp hA0.symm).mono fun y hy ↦ by
        rw [hy, Pi.zero_apply, zero_smul])).trans (integral_zero _ _)
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hA0, zero_mul]
  · set A := ∫ y, w y; set B := ∫ y, w y * ‖v y‖; set C := ∫ y, w y * ‖v y‖ ^ 2; set c := B / A
    have hq : 0 ≤ ∫ y, (w y * c ^ 2 - 2 * c * (w y * ‖v y‖) + w y * ‖v y‖ ^ 2) :=
      integral_nonneg fun y ↦ (mul_nonneg (hw_nn y) (sq_nonneg (c - ‖v y‖))).trans_eq (by ring)
    have h12 : Integrable (fun y ↦ w y * c ^ 2 - 2 * c * (w y * ‖v y‖)) :=
      (hw_int.mul_const (c ^ 2)).sub (hint_wn.const_mul (2 * c))
    rw [integral_add h12 hwv_int, integral_sub (hw_int.mul_const _) (hint_wn.const_mul _),
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul] at hq
    have hdiv : 0 ≤ (A * C - B ^ 2) / A := by
      have heq : (A * C - B ^ 2) / A = A * c ^ 2 - 2 * c * B + C := by
        dsimp only [c]; field_simp [hApos.ne']; ring
      exact heq ▸ hq
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (by nlinarith [(div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith [h.2])])

/-- Almost-sure nonnegativity of an $L^2(\mu)$-limit of almost-surely nonnegative functions. -/
lemma ae_nonneg_of_tendsto_sq_integral_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hsub_asm : ∀ n, AEStronglyMeasurable (fun ω ↦ f n ω - g ω) μ)
    (hmem_sq : ∀ n, Integrable (fun ω ↦ (f n ω - g ω) ^ 2) μ)
    (htend : Tendsto (fun n ↦ ∫ ω, (f n ω - g ω) ^ 2 ∂μ) atTop (𝓝 0))
    (hnn : ∀ n, 0 ≤ᵐ[μ] f n) : 0 ≤ᵐ[μ] g := by
  have hmeas_tend : TendstoInMeasure μ f atTop g := by
    rw [tendstoInMeasure_iff_dist]; intro δ hδ
    have hδ2_pos : 0 < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ)
    have h_bound : ∀ n, μ {ω | δ ≤ dist (f n ω) (g ω)} ≤
        ENNReal.ofReal (∫ ω, (f n ω - g ω) ^ 2 ∂μ) / ENNReal.ofReal (δ ^ 2) := fun n ↦ by
      let h_n : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((f n ω - g ω) ^ 2)
      have hmk := meas_ge_le_lintegral_div ((hsub_asm n).aemeasurable.pow_const 2).ennreal_ofReal
        hδ2_pos.ne' ENNReal.ofReal_ne_top
      rw [← ofReal_integral_eq_lintegral_ofReal (hmem_sq n) (.of_forall fun _ ↦ sq_nonneg _)] at hmk
      have hsub : {ω | δ ≤ dist (f n ω) (g ω)} ⊆
          {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((f n ω - g ω) ^ 2)} :=
        fun ω (hω : δ ≤ dist (f n ω) (g ω)) ↦ ENNReal.ofReal_le_ofReal <| by
          rw [Real.dist_eq] at hω; rw [← sq_abs (f n ω - g ω)]
          exact pow_le_pow_left₀ hδ.le hω 2
      exact (measure_mono hsub).trans hmk
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (f n ω - g ω) ^ 2 ∂μ) /
        ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa [ENNReal.ofReal_zero] using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend)
        (Or.inr (ENNReal.inv_ne_top.mpr hδ2_pos.ne'))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ bot_le) h_bound
  obtain ⟨ns, _, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hnn (ns k)] with ω hlim hfk
  exact ge_of_tendsto' hlim hfk

/-- Upgrade pointwise a.s. nonnegativity of a continuous random field on `[0, T] × ℝ` to
joint pathwise a.s. nonnegativity. -/
lemma nonneg_ae_of_forall_pointwise_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hpt : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ᵐ[μ] fun ω ↦ Z ω t x) :
    ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z ω t x := by
  obtain ⟨St, hSt_c, hSt_d⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  obtain ⟨Sx, hSx_c, hSx_d⟩ := TopologicalSpace.exists_countable_dense ℝ
  have : Countable St := hSt_c.to_subtype; have : Countable Sx := hSx_c.to_subtype
  filter_upwards [ae_all_iff.mpr fun t : St ↦ ae_all_iff.mpr fun x : Sx ↦ hpt t.1 x.1]
    with ω hω t x
  exact ((hSt_d.prod hSx_d).closure_eq ▸ closure_minimal
    (fun (p : Icc (0 : ℝ) T × ℝ) (hp : p ∈ St ×ˢ Sx) ↦ hω ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩)
    (isClosed_Ici.preimage (Z ω).uncurry.continuous)) (mem_univ (t, x))

/-- Closure of `HasSubexpGrowth` under subtraction. -/
lemma hasSubexpGrowth_sub {u v : C(ℝ, ℝ)} (hu : HasSubexpGrowth u)
    (hv : HasSubexpGrowth v) : HasSubexpGrowth (u - v) := by
  obtain ⟨C₁, hC₁, κ₁, hκ₁, hbd₁⟩ := hu; obtain ⟨C₂, hC₂, κ₂, hκ₂, hbd₂⟩ := hv
  refine ⟨C₁ + C₂, by positivity, max κ₁ κ₂, le_max_of_le_left hκ₁, fun x ↦ ?_⟩
  have he1 : Real.exp (κ₁ * |x|) ≤ Real.exp (max κ₁ κ₂ * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))
  have he2 : Real.exp (κ₂ * |x|) ≤ Real.exp (max κ₁ κ₂ * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg x))
  change |u x - v x| ≤ _
  calc |u x - v x| ≤ |u x| + |v x| := abs_sub _ _
    _ ≤ C₁ * Real.exp (max κ₁ κ₂ * |x|) + C₂ * Real.exp (max κ₁ κ₂ * |x|) :=
        add_le_add ((hbd₁ x).trans (mul_le_mul_of_nonneg_left he1 hC₁))
          ((hbd₂ x).trans (mul_le_mul_of_nonneg_left he2 hC₂))
    _ = (C₁ + C₂) * Real.exp (max κ₁ κ₂ * |x|) := by ring

private noncomputable def subexpVolterraSeq' (C : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (C * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) / Real.Gamma (1 + (k : ℝ) / 2)

private lemma integrableOn_rpow_subexpVolterraSeq' (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C k s) (Ioc 0 t) := by
  have heq : (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C k s) = fun s ↦
      ((C * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((k : ℝ) / 2 + 1 / 2) - 1 / 2)) := by
    ext s; dsimp only [subexpVolterraSeq']; ring_nf
  rw [heq]
  exact (integrableOn_beta_volterra ht (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity])
    ).const_mul _

private lemma integral_rpow_subexpVolterraSeq' (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    C * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C k s =
      subexpVolterraSeq' C (k + 1) t := by
  have hGne : Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have heq : (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C k s) = fun s ↦
      ((C * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2)) := by
    ext s; dsimp only [subexpVolterraSeq']; ring
  rw [heq, MeasureTheory.integral_const_mul,
    integral_Ioc_rpow_half_sub ht (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]),
    Real.Gamma_one_half_eq]
  dsimp only [subexpVolterraSeq']
  rw [show (k : ℝ) / 2 + 1 = 1 + (k : ℝ) / 2 by ring,
    show (k : ℝ) / 2 + 3 / 2 = 1 + ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (k : ℝ) / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring, pow_succ]
  field_simp [hGne]

/-- The zero process solves `IsWholeLineMildSheSolutionRandomInit` with zero initial data. -/
lemma isWholeLineMildSheSolutionRandomInit_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam (fun _ ↦ 0) (fun _ ↦ 0) where
  measurable := measurable_const
  adapted _ _ := ⟨0, measurable_const, EventuallyEq.rfl⟩
  growth := ⟨0, le_rfl, 0, le_rfl, fun _ _ ↦ ⟨memLp_const 0, by simp⟩⟩
  init _ _ _ := rfl
  mild_eq t _ _ := by
    have h0 : lineSheMildIntegrand α lam (fun _ : Ω ↦ (0 : C(Icc (0 : ℝ) T, C(ℝ, ℝ))))
        t ‹_› = 0 := by
      ext z ω; by_cases h : 0 < z.1 ∧ z.1 ≤ t.1 <;> simp [lineSheMildIntegrand_def, h]
    rw [h0]; refine ⟨isLinePredictableWalshIntegrand_zero μ ℱ T, ?_⟩
    filter_upwards [hJ.map_zero_ae_eq] with ω hω; simp [lineHeatPropagator_def, hω]

private lemma lineHeatPropagator_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α t δ a : ℝ} (hα : 0 < α) (ht : 0 < t) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {Y : Ω → C(ℝ, ℝ)} (hYm : Measurable Y)
    (hbd : ∀ y : ℝ, MemLp (fun ω ↦ Y ω y) 2 μ ∧ ∫ ω, Y ω y ^ 2 ∂μ ≤ δ * Real.exp (a * |y|))
    (x : ℝ) :
    MemLp (fun ω ↦ lineHeatPropagator α t (Y ω) x) 2 μ ∧
      ∫ ω, lineHeatPropagator α t (Y ω) x ^ 2 ∂μ ≤
        2 * δ * Real.exp (a * |x| + α * a ^ 2 * t / 2) := by
  let k : ℝ → ℝ := fun y ↦ lineHeatKernel α t (x - y)
  have hk_nn : ∀ y, 0 ≤ k y := fun y ↦ lineHeatKernel_nonneg α t (x - y)
  have hk_int : Integrable k := (integrable_lineHeatKernel hα ht).comp_sub_left x
  have hk_sum : ∫ y, k y = 1 :=
    (integral_sub_left_eq_self (lineHeatKernel α t) volume x).trans (integral_lineHeatKernel hα ht)
  let G : ℝ → Ω → ℝ := fun y ω ↦ k y * Y ω y ^ 2
  have hG_m : Measurable (Function.uncurry G) :=
    ((by simp_rw [k, lineHeatKernel_of_pos hα ht]; fun_prop : Measurable k).comp
      measurable_fst).mul ((continuous_eval.measurable.comp
      ((hYm.comp measurable_snd).prodMk measurable_fst)).pow_const 2)
  have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
    refine (integrable_prod_iff hG_m.aestronglyMeasurable).mpr
      ⟨.of_forall fun y ↦ (hbd y).1.integrable_sq.const_mul (k y),
       ((integrable_lineHeatKernel_mul_exp_abs hα ht a x).const_mul δ).mono'
         hG_m.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun y ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show ∫ ω, ‖Function.uncurry G (y, ω)‖ ∂μ = k y * ∫ ω, Y ω y ^ 2 ∂μ by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦
          Real.norm_of_nonneg (mul_nonneg (hk_nn y) (sq_nonneg _)))]
    exact (mul_le_mul_of_nonneg_left (hbd y).2 (hk_nn y)).trans_eq (by ring)
  have hpt_sq : ∀ᵐ ω ∂μ, lineHeatPropagator α t (Y ω) x ^ 2 ≤ ∫ y : ℝ, k y * Y ω y ^ 2 :=
    hG_int.prod_left_ae.mono fun ω hω ↦ by
      have hcs := norm_integral_sq_le_mul_integral_norm_sq hk_nn hk_int
        (Y ω).continuous.aestronglyMeasurable
        (hω.congr (.of_forall fun y ↦ by dsimp only [Function.uncurry, G]; simp [Real.norm_eq_abs]))
      rw [hk_sum, one_mul] at hcs; dsimp only [k] at hcs
      simpa only [lineHeatPropagator_def, smul_eq_mul, Real.norm_eq_abs, sq_abs] using hcs
  have hprop_m : Measurable (fun ω ↦ lineHeatPropagator α t (Y ω) x) :=
    (((by simp_rw [k, lineHeatKernel_of_pos hα ht]; fun_prop : Measurable k).comp
      measurable_fst).mul (continuous_eval.measurable.comp
      ((hYm.comp measurable_snd).prodMk measurable_fst))
      ).stronglyMeasurable.integral_prod_left'.measurable
  have hswap : ∫ ω, (∫ y : ℝ, k y * Y ω y ^ 2) ∂μ ≤
      2 * δ * Real.exp (a * |x| + α * a ^ 2 * t / 2) := by
    rw [← integral_integral_swap hG_int]
    have hmono : ∫ y : ℝ, ∫ ω, k y * Y ω y ^ 2 ∂μ ≤
        δ * ∫ y : ℝ, k y * Real.exp (a * |y|) := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (hk_nn _) (sq_nonneg _))
        ((integrable_lineHeatKernel_mul_exp_abs hα ht a x).const_mul δ) (.of_forall fun y ↦ ?_)
      dsimp only; rw [MeasureTheory.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hbd y).2 (hk_nn y)).trans_eq (by ring)
    exact (hmono.trans (mul_le_mul_of_nonneg_left
      (integral_lineHeatKernel_mul_exp_abs_le hα ht ha x) hδ)).trans_eq (by ring)
  have hmem2 : MemLp (fun ω ↦ lineHeatPropagator α t (Y ω) x) 2 μ :=
    (memLp_two_iff_integrable_sq hprop_m.aestronglyMeasurable).mpr
      (hG_int.integral_prod_right.mono' (hprop_m.pow_const 2).aestronglyMeasurable
        (hpt_sq.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  exact ⟨hmem2,
    (integral_mono_ae hmem2.integrable_sq hG_int.integral_prod_right hpt_sq).trans hswap⟩

private lemma randomInit_volterra_iter {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {τ α lam δ a B a' : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hB : 0 ≤ B) (ha' : 0 ≤ a')
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ τ J α lam Z₀ Z)
    (hinit : ∀ y : ℝ, MemLp (fun ω ↦ Z₀ ω y) 2 μ ∧ ∫ ω, Z₀ ω y ^ 2 ∂μ ≤ δ * Real.exp (a * |y|))
    (hgrow : ∀ (t : Icc (0 : ℝ) τ) (x : ℝ), ∫ ω, Z ω t x ^ 2 ∂μ ≤ B * Real.exp (a' * |x|)) :
    let E := 4 * δ * Real.exp (α * a ^ 2 * τ / 2)
    let C₁ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * τ / 4)
    let C₂ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a' ^ 2 * τ / 4)
    ∀ (N : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) τ) (x : ℝ),
      ∫ ω, Z ω ⟨t, ⟨ht.1.le, ht.2⟩⟩ x ^ 2 ∂μ ≤
        E * (∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k t) * Real.exp (a * |x|) +
          B * subexpVolterraSeq' C₂ N t * Real.exp (a' * |x|) := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hZ₀m : Measurable Z₀ := by
    have heq : Z₀ = fun ω ↦ Z ω ⟨0, ⟨le_rfl, hτ.le⟩⟩ :=
      funext fun ω ↦ ContinuousMap.ext fun y ↦ (hZ.init ⟨le_rfl, hτ.le⟩ ω y).symm
    exact heq ▸ (continuous_eval_const _).measurable.comp hZ.measurable
  intro E C₁ C₂ N
  have hseq_nn : ∀ C ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), ∀ k : ℕ, 0 ≤ subexpVolterraSeq' C k s :=
    fun C hC s hs k ↦ div_nonneg (mul_nonneg (pow_nonneg (by positivity) k)
      (Real.rpow_nonneg hs _)) (Real.Gamma_pos_of_pos (by positivity)).le
  induction N with
  | zero => intro t ht x; simpa [subexpVolterraSeq', Real.Gamma_one] using hgrow _ x
  | succ N ih =>
    intro t ht x; let t' : Icc (0 : ℝ) τ := ⟨t, ⟨ht.1.le, ht.2⟩⟩
    obtain ⟨hP, hmild⟩ := hZ.mild_eq t' ht.1 x
    obtain ⟨hP_mem, hP_bd⟩ := lineHeatPropagator_sq_integral_le hα ht.1 hδ ha hZ₀m hinit x
    obtain ⟨hJ_lp, _, _⟩ := hJ.isometry _ hP
    have hP_bd' : 2 * ∫ ω, lineHeatPropagator α t (Z₀ ω) x ^ 2 ∂μ ≤ E * Real.exp (a * |x|) := by
      have h1 : Real.exp (a * |x| + α * a ^ 2 * t / 2) ≤
          Real.exp (α * a ^ 2 * τ / 2) * Real.exp (a * |x|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        linarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hα.le (sq_nonneg a))]
      have h2 := hP_bd.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      dsimp only [E]; linarith
    have hZ_sq_le : ∫ ω, Z ω t' x ^ 2 ∂μ ≤ 2 * ∫ ω, lineHeatPropagator α t (Z₀ ω) x ^ 2 ∂μ +
        2 * ∫ ω, J (lineSheMildIntegrand α lam Z t' x) ω ^ 2 ∂μ := by
      have hle : ∫ ω, Z ω t' x ^ 2 ∂μ ≤ ∫ ω, 2 * (lineHeatPropagator α t (Z₀ ω) x ^ 2 +
          J (lineSheMildIntegrand α lam Z t' x) ω ^ 2) ∂μ := by
        rw [integral_congr_ae (hmild.mono fun ω hω ↦ show
          Z ω t' x ^ 2 = (lineHeatPropagator α t (Z₀ ω) x +
            J (lineSheMildIntegrand α lam Z t' x) ω) ^ 2 from by dsimp only at hω; rw [hω])]
        exact integral_mono (hP_mem.add hJ_lp).integrable_sq
          ((hP_mem.integrable_sq.add hJ_lp.integrable_sq).const_mul 2) fun ω ↦ by
            nlinarith [sq_nonneg (lineHeatPropagator α t (Z₀ ω) x -
              J (lineSheMildIntegrand α lam Z t' x) ω)]
      rwa [integral_const_mul, integral_add hP_mem.integrable_sq hJ_lp.integrable_sq,
        mul_add] at hle
    have hwalsh_eq : ∫ ω, J (lineSheMildIntegrand α lam Z t' x) ω ^ 2 ∂μ =
        ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
          ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ := by
      rw [IsLineWalshIntegralFor.isometry_iterated hJ hP, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext s; by_cases hs : s ∈ Ioc (0 : ℝ) t
      · simp [hs, hs.1]
      · by_cases hs0 : s ∈ Ioi (0 : ℝ)
        · have hnot : ¬ (0 < s ∧ s ≤ t'.1) := fun h ↦ hs ⟨h.1, h.2⟩
          simp [hs, hs0, show ∀ y ω, lineSheMildIntegrand α lam Z t' x (s, y) ω = 0 from
            fun y ω ↦ by simp [lineSheMildIntegrand_def, hnot]]
        · simp [hs, hs0]
    let g₁ : ℝ → ℝ := fun s ↦ (C₁ * E * Real.exp (a * |x|)) *
      ∑ k ∈ Finset.range N, (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₁ k s
    let g₂ : ℝ → ℝ := fun s ↦ (C₂ * B * Real.exp (a' * |x|)) *
      ((t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₂ N s)
    have hg₁_int : IntegrableOn g₁ (Ioc 0 t) :=
      (integrable_finsetSum _ fun k _ ↦ integrableOn_rpow_subexpVolterraSeq' C₁ k ht.1).const_mul _
    have hg₂_int : IntegrableOn g₂ (Ioc 0 t) :=
      (integrableOn_rpow_subexpVolterraSeq' C₂ N ht.1).const_mul _
    have houter : 2 * ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
        ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ ≤
        ∫ s in Ioc (0 : ℝ) t, (g₁ s + g₂ s) := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg zero_le_two
          (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) (hg₁_int.add hg₂_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs hne
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      have hsτ : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, hs.2.trans ht.2⟩
      set S_N := ∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k s
      have hS_N : 0 ≤ S_N := Finset.sum_nonneg fun k _ ↦ hseq_nn C₁ (by positivity) s hs.1.le k
      have hV_N : 0 ≤ B * subexpVolterraSeq' C₂ N s :=
        mul_nonneg hB (hseq_nn C₂ (by positivity) s hs.1.le N)
      have hi1 := (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul
        (lam ^ 2 * (E * S_N))
      have hi2 := (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a' x).const_mul
        (lam ^ 2 * (B * subexpVolterraSeq' C₂ N s))
      have hy_le : 2 * ∫ y : ℝ, ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ ≤
          2 * ((lam ^ 2 * (E * S_N)) *
              (∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|)) +
            (lam ^ 2 * (B * subexpVolterraSeq' C₂ N s)) *
              (∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a' * |y|))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← integral_add hi1 hi2]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (hi1.add hi2) (ae_of_all _ fun y ↦ ?_)
        dsimp only [Pi.add_apply]
        have hfn : (fun ω ↦ (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2) = fun ω ↦
            (lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2) * Z ω ⟨s, ⟨hsτ.1.le, hsτ.2⟩⟩ y ^ 2 :=
          funext fun ω ↦ by
            rw [lineSheMildIntegrand_of_mem α lam Z t' x (sz := (s, y)) ⟨hs.1, hs.2⟩]; ring
        rw [hfn, MeasureTheory.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (ih hsτ y) (by positivity)).trans_eq
          (by dsimp only [S_N]; ring)
      have hbd_kern : ∀ (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 ≤ u),
          2 * ((lam ^ 2 * u) * ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (c * |y|)) ≤
            4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * c ^ 2 * τ / 4) *
              u * Real.exp (c * |x|) * (t - s) ^ (-(1 / 2 : ℝ)) := fun c hc u hu ↦ by
        have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hc x
        have hexp : Real.exp (c * |x| + α * c ^ 2 * (t - s) / 4) ≤
            Real.exp (c * |x| + α * c ^ 2 * τ / 4) := Real.exp_le_exp.mpr
          (add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (by positivity)) (by norm_num)))
        rw [Real.mul_rpow (by positivity) hts.le] at hk
        calc 2 * ((lam ^ 2 * u) * ∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (c * |y|))
            ≤ 2 * ((lam ^ 2 * u) * (2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
                (t - s) ^ (-(1 / 2 : ℝ))) * Real.exp (c * |x| + α * c ^ 2 * τ / 4))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hk.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity))
                zero_le_two
          _ = _ := by rw [Real.exp_add]; ring
      have ht1 : 2 * ((lam ^ 2 * (E * S_N)) *
            ∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|)) ≤ g₁ s :=
        (hbd_kern a ha (E * S_N) (by positivity)).trans_eq (by
          dsimp only [g₁, C₁, S_N]; simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      have ht2 : 2 * ((lam ^ 2 * (B * subexpVolterraSeq' C₂ N s)) *
            ∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a' * |y|)) ≤ g₂ s :=
        (hbd_kern a' ha' (B * subexpVolterraSeq' C₂ N s) hV_N).trans_eq
          (by dsimp only [g₂, C₂]; ring)
      refine hy_le.trans ?_
      rw [mul_add]
      exact add_le_add ht1 ht2
    have hg₁_ev : ∫ s in Ioc (0 : ℝ) t, g₁ s =
        E * (∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ (k + 1) t) * Real.exp (a * |x|) := by
      dsimp only [g₁]
      rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun k _ ↦
        integrableOn_rpow_subexpVolterraSeq' C₁ k ht.1, Finset.mul_sum, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (by rw [← Finset.sum_mul, ← Finset.mul_sum])
      rw [show C₁ * E * Real.exp (a * |x|) * ∫ s in Ioc (0 : ℝ) t,
          (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₁ k s = E * (C₁ * ∫ s in Ioc (0 : ℝ) t,
          (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₁ k s) * Real.exp (a * |x|) by ring,
        integral_rpow_subexpVolterraSeq' C₁ k ht.1]
    have hg₂_ev : ∫ s in Ioc (0 : ℝ) t, g₂ s =
        B * subexpVolterraSeq' C₂ (N + 1) t * Real.exp (a' * |x|) := by
      dsimp only [g₂]; rw [MeasureTheory.integral_const_mul,
        show C₂ * B * Real.exp (a' * |x|) * ∫ s in Ioc (0 : ℝ) t,
          (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₂ N s = B * (C₂ * ∫ s in Ioc (0 : ℝ) t,
          (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq' C₂ N s) * Real.exp (a' * |x|) by ring,
        integral_rpow_subexpVolterraSeq' C₂ N ht.1]
    rw [integral_add hg₁_int hg₂_int, hg₁_ev, hg₂_ev, ← hwalsh_eq] at houter
    have hsum : (1 : ℝ) + ∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ (k + 1) t =
        ∑ k ∈ Finset.range (N + 1), subexpVolterraSeq' C₁ k t := by
      rw [Finset.sum_range_succ',
        show subexpVolterraSeq' C₁ 0 t = 1 by simp [subexpVolterraSeq', Real.Gamma_one], add_comm]
    calc ∫ ω, Z ω t' x ^ 2 ∂μ ≤ E * Real.exp (a * |x|) + (E * (∑ k ∈ Finset.range N,
          subexpVolterraSeq' C₁ (k + 1) t) * Real.exp (a * |x|) +
          B * subexpVolterraSeq' C₂ (N + 1) t * Real.exp (a' * |x|)) := by linarith
      _ = E * (1 + ∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ (k + 1) t) * Real.exp (a * |x|) +
          B * subexpVolterraSeq' C₂ (N + 1) t * Real.exp (a' * |x|) := by ring
      _ = _ := by rw [hsum]

/-- Uniform Mittag–Leffler stability constant for $L^2(\mu)$ comparison of whole-line mild SHE
solutions with initial growth exponent $a \ge 0$ on $[0, \tau]$. -/
noncomputable def sheStabilityConst (α τ lam a : ℝ) : ℝ :=
  let C₁ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * τ / 4)
  (4 * Real.exp (α * a ^ 2 * τ / 2)) *
    ∑' k : ℕ, (C₁ * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2)

/-- Definitional formula for `sheStabilityConst`. -/
lemma sheStabilityConst_def (α τ lam a : ℝ) :
    sheStabilityConst α τ lam a =
      let C₁ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * τ / 4)
      (4 * Real.exp (α * a ^ 2 * τ / 2)) *
        ∑' k : ℕ, (C₁ * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2) :=
  rfl

/-- **$L^2(\mu)$ Volterra stability for random-initial-data mild SHE solutions**: if
$\mathbb{E}[(Z_{0,1}(y) - Z_{0,2}(y))^2] \le \delta e^{a|y|}$ for all $y \in \mathbb{R}$, then
$\mathbb{E}[(Z_1(t, x) - Z_2(t, x))^2] \le \mathrm{sheStabilityConst}(\alpha, \tau, \lambda, a)\,
\delta\,e^{a|x|}$ for all $(t, x) \in [0, \tau] \times \mathbb{R}$. -/
theorem randomInit_l2_stability {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {τ α lam δ a : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J)
    {Z₀₁ Z₀₂ : Ω → C(ℝ, ℝ)} {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolutionRandomInit μ ℱ τ J α lam Z₀₁ Z₁)
    (hZ₂ : IsWholeLineMildSheSolutionRandomInit μ ℱ τ J α lam Z₀₂ Z₂)
    (hinit : ∀ y : ℝ, MemLp (fun ω ↦ Z₀₁ ω y - Z₀₂ ω y) 2 μ ∧
      ∫ ω, (Z₀₁ ω y - Z₀₂ ω y) ^ 2 ∂μ ≤ δ * Real.exp (a * |y|))
    (t : Icc (0 : ℝ) τ) (x : ℝ) :
    ∫ ω, (Z₁ ω t x - Z₂ ω t x) ^ 2 ∂μ ≤ sheStabilityConst α τ lam a * δ * Real.exp (a * |x|) := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let C₁ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * τ / 4)
  have hsum : Summable (fun k : ℕ ↦
      (C₁ * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2)) :=
    summable_pow_div_gamma_one_add_half _ (by positivity)
  have hM_ge1 : 1 ≤ ∑' k : ℕ,
      (C₁ * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
    simpa [Real.Gamma_one] using hsum.le_tsum (0 : ℕ) fun k _ ↦
      div_nonneg (pow_nonneg (by positivity) k) (Real.Gamma_pos_of_pos (by positivity)).le
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
    rw [show t = ⟨0, h0⟩ from Subtype.ext ht0.symm]
    simp_rw [hZ₁.init h0, hZ₂.init h0]
    have hexp_ge1 : 1 ≤ 4 * Real.exp (α * a ^ 2 * τ / 2) := by
      have : 1 ≤ Real.exp (α * a ^ 2 * τ / 2) := Real.one_le_exp (by positivity); linarith
    exact (hinit x).2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hδ (one_le_mul_of_one_le_of_one_le hexp_ge1 hM_ge1))
      (Real.exp_pos _).le)
  · have hΔ := hZ₁.sub hJ hα hZ₂
    obtain ⟨B, hB, a', ha', hgrow⟩ := hΔ.growth
    let C₂ := 4 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a' ^ 2 * τ / 4)
    have hiter := randomInit_volterra_iter hα (ht_pos.trans_le t.2.2) hδ ha hB ha' hJ hΔ hinit
      (fun s y ↦ (hgrow s y).2)
    have hseq_bd : ∀ (C : ℝ) (hC : 0 ≤ C) (k : ℕ), subexpVolterraSeq' C k t.1 ≤
        (C * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2) := fun C hC k ↦ by
      dsimp only [subexpVolterraSeq']
      have hpow : t.1 ^ ((k : ℝ) / 2) ≤ (Real.sqrt τ) ^ k :=
        (Real.rpow_le_rpow ht_pos.le t.2.2 (by positivity)).trans_eq
          (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ]; congr 1; ring)
      rw [mul_pow (C * Real.sqrt Real.pi) (Real.sqrt τ) k]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (Real.Gamma_pos_of_pos (by positivity)).le
    have htend : Tendsto (fun N : ℕ ↦ sheStabilityConst α τ lam a * δ * Real.exp (a * |x|) +
        B * Real.exp (a' * |x|) * ((C₂ * Real.sqrt Real.pi * Real.sqrt τ) ^ N /
          Real.Gamma (1 + (N : ℝ) / 2))) atTop
        (𝓝 (sheStabilityConst α τ lam a * δ * Real.exp (a * |x|))) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        ((tendsto_pow_div_gamma_one_add_half_zero (C₂ * Real.sqrt Real.pi * Real.sqrt τ)
          (by positivity)).const_mul (B * Real.exp (a' * |x|)))
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun N ↦ ?_
    have hsum_le : ∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k t.1 ≤ ∑' k : ℕ,
        (C₁ * Real.sqrt Real.pi * Real.sqrt τ) ^ k / Real.Gamma (1 + (k : ℝ) / 2) :=
      (Finset.sum_le_sum fun k _ ↦ hseq_bd C₁ (by positivity) k).trans
        (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity)
    have h1 : (4 * δ * Real.exp (α * a ^ 2 * τ / 2)) *
          (∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k t.1) * Real.exp (a * |x|) ≤
        sheStabilityConst α τ lam a * δ * Real.exp (a * |x|) := by
      dsimp only [sheStabilityConst]
      rw [show (4 * δ * Real.exp (α * a ^ 2 * τ / 2)) *
          (∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k t.1) * Real.exp (a * |x|) =
        (4 * Real.exp (α * a ^ 2 * τ / 2) *
          (∑ k ∈ Finset.range N, subexpVolterraSeq' C₁ k t.1)) * δ * Real.exp (a * |x|) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hδ) (Real.exp_pos _).le
    have h2 : B * subexpVolterraSeq' C₂ N t.1 * Real.exp (a' * |x|) ≤ B * Real.exp (a' * |x|) *
        ((C₂ * Real.sqrt Real.pi * Real.sqrt τ) ^ N / Real.Gamma (1 + (N : ℝ) / 2)) :=
      (mul_le_mul_of_nonneg_left (hseq_bd C₂ (by positivity) N)
        (by positivity : 0 ≤ B * Real.exp (a' * |x|))).trans_eq' (by ring)
    exact (hiter N ⟨ht_pos, t.2.2⟩ x).trans (add_le_add h1 h2)

/-- Spatial continuity of the 1D heat kernel `lineHeatKernel α u` for `α > 0`, `u > 0`. -/
lemma continuous_lineHeatKernel_of_pos {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Continuous (lineHeatKernel α u) := by
  refine ((continuous_const (y := (2 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)))).mul
    (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const (2 * α * u)))).congr
    fun y ↦ (lineHeatKernel_of_pos hα hu y).symm

/-- Integrability of `s ↦ (t - s) ^ (-1/2)` on `(0, t]` for `t > 0`. -/
lemma integrableOn_Ioc_sub_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
  refine (integrableOn_beta_volterra ht (by norm_num : -(1 / 2 : ℝ) < 1 / 2)).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioc
  simp

/-- Exact value `∫ r in Ioc 0 s, (s - r) ^ (-1/2) = 2 √s` for `s > 0`. -/
lemma integral_Ioc_sub_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt s := by
  rw [← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) s]
  simp only [sub_self, sub_zero]; rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [← Real.sqrt_eq_rpow]; ring

/-- Joint measurability of `(t, x) ↦ lineHeatKernel α t x` for `α > 0`. -/
lemma measurable_lineHeatKernel_pair {α : ℝ} (hα : 0 < α) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  exact Measurable.ite (by
    have hset : {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} = {p : ℝ × ℝ | 0 < p.1} := by
      ext p; simp [hα]
    rw [hset]; exact measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

/-- The caloric flow preserves global Lipschitz constants: if `|z₀ x - z₀ y| ≤ L |x - y|`, then
`|caloricFlow α z₀ t x - caloricFlow α z₀ t x'| ≤ L |x - x'|` for all `t ≥ 0`. -/
lemma abs_caloricFlow_sub_le_of_lip {α : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y : ℝ, |z₀ x - z₀ y| ≤ L * |x - y|)
    {t : ℝ} (ht : 0 ≤ t) (x x' : ℝ) :
    |caloricFlow α z₀ t x - caloricFlow α z₀ t x'| ≤ L * |x - x'| := by
  have hsub_gr : ∀ w y : ℝ, |z₀ (w - y)| ≤ (|z₀ 0| + L * |w| + L) * Real.exp (1 * |y|) :=
    fun w y ↦ by
      have h1 := hlip (w - y) 0; rw [sub_zero] at h1
      have h2 : |z₀ (w - y)| ≤ |z₀ 0| + L * |w - y| := by
        linarith [abs_sub_abs_le_abs_sub (z₀ (w - y)) (z₀ 0)]
      have h3 : |w - y| ≤ |w| + |y| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le w (-y)
      have h4 : (1 : ℝ) + |y| ≤ Real.exp (1 * |y|) := by
        simpa only [one_mul, add_comm] using Real.add_one_le_exp |y|
      have h0 : 0 ≤ |z₀ 0| + L * |w| + L := by positivity
      calc |z₀ (w - y)| ≤ |z₀ 0| + L * (|w| + |y|) :=
            h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left h3 hL) _)
        _ ≤ (|z₀ 0| + L * |w| + L) * (1 + |y|) := by
            nlinarith [mul_nonneg (abs_nonneg (z₀ 0)) (abs_nonneg y),
              mul_nonneg (mul_nonneg hL (abs_nonneg w)) (abs_nonneg y)]
        _ ≤ (|z₀ 0| + L * |w| + L) * Real.exp (1 * |y|) := mul_le_mul_of_nonneg_left h4 h0
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hlip x x']
  · rw [caloricFlow_of_pos ht_pos, caloricFlow_of_pos ht_pos, lineHeatPropagator_def,
      lineHeatPropagator_def]
    have hcov : ∀ w : ℝ, ∫ y : ℝ, lineHeatKernel α t (w - y) * z₀ y =
        ∫ u : ℝ, lineHeatKernel α t u * z₀ (w - u) := fun w ↦
      (integral_sub_left_eq_self (fun y ↦ lineHeatKernel α t (w - y) * z₀ y) volume w).symm.trans
        (integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [sub_sub_cancel]))
    have hint : ∀ w : ℝ, Integrable (fun u : ℝ ↦ lineHeatKernel α t u * z₀ (w - u)) := fun w ↦ by
      refine ((integrable_lineHeatKernel_mul_exp_abs hα ht_pos 1 0).const_mul
        (|z₀ 0| + L * |w| + L)).mono' ((continuous_lineHeatKernel_of_pos hα ht_pos).mul
          (z₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _), zero_sub,
        lineHeatKernel_neg]
      exact (mul_le_mul_of_nonneg_left (hsub_gr w u)
        (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)
    rw [hcov x, hcov x', ← integral_sub (hint x) (hint x')]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) ((integrable_lineHeatKernel hα ht_pos).mul_const
      (L * |x - x'|)) (.of_forall fun u ↦ ?_)).trans ?_)
    · dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
      simpa only [sub_sub_sub_cancel_right] using hlip (x - u) (x' - u)
    · rw [MeasureTheory.integral_mul_const, integral_lineHeatKernel hα ht_pos, one_mul]

/-- Exact $L^2(\mathbb{R})$ squared distance between two heat kernels at times `u, v > 0`. -/
lemma lineHeatKernel_time_diff_sq_pt {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    ∫ w : ℝ, (lineHeatKernel α u (x - w) - lineHeatKernel α v (x - w)) ^ 2 =
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (u ^ (-(1 / 2 : ℝ)) + v ^ (-(1 / 2 : ℝ)) - 2 * ((u + v) / 2) ^ (-(1 / 2 : ℝ))) := by
  have h1 : Integrable (fun w ↦ lineHeatKernel α u (x - w) ^ 2) := by
    simpa using integrable_lineHeatKernel_sq_mul_exp_abs hα hu 0 x
  have h2 : Integrable (fun w ↦ lineHeatKernel α v (x - w) ^ 2) := by
    simpa using integrable_lineHeatKernel_sq_mul_exp_abs hα hv 0 x
  have h12 : Integrable (fun w ↦ lineHeatKernel α u (x - w) * lineHeatKernel α v (x - w)) :=
    (h1.add h2).mono' (((continuous_lineHeatKernel_of_pos hα hu).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      ((continuous_lineHeatKernel_of_pos hα hv).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
        (lineHeatKernel_nonneg _ _ _))]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (lineHeatKernel α u (x - w) - lineHeatKernel α v (x - w))])
  have hconv : ∫ w : ℝ, lineHeatKernel α u (x - w) * lineHeatKernel α v (x - w) =
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * ((u + v) / 2) ^ (-(1 / 2 : ℝ)) := by
    have hc : ∫ w : ℝ, lineHeatKernel α u (x - w) * lineHeatKernel α v (x - w) =
        ∫ w : ℝ, lineHeatKernel α u (0 - w) * lineHeatKernel α v w := by
      rw [← integral_sub_right_eq_self (μ := volume)
        (fun w ↦ lineHeatKernel α u (0 - w) * lineHeatKernel α v w) x]
      exact integral_congr_ae (.of_forall fun w ↦ by
        dsimp only; rw [zero_sub, lineHeatKernel_neg α u (w - x), ← lineHeatKernel_neg α u (x - w),
          neg_sub, ← lineHeatKernel_neg α v (x - w), neg_sub])
    rw [hc, lineHeatKernel_convolution hα hu hv 0, lineHeatKernel_of_pos hα (by linarith),
      zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      show 2 * Real.pi * α * (u + v) = 4 * Real.pi * α * ((u + v) / 2) by ring,
      Real.mul_rpow (by positivity) (by linarith)]
  have hsum : Integrable (fun w ↦ lineHeatKernel α u (x - w) ^ 2 +
      lineHeatKernel α v (x - w) ^ 2) := h1.add h2
  rw [show (fun w ↦ (lineHeatKernel α u (x - w) - lineHeatKernel α v (x - w)) ^ 2) = fun w ↦
      (lineHeatKernel α u (x - w) ^ 2 + lineHeatKernel α v (x - w) ^ 2) -
        2 * (lineHeatKernel α u (x - w) * lineHeatKernel α v (x - w)) from funext fun _ ↦ by ring,
    integral_sub hsum (h12.const_mul 2), integral_add h1 h2, MeasureTheory.integral_const_mul,
    integral_lineHeatKernel_sq hα hu x, integral_lineHeatKernel_sq hα hv x, hconv,
    Real.mul_rpow (by positivity) hu.le, Real.mul_rpow (by positivity) hv.le]; ring

/-- Integrability on `(0, s]` of the spatial $L^2$-difference of time-shifted heat kernels. -/
lemma integrableOn_lineHeatKernel_time_diff_sq {α s η c : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hη : 0 < η) (hc : 0 ≤ c) (y : ℝ) :
    IntegrableOn (fun r : ℝ ↦ c * ∫ w : ℝ,
        (lineHeatKernel α (s - r + η) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2)
      (Ioc 0 s) := by
  have hm_p : Measurable (Function.uncurry fun r w : ℝ ↦
      (lineHeatKernel α (s - r + η) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2) :=
    (((measurable_lineHeatKernel_pair hα).comp (((measurable_const.sub measurable_fst).add
      measurable_const).prodMk (measurable_const.sub measurable_snd))).sub
      ((measurable_lineHeatKernel_pair hα).comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd)))).pow_const 2
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ c * ∫ w : ℝ,
      (lineHeatKernel α (s - r + η) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2)
      (volume.restrict (Ioo 0 s)) :=
    ((hm_p.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable.const_mul
      c).restrict
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine ((integrableOn_Ioc_sub_rpow_neg_half hs).mono_set Ioo_subset_Ioc_self |>.const_mul
    (c * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).mono' hm
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _))]
  have hsr : 0 < s - r := sub_pos.mpr hr.2
  rw [lineHeatKernel_time_diff_sq_pt hα (by linarith) hsr y]
  have hle1 : (s - r + η) ^ (-(1 / 2 : ℝ)) ≤ (s - r) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hsr (by linarith) (by norm_num)
  have hle2 : 0 ≤ 2 * ((s - r + η + (s - r)) / 2) ^ (-(1 / 2 : ℝ)) := by positivity
  have hnn : 0 ≤ c * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- Space-time $L^2$ difference bound for a time-shifted heat kernel:
`∫ r in Ioc 0 s, ∫ w, (G_α(s - r + η, x - w) - G_α(s - r, x - w)) ^ 2 ≤
4 (4πα)^{-1/2} √(η/2)`. -/
lemma integral_lineHeatKernel_time_diff_sq_le {α s η : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hη : 0 < η) (x : ℝ) :
    ∫ r in Ioc (0 : ℝ) s, ∫ w : ℝ,
        (lineHeatKernel α (s - r + η) (x - w) - lineHeatKernel α (s - r) (x - w)) ^ 2 ≤
      4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt (η / 2) := by
  have hle_pt : ∀ r ∈ Ioo (0 : ℝ) s,
      ∫ w : ℝ, (lineHeatKernel α (s - r + η) (x - w) - lineHeatKernel α (s - r) (x - w)) ^ 2 ≤
        2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          ((s - r) ^ (-(1 / 2 : ℝ)) - (s - r + η / 2) ^ (-(1 / 2 : ℝ))) := fun r hr ↦ by
    have hsr : 0 < s - r := sub_pos.mpr hr.2
    rw [lineHeatKernel_time_diff_sq_pt hα (by linarith) hsr x,
      show (s - r + η + (s - r)) / 2 = s - r + η / 2 by ring]
    have hle1 : (s - r + η) ^ (-(1 / 2 : ℝ)) ≤ (s - r) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hsr (by linarith) (by norm_num)
    have hnn : 0 ≤ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  have hi_l : IntegrableOn (fun r : ℝ ↦ ∫ w : ℝ,
      (lineHeatKernel α (s - r + η) (x - w) - lineHeatKernel α (s - r) (x - w)) ^ 2) (Ioc 0 s) := by
    simpa only [one_mul] using integrableOn_lineHeatKernel_time_diff_sq hα hs hη zero_le_one x
  have h2_int : IntegrableOn (fun r : ℝ ↦ (s - r + η / 2) ^ (-(1 / 2 : ℝ))) (Ioc 0 s) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (η / 2) ^ (-(1 / 2 : ℝ)))).mono'
      (((measurable_const.sub measurable_id).add measurable_const).pow_const _
        ).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hr.2]) (by norm_num))
  have hi_r : IntegrableOn (fun r : ℝ ↦ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      ((s - r) ^ (-(1 / 2 : ℝ)) - (s - r + η / 2) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    ((integrableOn_Ioc_sub_rpow_neg_half hs).sub h2_int).const_mul _
  have hmono : ∫ r in Ioc (0 : ℝ) s, ∫ w : ℝ,
        (lineHeatKernel α (s - r + η) (x - w) - lineHeatKernel α (s - r) (x - w)) ^ 2 ≤
      2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        ((∫ r in Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ))) -
          ∫ r in Ioc (0 : ℝ) s, (s - r + η / 2) ^ (-(1 / 2 : ℝ))) := by
    rw [integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on (hi_l.mono_set Ioo_subset_Ioc_self)
      (hi_r.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hle_pt).trans_eq ?_
    rw [← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_const_mul,
      integral_sub (integrableOn_Ioc_sub_rpow_neg_half hs) h2_int]
  have hev2 : ∫ r in Ioc (0 : ℝ) s, (s - r + η / 2) ^ (-(1 / 2 : ℝ)) =
      2 * Real.sqrt (s + η / 2) - 2 * Real.sqrt (η / 2) := by
    rw [← intervalIntegral.integral_of_le hs.le]
    simp_rw [show ∀ r : ℝ, s - r + η / 2 = (s + η / 2) - r by intro r; ring]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (s + η / 2)]
    simp only [sub_zero]; rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [← Real.sqrt_eq_rpow]; ring
  rw [integral_Ioc_sub_rpow_neg_half hs, hev2] at hmono
  have hsqrt_le : Real.sqrt s ≤ Real.sqrt (s + η / 2) := Real.sqrt_le_sqrt (by linarith)
  have hnn : 0 ≤ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

end StabilityHelpers

end ProbabilityTheory.SheCore
