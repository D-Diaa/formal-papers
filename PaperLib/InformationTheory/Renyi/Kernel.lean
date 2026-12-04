module

public import PaperLib.InformationTheory.Renyi.DonskerVaradhan
public import Mathlib.Probability.Kernel.RadonNikodym

import PaperLib.Statistics.CoinBetting.MixtureMartingale
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Measurability and Conditional Variational Bounds for Rényi Divergences of Kernels

Measurability of Hellinger integrals, max-divergence, and extended-order Rényi divergences for
finite Markov kernels into a countably generated target (or from a countable source), `compProd`
Hellinger decompositions and conditional Rényi Jensen inequalities, extended (`ℝ≥0∞`/`EReal`) and
real conditional Rényi Donsker–Varadhan variational inequalities under base-measure shift
$\nu \ll \mu$, tilted equality characterization, and concrete non-constant `Bool` witnesses.

## Main declarations

* `ProbabilityTheory.Kernel.measurable_hellingerIntegral`,
  `ProbabilityTheory.Kernel.measurable_maxDiv`,
  `ProbabilityTheory.Kernel.measurable_renyiDiv`: measurability of $a \mapsto H_r(\kappa_a \Vert
  \eta_a)$, $a \mapsto D_\infty(\kappa_a \Vert \eta_a)$, and $a \mapsto D_\alpha(\kappa_a \Vert
  \eta_a)$.
* `InformationTheory.hellingerIntegral_compProd_right_of_le_one`,
  `InformationTheory.hellingerIntegral_compProd_right`,
  `InformationTheory.renyiDiv_compProd_right_le_lintegral`,
  `InformationTheory.renyiDiv_one_compProd_right`,
  `InformationTheory.lintegral_renyiDiv_compProd_le`: `compProd` Hellinger decomposition across
  all real orders and conditional Rényi Jensen inequalities across subcritical, KL, and
  supercritical orders.
* `InformationTheory.lintegral_toENNReal_ennrealLog_le`,
  `InformationTheory.coe_lintegral_toENNReal_ennrealLog_le`,
  `InformationTheory.coe_lintegral_toENNReal_ennrealLog_le_of_one_le`,
  `InformationTheory.lintegral_toENNReal_ennrealLog_exp_le`,
  `InformationTheory.coe_lintegral_toENNReal_ennrealLog_exp_le`: extended `ℝ≥0∞` and `EReal`
  conditional Rényi variational bounds over Markov kernels and base shift $\nu$ vs $\mu$.
* `InformationTheory.integral_log_integral_rpow_le_renyiDiv_add_klDiv`,
  `InformationTheory.integral_log_integral_exp_le_renyiDiv_add_klDiv`,
  `InformationTheory.integral_log_integral_exp_le_of_lintegral_ne_top`,
  `InformationTheory.integral_log_integral_exp_eq_renyiDiv_add_klDiv_iff`,
  `InformationTheory.ofReal_condRenyiVarObj_le_lintegral_renyiDiv_add_klDiv`,
  `InformationTheory.ofReal_condRenyiVarObj_le_of_bound`: real conditional Rényi
  Donsker–Varadhan bounds, tilted equality characterization, and unbounded-divergence variational
  lower bounds.
* `InformationTheory.exists_nontrivial_renyiKernel_witness`,
  `InformationTheory.exists_bool_condRenyiVar_rpow_log_zero_gap`: non-constant `Bool` kernel
  witness (strict fiber variation, strict Jensen gap, and variational equality) and `Real.log 0`
  guard-sharpness counterexample.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

section KernelMeasurability

private lemma measurable_essSup_prod {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (η : Kernel α β) [IsFiniteKernel η]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a ↦ essSup (fun b ↦ f (a, b)) (η a) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hpre : (fun a ↦ essSup (fun b ↦ f (a, b)) (η a)) ⁻¹' Iic c =
      {a : α | η a (Prod.mk a ⁻¹' {p : α × β | c < f p}) = 0} := by
    ext a
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    refine ⟨fun hle ↦ ?_, fun h0 ↦ ?_⟩
    · have hset : Prod.mk a ⁻¹' {p : α × β | c < f p} = {b | ¬ f (a, b) ≤ c} := by
        ext b; simp
      rw [hset, ← ae_iff]
      filter_upwards [ENNReal.ae_le_essSup (fun b ↦ f (a, b))] with b hb
      exact hb.trans hle
    · refine essSup_le_of_ae_le c ?_
      change ∀ᵐ b ∂η a, f (a, b) ≤ c
      rw [ae_iff]
      simpa [not_le] using h0
  rw [hpre]
  have hS : MeasurableSet {p : α × β | c < f p} := measurableSet_lt measurable_const hf
  exact (measurable_kernel_prodMk_left hS) (measurableSet_singleton 0)

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {κ η : Kernel α β} [MeasurableSpace.CountableOrCountablyGenerated α β]
  [IsFiniteKernel κ] [IsFiniteKernel η]

variable (κ η) in
/-- The Hellinger integral $a \mapsto H_r(\kappa_a \Vert \eta_a)$ of two finite kernels is
measurable when the source is countable or the target is countably generated. -/
@[fun_prop]
theorem measurable_hellingerIntegral (r : ℝ) :
    Measurable fun a ↦ InformationTheory.hellingerIntegral r (κ a) (η a) := by
  classical
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp_rw [InformationTheory.hellingerIntegral_of_neg hr]
    exact measurable_const
  · have h_eq : (fun a ↦ InformationTheory.hellingerIntegral 0 (κ a) (η a)) =
        fun a ↦ η a (Prod.mk a ⁻¹' {p : α × β | 0 < κ.rnDeriv η p.1 p.2}) := by
      ext a
      rw [InformationTheory.hellingerIntegral_zero]
      refine measure_congr ?_
      filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      change (0 < (κ a).rnDeriv (η a) b) ↔ (0 < κ.rnDeriv η a b)
      rw [hb]
    rw [h_eq]
    exact measurable_kernel_prodMk_left
      (measurableSet_lt measurable_const (measurable_rnDeriv κ η))
  · have hint_meas : Measurable fun a ↦ ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a :=
      Measurable.lintegral_kernel_prod_right ((measurable_rnDeriv κ η).pow_const r)
    have hint_eq : ∀ a, ∫⁻ b, (κ a).rnDeriv (η a) b ^ r ∂η a =
        ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a := fun a ↦
      lintegral_congr_ae ((rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)).symm.mono
        fun _ hb ↦ by dsimp only; rw [hb])
    rcases le_or_gt r 1 with hr1 | hr1
    · have h_eq : (fun a ↦ InformationTheory.hellingerIntegral r (κ a) (η a)) =
          fun a ↦ ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a := by
        ext a; rw [InformationTheory.hellingerIntegral_of_pos_of_le_one hr hr1, hint_eq a]
      rw [h_eq]; exact hint_meas
    · have h_eq : (fun a ↦ InformationTheory.hellingerIntegral r (κ a) (η a)) =
          fun a ↦ if κ a ≪ η a then ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a else ∞ := by
        ext a
        split_ifs with ha
        · rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hr1 ha, hint_eq a]
        · exact InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hr1 ha
      rw [h_eq]
      exact Measurable.ite (measurableSet_absolutelyContinuous κ η) hint_meas measurable_const

variable (κ η) in
/-- The max-divergence $a \mapsto D_\infty(\kappa_a \Vert \eta_a)$ of two finite kernels is
measurable when the source is countable or the target is countably generated. -/
@[fun_prop]
theorem measurable_maxDiv :
    Measurable fun a ↦ InformationTheory.maxDiv (κ a) (η a) := by
  classical
  have h_eq : (fun a ↦ InformationTheory.maxDiv (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then
        (ENNReal.log (essSup (fun b ↦ κ.rnDeriv η a b) (η a))).toENNReal
      else ∞ := by
    ext a
    split_ifs with ha
    · rw [InformationTheory.maxDiv_of_ac ha,
        essSup_congr_ae (rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)).symm]
    · exact InformationTheory.maxDiv_of_not_ac ha
  rw [h_eq]
  refine Measurable.ite (measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact ((measurable_essSup_prod η (measurable_rnDeriv κ η)).ennreal_log).ereal_toENNReal

variable (κ η) in
/-- The extended-order Rényi divergence $a \mapsto D_\alpha(\kappa_a \Vert \eta_a)$ of two finite
kernels is measurable for every $\alpha \in [0, \infty]$ when the source is countable or the target
is countably generated. -/
@[fun_prop]
theorem measurable_renyiDiv (αe : ℝ≥0∞) :
    Measurable fun a ↦ InformationTheory.renyiDiv αe (κ a) (η a) := by
  by_cases h0 : αe = 0
  · subst h0; simp_rw [InformationTheory.renyiDiv_zero]
    exact (((measurable_hellingerIntegral κ η 0).ennreal_log).neg).ereal_toENNReal
  by_cases h1 : αe = 1
  · subst h1; simp_rw [InformationTheory.renyiDiv_one]; exact measurable_klDiv κ η
  by_cases htop : αe = ∞
  · subst htop; simp_rw [InformationTheory.renyiDiv_top]; exact measurable_maxDiv κ η
  simp_rw [InformationTheory.renyiDiv_of_ne h0 h1 htop]
  exact ((measurable_const.mul
    (measurable_hellingerIntegral κ η αe.toReal).ennreal_log)).ereal_toENNReal

end KernelMeasurability

end ProbabilityTheory.Kernel

namespace InformationTheory

/-! ### `compProd` Hellinger identities and conditional Rényi Jensen inequalities -/

section CompProdJensen

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]

private lemma hellingerIntegral_compProd_right_of_nonneg_le_one {μ : Measure α} [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η] {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ := by
  rw [hellingerIntegral_of_pos_of_le_one hr0 hr1]
  calc
    ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p ^ r ∂(μ ⊗ₘ η)
      = ∫⁻ p, κ.rnDeriv η p.1 p.2 ^ r ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp; rw [hp]
    _ = ∫⁻ a, ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a ∂μ :=
          Measure.lintegral_compProd ((Kernel.measurable_rnDeriv κ η).pow_const r)
    _ = ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ := by
          refine lintegral_congr fun a ↦ ?_
          rw [hellingerIntegral_of_pos_of_le_one hr0 hr1]
          exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure).mono fun _ hb ↦ by
            dsimp only; rw [hb])

/-- **Subcritical and critical `compProd` Hellinger identity**: for a finite measure $\mu$, finite
kernels $\kappa, \eta$, and $r \le 1$,
$H_r(\mu \otimes \kappa \Vert \mu \otimes \eta) = \int H_r(\kappa_a \Vert \eta_a)\,d\mu(a)$. -/
theorem hellingerIntegral_compProd_right_of_le_one {μ : Measure α} [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η] {r : ℝ} (hr : r ≤ 1) :
    hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ := by
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · simp [hellingerIntegral_of_neg hr0]
  · rw [hellingerIntegral_zero]
    have hset : {p : α × β | 0 < (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p} =ᵐ[μ ⊗ₘ η]
        {p : α × β | 0 < κ.rnDeriv η p.1 p.2} := by
      filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp; rw [hp]
    rw [measure_congr hset,
      Measure.compProd_apply (measurableSet_lt measurable_const (Kernel.measurable_rnDeriv κ η))]
    refine lintegral_congr fun a ↦ ?_
    rw [hellingerIntegral_zero]
    refine measure_congr ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
    change (0 < κ.rnDeriv η a b) ↔ (0 < (κ a).rnDeriv (η a) b)
    rw [hb]
  · exact hellingerIntegral_compProd_right_of_nonneg_le_one hr0 hr

/-- **Supercritical `compProd` Hellinger identity**: for a finite measure $\mu$, finite kernels
$\kappa, \eta$, and $r > 1$,
$H_r(\mu \otimes \kappa \Vert \mu \otimes \eta) = \int H_r(\kappa_a \Vert \eta_a)\,d\mu(a)$. -/
theorem hellingerIntegral_compProd_right {μ : Measure α} [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η] {r : ℝ} (hr : 1 < r) :
    hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [hellingerIntegral_of_one_lt_of_ac hr
      (Measure.absolutelyContinuous_compProd_right_iff.2 h)]
    calc
      ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p ^ r ∂(μ ⊗ₘ η)
        = ∫⁻ p, κ.rnDeriv η p.1 p.2 ^ r ∂(μ ⊗ₘ η) := by
            refine lintegral_congr_ae ?_
            filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp; rw [hp]
      _ = ∫⁻ a, ∫⁻ b, κ.rnDeriv η a b ^ r ∂η a ∂μ :=
            Measure.lintegral_compProd ((Kernel.measurable_rnDeriv κ η).pow_const r)
      _ = ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [h] with a ha
            rw [hellingerIntegral_of_one_lt_of_ac hr ha]
            exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure).mono fun _ hb ↦ by
              dsimp only; rw [hb])
  · rw [hellingerIntegral_of_one_lt_of_not_ac hr
      (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero
      (Kernel.measurable_hellingerIntegral κ η r).aemeasurable fun h0 ↦
        h (ae_iff.2 (measure_mono_null (fun a ha ↦ hellingerIntegral_of_one_lt_of_not_ac hr ha) h0))

private lemma real_log_integral_ge_integral_log {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf_int : Integrable f μ) (hf_pos : ∀ᵐ a ∂μ, 0 < f a)
    (hf_log_int : Integrable (fun a ↦ Real.log (f a)) μ) :
    ∫ a, Real.log (f a) ∂μ ≤ Real.log (∫ a, f a ∂μ) := by
  have hc_pos : 0 < ∫ a, f a ∂μ := by
    have hne : ∫ a, f a ∂μ ≠ 0 := fun h0 ↦ by
      obtain ⟨a, ha0, hap⟩ := ((integral_eq_zero_iff_of_nonneg_ae
        (hf_pos.mono fun _ h ↦ h.le) hf_int).1 h0 |>.and hf_pos).exists
      exact hap.ne' ha0
    exact lt_of_le_of_ne (integral_nonneg_of_ae (hf_pos.mono fun _ h ↦ h.le)) hne.symm
  set c : ℝ := ∫ a, f a ∂μ
  have hpt : ∀ᵐ a ∂μ, Real.log (f a) ≤ f a / c - 1 + Real.log c := by
    filter_upwards [hf_pos] with a ha
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hc_pos)
    rw [Real.log_div ha.ne' hc_pos.ne'] at hlog
    linarith
  have hint := integral_mono_ae hf_log_int
    ((hf_int.div_const c |>.sub (integrable_const 1)).add (integrable_const (Real.log c))) hpt
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  have hf_sub : Integrable (fun a ↦ f a / c - 1) μ :=
    ((hf_int.div_const c).sub (integrable_const 1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hrhs : ∫ a, (f a / c - 1 + Real.log c) ∂μ = Real.log c := by
    rw [integral_add hf_sub (integrable_const (Real.log c)),
      integral_sub (hf_int.div_const c) (integrable_const 1), integral_div,
      show ∫ a, f a ∂μ = c from rfl, div_self hc_pos.ne', integral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul, sub_self, zero_add]
  exact hint.trans_eq hrhs

/-- **Subcritical conditional Rényi Jensen inequality ($0 < r < 1$)**: for a probability measure
$\mu$, Markov kernels $\kappa, \eta$, and $0 < r < 1$,
$D_r(\mu \otimes \kappa \Vert \mu \otimes \eta) \le \int D_r(\kappa_a \Vert \eta_a)\,d\mu(a)$. -/
theorem renyiDiv_compProd_right_le_lintegral {μ : Measure α} [IsProbabilityMeasure μ]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    renyiDiv (ENNReal.ofReal r) (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤
      ∫⁻ a, renyiDiv (ENNReal.ofReal r) (κ a) (η a) ∂μ := by
  by_cases htop : ∫⁻ a, renyiDiv (ENNReal.ofReal r) (κ a) (η a) ∂μ = ∞
  · rw [htop]; exact le_top
  have hae_fin : ∀ᵐ a ∂μ, renyiDiv (ENNReal.ofReal r) (κ a) (η a) ≠ ∞ :=
    (ae_lt_top (Kernel.measurable_renyiDiv κ η (ENNReal.ofReal r)) htop).mono fun _ h ↦ h.ne
  have hae_H_pos : ∀ᵐ a ∂μ, 0 < hellingerIntegral r (κ a) (η a) := by
    filter_upwards [hae_fin] with a ha
    by_contra! h0
    have hsing : κ a ⟂ₘ η a :=
      (hellingerIntegral_eq_zero_iff hr₀.le hr₁.le).1 (nonpos_iff_eq_zero.1 h0)
    exact ha ((renyiDiv_eq_top_iff_mutuallySingular (ENNReal.ofReal_lt_one.2 hr₁)).2 hsing)
  have h1r : 0 < 1 - r := sub_pos.2 hr₁
  have hae_H_le1 : ∀ᵐ a ∂μ, hellingerIntegral r (κ a) (η a) ≤ 1 :=
    ae_of_all _ fun a ↦ hellingerIntegral_le_one hr₁.le
  let f : α → ℝ := fun a ↦ (hellingerIntegral r (κ a) (η a)).toReal
  have hf_meas : Measurable f := (Kernel.measurable_hellingerIntegral κ η r).ennreal_toReal
  have hf_pos : ∀ᵐ a ∂μ, 0 < f a :=
    hae_H_pos.mp (hae_H_le1.mono fun _ ha1 ha0 ↦
      ENNReal.toReal_pos ha0.ne' (ha1.trans_lt ENNReal.one_lt_top).ne)
  have hf_le1 : ∀ᵐ a ∂μ, f a ≤ 1 :=
    hae_H_le1.mono fun _ h ↦ ENNReal.toReal_mono ENNReal.one_ne_top h
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (hf_pos.mp (hf_le1.mono fun _ ha1 ha0 ↦ by rw [Real.norm_of_nonneg ha0.le]; exact ha1))
  have hae_D_eq : (fun a ↦ renyiDiv (ENNReal.ofReal r) (κ a) (η a)) =ᵐ[μ]
      fun a ↦ ENNReal.ofReal ((1 - r)⁻¹ * (-Real.log (f a))) := by
    filter_upwards [hae_H_pos, hae_H_le1] with a ha0 ha1
    rw [renyiDiv_ofReal hr₀ hr₁.ne,
      ENNReal.log_pos_real ha0.ne' (ha1.trans_lt ENNReal.one_lt_top).ne,
      show ((r - 1)⁻¹ : ℝ) = -((1 - r)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
      EReal.coe_neg, neg_mul, ← mul_neg, ← EReal.coe_neg, ← EReal.coe_mul,
      EReal.real_coe_toENNReal]
  have hD_int : Integrable (fun a ↦ (1 - r)⁻¹ * (-Real.log (f a))) μ := by
    have hD_meas : Measurable fun a ↦ (1 - r)⁻¹ * (-Real.log (f a)) := by
      have heq : (fun a ↦ (1 - r)⁻¹ * (-Real.log (f a))) =
          fun a ↦ (-(1 - r)⁻¹) * Real.log (f a) := by ext a; ring
      rw [heq]
      exact hf_meas.log.const_mul (-(1 - r)⁻¹)
    refine (lintegral_ofReal_ne_top_iff_integrable hD_meas.aestronglyMeasurable ?_).1 ?_
    · filter_upwards [hf_pos, hf_le1] with a ha0 ha1
      exact mul_nonneg (inv_nonneg.2 h1r.le) (neg_nonneg.2 (Real.log_nonpos ha0.le ha1))
    · rw [← lintegral_congr_ae hae_D_eq]; exact htop
  have hf_log_int : Integrable (fun a ↦ Real.log (f a)) μ :=
    ((hD_int.const_mul (-(1 - r))).congr (ae_of_all _ fun a ↦ by
      dsimp only
      rw [← mul_assoc, neg_mul, mul_inv_cancel₀ h1r.ne', neg_one_mul, neg_neg]))
  have hjensen : ∫ a, Real.log (f a) ∂μ ≤ Real.log (∫ a, f a ∂μ) :=
    real_log_integral_ge_integral_log hf_int hf_pos hf_log_int
  have hH_prod_eq : hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) = ENNReal.ofReal (∫ a, f a ∂μ) := by
    rw [hellingerIntegral_compProd_right_of_le_one hr₁.le,
      ofReal_integral_eq_lintegral_ofReal hf_int (hf_pos.mono fun _ h ↦ h.le)]
    exact lintegral_congr_ae (hae_H_le1.mono fun _ ha1 ↦
      (ENNReal.ofReal_toReal (ha1.trans_lt ENNReal.one_lt_top).ne).symm)
  have hc_pos : 0 < ∫ a, f a ∂μ := by
    have hne : ∫ a, f a ∂μ ≠ 0 := fun h0 ↦ by
      obtain ⟨a, ha0, hap⟩ := ((integral_eq_zero_iff_of_nonneg_ae
        (hf_pos.mono fun _ h ↦ h.le) hf_int).1 h0 |>.and hf_pos).exists
      exact hap.ne' ha0
    exact lt_of_le_of_ne (integral_nonneg_of_ae (hf_pos.mono fun _ h ↦ h.le)) hne.symm
  rw [renyiDiv_ofReal hr₀ hr₁.ne, hH_prod_eq, ENNReal.log_ofReal_of_pos hc_pos,
    show ((r - 1)⁻¹ : ℝ) = -((1 - r)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
    EReal.coe_neg, neg_mul, ← mul_neg, ← EReal.coe_neg, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, lintegral_congr_ae hae_D_eq,
    ← ofReal_integral_eq_lintegral_ofReal hD_int
      (hf_pos.mp (hf_le1.mono fun a ha1 ha0 ↦
        mul_nonneg (inv_nonneg.2 h1r.le) (neg_nonneg.2 (Real.log_nonpos ha0.le ha1))))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_neg]
  exact mul_le_mul_of_nonneg_left (neg_le_neg hjensen) (inv_nonneg.2 h1r.le)

/-- **Order-one `compProd` Rényi identity**: for a finite measure $\mu$ and finite kernels
$\kappa, \eta$, $D_1(\mu \otimes \kappa \Vert \mu \otimes \eta) =
\int D_1(\kappa_a \Vert \eta_a)\,d\mu(a)$. -/
theorem renyiDiv_one_compProd_right {μ : Measure α} [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η] :
    renyiDiv 1 (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, renyiDiv 1 (κ a) (η a) ∂μ := by
  simpa only [renyiDiv_one] using TauCeti.klDiv_compProd_right

/-- **Conditional Rényi Jensen inequality ($\alpha > 1$)**: for a probability measure $\mu$,
Markov kernels $\kappa, \eta$, and $r > 1$,
$\int D_r(\kappa_a \Vert \eta_a)\,d\mu(a) \le D_r(\mu \otimes \kappa \Vert \mu \otimes \eta)$. -/
theorem lintegral_renyiDiv_compProd_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] {r : ℝ} (hr : 1 < r) :
    ∫⁻ a, renyiDiv (ENNReal.ofReal r) (κ a) (η a) ∂μ ≤
      renyiDiv (ENNReal.ofReal r) (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  by_cases htop : renyiDiv (ENNReal.ofReal r) (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∞
  · rw [htop]; exact le_top
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsub : 0 < r - 1 := sub_pos.2 hr
  have hH_prod_top : hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ∞ := fun hH ↦ htop <| by
    rw [renyiDiv_ofReal hr0 hr.ne', hH, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.2 hsub), EReal.toENNReal_top]
  have hH_int_top : ∫⁻ a, hellingerIntegral r (κ a) (η a) ∂μ ≠ ∞ := by
    rwa [← hellingerIntegral_compProd_right hr]
  have hae_H_top : ∀ᵐ a ∂μ, hellingerIntegral r (κ a) (η a) ≠ ∞ :=
    (ae_lt_top (Kernel.measurable_hellingerIntegral κ η r) hH_int_top).mono fun _ h ↦ h.ne
  have hae_H_ge1 : ∀ᵐ a ∂μ, 1 ≤ hellingerIntegral r (κ a) (η a) :=
    ae_of_all _ fun a ↦ one_le_hellingerIntegral hr
  let f : α → ℝ := fun a ↦ (hellingerIntegral r (κ a) (η a)).toReal
  have hf_meas : Measurable f := (Kernel.measurable_hellingerIntegral κ η r).ennreal_toReal
  have hf_int : Integrable f μ := integrable_toReal_of_lintegral_ne_top
    (Kernel.measurable_hellingerIntegral κ η r).aemeasurable hH_int_top
  have hf_ge1 : ∀ᵐ a ∂μ, 1 ≤ f a := hae_H_ge1.mp (hae_H_top.mono fun _ hatop ha1 ↦ by
    simpa using ENNReal.toReal_mono hatop ha1)
  have hf_pos : ∀ᵐ a ∂μ, 0 < f a := hf_ge1.mono fun _ h ↦ zero_lt_one.trans_le h
  have hf_log_int : Integrable (fun a ↦ Real.log (f a)) μ := by
    refine hf_int.mono' hf_meas.log.aestronglyMeasurable ?_
    filter_upwards [hf_ge1] with a ha1
    rw [Real.norm_of_nonneg (Real.log_nonneg ha1)]
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ha1)).trans (by linarith)
  have hjensen : ∫ a, Real.log (f a) ∂μ ≤ Real.log (∫ a, f a ∂μ) :=
    real_log_integral_ge_integral_log hf_int hf_pos hf_log_int
  have hae_D_eq : (fun a ↦ renyiDiv (ENNReal.ofReal r) (κ a) (η a)) =ᵐ[μ]
      fun a ↦ ENNReal.ofReal ((r - 1)⁻¹ * Real.log (f a)) := by
    filter_upwards [hae_H_ge1, hae_H_top] with a ha1 hatop
    rw [renyiDiv_ofReal hr0 hr.ne', ENNReal.log_pos_real (zero_lt_one.trans_le ha1).ne' hatop,
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
  have hH_prod_eq : hellingerIntegral r (μ ⊗ₘ κ) (μ ⊗ₘ η) = ENNReal.ofReal (∫ a, f a ∂μ) := by
    rw [hellingerIntegral_compProd_right hr,
      ofReal_integral_eq_lintegral_ofReal hf_int (hf_pos.mono fun _ h ↦ h.le)]
    exact lintegral_congr_ae (hae_H_top.mono fun _ hatop ↦ (ENNReal.ofReal_toReal hatop).symm)
  have hc_pos : 0 < ∫ a, f a ∂μ :=
    zero_lt_one.trans_le (by simpa using integral_mono_ae (integrable_const (1 : ℝ)) hf_int hf_ge1)
  rw [lintegral_congr_ae hae_D_eq,
    ← ofReal_integral_eq_lintegral_ofReal (hf_log_int.const_mul (r - 1)⁻¹)
      (hf_ge1.mono fun a ha1 ↦ mul_nonneg (inv_nonneg.2 hsub.le) (Real.log_nonneg ha1)),
    renyiDiv_ofReal hr0 hr.ne', hH_prod_eq, ENNReal.log_ofReal_of_pos hc_pos, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hjensen (inv_nonneg.2 hsub.le)

end CompProdJensen

/-! ### Conditional Rényi Donsker–Varadhan variational inequalities -/

section ConditionalVariational

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

private lemma ereal_exp_toENNReal_ennrealLog (x : ℝ≥0∞) :
    EReal.exp (((ENNReal.log x).toENNReal : ℝ≥0∞) : EReal) = max x 1 := by
  rcases le_total x 1 with hx | hx
  · rw [EReal.toENNReal_eq_zero_iff.2 (ENNReal.log_le_zero_iff.2 hx),
      ENNReal.toEReal_zero, EReal.exp_zero, max_eq_right hx]
  · rw [EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 hx), ENNReal.exp_log, max_eq_left hx]

private lemma ereal_le_coe_toENNReal (z : EReal) : z ≤ (z.toENNReal : EReal) := by
  rcases le_total z 0 with hz | hz
  · exact hz.trans (EReal.coe_ennreal_nonneg _)
  · rw [EReal.coe_toENNReal hz]

/-- **Extended `ℝ≥0∞` conditional Rényi variational inequality**: for probability measures
$\mu, \nu$, Markov kernels $\kappa, \eta$, supercritical order $\alpha > 1$, and jointly measurable
$h : \alpha \times \beta \to [0, \infty]$,
$\int (\log \int h(a, b)\,d\kappa_a(b))^+\,d\nu(a) \le \frac{\alpha - 1}{\alpha}\bigl(
\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) + D_{\mathrm{KL}}(\nu \Vert \mu) +
(\log \int \max(\int h(a, b)^{\alpha/(\alpha-1)}\,d\eta_a(b),\, 1)\,d\mu(a))^+\bigr)$. -/
theorem lintegral_toENNReal_ennrealLog_le
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {h : α → β → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    ∫⁻ a, (ENNReal.log (∫⁻ b, h a b ∂κ a)).toENNReal ∂ν ≤
      ENNReal.ofReal ((αr - 1) / αr) *
        (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν + klDiv ν μ +
          (ENNReal.log (∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ)).toENNReal) := by
  have hc_pos : 0 < (αr - 1) / αr := div_pos (sub_pos.2 hα) (zero_lt_one.trans hα)
  let B : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a
  have hB_meas : Measurable B :=
    Measurable.lintegral_kernel_prod_right (hh.pow_const (αr / (αr - 1)))
  have hB_log_meas : Measurable fun a ↦ (ENNReal.log (B a)).toENNReal :=
    (hB_meas.ennreal_log).ereal_toENNReal
  have hpt : ∀ a, (ENNReal.log (∫⁻ b, h a b ∂κ a)).toENNReal ≤
      ENNReal.ofReal ((αr - 1) / αr) *
        (renyiDiv (ENNReal.ofReal αr) (κ a) (η a) + (ENNReal.log (B a)).toENNReal) := by
    intro a
    by_cases hD : renyiDiv (ENNReal.ofReal αr) (κ a) (η a) = ∞
    · rw [hD, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']; exact le_top
    have hha : Measurable (h a) := hh.comp measurable_prodMk_left
    have hfiber := ennrealLog_lintegral_le_of_renyiDiv_ne_top (μ := κ a) (ν := η a) hα
      hha.aemeasurable hD
    have hle_ereal : ENNReal.log (∫⁻ b, h a b ∂κ a) ≤
        ((ENNReal.ofReal ((αr - 1) / αr) *
          (renyiDiv (ENNReal.ofReal αr) (κ a) (η a) + (ENNReal.log (B a)).toENNReal) :
            ℝ≥0∞) : EReal) := by
      refine hfiber.trans ?_
      rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le,
        EReal.coe_ennreal_add]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (ereal_le_coe_toENNReal (ENNReal.log (B a))))
        (EReal.coe_nonneg.2 hc_pos.le)
    exact (EReal.toENNReal_le_toENNReal hle_ereal).trans_eq EReal.toENNReal_coe
  have hdv := ProbabilityTheory.lintegral_le_klDiv_add_toENNReal_log_lintegral_exp
    (ρ := ν) (π := μ) hB_log_meas
  have hexp_eq : (fun a ↦ EReal.exp (((ENNReal.log (B a)).toENNReal : ℝ≥0∞) : EReal)) =
      fun a ↦ max (B a) 1 := by ext a; exact ereal_exp_toENNReal_ennrealLog (B a)
  rw [hexp_eq] at hdv
  calc
    ∫⁻ a, (ENNReal.log (∫⁻ b, h a b ∂κ a)).toENNReal ∂ν
      ≤ ∫⁻ a, ENNReal.ofReal ((αr - 1) / αr) *
          (renyiDiv (ENNReal.ofReal αr) (κ a) (η a) + (ENNReal.log (B a)).toENNReal) ∂ν :=
          lintegral_mono hpt
    _ = ENNReal.ofReal ((αr - 1) / αr) *
          (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν +
            ∫⁻ a, (ENNReal.log (B a)).toENNReal ∂ν) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hB_log_meas]
    _ ≤ ENNReal.ofReal ((αr - 1) / αr) *
          (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν + klDiv ν μ +
            (ENNReal.log (∫⁻ a, max (B a) 1 ∂μ)).toENNReal) := by
          rw [add_assoc]; exact mul_le_mul_right (add_le_add le_rfl hdv) _

/-- **Extended `EReal` conditional Rényi variational inequality**: `EReal`-cast counterpart of
`lintegral_toENNReal_ennrealLog_le`, keeping the outer logarithm unclipped in $[0, \infty]$. -/
theorem coe_lintegral_toENNReal_ennrealLog_le
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {h : α → β → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    ((∫⁻ a, (ENNReal.log (∫⁻ b, h a b ∂κ a)).toENNReal ∂ν : ℝ≥0∞) : EReal) ≤
      (((αr - 1) / αr : ℝ) : EReal) *
        ((∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν : EReal) + (klDiv ν μ : EReal) +
          ENNReal.log (∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ)) := by
  have hc_nn : 0 ≤ (αr - 1) / αr := (div_pos (sub_pos.2 hα) (zero_lt_one.trans hα)).le
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂μ := by simp
      _ ≤ ∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ :=
          lintegral_mono fun _ ↦ le_max_right _ _
  have hle := EReal.coe_ennreal_le_coe_ennreal_iff.2
    (lintegral_toENNReal_ennrealLog_le (μ := μ) (ν := ν) (κ := κ) (η := η) hα hh)
  rwa [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc_nn,
    EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 h1)] at hle

/-- **Extended `EReal` conditional Rényi variational inequality (unclamped outer integral)**:
when $\int h(a, b)^{\alpha/(\alpha-1)}\,d\eta_a(b) \ge 1$ for $\mu$-almost every $a$, the
$\max(\cdot, 1)$ clamp disappears and the outer integral reduces to $\mu \otimes \eta$. -/
theorem coe_lintegral_toENNReal_ennrealLog_le_of_one_le
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {h : α → β → ℝ≥0∞} (hh : Measurable (Function.uncurry h))
    (h1 : ∀ᵐ a ∂μ, 1 ≤ ∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) :
    ((∫⁻ a, (ENNReal.log (∫⁻ b, h a b ∂κ a)).toENNReal ∂ν : ℝ≥0∞) : EReal) ≤
      (((αr - 1) / αr : ℝ) : EReal) *
        ((∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν : EReal) + (klDiv ν μ : EReal) +
          ENNReal.log (∫⁻ p : α × β, h p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ η))) := by
  have heq : ∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ =
      ∫⁻ p : α × β, h p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ η) := by
    have hcomp := Measure.lintegral_compProd (μ := μ) (κ := η) (hh.pow_const (αr / (αr - 1)))
    dsimp only [Function.uncurry] at hcomp
    rw [hcomp]; exact lintegral_congr_ae (h1.mono fun _ ha ↦ max_eq_left ha)
  simpa only [heq] using coe_lintegral_toENNReal_ennrealLog_le (μ := μ) (ν := ν) (κ := κ) (η := η)
    hα hh

/-- **Extended `ℝ≥0∞` conditional Rényi variational inequality for `EReal.exp`**: for
$g : \alpha \times \beta \to [0, \infty]$ jointly measurable,
$\int \log \int \exp(g(a, b))\,d\kappa_a(b)\,d\nu(a) \le \frac{\alpha - 1}{\alpha}\bigl(
\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) + D_{\mathrm{KL}}(\nu \Vert \mu) +
\log \int \exp\bigl(\tfrac{\alpha}{\alpha-1} g\bigr)\,d(\mu \otimes \eta)\bigr)$. -/
theorem lintegral_toENNReal_ennrealLog_exp_le
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {g : α → β → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ a, (ENNReal.log (∫⁻ b, EReal.exp (g a b : EReal) ∂κ a)).toENNReal ∂ν ≤
      ENNReal.ofReal ((αr - 1) / αr) *
        (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν + klDiv ν μ +
          (ENNReal.log (∫⁻ p : α × β, EReal.exp
            (((αr / (αr - 1) : ℝ) : EReal) * (g p.1 p.2 : EReal)) ∂(μ ⊗ₘ η))).toENNReal) := by
  let h : α → β → ℝ≥0∞ := fun a b ↦ EReal.exp (g a b : EReal)
  have hh : Measurable (Function.uncurry h) := hg.coe_ereal_ennreal.ereal_exp
  have h1 : ∀ᵐ a ∂μ, 1 ≤ ∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a :=
    ae_of_all _ fun a ↦ (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂η a).trans_le <|
      lintegral_mono fun b ↦ by
        have hb1 : 1 ≤ h a b := EReal.one_le_exp_iff.2 (EReal.coe_ennreal_nonneg _)
        simpa using ENNReal.rpow_le_rpow hb1
          (div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)).le
  have heq : ∫⁻ a, max (∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a) 1 ∂μ =
      ∫⁻ p : α × β,
        EReal.exp (((αr / (αr - 1) : ℝ) : EReal) * (g p.1 p.2 : EReal)) ∂(μ ⊗ₘ η) := by
    have hcomp := Measure.lintegral_compProd (μ := μ) (κ := η) (hh.pow_const (αr / (αr - 1)))
    dsimp only [Function.uncurry] at hcomp
    rw [lintegral_congr_ae (h1.mono fun _ ha ↦ max_eq_left ha), ← hcomp]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [h]; rw [← EReal.exp_mul, mul_comm (g p.1 p.2 : EReal)]
  simpa only [heq] using lintegral_toENNReal_ennrealLog_le (μ := μ) (ν := ν) (κ := κ) (η := η) hα hh

/-- **Extended `EReal` conditional Rényi variational inequality for `EReal.exp`**: `EReal`-cast
counterpart of `lintegral_toENNReal_ennrealLog_exp_le`. -/
theorem coe_lintegral_toENNReal_ennrealLog_exp_le
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {g : α → β → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ((∫⁻ a, (ENNReal.log (∫⁻ b, EReal.exp (g a b : EReal) ∂κ a)).toENNReal ∂ν : ℝ≥0∞) : EReal) ≤
      (((αr - 1) / αr : ℝ) : EReal) *
        ((∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν : EReal) + (klDiv ν μ : EReal) +
          ENNReal.log (∫⁻ p : α × β,
            EReal.exp (((αr / (αr - 1) : ℝ) : EReal) * (g p.1 p.2 : EReal)) ∂(μ ⊗ₘ η))) := by
  let h : α → β → ℝ≥0∞ := fun a b ↦ EReal.exp (g a b : EReal)
  have hh : Measurable (Function.uncurry h) := hg.coe_ereal_ennreal.ereal_exp
  have h1 : ∀ᵐ a ∂μ, 1 ≤ ∫⁻ b, h a b ^ (αr / (αr - 1)) ∂η a :=
    ae_of_all _ fun a ↦ (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂η a).trans_le <|
      lintegral_mono fun b ↦ by
        have hb1 : 1 ≤ h a b := EReal.one_le_exp_iff.2 (EReal.coe_ennreal_nonneg _)
        simpa using ENNReal.rpow_le_rpow hb1
          (div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)).le
  have hres := coe_lintegral_toENNReal_ennrealLog_le_of_one_le (μ := μ) (ν := ν) (κ := κ) (η := η)
    hα hh h1
  have heq : (fun p : α × β ↦ h p.1 p.2 ^ (αr / (αr - 1))) =
      fun p : α × β ↦ EReal.exp (((αr / (αr - 1) : ℝ) : EReal) * (g p.1 p.2 : EReal)) := by
    ext p; dsimp only [h]; rw [← EReal.exp_mul, mul_comm (g p.1 p.2 : EReal)]
  simpa only [heq] using hres

private lemma real_exp_max_log_zero_le_add_one {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (max (Real.log y) 0) ≤ y + 1 := by
  rcases le_total y 1 with hy1 | hy1
  · rw [max_eq_right (Real.log_nonpos hy hy1), Real.exp_zero]; linarith
  · rw [max_eq_left (Real.log_nonneg hy1), Real.exp_log (zero_lt_one.trans_le hy1)]; linarith

private lemma integrable_log_moment_of_upper_lower
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr)
    (hkl : klDiv ν μ ≠ ∞)
    (hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞)
    (hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν)
    {f : α → β → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ ⊗ₘ η))
    (hf0 : ∀ᵐ p ∂(μ ⊗ₘ η), 0 ≤ f p.1 p.2)
    (hInt : Integrable (fun p : α × β ↦ f p.1 p.2 ^ (αr / (αr - 1))) (μ ⊗ₘ η))
    (hpos : ∀ᵐ a ∂ν, 0 < ∫ b, f a b ∂κ a)
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, f a b ∂κ a)) ν) :
    Integrable (fun a ↦ Real.log (∫ b, f a b ^ (αr / (αr - 1)) ∂η a)) ν ∧
      (∀ᵐ a ∂ν, Real.log (∫ b, f a b ∂κ a) ≤
        ((αr - 1) / αr) * ((renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal +
          Real.log (∫ b, f a b ^ (αr / (αr - 1)) ∂η a))) ∧
      (∀ᵐ a ∂ν, 0 < ∫ b, f a b ^ (αr / (αr - 1)) ∂η a) := by
  have hα0 : 0 < αr := zero_lt_one.trans hα
  have hsub : 0 < αr - 1 := sub_pos.2 hα
  have hq : 0 < αr / (αr - 1) := div_pos hα0 hsub
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hJ_int : Integrable (fun a ↦ ∫ b, f a b ^ (αr / (αr - 1)) ∂η a) μ :=
    hInt.integral_compProd
  have hJ_nn_μ : ∀ᵐ a ∂μ, 0 ≤ ∫ b, f a b ^ (αr / (αr - 1)) ∂η a :=
    (Measure.ae_ae_of_ae_compProd hf0).mono fun _ ha ↦
      integral_nonneg_of_ae (ha.mono fun _ hb ↦ Real.rpow_nonneg hb _)
  let φ : α → ℝ := fun a ↦ Real.log (∫ b, f a b ^ (αr / (αr - 1)) ∂η a)
  have hφ_meas_μ : AEMeasurable φ μ :=
    Real.measurable_log.comp_aemeasurable hJ_int.aestronglyMeasurable.aemeasurable
  have hφ_posPart_ν : Integrable (fun a ↦ max (φ a) 0) ν := by
    have hkl_int : Integrable (fun a ↦ klFun (ν.rnDeriv μ a).toReal) μ :=
      (integrable_klFun_rnDeriv_iff hνμ).2 hllr
    have hprod_int : Integrable (fun a ↦ (ν.rnDeriv μ a).toReal * max (φ a) 0) μ := by
      refine (hkl_int.add hJ_int).mono'
        (((Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable.mul
          (hφ_meas_μ.max aemeasurable_const)).aestronglyMeasurable) ?_
      filter_upwards [hJ_nn_μ] with a ha
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
      have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
        (x := (ν.rnDeriv μ a).toReal) ENNReal.toReal_nonneg (max (φ a) 0)
      have hexp := real_exp_max_log_zero_le_add_one ha
      dsimp only [Pi.add_apply]; dsimp only [φ] at hfy hexp ⊢; linarith
    exact (integrable_toReal_rnDeriv_mul_iff hνμ).1 hprod_int
  have hae_fa : ∀ᵐ a ∂μ, AEMeasurable (f a) (η a) :=
    hf.ae_of_compProd.mono fun _ h ↦ h.aemeasurable
  have hae_f0 : ∀ᵐ a ∂μ, ∀ᵐ b ∂η a, 0 ≤ f a b := Measure.ae_ae_of_ae_compProd hf0
  have hae_Int : ∀ᵐ a ∂μ, Integrable (fun b ↦ f a b ^ (αr / (αr - 1))) (η a) :=
    hInt.ae_of_compProd
  have hpt_bound : ∀ᵐ a ∂ν, Real.log (∫ b, f a b ∂κ a) ≤
      ((αr - 1) / αr) * ((renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal + φ a) := by
    filter_upwards [hD_ae, hνμ.ae_le hae_fa, hνμ.ae_le hae_f0, hνμ.ae_le hae_Int, hpos]
      with a hDa hfa hf0a hInta hposa
    exact log_integral_rpow_le_renyiDiv hα hDa hfa hf0a hInta hposa
  have hpt_pos : ∀ᵐ a ∂ν, 0 < ∫ b, f a b ^ (αr / (αr - 1)) ∂η a := by
    filter_upwards [hD_ae, hνμ.ae_le hae_fa, hνμ.ae_le hae_f0, hνμ.ae_le hae_Int, hpos]
      with a hDa hfa hf0a hInta hposa
    have hle := integral_le_exp_renyiDiv_mul_integral_rpow hα hDa hfa hf0a hInta
    have hI_nn : 0 ≤ ∫ b, f a b ^ (αr / (αr - 1)) ∂η a :=
      integral_nonneg_of_ae (hf0a.mono fun _ h ↦ Real.rpow_nonneg h _)
    rcases hI_nn.eq_or_lt with h0 | hlt
    · rw [← h0, Real.zero_rpow (div_pos hsub hα0).ne', mul_zero] at hle
      exact absurd (hposa.trans_le hle) (lt_irrefl 0)
    · exact hlt
  have hφ_int : Integrable φ ν := by
    have hbound_int : Integrable (fun a ↦ 2 * max (φ a) 0 +
        ((renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal -
          (αr / (αr - 1)) * Real.log (∫ b, f a b ∂κ a))) ν :=
      (hφ_posPart_ν.const_mul 2).add (hD_int.sub (hInt_log.const_mul _))
    refine hbound_int.mono' (hφ_meas_μ.mono_ac hνμ).aestronglyMeasurable ?_
    filter_upwards [hpt_bound] with a ha
    have hneg : -φ a ≤ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal -
        (αr / (αr - 1)) * Real.log (∫ b, f a b ∂κ a) := by
      have hmul := mul_le_mul_of_nonneg_left ha hq.le
      rw [← mul_assoc, show (αr / (αr - 1)) * ((αr - 1) / αr) = 1 by field_simp [hα0.ne', hsub.ne'],
        one_mul] at hmul
      linarith
    have habs : |φ a| = 2 * max (φ a) 0 - φ a := by
      rcases le_total (φ a) 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge]; ring
    rw [Real.norm_eq_abs, habs]; linarith
  exact ⟨hφ_int, hpt_bound, hpt_pos⟩

private lemma integrable_log_exp_moment
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) (hkl : klDiv ν μ ≠ ∞)
    (hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞)
    (hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν)
    {g : α → β → ℝ}
    (hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η))
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν) :
    Integrable (fun a ↦ Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a)) ν ∧
      Integrable (fun a ↦
        Real.exp (Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a))) μ := by
  have hq : 0 < αr / (αr - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  obtain ⟨hνμ, _⟩ := klDiv_ne_top_iff.1 hkl
  have hg_ae : AEMeasurable (Function.uncurry g) (μ ⊗ₘ η) := by
    have hmeas := Real.measurable_log.comp_aemeasurable hInt.aestronglyMeasurable.aemeasurable
    refine (hmeas.const_mul (αr / (αr - 1))⁻¹).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, Function.comp_apply]
    rw [Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  have hexp_sm : AEStronglyMeasurable (Function.uncurry fun a b ↦ Real.exp (g a b)) (μ ⊗ₘ η) :=
    (Real.measurable_exp.comp_aemeasurable hg_ae).aestronglyMeasurable
  have hInt' : Integrable
      (fun p : α × β ↦ (Real.exp (g p.1 p.2)) ^ (αr / (αr - 1))) (μ ⊗ₘ η) := by
    simpa only [← Real.exp_mul, mul_comm (g _ _)] using hInt
  have hpos : ∀ᵐ a ∂ν, 0 < ∫ b, Real.exp (g a b) ∂κ a := by
    filter_upwards [hD_ae, hνμ.ae_le hInt.ae_of_compProd] with a hDa hInta
    simp only [Kernel.prodMkLeft_apply] at hInta
    exact integral_exp_pos (integrable_exp_of_renyiDiv_ne_top hα hDa hInta)
  obtain ⟨hφ_int, -, -⟩ := integrable_log_moment_of_upper_lower hα hkl hD_ae hD_int hexp_sm
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt' hpos hInt_log
  have hφ_int' : Integrable
      (fun a ↦ Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a)) ν := by
    simpa only [← Real.exp_mul, mul_comm (g _ _)] using hφ_int
  have hexp_ae : (fun a ↦ Real.exp (Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a))) =ᵐ[μ]
      fun a ↦ ∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a := by
    filter_upwards [hInt.ae_of_compProd] with a ha
    simp only [Kernel.prodMkLeft_apply] at ha
    rw [Real.exp_log (integral_exp_pos ha)]
  exact ⟨hφ_int', hInt.integral_compProd.congr hexp_ae.symm⟩

/-- **Real positive-moment conditional Rényi variational inequality**: for probability measures
$\mu, \nu$ with $D_{\mathrm{KL}}(\nu \Vert \mu) < \infty$ (in particular $\nu \ll \mu$), Markov
kernels $\kappa, \eta$ with $D_\alpha(\kappa_a \Vert \eta_a) < \infty$ $\nu$-a.e. and
$D_\alpha(\kappa_\cdot \Vert \eta_\cdot) \in L^1(\nu)$ ($\alpha > 1$), and jointly measurable
$f : \alpha \times \beta \to \mathbb{R}$ satisfying $f \ge 0$ ($\mu \otimes \eta$-a.e.),
$f^{\alpha/(\alpha-1)} \in L^1(\mu \otimes \eta)$, $\int f(a, \cdot)\,d\kappa_a > 0$ ($\nu$-a.e.),
and $a \mapsto \log \int f(a, \cdot)\,d\kappa_a \in L^1(\nu)$,
$\int \log \int f(a, b)\,d\kappa_a(b)\,d\nu(a) \le \frac{\alpha - 1}{\alpha}\bigl(
\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) + D_{\mathrm{KL}}(\nu \Vert \mu) +
\log \int f^{\alpha/(\alpha-1)}\,d(\mu \otimes \eta)\bigr)$. -/
theorem integral_log_integral_rpow_le_renyiDiv_add_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr)
    (hkl : klDiv ν μ ≠ ∞)
    (hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞)
    (hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν)
    {f : α → β → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ ⊗ₘ η))
    (hf0 : ∀ᵐ p ∂(μ ⊗ₘ η), 0 ≤ f p.1 p.2)
    (hInt : Integrable (fun p : α × β ↦ f p.1 p.2 ^ (αr / (αr - 1))) (μ ⊗ₘ η))
    (hpos : ∀ᵐ a ∂ν, 0 < ∫ b, f a b ∂κ a)
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, f a b ∂κ a)) ν) :
    ∫ a, Real.log (∫ b, f a b ∂κ a) ∂ν ≤
      ((αr - 1) / αr) *
        (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν +
          (klDiv ν μ).toReal +
          Real.log (∫ p : α × β, f p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ η))) := by
  have hc : 0 < (αr - 1) / αr := div_pos (sub_pos.2 hα) (zero_lt_one.trans hα)
  obtain ⟨hνμ, _⟩ := klDiv_ne_top_iff.1 hkl
  obtain ⟨hφ_int, hpt_bound, hpt_pos⟩ :=
    integrable_log_moment_of_upper_lower hα hkl hD_ae hD_int hf hf0 hInt hpos hInt_log
  let φ : α → ℝ := fun a ↦ Real.log (∫ b, f a b ^ (αr / (αr - 1)) ∂η a)
  have hJ_int : Integrable (fun a ↦ ∫ b, f a b ^ (αr / (αr - 1)) ∂η a) μ :=
    hInt.integral_compProd
  have hJ_nn_μ : ∀ᵐ a ∂μ, 0 ≤ ∫ b, f a b ^ (αr / (αr - 1)) ∂η a :=
    (Measure.ae_ae_of_ae_compProd hf0).mono fun _ ha ↦
      integral_nonneg_of_ae (ha.mono fun _ hb ↦ Real.rpow_nonneg hb _)
  let Z : ℝ := ∫ p : α × β, f p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ η)
  have hZ_eq : Z = ∫ a, ∫ b, f a b ^ (αr / (αr - 1)) ∂η a ∂μ := Measure.integral_compProd hInt
  have hZ_pos : 0 < Z := by
    rcases (hZ_eq ▸ integral_nonneg_of_ae hJ_nn_μ : 0 ≤ Z).eq_or_lt with h0 | hlt
    · exfalso
      have hae0 : ∀ᵐ a ∂μ, ∫ b, f a b ^ (αr / (αr - 1)) ∂η a = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hJ_nn_μ hJ_int).1 (hZ_eq.symm.trans h0.symm)
      have hae0' : ∀ᵐ a ∂ν, ∫ b, f a b ^ (αr / (αr - 1)) ∂η a = 0 := hνμ.ae_le hae0
      obtain ⟨a, ha0, hapos⟩ := (hae0'.and hpt_pos).exists
      exact hapos.ne' ha0
    · exact hlt
  let s : Set α := {a : α | 0 < ∫ b, f a b ^ (αr / (αr - 1)) ∂η a}
  have hexp_ae : s.indicator (fun a ↦ Real.exp (φ a - Real.log Z)) =ᵐ[μ]
      fun a ↦ (∫ b, f a b ^ (αr / (αr - 1)) ∂η a) / Z := by
    filter_upwards [hJ_nn_μ] with a ha
    by_cases hmem : a ∈ s
    · rw [indicator_of_mem hmem, Real.exp_sub, Real.exp_log (show 0 < _ from hmem),
        Real.exp_log hZ_pos]
    · rw [indicator_of_notMem hmem, le_antisymm (not_lt.1 hmem) ha, zero_div]
  have hexp_int : Integrable (s.indicator fun a ↦ Real.exp (φ a - Real.log Z)) μ :=
    (hJ_int.div_const Z).congr hexp_ae.symm
  have hφ_int' : Integrable φ ν := hφ_int
  have hdv := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    hpt_pos (hφ_int'.sub (integrable_const (Real.log Z))) hexp_int
  simp only [Pi.sub_apply] at hdv
  have hdv_eval : ∫ a, (φ a - Real.log Z) ∂ν -
      ∫ a, (s.indicator (fun a ↦ Real.exp (φ a - Real.log Z)) a - 1) ∂μ =
      ∫ a, φ a ∂ν - Real.log Z := by
    rw [integral_sub hφ_int' (integrable_const (Real.log Z)),
      integral_sub hexp_int (integrable_const 1),
      integral_congr_ae hexp_ae, integral_div, ← hZ_eq, div_self hZ_pos.ne']
    simp
  change ENNReal.ofReal (∫ a, (φ a - Real.log Z) ∂ν -
      ∫ a, (s.indicator (fun a ↦ Real.exp (φ a - Real.log Z)) a - 1) ∂μ) ≤ klDiv ν μ at hdv
  rw [hdv_eval] at hdv
  have hkl_le : ∫ a, φ a ∂ν - Real.log Z ≤ (klDiv ν μ).toReal := by
    by_cases hneg : ∫ a, φ a ∂ν - Real.log Z ≤ 0
    · exact hneg.trans ENNReal.toReal_nonneg
    · push Not at hneg; rw [← ENNReal.toReal_ofReal hneg.le]; exact ENNReal.toReal_mono hkl hdv
  have h1 := integral_mono_ae hInt_log ((hD_int.add hφ_int).const_mul ((αr - 1) / αr)) hpt_bound
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add hD_int hφ_int] at h1
  nlinarith

/-- **Conditional Atar–Chowdhary–Dupuis Rényi Donsker–Varadhan inequality**: for probability
measures $\mu, \nu$ with $D_{\mathrm{KL}}(\nu \Vert \mu) < \infty$, Markov kernels $\kappa, \eta$
with $D_\alpha(\kappa_a \Vert \eta_a) < \infty$ $\nu$-a.e. and
$D_\alpha(\kappa_\cdot \Vert \eta_\cdot) \in L^1(\nu)$ ($\alpha > 1$), and $g : \alpha \times
\beta \to \mathbb{R}$ with $\exp\bigl(\frac{\alpha}{\alpha-1} g\bigr) \in L^1(\mu \otimes \eta)$
and $a \mapsto \log \int \exp(g(a, b))\,d\kappa_a(b) \in L^1(\nu)$,
$\int \log \int \exp(g(a, b))\,d\kappa_a(b)\,d\nu(a) \le \frac{\alpha - 1}{\alpha}\bigl(
\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) + D_{\mathrm{KL}}(\nu \Vert \mu) +
\log \int \exp\bigl(\frac{\alpha}{\alpha-1} g\bigr)\,d(\mu \otimes \eta)\bigr)$. -/
theorem integral_log_integral_exp_le_renyiDiv_add_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr)
    (hkl : klDiv ν μ ≠ ∞)
    (hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞)
    (hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν)
    {g : α → β → ℝ}
    (hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η))
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν) :
    ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν ≤
      ((αr - 1) / αr) *
        (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν +
          (klDiv ν μ).toReal +
          Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η))) := by
  have hq : 0 < αr / (αr - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  obtain ⟨hνμ, _⟩ := klDiv_ne_top_iff.1 hkl
  have hg_ae : AEMeasurable (Function.uncurry g) (μ ⊗ₘ η) := by
    have hmeas := Real.measurable_log.comp_aemeasurable hInt.aestronglyMeasurable.aemeasurable
    refine (hmeas.const_mul (αr / (αr - 1))⁻¹).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, Function.comp_apply]
    rw [Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  have hexp_sm : AEStronglyMeasurable (Function.uncurry fun a b ↦ Real.exp (g a b)) (μ ⊗ₘ η) :=
    (Real.measurable_exp.comp_aemeasurable hg_ae).aestronglyMeasurable
  have hInt' : Integrable
      (fun p : α × β ↦ (Real.exp (g p.1 p.2)) ^ (αr / (αr - 1))) (μ ⊗ₘ η) := by
    simpa only [← Real.exp_mul, mul_comm (g _ _)] using hInt
  have hpos : ∀ᵐ a ∂ν, 0 < ∫ b, Real.exp (g a b) ∂κ a := by
    filter_upwards [hD_ae, hνμ.ae_le hInt.ae_of_compProd] with a hDa hInta
    simp only [Kernel.prodMkLeft_apply] at hInta
    exact integral_exp_pos (integrable_exp_of_renyiDiv_ne_top hα hDa hInta)
  simpa only [← Real.exp_mul, mul_comm (g _ _)] using
    integral_log_integral_rpow_le_renyiDiv_add_klDiv hα hkl hD_ae hD_int hexp_sm
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt' hpos hInt_log

/-- **Conditional Rényi Donsker–Varadhan inequality from finite `∫⁻` fiber divergence**: under
`CountableOrCountablyGenerated α β`, a single finiteness hypothesis
$\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) \neq \infty$ implies both $\nu$-a.e. finiteness and
$L^1(\nu)$ integrability of $a \mapsto D_\alpha(\kappa_a \Vert \eta_a)$. -/
theorem integral_log_integral_exp_le_of_lintegral_ne_top
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr)
    (hkl : klDiv ν μ ≠ ∞)
    (hD : ∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν ≠ ∞)
    {g : α → β → ℝ}
    (hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η))
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν) :
    ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν ≤
      ((αr - 1) / αr) *
        ((∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν).toReal +
          (klDiv ν μ).toReal +
          Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η))) := by
  have hD_meas := Kernel.measurable_renyiDiv κ η (ENNReal.ofReal αr)
  have hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞ :=
    (ae_lt_top hD_meas hD).mono fun _ h ↦ h.ne
  have hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hD_meas.aemeasurable hD
  have hD_eq : ∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν =
      (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hD_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      lintegral_congr_ae (hD_ae.mono fun _ h ↦ ENNReal.ofReal_toReal h)]
  rw [← hD_eq]
  exact integral_log_integral_exp_le_renyiDiv_add_klDiv hα hkl hD_ae hD_int hInt hInt_log

/-- **Tilted-kernel and tilted-base equality characterization** of the conditional Rényi
Donsker–Varadhan inequality: equality holds in
`integral_log_integral_exp_le_renyiDiv_add_klDiv` if and only if $\kappa_a =
(\eta_a)_{\mathrm{tilted}}((\alpha - 1)^{-1} g(a, \cdot))$ for $\nu$-almost every $a$ and
$\nu = \mu_{\mathrm{tilted}}\bigl(a \mapsto \log \int \exp\bigl(\frac{\alpha}{\alpha-1}
g(a, b)\bigr)\,d\eta_a(b)\bigr)$. -/
theorem integral_log_integral_exp_eq_renyiDiv_add_klDiv_iff
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr)
    (hkl : klDiv ν μ ≠ ∞)
    (hD_ae : ∀ᵐ a ∂ν, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ≠ ∞)
    (hD_int : Integrable (fun a ↦ (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal) ν)
    {g : α → β → ℝ}
    (hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η))
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν) :
    ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
        ((αr - 1) / αr) *
          (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν +
            (klDiv ν μ).toReal +
            Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η))) ↔
      (∀ᵐ a ∂ν, κ a = (η a).tilted fun b ↦ (αr - 1)⁻¹ * g a b) ∧
        ν = μ.tilted fun a ↦
          Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a) := by
  have hc : 0 < (αr - 1) / αr := div_pos (sub_pos.2 hα) (zero_lt_one.trans hα)
  obtain ⟨hνμ, _⟩ := klDiv_ne_top_iff.1 hkl
  let φ : α → ℝ := fun a ↦ Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a)
  obtain ⟨hφ_int, hexp_int⟩ := integrable_log_exp_moment hα hkl hD_ae hD_int hInt hInt_log
  have hexp_ae : (fun a ↦ Real.exp (φ a)) =ᵐ[μ]
      fun a ↦ ∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a := by
    filter_upwards [hInt.ae_of_compProd] with a ha
    simp only [Kernel.prodMkLeft_apply] at ha
    rw [show φ a = Real.log (∫ b, Real.exp ((αr / (αr - 1)) * g a b) ∂η a) from rfl,
      Real.exp_log (integral_exp_pos ha)]
  have hZ_eq : ∫ a, Real.exp (φ a) ∂μ =
      ∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η) := by
    rw [integral_congr_ae hexp_ae, Measure.integral_compProd hInt]
  have hZ_pos : 0 < ∫ a, Real.exp (φ a) ∂μ := integral_exp_pos hexp_int
  have hfiber_le : ∀ᵐ a ∂ν, Real.log (∫ b, Real.exp (g a b) ∂κ a) ≤
      ((αr - 1) / αr) * ((renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal + φ a) := by
    filter_upwards [hD_ae, hνμ.ae_le hInt.ae_of_compProd] with a hDa hInta
    simp only [Kernel.prodMkLeft_apply] at hInta
    exact log_integral_exp_le_renyiDiv hα hDa hInta
  have h1 : ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν ≤
      ((αr - 1) / αr) * (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν +
        ∫ a, φ a ∂ν) := by
    have hle := integral_mono_ae hInt_log ((hD_int.add hφ_int).const_mul ((αr - 1) / αr))
      hfiber_le
    simp only [Pi.add_apply] at hle
    rwa [integral_const_mul, integral_add hD_int hφ_int] at hle
  have h2 : ∫ a, φ a ∂ν - Real.log (∫ a, Real.exp (φ a) ∂μ) ≤ (klDiv ν μ).toReal := by
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hφ_int hexp_int
    by_cases hneg : ∫ a, φ a ∂ν - Real.log (∫ a, Real.exp (φ a) ∂μ) ≤ 0
    · exact hneg.trans ENNReal.toReal_nonneg
    · push Not at hneg; rw [← ENNReal.toReal_ofReal hneg.le]; exact ENNReal.toReal_mono hkl hdv
  have hchain_iff :
      (∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
        ((αr - 1) / αr) *
          (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν + (klDiv ν μ).toReal +
            Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η)))) ↔
      (∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
          ((αr - 1) / αr) *
            (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν + ∫ a, φ a ∂ν) ∧
        ∫ a, φ a ∂ν - Real.log (∫ a, Real.exp (φ a) ∂μ) = (klDiv ν μ).toReal) := by
    rw [← hZ_eq]
    refine ⟨fun heq ↦ ?_, fun ⟨heq1, heq2⟩ ↦ by rw [heq1]; congr 1; linarith⟩
    have h12 : ((αr - 1) / αr) *
        (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν + ∫ a, φ a ∂ν) ≤
        ((αr - 1) / αr) *
          (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν + (klDiv ν μ).toReal +
            Real.log (∫ a, Real.exp (φ a) ∂μ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have heq1 : ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
        ((αr - 1) / αr) *
          (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal ∂ν + ∫ a, φ a ∂ν) :=
      le_antisymm h1 (h12.trans_eq heq.symm)
    exact ⟨heq1, by nlinarith [heq, heq1]⟩
  rw [hchain_iff]
  refine and_congr ?_ ?_
  · have hR_int : Integrable
        (fun a ↦ ((αr - 1) / αr) *
          ((renyiDiv (ENNReal.ofReal αr) (κ a) (η a)).toReal + φ a)) ν := by
      simpa only [Pi.add_apply] using (hD_int.add hφ_int).const_mul ((αr - 1) / αr)
    have hdiff := integral_eq_zero_iff_of_nonneg_ae
      (hfiber_le.mono fun _ ha ↦ sub_nonneg.2 ha) (hR_int.sub hInt_log)
    rw [integral_sub hR_int hInt_log, integral_const_mul, integral_add hD_int hφ_int,
      sub_eq_zero, eq_comm] at hdiff
    rw [hdiff]
    refine Filter.eventually_congr ?_
    filter_upwards [hD_ae, hνμ.ae_le hInt.ae_of_compProd] with a hDa hInta
    simp only [Kernel.prodMkLeft_apply] at hInta
    rw [Pi.zero_apply, sub_eq_zero, eq_comm]
    exact log_integral_exp_eq_renyiDiv_iff hα hDa hInta
  · let Z0 : ℝ := ∫ a, Real.exp (φ a) ∂μ
    have hφ_int' : Integrable φ ν := hφ_int
    have hexp_div : (fun a ↦ Real.exp (φ a - Real.log Z0)) = fun a ↦ Real.exp (φ a) / Z0 := by
      ext a; rw [Real.exp_sub, Real.exp_log hZ_pos]
    have hexp' : Integrable (fun a ↦ Real.exp (φ a - Real.log Z0)) μ :=
      (hexp_int.div_const Z0).congr (ae_of_all _ fun a ↦ (congrFun hexp_div a).symm)
    have hsub_eq : ∫ a, (φ a - Real.log Z0) ∂ν -
        ∫ a, (Set.univ.indicator (fun a ↦ Real.exp (φ a - Real.log Z0)) a - 1) ∂μ =
        ∫ a, φ a ∂ν - Real.log Z0 := by
      rw [integral_sub hφ_int' (integrable_const (Real.log Z0))]
      simp only [Set.indicator_univ]
      rw [integral_sub hexp' (integrable_const 1), hexp_div,
        integral_div, show ∫ a, Real.exp (φ a) ∂μ = Z0 from rfl, div_self hZ_pos.ne']
      simp
    have hexp_ind : Integrable (Set.univ.indicator fun a ↦ Real.exp (φ a - Real.log Z0)) μ := by
      simpa only [Set.indicator_univ] using hexp'
    have hkl_iff := TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
      (s := Set.univ) (ae_of_all _ fun _ ↦ mem_univ _)
      (hφ_int'.sub (integrable_const (Real.log Z0))) hexp_ind hkl
    simp only [Pi.sub_apply] at hkl_iff
    rw [hsub_eq] at hkl_iff
    have hwd : μ.tilted φ = μ.withDensity (fun a ↦ ENNReal.ofReal
        (Set.univ.indicator (fun x ↦ Real.exp (φ x - Real.log Z0)) a)) := by
      rw [Measure.tilted]
      refine withDensity_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only
      rw [Set.indicator_univ, Real.exp_sub, Real.exp_log hZ_pos]
    rwa [← hwd] at hkl_iff

/-- **Unconstrained conditional Rényi variational lower bound**: under
`CountableOrCountablyGenerated α β` and without assuming finiteness of $D_\alpha(\kappa_a \Vert
\eta_a)$ or $D_{\mathrm{KL}}(\nu \Vert \mu)$,
$\bigl(\frac{\alpha}{\alpha-1} \int \log \int \exp(g(a, b))\,d\kappa_a(b)\,d\nu(a) -
\log \int \exp\bigl(\frac{\alpha}{\alpha-1} g\bigr)\,d(\mu \otimes \eta)\bigr)^+ \le
\int D_\alpha(\kappa_a \Vert \eta_a)\,d\nu(a) + D_{\mathrm{KL}}(\nu \Vert \mu)$. -/
theorem ofReal_condRenyiVarObj_le_lintegral_renyiDiv_add_klDiv
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {g : α → β → ℝ}
    (hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η))
    (hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν) :
    ENNReal.ofReal ((αr / (αr - 1)) * ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν -
        Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η))) ≤
      (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν) + klDiv ν μ := by
  by_cases hkl : klDiv ν μ = ∞
  · simp [hkl]
  by_cases hD : ∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν = ∞
  · simp [hD]
  have hα0 : 0 < αr := zero_lt_one.trans hα
  have hsub : 0 < αr - 1 := sub_pos.2 hα
  have hle := integral_log_integral_exp_le_of_lintegral_ne_top hα hkl hD hInt hInt_log
  have hmul := mul_le_mul_of_nonneg_left hle (div_pos hα0 hsub).le
  rw [← mul_assoc, show (αr / (αr - 1)) * ((αr - 1) / αr) = 1 by field_simp [hα0.ne', hsub.ne'],
    one_mul] at hmul
  rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_toReal hkl,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Bounded measurable conditional Rényi variational lower bound**: automatic integrability
specialization of `ofReal_condRenyiVarObj_le_lintegral_renyiDiv_add_klDiv` for any bounded
jointly measurable test function $g : \alpha \times \beta \to \mathbb{R}$. -/
theorem ofReal_condRenyiVarObj_le_of_bound
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {αr : ℝ} (hα : 1 < αr) {g : α → β → ℝ}
    (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ a b, |g a b| ≤ C) :
    ENNReal.ofReal ((αr / (αr - 1)) * ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν -
        Real.log (∫ p : α × β, Real.exp ((αr / (αr - 1)) * g p.1 p.2) ∂(μ ⊗ₘ η))) ≤
      (∫⁻ a, renyiDiv (ENNReal.ofReal αr) (κ a) (η a) ∂ν) + klDiv ν μ := by
  have hq : 0 < αr / (αr - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  have hInt : Integrable (fun p : α × β ↦ Real.exp ((αr / (αr - 1)) * g p.1 p.2)) (μ ⊗ₘ η) :=
    .of_bound (hg.const_mul _).exp.aestronglyMeasurable (Real.exp ((αr / (αr - 1)) * C))
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_abs_le (hC p.1 p.2)) hq.le))
  have hlog_meas : Measurable fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a) :=
    hg.exp.stronglyMeasurable.integral_kernel_prod_right.measurable.log
  have hInt_log : Integrable (fun a ↦ Real.log (∫ b, Real.exp (g a b) ∂κ a)) ν := by
    refine .of_bound hlog_meas.aestronglyMeasurable C (ae_of_all _ fun a ↦ ?_)
    have hexp_int : Integrable (fun b ↦ Real.exp (g a b)) (κ a) :=
      .of_bound hg.of_uncurry_left.exp.aestronglyMeasurable (Real.exp C)
        (ae_of_all _ fun b ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (le_of_abs_le (hC a b)))
    have hlow : Real.exp (-C) ≤ ∫ b, Real.exp (g a b) ∂κ a :=
      (by simp : Real.exp (-C) = ∫ _, Real.exp (-C) ∂κ a).trans_le <|
        integral_mono (integrable_const _) hexp_int fun b ↦
          Real.exp_le_exp.2 (neg_le_of_abs_le (hC a b))
    have hhigh : ∫ b, Real.exp (g a b) ∂κ a ≤ Real.exp C :=
      (integral_mono hexp_int (integrable_const _) fun b ↦
        Real.exp_le_exp.2 (le_of_abs_le (hC a b))).trans_eq (by simp)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos (-C)) hlow,
      by simpa using Real.log_le_log ((Real.exp_pos (-C)).trans_le hlow) hhigh⟩
  exact ofReal_condRenyiVarObj_le_lintegral_renyiDiv_add_klDiv hα hInt hInt_log

end ConditionalVariational

/-! ### Non-constant `Bool` kernel witness and guard-sharpness counterexample -/

section KernelWitnesses

private lemma isProbMeasure_bool_of_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal q • Measure.dirac false) := ⟨by
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]⟩

private lemma bool_hellingerIntegral_two_fair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {μ : Measure Bool} (hμt : μ {true} = ENNReal.ofReal (1 / 2))
    (hμf : μ {false} = ENNReal.ofReal (1 / 2)) :
    hellingerIntegral 2 (ENNReal.ofReal p • Measure.dirac true +
        ENNReal.ofReal q • Measure.dirac false) μ =
      ENNReal.ofReal (2 * (p ^ 2 + q ^ 2)) := by
  let π : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal q • Measure.dirac false
  have hπt : π {true} = ENNReal.ofReal p := by
    simp [π, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hπf : π {false} = ENNReal.ofReal q := by
    simp [π, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hπ_prob : IsProbabilityMeasure π := isProbMeasure_bool_of_add hp.le hq.le hpq
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [Fintype.sum_bool, hμt, hμf]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hπ_ac : π ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hm : ∀ b : Bool, b ∉ s := fun b hb ↦ by
      have h0 : μ {b} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hb) hs
      cases b <;> simp [hμt, hμf] at h0
    have hs_empty : s = ∅ := by ext b; simp [hm b]
    simp [hs_empty]
  rw [hellingerIntegral_fintype_of_ac (by norm_num) hπ_ac,
    Finset.filter_true_of_mem (fun b _ ↦ by cases b <;> simp [hμt, hμf]), Fintype.sum_bool,
    hπt, hπf, hμt, hμf, show (1 - 2 : ℝ) = -1 by norm_num, ENNReal.rpow_neg_one,
    ENNReal.rpow_two, ENNReal.rpow_two,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_pow hq.le,
    ← ENNReal.ofReal_mul (sq_nonneg p), ← ENNReal.ofReal_mul (sq_nonneg q),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg p) (by norm_num))
      (mul_nonneg (sq_nonneg q) (by norm_num))]
  congr 1; ring

private lemma bool_integral_exp_pair {π : Measure Bool} [IsProbabilityMeasure π]
    {pt pf : ℝ} (hpt : π.real {true} = pt) (hpf : π.real {false} = pf)
    {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : Bool, Real.exp (c * (if x then Real.log a else Real.log b)) ∂π =
      pt * a ^ c + pf * b ^ c := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, hpt, hpf]
  rw [mul_comm c, Real.exp_mul, Real.exp_log ha, mul_comm c, Real.exp_mul, Real.exp_log hb]

/-- **Nontrivial Markov-kernel witness on `Bool`**: explicit non-constant kernel
$\kappa_{\mathrm{true}} = \frac{7}{8}\delta_{\mathrm{true}} + \frac{1}{8}\delta_{\mathrm{false}}$,
$\kappa_{\mathrm{false}} = \frac{3}{4}\delta_{\mathrm{true}} + \frac{1}{4}\delta_{\mathrm{false}}$
against fair-coin reference $\eta_a = \mu = \frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ and shifted base $\nu = \frac{5}{9}\delta_{\mathrm{true}} +
\frac{4}{9}\delta_{\mathrm{false}}$, verifying strictly varying fiber Rényi divergences,
measurability, strict gap in `lintegral_renyiDiv_compProd_le` ($2000 < 2025$), and exact
equality in `integral_log_integral_exp_le_renyiDiv_add_klDiv`. -/
theorem exists_nontrivial_renyiKernel_witness :
    ∃ (μ ν : Measure Bool) (κ η : ProbabilityTheory.Kernel Bool Bool) (g : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ProbabilityTheory.IsMarkovKernel κ ∧ ProbabilityTheory.IsMarkovKernel η ∧
      κ true ≠ κ false ∧ ν ≠ μ ∧ klDiv ν μ ≠ ∞ ∧ 0 < klDiv ν μ ∧
      0 < renyiDiv (ENNReal.ofReal 2) (κ false) (η false) ∧
      renyiDiv (ENNReal.ofReal 2) (κ true) (η true) ≠
        renyiDiv (ENNReal.ofReal 2) (κ false) (η false) ∧
      renyiDiv (ENNReal.ofReal 2) (κ true) (η true) ≠ ∞ ∧
      Measurable (fun a ↦ hellingerIntegral 2 (κ a) (η a)) ∧
      Measurable (fun a ↦ maxDiv (κ a) (η a)) ∧
      Measurable (fun a ↦ renyiDiv (ENNReal.ofReal 2) (κ a) (η a)) ∧
      ∫⁻ a, renyiDiv (ENNReal.ofReal 2) (κ a) (η a) ∂μ <
        renyiDiv (ENNReal.ofReal 2) (μ ⊗ₘ κ) (μ ⊗ₘ η) ∧
      ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
        ((2 - 1) / 2 : ℝ) *
          (∫ a, (renyiDiv (ENNReal.ofReal 2) (κ a) (η a)).toReal ∂ν +
            (klDiv ν μ).toReal +
            Real.log (∫ p : Bool × Bool,
              Real.exp ((2 / (2 - 1) : ℝ) * g p.1 p.2) ∂(μ ⊗ₘ η))) := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let ν : Measure Bool :=
    ENNReal.ofReal (5 / 9) • Measure.dirac true + ENNReal.ofReal (4 / 9) • Measure.dirac false
  let κt : Measure Bool :=
    ENNReal.ofReal (7 / 8) • Measure.dirac true + ENNReal.ofReal (1 / 8) • Measure.dirac false
  let κf : Measure Bool :=
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  have hμ := isProbMeasure_bool_of_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hν := isProbMeasure_bool_of_add (by norm_num : (0 : ℝ) ≤ 5 / 9)
    (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num)
  have hκt := isProbMeasure_bool_of_add (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hκf := isProbMeasure_bool_of_add (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  let κ : ProbabilityTheory.Kernel Bool Bool := ProbabilityTheory.Kernel.boolKernel κf κt
  let η : ProbabilityTheory.Kernel Bool Bool := ProbabilityTheory.Kernel.const Bool μ
  let g : Bool → Bool → ℝ := fun a b ↦
    if a then (if b then Real.log (7 / 4) else Real.log (1 / 4))
    else (if b then Real.log (3 / 2) else Real.log (1 / 2))
  have hμt : μ {true} = ENNReal.ofReal (1 / 2) := by
    simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hμf : μ {false} = ENNReal.ofReal (1 / 2) := by
    simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hνt : ν {true} = ENNReal.ofReal (5 / 9) := by
    simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hνf : ν {false} = ENNReal.ofReal (4 / 9) := by
    simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hκtt : κt {true} = ENNReal.ofReal (7 / 8) := by
    simp [κt, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hκtf : κt {false} = ENNReal.ofReal (1 / 8) := by
    simp [κt, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hκft : κf {true} = ENNReal.ofReal (3 / 4) := by
    simp [κf, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hκff : κf {false} = ENNReal.ofReal (1 / 4) := by
    simp [κf, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hκ_ne : κ true ≠ κ false := fun h ↦ by
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) h
    dsimp only [κ] at ht
    simp only [ProbabilityTheory.Kernel.boolKernel_true,
      ProbabilityTheory.Kernel.boolKernel_false, hκtt, hκft,
      ENNReal.ofReal_eq_ofReal_iff (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)] at ht
    norm_num at ht
  have hν_ne : ν ≠ μ := fun h ↦ by
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) h
    rw [hνt, hμt, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at ht
    norm_num at ht
  have hμ_sing_ne0 : ∀ b : Bool, μ {b} ≠ 0 := fun b ↦ by cases b <;> simp [hμt, hμf]
  have hkl_eq : klDiv ν μ =
      ENNReal.ofReal ((5 / 9 : ℝ) * Real.log (10 / 9) + (4 / 9 : ℝ) * Real.log (8 / 9)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hμ_sing_ne0, Fintype.sum_bool,
      probReal_univ, probReal_univ, add_sub_cancel_right]
    simp only [measureReal_def, hνt, hνf, hμt, hμf,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 9),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 9),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hkl_ne_top : klDiv ν μ ≠ ∞ := hkl_eq ▸ ENNReal.ofReal_ne_top
  have hkl_pos : 0 < klDiv ν μ := pos_iff_ne_zero.2 (mt klDiv_eq_zero_iff.1 hν_ne)
  have hHt : hellingerIntegral 2 κt μ = ENNReal.ofReal (25 / 16) := by
    simpa [κt] using (bool_hellingerIntegral_two_fair (by norm_num : (0 : ℝ) < 7 / 8)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hμt hμf).trans (by norm_num)
  have hHf : hellingerIntegral 2 κf μ = ENNReal.ofReal (5 / 4) := by
    simpa [κf] using (bool_hellingerIntegral_two_fair (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hμt hμf).trans (by norm_num)
  have hDt : renyiDiv (ENNReal.ofReal 2) (κ true) (η true) =
      ENNReal.ofReal (Real.log (25 / 16)) := by
    simp only [κ, η, ProbabilityTheory.Kernel.boolKernel_true, ProbabilityTheory.Kernel.const_apply]
    rw [renyiDiv_ofReal (by norm_num) (by norm_num), hHt, ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num
  have hDf : renyiDiv (ENNReal.ofReal 2) (κ false) (η false) =
      ENNReal.ofReal (Real.log (5 / 4)) := by
    simp only [κ, η, ProbabilityTheory.Kernel.boolKernel_false,
      ProbabilityTheory.Kernel.const_apply]
    rw [renyiDiv_ofReal (by norm_num) (by norm_num), hHf, ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num
  have hDf_pos : 0 < renyiDiv (ENNReal.ofReal 2) (κ false) (η false) := by
    rw [hDf, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num)
  have hDt_ne_Df : renyiDiv (ENNReal.ofReal 2) (κ true) (η true) ≠
      renyiDiv (ENNReal.ofReal 2) (κ false) (η false) := by
    rw [hDt, hDf, ne_eq, ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by norm_num))]
    intro hlog
    have h25 := congrArg Real.exp hlog
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at h25
    norm_num at h25
  have hH_prod : hellingerIntegral 2 (μ ⊗ₘ κ) (μ ⊗ₘ η) = ENNReal.ofReal (45 / 32) := by
    rw [hellingerIntegral_compProd_right (by norm_num), lintegral_fintype, Fintype.sum_bool]
    simp only [κ, η, ProbabilityTheory.Kernel.boolKernel_true,
      ProbabilityTheory.Kernel.boolKernel_false, ProbabilityTheory.Kernel.const_apply,
      hHt, hHf, hμt, hμf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 25 / 16),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (25 / 16) * (1 / 2))
        (by norm_num : (0 : ℝ) ≤ (5 / 4) * (1 / 2))]
    norm_num
  have hD_prod : renyiDiv (ENNReal.ofReal 2) (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ENNReal.ofReal (Real.log (45 / 32)) := by
    rw [renyiDiv_ofReal (by norm_num) (by norm_num), hH_prod,
      ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num
  have hgap : ∫⁻ a, renyiDiv (ENNReal.ofReal 2) (κ a) (η a) ∂μ <
      renyiDiv (ENNReal.ofReal 2) (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
    rw [lintegral_fintype, Fintype.sum_bool, hDt, hDf, hμt, hμf, hD_prod,
      ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)),
      ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
        (mul_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)),
      ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
    have hprod_lt := Real.log_lt_log (by norm_num) (by norm_num :
      (25 / 16 : ℝ) * (5 / 4) < (45 / 32 : ℝ) ^ 2)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hprod_lt
    norm_num at hprod_lt ⊢; linarith
  have hμtr : μ.real {true} = 1 / 2 := by simp [measureReal_def, hμt]
  have hμfr : μ.real {false} = 1 / 2 := by simp [measureReal_def, hμf]
  have hνtr : ν.real {true} = 5 / 9 := by simp [measureReal_def, hνt]; norm_num
  have hνfr : ν.real {false} = 4 / 9 := by simp [measureReal_def, hνf]; norm_num
  have hInt_κt : ∫ b, Real.exp (g true b) ∂κt = 25 / 16 := by
    have ht : κt.real {true} = 7 / 8 := by simp [measureReal_def, hκtt]; norm_num
    have hf : κt.real {false} = 1 / 8 := by simp [measureReal_def, hκtf]
    have h1 := bool_integral_exp_pair ht hf (c := 1)
      (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    simpa [g] using h1.trans (by norm_num)
  have hInt_κf : ∫ b, Real.exp (g false b) ∂κf = 5 / 4 := by
    have ht : κf.real {true} = 3 / 4 := by simp [measureReal_def, hκft]; norm_num
    have hf : κf.real {false} = 1 / 4 := by simp [measureReal_def, hκff]
    have h1 := bool_integral_exp_pair ht hf (c := 1)
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [g] using h1.trans (by norm_num)
  have hInt_ηt : ∫ b, Real.exp ((2 / (2 - 1) : ℝ) * g true b) ∂μ = 25 / 16 := by
    have h2 := bool_integral_exp_pair hμtr hμfr (c := 2 / (2 - 1))
      (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    simpa [g] using h2.trans (by norm_num)
  have hInt_ηf : ∫ b, Real.exp ((2 / (2 - 1) : ℝ) * g false b) ∂μ = 5 / 4 := by
    have h2 := bool_integral_exp_pair hμtr hμfr (c := 2 / (2 - 1))
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [g] using h2.trans (by norm_num)
  have hLHS : ∫ a, Real.log (∫ b, Real.exp (g a b) ∂κ a) ∂ν =
      (5 / 9 : ℝ) * Real.log (25 / 16) + (4 / 9 : ℝ) * Real.log (5 / 4) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [κ, ProbabilityTheory.Kernel.boolKernel_true,
      ProbabilityTheory.Kernel.boolKernel_false, smul_eq_mul, hInt_κt, hInt_κf, hνtr, hνfr]
  have hD_ν : ∫ a, (renyiDiv (ENNReal.ofReal 2) (κ a) (η a)).toReal ∂ν =
      (5 / 9 : ℝ) * Real.log (25 / 16) + (4 / 9 : ℝ) * Real.log (5 / 4) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hDt, hDf,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)), smul_eq_mul, smul_eq_mul, hνtr, hνfr]
  have hInt_prod : ∫ p : Bool × Bool, Real.exp ((2 / (2 - 1) : ℝ) * g p.1 p.2) ∂(μ ⊗ₘ η) =
      45 / 32 := by
    rw [Measure.integral_compProd Integrable.of_finite, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]
    simp only [η, ProbabilityTheory.Kernel.const_apply, hInt_ηt, hInt_ηf, smul_eq_mul, hμtr, hμfr]
    norm_num
  have hkl_toReal : (klDiv ν μ).toReal =
      (5 / 9 : ℝ) * Real.log (10 / 9) + (4 / 9 : ℝ) * Real.log (8 / 9) := by
    have hkl_nn : 0 ≤ (5 / 9 : ℝ) * Real.log (10 / 9) + (4 / 9 : ℝ) * Real.log (8 / 9) := by
      have h1 := Real.log_lt_log zero_lt_one
        (by norm_num : (1 : ℝ) < (10 / 9 : ℝ) ^ 5 * (8 / 9) ^ 4)
      rw [Real.log_one, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow] at h1
      norm_num at h1 ⊢; linarith
    rw [hkl_eq, ENNReal.toReal_ofReal hkl_nn]
  refine ⟨μ, ν, κ, η, g, hμ, hν, inferInstance, inferInstance, hκ_ne, hν_ne, hkl_ne_top,
    hkl_pos, hDf_pos, hDt_ne_Df, hDt ▸ ENNReal.ofReal_ne_top,
    ProbabilityTheory.Kernel.measurable_hellingerIntegral κ η 2,
    ProbabilityTheory.Kernel.measurable_maxDiv κ η,
    ProbabilityTheory.Kernel.measurable_renyiDiv κ η (ENNReal.ofReal 2), hgap, ?_⟩
  rw [hLHS, hD_ν, hkl_toReal, hInt_prod]
  have h10 : Real.log (10 / 9 : ℝ) + Real.log (45 / 32 : ℝ) = Real.log (25 / 16 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h8 : Real.log (8 / 9 : ℝ) + Real.log (45 / 32 : ℝ) = Real.log (5 / 4 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Guard-sharpness counterexample for `Real.log 0 = 0`**: when the `ν`-a.e. positivity guard
`∀ᵐ a ∂ν, 0 < ∫ b, f a b ∂κ a` in `integral_log_integral_rpow_le_renyiDiv_add_klDiv` is
violated (for $\mu = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$,
$\kappa = \mathrm{const}\,\mu$, and $f(\mathrm{true}, b) = 0$,
$f(\mathrm{false}, b) = \frac{1}{10}$),
Mathlib's `Real.log 0 = 0` convention makes the left-hand side strictly exceed the right-hand side
at every order $\alpha > 1$. -/
theorem exists_bool_condRenyiVar_rpow_log_zero_gap :
    ∃ (μ : Measure Bool) (κ : ProbabilityTheory.Kernel Bool Bool) (f : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ ProbabilityTheory.IsMarkovKernel κ ∧ (∀ a b, 0 ≤ f a b) ∧
      ∀ {αr : ℝ}, 1 < αr →
        ((αr - 1) / αr) *
          (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (κ a)).toReal ∂μ +
            (klDiv μ μ).toReal +
            Real.log (∫ p : Bool × Bool, f p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ κ))) <
          ∫ a, Real.log (∫ b, f a b ∂κ a) ∂μ := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hμ := isProbMeasure_bool_of_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let κ : ProbabilityTheory.Kernel Bool Bool := ProbabilityTheory.Kernel.const Bool μ
  let f : Bool → Bool → ℝ := fun a _ ↦ if a then 0 else 1 / 10
  have hμf : μ {false} = ENNReal.ofReal (1 / 2) := by
    simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hμfr : μ.real {false} = 1 / 2 := by simp [measureReal_def, hμf]
  refine ⟨μ, κ, f, hμ, inferInstance, fun a _ ↦ by cases a <;> norm_num [f], fun {αr} hα ↦ ?_⟩
  have hα0 : 0 < αr := zero_lt_one.trans hα
  have hsub : 0 < αr - 1 := sub_pos.2 hα
  have hq : 0 < αr / (αr - 1) := div_pos hα0 hsub
  have hc : 0 < (αr - 1) / αr := div_pos hsub hα0
  have hLHS : ∫ a, Real.log (∫ b, f a b ∂κ a) ∂μ = (1 / 2 : ℝ) * Real.log (1 / 10) := by
    have hft : ∫ b, f true b ∂μ = 0 := by simp [f]
    have hff : ∫ b, f false b ∂μ = 1 / 10 := by
      simp only [f, Bool.false_eq_true, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [κ, ProbabilityTheory.Kernel.const_apply, hft, hff, Real.log_zero, smul_eq_mul,
      mul_zero, zero_add, hμfr]
  have hInt_prod : ∫ p : Bool × Bool, f p.1 p.2 ^ (αr / (αr - 1)) ∂(μ ⊗ₘ κ) =
      (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (αr / (αr - 1)) := by
    rw [Measure.integral_compProd Integrable.of_finite, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]
    have hpt : ∫ b, f true b ^ (αr / (αr - 1)) ∂μ = 0 := by simp [f, Real.zero_rpow hq.ne']
    have hpf : ∫ b, f false b ^ (αr / (αr - 1)) ∂μ = (1 / 10 : ℝ) ^ (αr / (αr - 1)) := by
      simp only [f, Bool.false_eq_true, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    simp only [κ, ProbabilityTheory.Kernel.const_apply, hpt, hpf, smul_eq_mul, mul_zero, zero_add,
      hμfr]
  rw [hLHS, show (∫ a, (renyiDiv (ENNReal.ofReal αr) (κ a) (κ a)).toReal ∂μ) = 0 by
      simp [renyiDiv_self],
    klDiv_self, ENNReal.toReal_zero, zero_add, zero_add, hInt_prod,
    Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 10), mul_add, ← mul_assoc,
    show ((αr - 1) / αr) * (αr / (αr - 1)) = 1 by field_simp [hα0.ne', hsub.ne'], one_mul]
  have hlog10 : Real.log (1 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hc_neg : ((αr - 1) / αr) * Real.log (1 / 2 : ℝ) < 0 :=
    mul_neg_of_pos_of_neg hc (Real.log_neg (by norm_num) (by norm_num))
  linarith

end KernelWitnesses

end InformationTheory
