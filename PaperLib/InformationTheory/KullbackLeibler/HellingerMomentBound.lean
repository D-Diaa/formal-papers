module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Hellinger and Kullback–Leibler Moment Bounds for Measurable Observables

This module establishes sharp non-asymptotic bounds on the difference of expectations
`∫ x, f x ∂μ - ∫ x, f x ∂ν` between two probability measures `μ` and `ν` on a general measurable
space `α` in terms of the squared Hellinger distance `InformationTheory.hellingerSq μ ν`, the
Kullback–Leibler divergence `InformationTheory.klDiv μ ν`, and either the `L²(μ) ∩ L²(ν)` second
moments of `f` (Stuart's Hellinger–moment inequality and its KL corollaries) or the essential
supremum norm `eLpNorm f ∞ ξ` with respect to a common dominating measure `ξ` (the
Csiszár–Kullback–Pinsker observable bound). It also provides `L^p` and `L²` integrability criteria
from exponential integrability, together with an explicit non-degenerate witness on `Bool`.

## Main declarations

* `InformationTheory.norm_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq`: Stuart's sharp
  Banach-space bound `‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ +
  ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν)` for probability measures `μ, ν` and
  `f ∈ L²(μ) ∩ L²(ν)`.
* `InformationTheory.abs_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq`: scalar `ℝ`-valued
  specialization of Stuart's Hellinger–moment inequality.
* `InformationTheory.norm_integral_sub_le_sqrt_mul_klDiv` and
  `InformationTheory.abs_integral_sub_le_sqrt_mul_klDiv`: sharp KL divergence second-moment
  observable bounds with `√(2 * (klDiv μ ν).toReal)` when `klDiv μ ν ≠ ∞`.
* `InformationTheory.sq_integral_sub_le_two_mul_klDiv` and
  `InformationTheory.half_sq_integral_sub_le_klDiv`: squared forms of the KL second-moment
  observable bound.
* `InformationTheory.abs_integral_sub_le_eLpNorm_top_mul_klDiv`: Csiszár–Kullback–Pinsker
  essential-supremum observable bound `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
  (eLpNorm f ∞ ξ).toReal * √(2 * (klDiv μ ν).toReal)` when `μ ≪ ξ`, `ν ≪ ξ`, `f ∈ L^∞(ξ)`, and
  `klDiv μ ν ≠ ∞`.
* `InformationTheory.memLp_nat_of_exp_abs_integrable`,
  `InformationTheory.memLp_two_of_expIntegrable`,
  `InformationTheory.memLp_nat_of_exp_integrable_two_sided`, and
  `InformationTheory.memLp_two_of_expIntegrable_two_sided`: `L^p` (`p : ℕ`) and `L²` membership from
  one-sided absolute or two-sided exponential integrability.
* `InformationTheory.exists_probabilityMeasure_hellingerMoment_witness`: non-degenerate witness on
  `Bool` with `0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν|` and `klDiv μ ν ≠ ∞`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section HellingerMoment

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

private lemma sub_eq_sqrt_sub_mul_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a - b = (√a - √b) * (√a + √b) := by
  conv_lhs => rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb]
  ring

private lemma memLp_two_sqrt_rnDeriv {ρ : Measure α} [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √((μ.rnDeriv ρ x).toReal)) 2 ρ := by
  refine (memLp_two_iff_integrable_sq
    (μ.measurable_rnDeriv ρ).ennreal_toReal.sqrt.aestronglyMeasurable).mpr ?_
  have heq : (fun x ↦ √((μ.rnDeriv ρ x).toReal) ^ 2) = fun x ↦ (μ.rnDeriv ρ x).toReal := by
    ext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [heq]
  exact Measure.integrable_toReal_rnDeriv

private lemma memLp_two_rnDeriv_mul_norm {E : Type*} [NormedAddCommGroup E]
    {ρ : Measure α} (hμρ : μ ≪ ρ) [IsFiniteMeasure μ] [SigmaFinite ρ]
    {f : α → E} (hf_meas : AEStronglyMeasurable f ρ) (hf_mem : MemLp f 2 μ) :
    MemLp (fun x ↦ √((μ.rnDeriv ρ x).toReal) * ‖f x‖) 2 ρ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ √((μ.rnDeriv ρ x).toReal) * ‖f x‖) ρ :=
    (μ.measurable_rnDeriv ρ).ennreal_toReal.sqrt.aestronglyMeasurable.mul hf_meas.norm
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  have heq : (fun x ↦ (√((μ.rnDeriv ρ x).toReal) * ‖f x‖) ^ 2) =
      fun x ↦ (μ.rnDeriv ρ x).toReal * ‖f x‖ ^ 2 := by
    ext x
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [heq, integrable_toReal_rnDeriv_mul_iff hμρ]
  exact (memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem

private lemma integrable_rnDeriv_mul_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : Measure α} (hμρ : μ ≪ ρ) [IsFiniteMeasure μ] [SigmaFinite ρ]
    {f : α → E} (hf_mem : MemLp f 2 μ) :
    Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal • f x) ρ := by
  rw [integrable_rnDeriv_smul_iff hμρ]
  exact hf_mem.integrable one_le_two

private lemma integral_sq_sqrt_rnDeriv_mul_norm {E : Type*} [NormedAddCommGroup E]
    {ρ : Measure α} (hμρ : μ ≪ ρ) [IsFiniteMeasure μ] [SigmaFinite ρ]
    {f : α → E} :
    ∫ x, (√((μ.rnDeriv ρ x).toReal) * ‖f x‖) ^ 2 ∂ρ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have heq : (fun x ↦ (√((μ.rnDeriv ρ x).toReal) * ‖f x‖) ^ 2) =
      fun x ↦ (μ.rnDeriv ρ x).toReal * ‖f x‖ ^ 2 := by
    ext x
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [heq, integral_toReal_rnDeriv_mul hμρ]

private lemma norm_integral_sub_le_of_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Measure α} (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite ρ]
    {f : α → E} (hf_meas : AEStronglyMeasurable f ρ)
    (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν) := by
  set p := fun x ↦ √((μ.rnDeriv ρ x).toReal)
  set q := fun x ↦ √((ν.rnDeriv ρ x).toReal)
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal • f x) ρ :=
    integrable_rnDeriv_mul_of_memLp_two hμρ hfμ
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal • f x) ρ :=
    integrable_rnDeriv_mul_of_memLp_two hνρ hfν
  have hsub_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) • f x ∂ρ := by
    rw [← integral_rnDeriv_smul hμρ, ← integral_rnDeriv_smul hνρ, ← integral_sub hμ_int hν_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [sub_smul]
  have hnorm_le : ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      ∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ := by
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_eq_abs,
      sub_eq_sqrt_sub_mul_sqrt_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    ring
  have hp_mem : MemLp p 2 ρ := memLp_two_sqrt_rnDeriv
  have hq_mem : MemLp q 2 ρ := memLp_two_sqrt_rnDeriv
  have hpq_sub : MemLp (fun x ↦ |p x - q x|) 2 ρ := (hp_mem.sub hq_mem).abs
  have hp_norm : MemLp (fun x ↦ p x * ‖f x‖) 2 ρ := memLp_two_rnDeriv_mul_norm hμρ hf_meas hfμ
  have hq_norm : MemLp (fun x ↦ q x * ‖f x‖) 2 ρ := memLp_two_rnDeriv_mul_norm hνρ hf_meas hfν
  have hsum_mem : MemLp (fun x ↦ (p x + q x) * ‖f x‖) 2 ρ := by
    have heq : (fun x ↦ (p x + q x) * ‖f x‖) = fun x ↦ p x * ‖f x‖ + q x * ‖f x‖ := by
      ext x; ring
    rw [heq]
    exact hp_norm.add hq_norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hpq_sub hsum_mem
  have hH_eq : ∫ x, |p x - q x| ^ 2 ∂ρ = hellingerSq μ ν := by
    simp_rw [sq_abs]
    exact (hellingerSq_eq_integral_of_ac hμρ hνρ).symm
  have hS_le : ∫ x, ((p x + q x) * ‖f x‖) ^ 2 ∂ρ ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) := by
    have hpt : ∀ x, ((p x + q x) * ‖f x‖) ^ 2 ≤
        2 * ((p x * ‖f x‖) ^ 2 + (q x * ‖f x‖) ^ 2) := by
      intro x
      set u := p x * ‖f x‖
      set v := q x * ‖f x‖
      have huv : (p x + q x) * ‖f x‖ = u + v := by ring
      rw [huv]
      nlinarith [sq_nonneg (u - v)]
    have hL : Integrable (fun x ↦ ((p x + q x) * ‖f x‖) ^ 2) ρ := hsum_mem.integrable_sq
    have hp2 : Integrable (fun x ↦ (p x * ‖f x‖) ^ 2) ρ := hp_norm.integrable_sq
    have hq2 : Integrable (fun x ↦ (q x * ‖f x‖) ^ 2) ρ := hq_norm.integrable_sq
    calc ∫ x, ((p x + q x) * ‖f x‖) ^ 2 ∂ρ
        ≤ ∫ x, 2 * ((p x * ‖f x‖) ^ 2 + (q x * ‖f x‖) ^ 2) ∂ρ :=
          integral_mono hL ((hp2.add hq2).const_mul 2) hpt
      _ = 2 * ((∫ x, (p x * ‖f x‖) ^ 2 ∂ρ) + (∫ x, (q x * ‖f x‖) ^ 2 ∂ρ)) := by
          rw [integral_const_mul, integral_add hp2 hq2]
      _ = 2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) := by
          rw [integral_sq_sqrt_rnDeriv_mul_norm hμρ, integral_sq_sqrt_rnDeriv_mul_norm hνρ]
  have hsq : (∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ) ^ 2 ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * hellingerSq μ ν := by
    rw [hH_eq] at hcs
    calc (∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ) ^ 2
        ≤ hellingerSq μ ν * ∫ x, ((p x + q x) * ‖f x‖) ^ 2 ∂ρ := hcs
      _ ≤ hellingerSq μ ν * (2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν)) :=
          mul_le_mul_of_nonneg_left hS_le (hellingerSq_nonneg μ ν)
      _ = 2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * hellingerSq μ ν := by ring
  have hsqrt : ∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ ≤
      √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν) := by
    have hM_nn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν :=
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ
        ≤ √((∫ x, |p x - q x| * ((p x + q x) * ‖f x‖) ∂ρ) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ √(2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * hellingerSq μ ν) :=
          Real.sqrt_le_sqrt hsq
      _ = √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν) := by
          rw [Real.sqrt_mul (mul_nonneg (by norm_num) hM_nn), Real.sqrt_mul (by norm_num)]
  exact hnorm_le.trans hsqrt

/-- **Stuart's sharp Hellinger–moment inequality (Banach-space form)**: for any two probability
measures `μ, ν` on a measurable space `α` and any `f ∈ L²(μ) ∩ L²(ν)` taking values in a real
normed space `E`,
`‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) *
√(hellingerSq μ ν)`. -/
theorem norm_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → E} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν) := by
  rcases hfμ.aestronglyMeasurable with ⟨g₁, hg₁, hfg₁⟩
  rcases hfν.aestronglyMeasurable with ⟨g₂, hg₂, hfg₂⟩
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  classical
  let A : Set α := {x | μ.rnDeriv ρ x ≠ 0}
  have hA : MeasurableSet A := (μ.measurable_rnDeriv ρ (measurableSet_singleton 0)).compl
  let g : α → E := fun x ↦ if x ∈ A then g₁ x else g₂ x
  have hg_str : StronglyMeasurable g := hg₁.ite hA hg₂
  have hμAc : μ Aᶜ = 0 := by
    rw [← Measure.setLIntegral_rnDeriv' hμρ hA.compl]
    have hzero : ∫⁻ x in Aᶜ, μ.rnDeriv ρ x ∂ρ = ∫⁻ _ in Aᶜ, (0 : ℝ≥0∞) ∂ρ := by
      refine setLIntegral_congr_fun hA.compl fun x hx ↦ ?_
      simpa [A] using hx
    simp [hzero]
  have hfgμ : f =ᵐ[μ] g := by
    have hA_ae : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hμAc
    filter_upwards [hA_ae, hfg₁] with x hxA hfx
    simp [g, hxA, hfx]
  have hfgν : f =ᵐ[ν] g := by
    obtain ⟨N, hBN, hN, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg₁)
    have hAN : MeasurableSet (A ∩ N) := hA.inter hN
    have hlint : ∫⁻ x in A ∩ N, μ.rnDeriv ρ x ∂ρ = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hμρ hAN]
      exact le_antisymm ((measure_mono inter_subset_right).trans hμN.le) zero_le
    have hae_zero : μ.rnDeriv ρ =ᵐ[ρ.restrict (A ∩ N)] 0 :=
      (lintegral_eq_zero_iff (μ.measurable_rnDeriv ρ)).mp hlint
    have hρAN : ρ (A ∩ N) = 0 := by
      have h0 : (ρ.restrict (A ∩ N)) A = 0 := by simpa [A] using ae_iff.mp hae_zero
      rwa [Measure.restrict_apply hA, ← inter_assoc, inter_self] at h0
    have hνAN : ν (A ∩ N) = 0 :=
      le_antisymm ((Measure.le_add_left le_rfl (A ∩ N)).trans hρAN.le) zero_le
    have hnot_ae : ∀ᵐ x ∂ν, x ∉ A ∩ N := ae_iff.mpr (by simpa using hνAN)
    filter_upwards [hnot_ae, hfg₂] with x hxAN hfx
    by_cases hxA : x ∈ A
    · have hxN : x ∉ N := fun hxN ↦ hxAN ⟨hxA, hxN⟩
      have hfg₁_x : f x = g₁ x := by_contra fun hne ↦ hxN (hBN hne)
      simp [g, hxA, hfg₁_x]
    · simp [g, hxA, hfx]
  have hgμ : MemLp g 2 μ := hfμ.ae_eq hfgμ
  have hgν : MemLp g 2 ν := hfν.ae_eq hfgν
  have hintμ : ∫ x, f x ∂μ = ∫ x, g x ∂μ := integral_congr_ae hfgμ
  have hintν : ∫ x, f x ∂ν = ∫ x, g x ∂ν := integral_congr_ae hfgν
  have hsqμ : ∫ x, ‖f x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ :=
    integral_congr_ae (hfgμ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsqν : ∫ x, ‖f x‖ ^ 2 ∂ν = ∫ x, ‖g x‖ ^ 2 ∂ν :=
    integral_congr_ae (hfgν.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hintμ, hintν, hsqμ, hsqν]
  exact norm_integral_sub_le_of_ac hμρ hνρ hg_str.aestronglyMeasurable hgμ hgν

/-- **Stuart's sharp Hellinger–moment inequality (scalar form)**: for probability measures `μ, ν`
and `f ∈ L²(μ) ∩ L²(ν)` taking values in `ℝ`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √2 * √(∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * √(hellingerSq μ ν)`. -/
theorem abs_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      √2 * √(∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * √(hellingerSq μ ν) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    norm_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq hfμ hfν

/-- **Sharp Kullback–Leibler second-moment observable bound (Banach-space form)**: for
probability measures `μ, ν` with `klDiv μ ν ≠ ∞` and `f ∈ L²(μ) ∩ L²(ν)` taking values in a real
normed space `E`,
`‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) *
√(2 * (klDiv μ ν).toReal)`. -/
theorem norm_integral_sub_le_sqrt_mul_klDiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞)
    {f : α → E} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(2 * (klDiv μ ν).toReal) := by
  have hH_le : hellingerSq μ ν ≤ (klDiv μ ν).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_hellingerSq_le_klDiv μ ν)
  have hsqrt_le : √(hellingerSq μ ν) ≤ √((klDiv μ ν).toReal) := Real.sqrt_le_sqrt hH_le
  have hM_nn : 0 ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) := Real.sqrt_nonneg _
  calc ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖
      ≤ √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(hellingerSq μ ν) :=
        norm_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq hfμ hfν
    _ ≤ √2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √((klDiv μ ν).toReal) := by
        gcongr
    _ = √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * √(2 * (klDiv μ ν).toReal) := by
        rw [Real.sqrt_mul (by norm_num)]; ring

/-- **Sharp Kullback–Leibler second-moment observable bound (scalar form)**: for probability
measures `μ, ν` with `klDiv μ ν ≠ ∞` and `f ∈ L²(μ) ∩ L²(ν)` taking values in `ℝ`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) *
√(2 * (klDiv μ ν).toReal)`. -/
theorem abs_integral_sub_le_sqrt_mul_klDiv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞)
    {f : α → ℝ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      √(∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * √(2 * (klDiv μ ν).toReal) := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_integral_sub_le_sqrt_mul_klDiv hfin hfμ hfν

/-- **Squared Kullback–Leibler second-moment observable bound**: for probability measures `μ, ν`
with `klDiv μ ν ≠ ∞` and `f ∈ L²(μ) ∩ L²(ν)`,
`(∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 ≤ 2 * (∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) *
(klDiv μ ν).toReal`. -/
theorem sq_integral_sub_le_two_mul_klDiv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞)
    {f : α → ℝ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 ≤
      2 * (∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * (klDiv μ ν).toReal := by
  have h := abs_integral_sub_le_sqrt_mul_klDiv hfin hfμ hfν
  have hsq : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ^ 2 ≤
      (√(∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * √(2 * (klDiv μ ν).toReal)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  have hM_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hK_nn : 0 ≤ 2 * (klDiv μ ν).toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  rw [sq_abs, mul_pow, Real.sq_sqrt hM_nn, Real.sq_sqrt hK_nn] at hsq
  linarith

/-- **Half-squared Kullback–Leibler second-moment observable bound**: for probability measures
`μ, ν` with `klDiv μ ν ≠ ∞` and `f ∈ L²(μ) ∩ L²(ν)`,
`(∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 / 2 ≤ (∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) *
(klDiv μ ν).toReal`. -/
theorem half_sq_integral_sub_le_klDiv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞)
    {f : α → ℝ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 / 2 ≤
      (∫ x, f x ^ 2 ∂μ + ∫ x, f x ^ 2 ∂ν) * (klDiv μ ν).toReal := by
  linarith [sq_integral_sub_le_two_mul_klDiv hfin hfμ hfν]

end HellingerMoment

section CKPBound

variable {α : Type*} [MeasurableSpace α] {μ ν ξ : Measure α}

private lemma tvDist_eq_integral_abs_sub_rnDeriv_of_ac' {ρ : Measure α} [SigmaFinite ρ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    tvDist μ ν = ∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ := by
  set s := {x | μ.rnDeriv ρ x ≤ ν.rnDeriv ρ x}
  have hs : MeasurableSet s := measurableSet_le (μ.measurable_rnDeriv ρ) (ν.measurable_rnDeriv ρ)
  have h_hahn : IsHahnDecomposition μ ν s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs)]
      exact setLIntegral_mono (ν.measurable_rnDeriv ρ) fun x hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs.compl)]
      exact setLIntegral_mono (μ.measurable_rnDeriv ρ) fun x hx ↦ le_of_not_ge hx.2
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv hν s,
    ← Measure.setIntegral_toReal_rnDeriv hμ s, ← Measure.setIntegral_toReal_rnDeriv hμ sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv hν sᶜ,
    ← integral_sub hν_int.integrableOn hμ_int.integrableOn,
    ← integral_sub hμ_int.integrableOn hν_int.integrableOn]
  have hs_eq : ∫ x in s, ((ν.rnDeriv ρ x).toReal - (μ.rnDeriv ρ x).toReal) ∂ρ =
      ∫ x in s, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ν.rnDeriv_ne_top ρ)] with x hxs hνtop
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hνtop hxs))]
  have hsc_eq : ∫ x in sᶜ, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ∂ρ =
      ∫ x in sᶜ, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl,
      ae_restrict_of_ae (μ.rnDeriv_ne_top ρ)] with x hxsc hμtop
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hμtop (le_of_not_ge hxsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (hμ_int.sub hν_int).abs

/-- **Csiszár–Kullback–Pinsker essential-supremum observable bound**: for probability measures
`μ, ν` both absolutely continuous with respect to a measure `ξ`, any `f ∈ L^∞(ξ)`, and
`klDiv μ ν ≠ ∞`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (eLpNorm f ∞ ξ).toReal * √(2 * (klDiv μ ν).toReal)`. -/
theorem abs_integral_sub_le_eLpNorm_top_mul_klDiv
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) (hfin : klDiv μ ν ≠ ∞)
    {f : α → ℝ} (hf : MemLp f ∞ ξ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (eLpNorm f ∞ ξ).toReal * √(2 * (klDiv μ ν).toReal) := by
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hρξ : ρ ≪ ξ := hμξ.add_left hνξ
  have hae_ξ : ∀ᵐ x ∂ξ, |f x| ≤ (eLpNorm f ∞ ξ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ξ)] with x hx
    have hx' : ENNReal.ofReal |f x| ≤ eLpNorm f ∞ ξ := by
      simpa [Real.eNorm_eq_ofReal_abs] using hx.trans eLpNormEssSup_le_eLpNorm_top
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx'
  have hae_μ : ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ ξ).toReal := hμξ hae_ξ
  have hae_ν : ∀ᵐ x ∂ν, |f x| ≤ (eLpNorm f ∞ ξ).toReal := hνξ hae_ξ
  have hae_ρ : ∀ᵐ x ∂ρ, |f x| ≤ (eLpNorm f ∞ ξ).toReal := hρξ hae_ξ
  have hf_meas : AEStronglyMeasurable f ξ := hf.aestronglyMeasurable
  have hint_μ : Integrable f μ :=
    (memLp_top_of_bound (hf_meas.mono_ac hμξ) (eLpNorm f ∞ ξ).toReal hae_μ).integrable le_top
  have hint_ν : Integrable f ν :=
    (memLp_top_of_bound (hf_meas.mono_ac hνξ) (eLpNorm f ∞ ξ).toReal hae_ν).integrable le_top
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal * f x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hμρ).mpr hint_μ
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal * f x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hνρ).mpr hint_ν
  have hsub_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) * f x ∂ρ := by
    rw [← integral_toReal_rnDeriv_mul hμρ, ← integral_toReal_rnDeriv_mul hνρ,
      ← integral_sub hμ_int hν_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have htv_int : Integrable (fun x ↦ |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal|) ρ :=
    ((Measure.integrable_toReal_rnDeriv (μ := μ)).sub
      (Measure.integrable_toReal_rnDeriv (μ := ν))).abs
  have h_le_tv : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (eLpNorm f ∞ ξ).toReal * tvDist μ ν := by
    rw [hsub_eq]
    calc |∫ x, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) * f x ∂ρ|
        ≤ ∫ x, |((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) * f x| ∂ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| * (eLpNorm f ∞ ξ).toReal ∂ρ := by
          refine integral_mono_ae (hμ_int.sub hν_int |>.abs.congr (.of_forall fun x ↦ ?_))
            (htv_int.mul_const _) ?_
          · simp [sub_mul]
          · filter_upwards [hae_ρ] with x hx
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = (eLpNorm f ∞ ξ).toReal * tvDist μ ν := by
          rw [integral_mul_const, ← tvDist_eq_integral_abs_sub_rnDeriv_of_ac' hμρ hνρ, mul_comm]
  have hpinsker : tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal) := by
    have h1 : ENNReal.ofReal (tvDist μ ν ^ 2) ≤ ENNReal.ofReal (2 * (klDiv μ ν).toReal) := by
      calc ENNReal.ofReal (tvDist μ ν ^ 2)
          = etvDist μ ν ^ 2 := by rw [← ofReal_tvDist μ ν, ← ENNReal.ofReal_pow tvDist_nonneg]
        _ ≤ 2 * klDiv μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv
        _ = ENNReal.ofReal (2 * (klDiv μ ν).toReal) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin]
    have hsq : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp h1
    exact Real.le_sqrt_of_sq_le hsq
  exact h_le_tv.trans (mul_le_mul_of_nonneg_left hpinsker ENNReal.toReal_nonneg)

end CKPBound

section ExpIntegrable

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Any measurable function `f : α → ℝ` whose scaled absolute exponential `exp (λ₀ * |f x|)` is
integrable for some `λ₀ > 0` belongs to `L^p(μ)` for every `p : ℕ`. -/
theorem memLp_nat_of_exp_abs_integrable
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun x ↦ Real.exp (lam * |f x|)) μ) (p : ℕ) :
    MemLp f p μ := by
  by_cases hp0 : p = 0
  · subst hp0
    simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hf
  · have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
    rw [← memLp_norm_rpow_iff hf hp_ne hp_top, ENNReal.div_self hp_ne hp_top,
      memLp_one_iff_integrable]
    have hpow_int : Integrable (fun x ↦ ‖f x‖ ^ (p : ℝ)) μ := by
      refine (hexp.const_mul ((p.factorial : ℝ) / lam ^ p)).mono'
        ((hf.norm.aemeasurable.pow_const (p : ℝ)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ ‖f x‖ ^ (p : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_of_nonneg hnn, Real.rpow_natCast, Real.norm_eq_abs]
      have hexp_bound :=
        Real.pow_div_factorial_le_exp (x := lam * |f x|) (mul_nonneg hlam.le (abs_nonneg (f x))) p
      have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hlamp_pos : 0 < lam ^ p := pow_pos hlam p
      rw [mul_pow, div_le_iff₀ hfac_pos] at hexp_bound
      calc |f x| ^ p
          = (lam ^ p * |f x| ^ p) / lam ^ p := by field_simp
        _ ≤ (Real.exp (lam * |f x|) * (p.factorial : ℝ)) / lam ^ p :=
            div_le_div_of_nonneg_right hexp_bound hlamp_pos.le
        _ = (p.factorial : ℝ) / lam ^ p * Real.exp (lam * |f x|) := by ring
    simpa only [ENNReal.toReal_natCast] using hpow_int

/-- Any measurable function `f : α → ℝ` whose scaled absolute exponential `exp (lam * |f x|)` is
integrable for some `lam > 0` belongs to `L²(μ)`. -/
theorem memLp_two_of_expIntegrable
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun x ↦ Real.exp (lam * |f x|)) μ) :
    MemLp f 2 μ :=
  memLp_nat_of_exp_abs_integrable hf hlam hexp 2

/-- Any measurable function `f : α → ℝ` with two-sided exponential integrability
`exp (lam * f x), exp (-lam * f x) ∈ L¹(μ)` for some `lam > 0` belongs to `L^p(μ)` for every
`p : ℕ`. -/
theorem memLp_nat_of_exp_integrable_two_sided
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hexp_pos : Integrable (fun x ↦ Real.exp (lam * f x)) μ)
    (hexp_neg : Integrable (fun x ↦ Real.exp (-lam * f x)) μ) (p : ℕ) :
    MemLp f p μ := by
  have hexp_abs : Integrable (fun x ↦ Real.exp (lam * |f x|)) μ := by
    refine (hexp_pos.add hexp_neg).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp_aestronglyMeasurable
        hf)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 (f x) with hfx | hfx
    · rw [abs_of_nonneg hfx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hfx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact memLp_nat_of_exp_abs_integrable hf hlam hexp_abs p

/-- Any measurable function `f : α → ℝ` with two-sided exponential integrability
`exp (lam * f x), exp (-lam * f x) ∈ L¹(μ)` for some `lam > 0` belongs to `L²(μ)`. -/
theorem memLp_two_of_expIntegrable_two_sided
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hexp_pos : Integrable (fun x ↦ Real.exp (lam * f x)) μ)
    (hexp_neg : Integrable (fun x ↦ Real.exp (-lam * f x)) μ) :
    MemLp f 2 μ :=
  memLp_nat_of_exp_integrable_two_sided hf hlam hexp_pos hexp_neg 2

end ExpIntegrable

section Witness

/-- Non-degenerate witness on `Bool` for the Hellinger and KL moment bounds: there exist
probability measures `μ, ν` on `Bool` and an observable `f ∈ L²(μ) ∩ L²(ν)` such that
`0 < hellingerSq μ ν`, `0 < klDiv μ ν`, `klDiv μ ν ≠ ∞`, and `0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν|`. -/
theorem exists_probabilityMeasure_hellingerMoment_witness :
    ∃ (μ ν : Measure Bool) (f : Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      MemLp f 2 μ ∧ MemLp f 2 ν ∧
      0 < hellingerSq μ ν ∧ 0 < klDiv μ ν ∧ klDiv μ ν ≠ ∞ ∧
      0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false 0
  let ν : Measure Bool := ProbabilityTheory.bernoulliMeasure true false q
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨μ, ν, f, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq
      Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite
  · exact (memLp_two_iff_integrable_sq
      Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite
  · have hne : μ ≠ ν := fun heq ↦ by
      have hkl0 : binaryKL 0 q = 0 := by simp [binaryKL_def, μ, ν, heq]
      have hval := congrArg Subtype.val (binaryKL_eq_zero_iff.mp hkl0)
      norm_num [q] at hval
    exact lt_of_le_of_ne (hellingerSq_nonneg μ ν)
      (fun h0 ↦ hne (hellingerSq_eq_zero_iff.mp h0.symm))
  · rw [← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
    intro h0
    have hval := congrArg Subtype.val h0
    norm_num [q] at hval
  · exact binaryKL_def 0 q ▸
      binaryKL_ne_top_of_pos_of_lt_one 0 (q := q) (by norm_num [q]) (by norm_num [q])
  · have hμ_int : ∫ x, f x ∂μ = 0 := by
      rw [show μ = Measure.dirac false from ProbabilityTheory.bernoulliMeasure_zero true false,
        integral_dirac]
      simp [f]
    have hν_int : ∫ x, f x ∂ν = 2⁻¹ := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Fintype.sum_bool, smul_eq_mul, f, ite_true, Bool.false_eq_true, ite_false,
        mul_one, mul_zero, add_zero]
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem q
        (measurableSet_singleton true) rfl (by simp)]
    rw [hμ_int, hν_int]
    norm_num

end Witness

end InformationTheory
