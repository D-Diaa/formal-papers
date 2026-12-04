module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.MomentEfronStein
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Hom.Basic
public import TauCeti.Probability.Concentration.EfronStein
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Variance

/-!
# Efron--Stein--Steele Variance Inequality Suite

This module develops the classical Efron--Stein--Steele suite of variance inequalities on finite
product probability spaces, connecting independent-copy and one-sided variance identities, Steele's
leave-one-out variance bound, coordinate-infimum replacement, bounded differences, and canonical
applications to empirical process suprema, longest common subsequences, bin packing, and kernel
density `L¹` estimation error.

## Main declarations

* `variance_eq_half_integral_sq_sub`, `variance_eq_integral_posPart_sq_sub`,
  `variance_eq_integral_negPart_sq_sub`: independent-copy and one-sided variance identities.
* `efronStein_variance_le`, `efronStein_resampled_eq`, `efronStein_resampled_variance_le`:
  real-valued Efron--Stein variance inequality and resampled-coordinate identity.
* `efronSteinVMinus` (with `_def`, `_apply`, `_nonneg`, `_eq_vPlus_neg`, `measurable_`),
  `efronStein_posPart_eq`, `efronStein_negPart_eq`, `efronStein_posPart_variance_le`,
  `efronStein_negPart_variance_le`: one-sided conditional variance sums and bounds.
* `variance_le_integral_sq_sub_const`, `steele_leaveOneOut_variance_le`, `coordInf` (with `_def`,
  `_apply`, `_update`, `_le`, `measurable_coordInf_of_countable`), `efronStein_inf_replacement_le`,
  `boundedDiff_variance_le_quarter_sum_sq`: Steele's leave-one-out, infimum replacement, and
  bounded-differences variance bounds.
* `lipschitz_sup_empirical_variance_le`, `rademacher_sup_variance_le`,
  `nonneg_sup_empirical_variance_le`: empirical and Rademacher process supremum variance bounds.
* `HasCommonSubseq`, `lcsLen` (with `_def`, `_le_min`, `_hasBoundedDifferences_left`,
  `measurable_lcsLen`, `_variance_le`), `CanPackBins`, `binPackingNum` (with `_def`, `_le_card`,
  `_hasBoundedDifferences`, `measurable_binPackingNum`, `_variance_le`), `kdeL1Error` (with
  `_def`, `_apply`, `_hasBoundedDifferences`, `measurable_kdeL1Error`, `_variance_le`):
  combinatorial and statistical variance bounds.
* `exists_efronStein_steele_witness`: concrete non-vacuity and strict-positivity witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory.ProductEntropyMethod

/-! ### 0. Private Helpers -/

private lemma integrable_posPart_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 ν) :
    Integrable (fun ω ↦ (max (g ω) 0) ^ 2) ν := by
  refine hg.integrable_sq.mono'
    ((hg.aestronglyMeasurable.aemeasurable.max measurable_const.aemeasurable).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (g ω) 0 with h | h
  · rw [max_eq_right h]; simp [sq_nonneg]
  · rw [max_eq_left h]

private lemma integrable_sq_sub_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i) (Measure.pi μ) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi μ i
  exact ((hL.comp_fst (μ i)).sub (hL.comp_measurePreserving hmp)).integrable_sq.integral_prod_left

private lemma integrable_posPart_sq_sub_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂μ i)
      (Measure.pi μ) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi μ i
  exact (integrable_posPart_sq
    ((hL.comp_fst (μ i)).sub (hL.comp_measurePreserving hmp))).integral_prod_left

private lemma measurable_finset_sup' {Ω τ : Type*} [MeasurableSpace Ω] {S : Finset τ}
    (hS : S.Nonempty) {F : τ → Ω → ℝ} (hF : ∀ s ∈ S, Measurable (F s)) :
    Measurable (fun ω ↦ S.sup' hS (fun s ↦ F s ω)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a T ha hT ih =>
    have hcons : (fun ω ↦ (Finset.cons a T ha).sup' (Finset.cons_nonempty ha)
        (fun s ↦ F s ω)) = fun ω ↦ max (F a ω) (T.sup' hT (fun s ↦ F s ω)) := by
      ext ω; exact Finset.sup'_cons hT _
    rw [hcons]
    exact (hF a (Finset.mem_cons_self a T)).max
      (ih (fun s hs ↦ hF s (Finset.mem_cons_of_mem hs)))

private lemma memLp_finset_sup' {Ω τ : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {S : Finset τ} (hS : S.Nonempty) {F : τ → Ω → ℝ}
    (hFm : ∀ s ∈ S, Measurable (F s)) (hFlp : ∀ s ∈ S, MemLp (F s) 2 ν) :
    MemLp (fun ω ↦ S.sup' hS (fun s ↦ F s ω)) 2 ν := by
  have hsum : MemLp (fun ω ↦ ∑ s ∈ S, |F s ω|) 2 ν :=
    memLp_finsetSum S fun s hs ↦ by simpa [Real.norm_eq_abs] using (hFlp s hs).norm
  refine hsum.mono' (measurable_finset_sup' hS hFm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨s₀, hs₀, hEq⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ F s ω)
  rw [Real.norm_eq_abs, hEq]
  exact Finset.single_le_sum (fun s _ ↦ abs_nonneg (F s ω)) hs₀

private lemma integrable_finset_sup'_nonneg {Ω τ : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {S : Finset τ} (hS : S.Nonempty) {F : τ → Ω → ℝ}
    (hFm : ∀ s ∈ S, Measurable (F s)) (hF0 : ∀ s ∈ S, ∀ ω, 0 ≤ F s ω)
    (hFint : ∀ s ∈ S, Integrable (F s) ν) :
    Integrable (fun ω ↦ S.sup' hS (fun s ↦ F s ω)) ν := by
  refine (integrable_finsetSum S hFint).mono'
    (measurable_finset_sup' hS hFm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨s₀, hs₀, hEq⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ F s ω)
  rw [Real.norm_of_nonneg (by rw [hEq]; exact hF0 s₀ hs₀ ω), hEq]
  exact Finset.single_le_sum (fun s hs ↦ hF0 s hs ω) hs₀

private lemma measurable_update_first {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι) (y : α i) :
    Measurable (fun x : ∀ j, α j ↦ Function.update x i y) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simpa [Function.update_of_ne hji] using measurable_pi_apply j

private lemma measurable_update_second {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (x : ∀ j, α j) (i : ι) :
    Measurable (fun y : α i ↦ Function.update x i y) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne hji]

/-! ### 1. Independent-Copy & One-Sided Coordinate Variance Identities -/

section VarianceIdentities

/-- Independent-copy identity for the variance of an `L²` real random variable:
`Var[g; ν] = (1 / 2) * ∫ y, ∫ y', (g y - g y') ^ 2 dν(y') dν(y)`. -/
theorem variance_eq_half_integral_sq_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : MemLp g 2 ν) :
    Var[g; ν] = (1 / 2 : ℝ) * ∫ y, ∫ y', (g y - g y') ^ 2 ∂ν ∂ν := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hg
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  have hvar : Var[g; ν] = ∫ y, g y ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have hint : Integrable (fun z : β × β ↦ (g z.1 - g z.2) ^ 2) (ν.prod ν) := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_sub_sq_prod
  rw [← integral_prod _ hint, hprod, hvar]
  ring

/-- Positive-part independent-copy identity for the variance of an `L²` real random variable:
`Var[g; ν] = ∫ y, ∫ y', (max (g y - g y') 0) ^ 2 dν(y') dν(y)`. -/
theorem variance_eq_integral_posPart_sq_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : MemLp g 2 ν) :
    Var[g; ν] = ∫ y, ∫ y', (max (g y - g y') 0) ^ 2 ∂ν ∂ν := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hg
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  have hvar : Var[g; ν] = ∫ y, g y ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have hpos_int : Integrable (fun z : β × β ↦ (max (g z.1 - g z.2) 0) ^ 2) (ν.prod ν) :=
    integrable_posPart_sq ((hg.comp_fst ν).sub (hg.comp_snd ν))
  have hpos_swap : Integrable (fun z : β × β ↦ (max (g z.2 - g z.1) 0) ^ 2) (ν.prod ν) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hpos_int
  have hswap : ∫ z : β × β, (max (g z.2 - g z.1) 0) ^ 2 ∂(ν.prod ν) =
      ∫ z : β × β, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun z ↦ (max (g z.1 - g z.2) 0) ^ 2)
  have hsplit : ∀ a b : ℝ, (a - b) ^ 2 = (max (a - b) 0) ^ 2 + (max (b - a) 0) ^ 2 := fun a b ↦ by
    rcases le_total b a with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have h2 : 2 * Var[g; ν] = 2 * ∫ z : β × β, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) := by
    rw [hvar, ← hprod]; simp_rw [hsplit]; rw [integral_add hpos_int hpos_swap, hswap]; ring
  rw [← integral_prod _ hpos_int]
  linarith

/-- Negative-part independent-copy identity for the variance of an `L²` real random variable:
`Var[g; ν] = ∫ y, ∫ y', (max (g y' - g y) 0) ^ 2 dν(y') dν(y)`. -/
theorem variance_eq_integral_negPart_sq_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : MemLp g 2 ν) :
    Var[g; ν] = ∫ y, ∫ y', (max (g y' - g y) 0) ^ 2 ∂ν ∂ν := by
  have hneg := variance_eq_integral_posPart_sq_sub hg.neg
  rw [variance_neg] at hneg
  simpa only [Pi.neg_apply, neg_sub_neg] using hneg

private lemma integrable_coord_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ Var[fun y ↦ f (Function.update x i y); μ i]) (Measure.pi μ) := by
  have hcomp : Integrable (fun x ↦
      ∫ y₁, ∫ y₂, (f (Function.update x i y₁) - f (Function.update x i y₂)) ^ 2 ∂μ i ∂μ i)
      (Measure.pi μ) :=
    (((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (integrable_sq_sub_update μ hL i)).integral_prod_left).congr
      (ae_of_all _ fun _ ↦ by simp only [Function.comp_apply, Function.update_idem])
  exact (hcomp.const_mul (1 / 2 : ℝ)).congr ((TauCeti.ae_memLp_pi_update μ i hL).mono fun x hx ↦
    (variance_eq_half_integral_sq_sub hx).symm)

/-- Real-valued Efron--Stein inequality on a finite product probability space: the variance of `f`
is bounded above by the sum of expected coordinate conditional variances. -/
theorem efronStein_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hevar_ae : ∀ i : ι, ∀ᵐ x ∂P,
      evariance (fun y ↦ f (Function.update x i y)) (μ i) =
        ENNReal.ofReal (Var[fun y ↦ f (Function.update x i y); μ i]) :=
    fun i ↦ (TauCeti.ae_memLp_pi_update μ i hL).mono fun x hx ↦ hx.ofReal_variance_eq.symm
  have hvar_int : ∀ i : ι, Integrable (fun x ↦ Var[fun y ↦ f (Function.update x i y); μ i]) P :=
    fun i ↦ integrable_coord_variance μ hL i
  have hfin : ∀ i : ι,
      ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P ≠ ∞ := fun i ↦ by
    rw [lintegral_congr_ae (hevar_ae i)]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ variance_nonneg _ _)).mp
      (hvar_int i).hasFiniteIntegral).ne
  have htoReal : ∀ i : ι,
      (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal =
        ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂P := fun i ↦ by
    rw [lintegral_congr_ae (hevar_ae i),
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ variance_nonneg _ _)
        (hvar_int i).aestronglyMeasurable]
  calc Var[f; P] = (evariance f P).toReal := rfl
    _ ≤ (∑ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)
          (TauCeti.Probability.efronStein μ hf hL)
    _ = ∑ i : ι, (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
        ENNReal.toReal_sum fun i _ ↦ hfin i
    _ = ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂P :=
        Finset.sum_congr rfl fun i _ ↦ htoReal i

/-- Resampled-coordinate identity for the sum of expected coordinate conditional variances on a
finite product probability space. -/
theorem efronStein_resampled_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ =
      (1 / 2 : ℝ) * ∑ i : ι, ∫ x, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i
        ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hsq : ∀ i : ι, Integrable (fun x ↦ ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i) P :=
    fun i ↦ by
      have hmp := TauCeti.measurePreserving_update_prod_pi μ i
      have hmeas : Measurable (fun p : (∀ j, α j) × α i ↦
          (f p.1 - f (Function.update p.1 i p.2)) ^ 2) :=
        ((hf.comp measurable_fst).sub (hf.comp hmp.measurable)).pow_const 2
      exact ⟨(hmeas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable,
        (integrable_sq_sub_update μ hL i).hasFiniteIntegral⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvar_ae : ∀ᵐ x ∂P,
      Var[fun y ↦ f (Function.update x i y); μ i] = (1 / 2 : ℝ) *
        ∫ y₁, ∫ y₂, (f (Function.update x i y₁) - f (Function.update x i y₂)) ^ 2 ∂μ i ∂μ i :=
    (TauCeti.ae_memLp_pi_update μ i hL).mono fun x hx ↦ variance_eq_half_integral_sq_sub hx
  rw [integral_congr_ae hvar_ae, integral_const_mul]
  congr 1
  simpa only [Function.update_idem] using TauCeti.integral_integral_update_pi μ i (hsq i)

/-- Resampled Efron--Stein variance inequality on a finite product probability space:
`Var[f; Measure.pi μ] ≤ (1 / 2) * ∑ i, ∫ x, ∫ y, (f x - f (update x i y)) ^ 2 dμ_i(y) dP(x)`. -/
theorem efronStein_resampled_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      (1 / 2 : ℝ) * ∑ i : ι, ∫ x, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i
        ∂Measure.pi μ := by
  rw [← efronStein_resampled_eq μ hf hL]
  exact efronStein_variance_le μ hf hL

/-- The negative Efron--Stein conditional variance sum
`V_-(x) = ∑ i, ∫ (max (f (Function.update x i y) - f x) 0) ^ 2 dμ_i(y)`. -/
noncomputable def efronSteinVMinus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) : ℝ :=
  ∑ i : ι, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂μ i

/-- Definitional expansion of `efronSteinVMinus`. -/
theorem efronSteinVMinus_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) :
    efronSteinVMinus μ f =
      fun x ↦ ∑ i : ι, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂μ i := by rfl

/-- Pointwise evaluation of `efronSteinVMinus`. -/
@[simp, grind =]
theorem efronSteinVMinus_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    efronSteinVMinus μ f x =
      ∑ i : ι, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂μ i := by rfl

/-- The negative Efron--Stein conditional variance sum is everywhere nonnegative. -/
theorem efronSteinVMinus_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    0 ≤ efronSteinVMinus μ f x :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Duality between `efronSteinVMinus` and `efronSteinVPlus`: `V_-(f) = V_+(-f)`. -/
theorem efronSteinVMinus_eq_vPlus_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) :
    efronSteinVMinus μ f = efronSteinVPlus μ (fun z ↦ -f z) := by
  ext x; simp only [efronSteinVMinus_apply, efronSteinVPlus_apply, neg_sub_neg]

/-- Measurability of `efronSteinVMinus μ f` for measurable `f` and `s`-finite coordinate
measures. -/
theorem measurable_efronSteinVMinus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SFinite (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable (efronSteinVMinus μ f) := by
  rw [efronSteinVMinus_eq_vPlus_neg]; exact measurable_efronSteinVPlus μ hf.neg

/-- Expected positive Efron--Stein conditional variance sum equals the sum of expected coordinate
conditional variances. -/
theorem efronStein_posPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, efronSteinVPlus μ f x ∂Measure.pi μ =
      ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hint := fun i ↦ integrable_posPart_sq_sub_update μ hL i
  calc ∫ x, efronSteinVPlus μ f x ∂P
      = ∑ i : ι, ∫ x, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂μ i ∂P := by
        simp only [efronSteinVPlus_apply]
        exact integral_finsetSum Finset.univ fun i _ ↦ hint i
    _ = ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvar_ae : ∀ᵐ x ∂P,
            Var[fun y ↦ f (Function.update x i y); μ i] =
              ∫ y₁, ∫ y₂, (max (f (Function.update x i y₁) - f (Function.update x i y₂)) 0) ^ 2
                ∂μ i ∂μ i :=
          (TauCeti.ae_memLp_pi_update μ i hL).mono fun x hx ↦
            variance_eq_integral_posPart_sq_sub hx
        rw [integral_congr_ae hvar_ae]
        simpa only [Function.update_idem] using
          (TauCeti.integral_integral_update_pi μ i (hint i)).symm

/-- Expected negative Efron--Stein conditional variance sum equals the sum of expected coordinate
conditional variances. -/
theorem efronStein_negPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, efronSteinVMinus μ f x ∂Measure.pi μ =
      ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ := by
  have hneg : MemLp (fun z ↦ -f z) 2 (Measure.pi μ) := hL.neg
  rw [efronSteinVMinus_eq_vPlus_neg, efronStein_posPart_eq μ hneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext x
  have h : (fun y ↦ -f (Function.update x i y)) = -(fun y ↦ f (Function.update x i y)) := rfl
  rw [h, variance_neg]

/-- Positive-part Efron--Stein variance inequality: `Var[f] ≤ E[V_+(f)]`. -/
theorem efronStein_posPart_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤ ∫ x, efronSteinVPlus μ f x ∂Measure.pi μ := by
  rw [efronStein_posPart_eq μ hL]; exact efronStein_variance_le μ hf hL

/-- Negative-part Efron--Stein variance inequality: `Var[f] ≤ E[V_-(f)]`. -/
theorem efronStein_negPart_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤ ∫ x, efronSteinVMinus μ f x ∂Measure.pi μ := by
  rw [efronStein_negPart_eq μ hL]; exact efronStein_variance_le μ hf hL

end VarianceIdentities

/-! ### 2. Optimal Substitution, Steele Leave-One-Out, Coordinate Infimum & Bounded Differences -/

section SteeleAndBoundedDiff

/-- Optimality of the mean for `L²` approximation: for any constant `a ∈ ℝ` and `g ∈ L²(ν)`,
`Var[g; ν] ≤ ∫ (g y - a) ^ 2 dν(y)`. -/
theorem variance_le_integral_sq_sub_const {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : MemLp g 2 ν) (a : ℝ) :
    Var[g; ν] ≤ ∫ y, (g y - a) ^ 2 ∂ν := by
  have hvar : Var[g; ν] = ∫ y, g y ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have h1 : Integrable (fun y ↦ g y ^ 2) ν := hg.integrable_sq
  have h2 : Integrable (fun y ↦ 2 * a * g y) ν := (hg.integrable one_le_two).const_mul (2 * a)
  have h12 : Integrable (fun y ↦ g y ^ 2 - 2 * a * g y) ν := h1.sub h2
  have h3 : Integrable (fun _ : β ↦ a ^ 2) ν := integrable_const _
  have hexp : (fun y ↦ (g y - a) ^ 2) = fun y ↦ (g y ^ 2 - 2 * a * g y) + a ^ 2 := by ext y; ring
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hvar]
  nlinarith [sq_nonneg ((∫ y, g y ∂ν) - a)]

/-- **Steele's leave-one-out variance inequality**: if each `Z_loo i` does not depend on coordinate
`i`, then `Var[f; Measure.pi μ] ≤ ∑ i, ∫ (f x - Z_loo i x) ^ 2 dP(x)`. -/
theorem steele_leaveOneOut_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    {Z_loo : ι → (∀ j, α j) → ℝ} (hZ_meas : ∀ i, Measurable (Z_loo i))
    (hZ_lp : ∀ i, MemLp (Z_loo i) 2 (Measure.pi μ))
    (hZ_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) :
    Var[f; Measure.pi μ] ≤ ∑ i : ι, ∫ x, (f x - Z_loo i x) ^ 2 ∂Measure.pi μ := by
  set P := Measure.pi μ
  refine (efronStein_variance_le μ hf hL).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsq_int : Integrable (fun x ↦ (f x - Z_loo i x) ^ 2) P :=
    ⟨((hf.sub (hZ_meas i)).pow_const 2).aestronglyMeasurable,
      (hL.sub (hZ_lp i)).integrable_sq.hasFiniteIntegral⟩
  have hvar_int := integrable_coord_variance μ hL i
  have hupd_int : Integrable (fun x ↦ ∫ y, (f (Function.update x i y) - Z_loo i x) ^ 2 ∂μ i) P :=
    (((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      hsq_int).integral_prod_left).congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply]; congr 1; ext y; rw [hZ_upd i x y])
  have hle_ae : ∀ᵐ x ∂P, Var[fun y ↦ f (Function.update x i y); μ i] ≤
      ∫ y, (f (Function.update x i y) - Z_loo i x) ^ 2 ∂μ i :=
    (TauCeti.ae_memLp_pi_update μ i hL).mono fun x hx ↦
      variance_le_integral_sq_sub_const hx (Z_loo i x)
  calc ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂P
      ≤ ∫ x, ∫ y, (f (Function.update x i y) - Z_loo i x) ^ 2 ∂μ i ∂P :=
        integral_mono_ae hvar_int hupd_int hle_ae
    _ = ∫ x, ∫ y, (f (Function.update x i y) - Z_loo i (Function.update x i y)) ^ 2 ∂μ i ∂P := by
        congr 1; ext x; congr 1; ext y; rw [hZ_upd i x y]
    _ = ∫ x, (f x - Z_loo i x) ^ 2 ∂P := TauCeti.integral_integral_update_pi μ i hsq_int

/-- Coordinate infimum of `f` along coordinate `i`:
`coordInf f i x = sInf (Set.range fun y ↦ f (Function.update x i y))`. -/
noncomputable def coordInf {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ j, α j) → ℝ) (i : ι) (x : ∀ j, α j) : ℝ :=
  sInf (Set.range fun y : α i ↦ f (Function.update x i y))

/-- Definitional expansion of `coordInf`. -/
theorem coordInf_def {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ j, α j) → ℝ) (i : ι) :
    coordInf f i = fun x ↦ sInf (Set.range fun y : α i ↦ f (Function.update x i y)) := by rfl

/-- Pointwise evaluation of `coordInf`. -/
@[simp, grind =]
theorem coordInf_apply {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ j, α j) → ℝ) (i : ι) (x : ∀ j, α j) :
    coordInf f i x = sInf (Set.range fun y : α i ↦ f (Function.update x i y)) := by rfl

/-- `coordInf f i` is invariant under changing coordinate `i`. -/
theorem coordInf_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ j, α j) → ℝ) (i : ι) (x : ∀ j, α j) (y : α i) :
    coordInf f i (Function.update x i y) = coordInf f i x := by
  simp only [coordInf_apply, Function.update_idem]

/-- When the `i`-th coordinate fiber of `f` at `x` is bounded below, `coordInf f i x ≤ f x`. -/
theorem coordInf_le {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {f : (∀ j, α j) → ℝ} {i : ι} {x : ∀ j, α j}
    (hbd : BddBelow (Set.range fun y : α i ↦ f (Function.update x i y))) :
    coordInf f i x ≤ f x := by
  rw [coordInf_apply]; exact csInf_le hbd ⟨x i, by simp⟩

/-- Measurability of `coordInf f i` whenever the `i`-th coordinate space is countable. -/
theorem measurable_coordInf_of_countable {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι) [Countable (α i)]
    {f : (∀ j, α j) → ℝ} (hf : Measurable f) :
    Measurable (coordInf f i) := by
  have hF : ∀ y : α i, Measurable (fun x : ∀ j, α j ↦ (f (Function.update x i y) : EReal)) :=
    fun y ↦ measurable_coe_real_ereal.comp (hf.comp (measurable_update_first i y))
  have hE : Measurable (fun x : ∀ j, α j ↦
      (⨅ y : α i, (f (Function.update x i y) : EReal)).toReal) :=
    measurable_ereal_toReal.comp (Measurable.iInf hF)
  have hEqFun : coordInf f i =
      fun x : ∀ j, α j ↦ (⨅ y : α i, (f (Function.update x i y) : EReal)).toReal := by
    ext x
    rw [coordInf_apply]
    rcases isEmpty_or_nonempty (α i) with hEα | hNα
    · simp [Set.range_eq_empty]
    · obtain ⟨y₀⟩ := hNα
      by_cases hbd : BddBelow (Set.range fun y : α i ↦ f (Function.update x i y))
      · have hEq : (⨅ y : α i, (f (Function.update x i y) : EReal)) =
            ((sInf (Set.range fun y : α i ↦ f (Function.update x i y)) : ℝ) : EReal) := by
          apply le_antisymm
          · by_contra hlt
            push Not at hlt
            obtain ⟨w, hw1, hw2⟩ := exists_between hlt
            have hw_bot : w ≠ ⊥ := ne_bot_of_gt hw1
            have hw_le_y0 : w ≤ (f (Function.update x i y₀) : EReal) :=
              hw2.le.trans (iInf_le (fun y ↦ (f (Function.update x i y) : EReal)) y₀)
            have hw_top : w ≠ ⊤ :=
              ne_top_of_lt (lt_of_le_of_lt hw_le_y0 (EReal.coe_lt_top _))
            have hcoe : (w.toReal : EReal) = w := EReal.coe_toReal hw_top hw_bot
            have hle_all : ∀ y : α i, w.toReal ≤ f (Function.update x i y) := fun y ↦
              EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hw2.le.trans
                (iInf_le (fun z ↦ (f (Function.update x i z) : EReal)) y))
            have hle_inf : w.toReal ≤ sInf (Set.range fun y : α i ↦ f (Function.update x i y)) :=
              le_csInf ⟨_, ⟨y₀, rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hle_all y)
            have hlt_real : sInf (Set.range fun y : α i ↦ f (Function.update x i y)) < w.toReal :=
              EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hw1)
            linarith
          · exact le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbd ⟨y, rfl⟩)
        rw [hEq, EReal.toReal_coe]
      · have hbot : (⨅ y : α i, (f (Function.update x i y) : EReal)) = ⊥ := by
          rw [iInf_eq_bot]
          intro b hb
          obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < b := by
            rcases eq_or_ne b ⊤ with rfl | htop
            · exact ⟨0, EReal.coe_lt_top 0⟩
            · refine ⟨b.toReal - 1, ?_⟩
              calc ((b.toReal - 1 : ℝ) : EReal) < (b.toReal : EReal) :=
                    EReal.coe_lt_coe_iff.mpr (by linarith)
                _ = b := EReal.coe_toReal htop hb.ne'
          have hnot : ¬ (∀ y : α i, r ≤ f (Function.update x i y)) := fun hle ↦
            hbd ⟨r, by rintro _ ⟨y, rfl⟩; exact hle y⟩
          push Not at hnot
          obtain ⟨y, hy⟩ := hnot
          exact ⟨y, (EReal.coe_lt_coe_iff.mpr hy).trans hr⟩
        rw [hbot, EReal.toReal_bot, Real.sInf_of_not_bddBelow hbd]
  rw [hEqFun]; exact hE

/-- Coordinate-infimum replacement variance inequality:
`Var[f; Measure.pi μ] ≤ ∑ i, ∫ (f x - coordInf f i x) ^ 2 dP(x)`. -/
theorem efronStein_inf_replacement_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    (hinf_meas : ∀ i, Measurable (coordInf f i))
    (hinf_lp : ∀ i, MemLp (coordInf f i) 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤ ∑ i : ι, ∫ x, (f x - coordInf f i x) ^ 2 ∂Measure.pi μ :=
  steele_leaveOneOut_variance_le μ hf hL hinf_meas hinf_lp fun i x y ↦ coordInf_update f i x y

/-- Bounded-differences variance inequality: if `f` has bounded differences with constants `c`,
then `Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2`. -/
theorem boundedDiff_variance_le_quarter_sum_sq {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    Var[f; Measure.pi μ] ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 :=
  hbd.variance_le μ hf

end SteeleAndBoundedDiff

/-! ### 3. Applications -/

section EmpiricalProcessSuprema

/-- Variance bound for the supremum of a centered finite empirical process:
`Var[sup_s ∑_i g s i (x i)] ≤ E[sup_s ∑_i g s i (x i)^2] + sup_s ∑_i E[g s i^2]`. -/
theorem lipschitz_sup_empirical_variance_le {ι τ : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : Finset τ} (hS : S.Nonempty) {g : τ → ∀ i, α i → ℝ}
    (hmeas : ∀ s ∈ S, ∀ i, Measurable (g s i))
    (hlp : ∀ s ∈ S, ∀ i, MemLp (g s i) 2 (μ i))
    (hzero : ∀ s ∈ S, ∀ i, ∫ y, g s i y ∂μ i = 0) :
    Var[fun x ↦ S.sup' hS (fun s ↦ ∑ i, g s i (x i)); Measure.pi μ] ≤
      (∫ x, S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) ∂Measure.pi μ) +
        S.sup' hS (fun s ↦ ∑ i, ∫ y, (g s i y) ^ 2 ∂μ i) := by
  classical
  set P := Measure.pi μ
  set Z : (∀ i, α i) → ℝ := fun x ↦ S.sup' hS (fun s ↦ ∑ i, g s i (x i))
  have hsum_meas : ∀ s ∈ S, Measurable (fun x : ∀ i, α i ↦ ∑ i, g s i (x i)) := fun s hs ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hmeas s hs i).comp (measurable_pi_apply i)
  have hsum_lp : ∀ s ∈ S, MemLp (fun x : ∀ i, α i ↦ ∑ i, g s i (x i)) 2 P := fun s hs ↦
    memLp_finsetSum Finset.univ fun i _ ↦
      (hlp s hs i).comp_measurePreserving (measurePreserving_eval μ i)
  have hZ_meas : Measurable Z := measurable_finset_sup' hS hsum_meas
  have hZ_lp : MemLp Z 2 P := memLp_finset_sup' hS hsum_meas hsum_lp
  have hsup_sq_int : Integrable (fun x ↦ S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2)) P :=
    integrable_finset_sup'_nonneg hS
      (fun s hs ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        ((hmeas s hs i).comp (measurable_pi_apply i)).pow_const 2)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ integrable_finsetSum Finset.univ fun i _ ↦
        ((hlp s hs i).comp_measurePreserving (measurePreserving_eval μ i)).integrable_sq)
  have hV_int : Integrable (efronSteinVPlus μ Z) P := by
    rw [efronSteinVPlus_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_posPart_sq_sub_update μ hZ_lp i
  set C : ℝ := S.sup' hS (fun s ↦ ∑ i, ∫ y, (g s i y) ^ 2 ∂μ i)
  have hpt : ∀ x : ∀ i, α i,
      efronSteinVPlus μ Z x ≤ S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) + C := fun x ↦ by
    obtain ⟨s₀, hs₀, hZ_eq⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ ∑ i, g s i (x i))
    rw [efronSteinVPlus_apply]
    have hcoord : ∀ i : ι,
        ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂μ i ≤
          (g s₀ i (x i)) ^ 2 + ∫ y, (g s₀ i y) ^ 2 ∂μ i := fun i ↦ by
      have hsub_le : ∀ y : α i,
          Z x - Z (Function.update x i y) ≤ g s₀ i (x i) - g s₀ i y := fun y ↦ by
        have hge : ∑ j, g s₀ j (Function.update x i y j) ≤ Z (Function.update x i y) :=
          Finset.le_sup' (fun s ↦ ∑ j, g s j (Function.update x i y j)) hs₀
        have hdiff : (∑ j, g s₀ j (x j)) - (∑ j, g s₀ j (Function.update x i y j)) =
            g s₀ i (x i) - g s₀ i y := by
          rw [← Finset.sum_sub_distrib,
            Finset.sum_eq_single i (fun j _ hji ↦ by simp [Function.update_of_ne hji])
              (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp
        linarith [hZ_eq, hge, hdiff]
      have hsq_le : ∀ y : α i,
          (max (Z x - Z (Function.update x i y)) 0) ^ 2 ≤ (g s₀ i (x i) - g s₀ i y) ^ 2 :=
        fun y ↦ by
          have h1 : 0 ≤ max (Z x - Z (Function.update x i y)) 0 := le_max_right _ _
          have h2 : max (Z x - Z (Function.update x i y)) 0 ≤ max (g s₀ i (x i) - g s₀ i y) 0 :=
            max_le_max_right 0 (hsub_le y)
          have h3 : (max (g s₀ i (x i) - g s₀ i y) 0) ^ 2 ≤ (g s₀ i (x i) - g s₀ i y) ^ 2 := by
            rcases le_total (g s₀ i (x i) - g s₀ i y) 0 with h | h
            · rw [max_eq_right h]; simp [sq_nonneg]
            · rw [max_eq_left h]
          exact ((sq_le_sq₀ h1 (le_max_right _ _)).mpr h2).trans h3
      have hrhs_int : Integrable (fun y ↦ (g s₀ i (x i) - g s₀ i y) ^ 2) (μ i) :=
        ((memLp_const (g s₀ i (x i))).sub (hlp s₀ hs₀ i)).integrable_sq
      have hlhs_int : Integrable (fun y ↦ (max (Z x - Z (Function.update x i y)) 0) ^ 2) (μ i) :=
        hrhs_int.mono'
          (((measurable_const.sub (hZ_meas.comp (measurable_update_second x i))).max
            measurable_const).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le y)
      have hexp : ∫ y, (g s₀ i (x i) - g s₀ i y) ^ 2 ∂μ i =
          (g s₀ i (x i)) ^ 2 + ∫ y, (g s₀ i y) ^ 2 ∂μ i := by
        have hfun : (fun y ↦ (g s₀ i (x i) - g s₀ i y) ^ 2) =
            fun y ↦ ((g s₀ i (x i)) ^ 2 - 2 * g s₀ i (x i) * g s₀ i y) + (g s₀ i y) ^ 2 := by
          ext y; ring
        have h1 : Integrable (fun _ : α i ↦ (g s₀ i (x i)) ^ 2) (μ i) := integrable_const _
        have h2 : Integrable (fun y ↦ 2 * g s₀ i (x i) * g s₀ i y) (μ i) :=
          ((hlp s₀ hs₀ i).integrable one_le_two).const_mul _
        have h12 : Integrable (fun y ↦ (g s₀ i (x i)) ^ 2 - 2 * g s₀ i (x i) * g s₀ i y) (μ i) :=
          h1.sub h2
        rw [hfun, integral_add h12 (hlp s₀ hs₀ i).integrable_sq, integral_sub h1 h2,
          integral_const_mul, hzero s₀ hs₀ i, mul_zero, sub_zero, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      exact (integral_mono hlhs_int hrhs_int hsq_le).trans_eq hexp
    calc ∑ i : ι, ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂μ i
        ≤ ∑ i : ι, ((g s₀ i (x i)) ^ 2 + ∫ y, (g s₀ i y) ^ 2 ∂μ i) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : ι, (g s₀ i (x i)) ^ 2) + (∑ i : ι, ∫ y, (g s₀ i y) ^ 2 ∂μ i) :=
          Finset.sum_add_distrib
      _ ≤ S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) + C :=
          add_le_add (Finset.le_sup' (fun s ↦ ∑ i, (g s i (x i)) ^ 2) hs₀)
            (Finset.le_sup' (fun s ↦ ∑ i, ∫ y, (g s i y) ^ 2 ∂μ i) hs₀)
  calc Var[Z; P] ≤ ∫ x, efronSteinVPlus μ Z x ∂P := efronStein_posPart_variance_le μ hZ_meas hZ_lp
    _ ≤ ∫ x, (S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) + C) ∂P :=
        integral_mono hV_int (hsup_sq_int.add (integrable_const C)) hpt
    _ = (∫ x, S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) ∂P) + C := by
        rw [integral_add hsup_sq_int (integrable_const C), integral_const, probReal_univ,
          smul_eq_mul, one_mul]

/-- Variance bound for the supremum of a finite Rademacher process:
`Var[sup_{s ∈ S} ∑_i ε_i a_{s,i}] ≤ 2 * sup_{s ∈ S} ∑_i a_{s,i}^2`. -/
theorem rademacher_sup_variance_le {ι τ : Type*} [Fintype ι]
    {S : Finset τ} (hS : S.Nonempty) (a : τ → ι → ℝ) :
    Var[fun ε : ι → ℝ ↦ S.sup' hS (fun s ↦ ∑ i, ε i * a s i);
        Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure] ≤
      2 * S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) := by
  let ν : ∀ _ : ι, Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let g : τ → ∀ _ : ι, ℝ → ℝ := fun s i u ↦ u * a s i
  have hmeas : ∀ s ∈ S, ∀ i, Measurable (g s i) := fun s _ i ↦ measurable_id.mul_const (a s i)
  have hlp : ∀ s ∈ S, ∀ i, MemLp (g s i) 2 (ν i) := fun s hs i ↦ by
    rw [memLp_two_iff_integrable_sq (hmeas s hs i).aestronglyMeasurable]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  have hzero : ∀ s ∈ S, ∀ i, ∫ u, g s i u ∂ν i = 0 := fun s _ i ↦ by
    simp only [g, ν, integral_mul_const, TauCeti.Probability.integral_id_rademacherMeasure,
      zero_mul]
  have hmain := lipschitz_sup_empirical_variance_le ν hS hmeas hlp hzero
  have hsq_rad : ∀ s : τ, ∀ i : ι, ∫ u, (g s i u) ^ 2 ∂ν i = (a s i) ^ 2 := fun s i ↦ by
    simp only [g, ν, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; ring
  have hae_one : ∀ i : ι, ∀ᵐ ε ∂Measure.pi ν, (ε i) ^ 2 = 1 := fun i ↦ by
    have hmap : (Measure.pi ν).map (fun ε : ι → ℝ ↦ ε i) =
        TauCeti.Probability.rademacherMeasure := (measurePreserving_eval ν i).map_eq
    exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap).mono
      fun ε hε ↦ by rcases hε with h | h <;> simp [h]
  have hae_all : ∀ᵐ ε ∂Measure.pi ν, ∀ i : ι, (ε i) ^ 2 = 1 := ae_all_iff.mpr hae_one
  have hint_eq : ∫ ε, S.sup' hS (fun s ↦ ∑ i, (g s i (ε i)) ^ 2) ∂Measure.pi ν =
      S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) := by
    have hcongr : (fun ε : ι → ℝ ↦ S.sup' hS (fun s ↦ ∑ i, (g s i (ε i)) ^ 2)) =ᵐ[Measure.pi ν]
        fun _ ↦ S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) :=
      hae_all.mono fun ε hε ↦ Finset.sup'_congr hS rfl fun s _ ↦
        Finset.sum_congr rfl fun i _ ↦ by simp only [g, mul_pow, hε i, one_mul]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 : S.sup' hS (fun s ↦ ∑ i, ∫ u, (g s i u) ^ 2 ∂ν i) =
      S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) :=
    Finset.sup'_congr hS rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ hsq_rad s i
  calc Var[fun ε : ι → ℝ ↦ S.sup' hS (fun s ↦ ∑ i, ε i * a s i); Measure.pi ν]
      ≤ (∫ ε, S.sup' hS (fun s ↦ ∑ i, (g s i (ε i)) ^ 2) ∂Measure.pi ν) +
          S.sup' hS (fun s ↦ ∑ i, ∫ u, (g s i u) ^ 2 ∂ν i) := hmain
    _ = S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) + S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) := by
        rw [hint_eq, h2]
    _ = 2 * S.sup' hS (fun s ↦ ∑ i, (a s i) ^ 2) := by ring

/-- Variance bound for the supremum of a nonnegative finite empirical process:
`Var[sup_{s ∈ S} ∑_i g s i (x i)] ≤ E[sup_{s ∈ S} ∑_i g s i (x i)^2]`. -/
theorem nonneg_sup_empirical_variance_le {ι τ : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : Finset τ} (hS : S.Nonempty) {g : τ → ∀ i, α i → ℝ}
    (hmeas : ∀ s ∈ S, ∀ i, Measurable (g s i))
    (hlp : ∀ s ∈ S, ∀ i, MemLp (g s i) 2 (μ i))
    (hnonneg : ∀ s ∈ S, ∀ i y, 0 ≤ g s i y) :
    Var[fun x ↦ S.sup' hS (fun s ↦ ∑ i, g s i (x i)); Measure.pi μ] ≤
      ∫ x, S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) ∂Measure.pi μ := by
  classical
  set P := Measure.pi μ
  set Z : (∀ i, α i) → ℝ := fun x ↦ S.sup' hS (fun s ↦ ∑ i, g s i (x i))
  set Z_loo : ι → (∀ j, α j) → ℝ :=
    fun i x ↦ S.sup' hS (fun s ↦ ∑ j ∈ Finset.univ.erase i, g s j (x j))
  have hsum_meas : ∀ s ∈ S, Measurable (fun x : ∀ i, α i ↦ ∑ i, g s i (x i)) := fun s hs ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hmeas s hs i).comp (measurable_pi_apply i)
  have hsum_lp : ∀ s ∈ S, MemLp (fun x : ∀ i, α i ↦ ∑ i, g s i (x i)) 2 P := fun s hs ↦
    memLp_finsetSum Finset.univ fun i _ ↦
      (hlp s hs i).comp_measurePreserving (measurePreserving_eval μ i)
  have hZ_meas : Measurable Z := measurable_finset_sup' hS hsum_meas
  have hZ_lp : MemLp Z 2 P := memLp_finset_sup' hS hsum_meas hsum_lp
  have hZ_loo_meas : ∀ i : ι, Measurable (Z_loo i) := fun i ↦
    measurable_finset_sup' hS fun s hs ↦
      Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦
        (hmeas s hs j).comp (measurable_pi_apply j)
  have hZ_loo_lp : ∀ i : ι, MemLp (Z_loo i) 2 P := fun i ↦
    memLp_finset_sup' hS
      (fun s hs ↦ Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦
        (hmeas s hs j).comp (measurable_pi_apply j))
      (fun s hs ↦ memLp_finsetSum (Finset.univ.erase i) fun j _ ↦
        (hlp s hs j).comp_measurePreserving (measurePreserving_eval μ j))
  have hZ_loo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x := fun i x y ↦
    Finset.sup'_congr hS rfl fun s _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsup_sq_int : Integrable (fun x ↦ S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2)) P :=
    integrable_finset_sup'_nonneg hS
      (fun s hs ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        ((hmeas s hs i).comp (measurable_pi_apply i)).pow_const 2)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ integrable_finsetSum Finset.univ fun i _ ↦
        ((hlp s hs i).comp_measurePreserving (measurePreserving_eval μ i)).integrable_sq)
  have hpt : ∀ x : ∀ i, α i,
      ∑ i : ι, (Z x - Z_loo i x) ^ 2 ≤ S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) := fun x ↦ by
    obtain ⟨s₀, hs₀, hZ_eq⟩ := Finset.exists_mem_eq_sup' hS (fun s ↦ ∑ i, g s i (x i))
    have hcoord : ∀ i : ι, (Z x - Z_loo i x) ^ 2 ≤ (g s₀ i (x i)) ^ 2 := fun i ↦ by
      have hle1 : Z_loo i x ≤ Z x := Finset.sup'_le hS _ fun s hs ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun j _ _ ↦ hnonneg s hs j (x j)).trans (Finset.le_sup' (fun s ↦ ∑ j, g s j (x j)) hs)
      have hle2 : ∑ j ∈ Finset.univ.erase i, g s₀ j (x j) ≤ Z_loo i x :=
        Finset.le_sup' (fun s ↦ ∑ j ∈ Finset.univ.erase i, g s j (x j)) hs₀
      have hsplit : ∑ j ∈ Finset.univ.erase i, g s₀ j (x j) + g s₀ i (x i) =
          ∑ j, g s₀ j (x j) :=
        Finset.sum_erase_add Finset.univ (fun j ↦ g s₀ j (x j)) (Finset.mem_univ i)
      exact (sq_le_sq₀ (sub_nonneg.mpr hle1) (hnonneg s₀ hs₀ i (x i))).mpr
        (by linarith [hZ_eq, hle2, hsplit])
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans
      (Finset.le_sup' (fun s ↦ ∑ i, (g s i (x i)) ^ 2) hs₀)
  calc Var[Z; P]
      ≤ ∑ i : ι, ∫ x, (Z x - Z_loo i x) ^ 2 ∂P :=
        steele_leaveOneOut_variance_le μ hZ_meas hZ_lp hZ_loo_meas hZ_loo_lp hZ_loo_upd
    _ = ∫ x, ∑ i : ι, (Z x - Z_loo i x) ^ 2 ∂P :=
        (integral_finsetSum Finset.univ fun i _ ↦ (hZ_lp.sub (hZ_loo_lp i)).integrable_sq).symm
    _ ≤ ∫ x, S.sup' hS (fun s ↦ ∑ i, (g s i (x i)) ^ 2) ∂P :=
        integral_mono (integrable_finsetSum Finset.univ fun i _ ↦
          (hZ_lp.sub (hZ_loo_lp i)).integrable_sq) hsup_sq_int hpt

end EmpiricalProcessSuprema

section LongestCommonSubsequence

/-- Predicate expressing that sequences `x : Fin m → A` and `y : Fin n → A` share a common
subsequence of length `k`. -/
def HasCommonSubseq {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) (k : ℕ) : Prop :=
  ∃ (φ : Fin k ↪o Fin m) (ψ : Fin k ↪o Fin n), ∀ r : Fin k, x (φ r) = y (ψ r)

/-- Length of a longest common subsequence of `x : Fin m → A` and `y : Fin n → A`. -/
noncomputable def lcsLen {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) : ℕ := by
  classical exact Nat.findGreatest (HasCommonSubseq x y) (min m n)

/-- Definitional expansion of `lcsLen`. -/
theorem lcsLen_def {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) :
    lcsLen x y = @Nat.findGreatest (HasCommonSubseq x y) (Classical.decPred _) (min m n) := by
  rfl

/-- The longest common subsequence length never exceeds `min m n`. -/
theorem lcsLen_le_min {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) :
    lcsLen x y ≤ min m n := by
  classical rw [lcsLen_def]; exact Nat.findGreatest_le (min m n)

private lemma hasCommonSubseq_zero {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) :
    HasCommonSubseq x y 0 :=
  ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0,
   OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0,
   fun r ↦ r.elim0⟩

private lemma hasCommonSubseq_le_min {A : Type*} {m n k : ℕ} {x : Fin m → A} {y : Fin n → A}
    (h : HasCommonSubseq x y k) : k ≤ min m n := by
  obtain ⟨φ, ψ, _⟩ := h
  exact le_min (by simpa using Fintype.card_le_of_injective φ φ.injective)
    (by simpa using Fintype.card_le_of_injective ψ ψ.injective)

private lemma le_lcsLen_of_hasCommonSubseq {A : Type*} {m n k : ℕ} {x : Fin m → A} {y : Fin n → A}
    (h : HasCommonSubseq x y k) : k ≤ lcsLen x y := by
  classical rw [lcsLen_def]; exact Nat.le_findGreatest (hasCommonSubseq_le_min h) h

private lemma hasCommonSubseq_lcsLen {A : Type*} {m n : ℕ} (x : Fin m → A) (y : Fin n → A) :
    HasCommonSubseq x y (lcsLen x y) := by
  classical rw [lcsLen_def]; exact Nat.findGreatest_spec (Nat.zero_le _) (hasCommonSubseq_zero x y)

private lemma lcsLen_le_add_one_of_agree_ne {A : Type*} {m n : ℕ} {x x' : Fin m → A}
    {y : Fin n → A} {i : Fin m} (hagree : ∀ j : Fin m, j ≠ i → x j = x' j) :
    lcsLen x y ≤ lcsLen x' y + 1 := by
  cases hk : lcsLen x y with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨φ, ψ, hEq⟩ := hk ▸ hasCommonSubseq_lcsLen x y
    by_cases hi : ∃ r₀ : Fin (k + 1), φ r₀ = i
    · obtain ⟨r₀, hr₀⟩ := hi
      have hsub : HasCommonSubseq x' y k := by
        refine ⟨(Fin.succAboveOrderEmb r₀).trans φ, (Fin.succAboveOrderEmb r₀).trans ψ, fun r ↦ ?_⟩
        change x' (φ (r₀.succAbove r)) = y (ψ (r₀.succAbove r))
        have hne : φ (r₀.succAbove r) ≠ i := by
          rw [← hr₀]; exact φ.injective.ne (Fin.succAbove_ne r₀ r)
        rw [← hagree _ hne]; exact hEq (r₀.succAbove r)
      exact Nat.succ_le_succ (le_lcsLen_of_hasCommonSubseq hsub)
    · push Not at hi
      have hsub : HasCommonSubseq x' y (k + 1) :=
        ⟨φ, ψ, fun r ↦ by rw [← hagree _ (hi r)]; exact hEq r⟩
      exact (le_lcsLen_of_hasCommonSubseq hsub).trans (Nat.le_succ _)

/-- For fixed `y`, `x ↦ (lcsLen x y : ℝ)` has bounded differences with constants `1`. -/
theorem lcsLen_hasBoundedDifferences_left {A : Type*} {m n : ℕ} (y : Fin n → A) :
    HasBoundedDifferences (fun x : Fin m → A ↦ (lcsLen x y : ℝ)) (fun _ ↦ 1) := by
  rw [hasBoundedDifferences_iff]
  intro i x x' hagree
  have h1 : (lcsLen x y : ℝ) ≤ (lcsLen x' y : ℝ) + 1 := by
    exact_mod_cast lcsLen_le_add_one_of_agree_ne (y := y) hagree
  have h2 : (lcsLen x' y : ℝ) ≤ (lcsLen x y : ℝ) + 1 := by
    exact_mod_cast lcsLen_le_add_one_of_agree_ne (y := y) fun j hj ↦ (hagree j hj).symm
  rw [abs_le]; constructor <;> linarith

/-- Automatic measurability of `x ↦ (lcsLen x y : ℝ)` whenever singletons in `A` are measurable. -/
theorem measurable_lcsLen {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n : ℕ} (y : Fin n → A) :
    Measurable (fun x : Fin m → A ↦ (lcsLen x y : ℝ)) := by
  have hcan : ∀ k : ℕ, MeasurableSet {x : Fin m → A | HasCommonSubseq x y k} := fun k ↦ by
    have : Finite (Fin k ↪o Fin m) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have : Finite (Fin k ↪o Fin n) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hset : {x : Fin m → A | HasCommonSubseq x y k} =
        ⋃ (φ : Fin k ↪o Fin m), ⋃ (ψ : Fin k ↪o Fin n), ⋂ (r : Fin k),
          (fun x : Fin m → A ↦ x (φ r)) ⁻¹' {y (ψ r)} := by ext x; simp [HasCommonSubseq]
    rw [hset]
    exact MeasurableSet.iUnion fun φ ↦ MeasurableSet.iUnion fun ψ ↦ MeasurableSet.iInter fun r ↦
      measurable_pi_apply (φ r) (measurableSet_singleton (y (ψ r)))
  have hnat : Measurable (fun x : Fin m → A ↦ lcsLen x y) := by
    intro s _
    rw [show (fun x : Fin m → A ↦ lcsLen x y) ⁻¹' s =
      ⋃ k ∈ s, (fun x : Fin m → A ↦ lcsLen x y) ⁻¹' {k} by ext x; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
    have hfiber : (fun x : Fin m → A ↦ lcsLen x y) ⁻¹' {k} =
        {x | HasCommonSubseq x y k} ∩ {x | HasCommonSubseq x y (k + 1)}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      constructor
      · intro hk
        refine ⟨hk ▸ hasCommonSubseq_lcsLen x y, fun hsucc ↦ ?_⟩
        have hle := le_lcsLen_of_hasCommonSubseq hsucc
        omega
      · rintro ⟨hk, hnot⟩
        have hle : k ≤ lcsLen x y := le_lcsLen_of_hasCommonSubseq hk
        have hge : lcsLen x y ≤ k := by
          by_contra hgt
          push Not at hgt
          obtain ⟨φ, ψ, hEq⟩ := hasCommonSubseq_lcsLen x y
          let ι : Fin (k + 1) ↪o Fin (lcsLen x y) :=
            OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 hgt⟩)
              fun a b hab ↦ hab
          exact hnot ⟨ι.trans φ, ι.trans ψ, fun r ↦ hEq (ι r)⟩
        omega
    rw [hfiber]; exact (hcan k).inter (hcan (k + 1)).compl
  exact Measurable.of_discrete.comp hnat

/-- Variance bound for the longest common subsequence length with a fixed reference string `y`:
`Var[x ↦ lcsLen x y; Measure.pi μ] ≤ m / 4`. -/
theorem lcsLen_variance_le {A : Type*} [MeasurableSpace A] {m n : ℕ}
    (μ : ∀ _ : Fin m, Measure A) [∀ i, IsProbabilityMeasure (μ i)] (y : Fin n → A)
    (hf : Measurable (fun x : Fin m → A ↦ (lcsLen x y : ℝ))) :
    Var[fun x : Fin m → A ↦ (lcsLen x y : ℝ); Measure.pi μ] ≤ (m : ℝ) / 4 := by
  have h := boundedDiff_variance_le_quarter_sum_sq μ hf (lcsLen_hasBoundedDifferences_left y)
  simpa [div_eq_mul_inv, mul_comm] using h

end LongestCommonSubsequence

section BinPacking

/-- Predicate expressing that item sizes `x : Fin n → ℝ` can be packed into `k` unit-capacity
bins. -/
def CanPackBins {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : Prop :=
  ∃ b : Fin n → Fin k, ∀ j : Fin k, (∑ i ∈ Finset.univ.filter (fun i ↦ b i = j), x i) ≤ 1

/-- Optimal number of unit-capacity bins required to pack item sizes `x : Fin n → ℝ`. -/
noncomputable def binPackingNum {n : ℕ} (x : Fin n → ℝ) : ℕ := by
  classical exact sInf {k : ℕ | CanPackBins x k}

/-- Definitional expansion of `binPackingNum`. -/
theorem binPackingNum_def {n : ℕ} (x : Fin n → ℝ) :
    binPackingNum x = sInf {k : ℕ | CanPackBins x k} := by rfl

private lemma canPackBins_card {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≤ 1) :
    CanPackBins x n := by
  refine ⟨fun i ↦ i, fun j ↦ ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i = j) = {j} := by ext i; simp
  rw [hfilt, Finset.sum_singleton]; exact hx j

/-- Every `n`-item instance with item sizes at most `1` can be packed into at most `n` bins. -/
theorem binPackingNum_le_card {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≤ 1) :
    binPackingNum x ≤ n := by
  rw [binPackingNum_def]; exact Nat.sInf_le (canPackBins_card hx)

private lemma canPackBins_binPackingNum {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ≤ 1) :
    CanPackBins x (binPackingNum x) := by
  rw [binPackingNum_def]
  exact Nat.sInf_mem (⟨n, canPackBins_card hx⟩ : {k : ℕ | CanPackBins x k}.Nonempty)

private lemma binPackingNum_le_add_one_of_agree_ne {n : ℕ} {x x' : Fin n → Set.Icc (0 : ℝ) 1}
    {i₀ : Fin n} (hagree : ∀ j : Fin n, j ≠ i₀ → x j = x' j) :
    binPackingNum (fun i ↦ (x' i : ℝ)) ≤ binPackingNum (fun i ↦ (x i : ℝ)) + 1 := by
  set k := binPackingNum (fun i ↦ (x i : ℝ))
  obtain ⟨b, hb⟩ := canPackBins_binPackingNum (x := fun i ↦ (x i : ℝ)) fun i ↦ (x i).2.2
  rw [binPackingNum_def]
  refine Nat.sInf_le ⟨fun i ↦ if i = i₀ then Fin.last k else (b i).castSucc, fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · have hfilt : Finset.univ.filter
        (fun i : Fin n ↦ (if i = i₀ then Fin.last k else (b i).castSucc) = Fin.last k) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      split_ifs with h
      · simp [h]
      · exact ⟨fun heq ↦ (Fin.castSucc_ne_last (b i) heq).elim, fun heq ↦ (h heq).elim⟩
    rw [hfilt, Finset.sum_singleton]; exact (x' i₀).2.2
  · have hsub : Finset.univ.filter
        (fun i : Fin n ↦ (if i = i₀ then Fin.last k else (b i).castSucc) = j₀.castSucc) ⊆
        Finset.univ.filter (fun i : Fin n ↦ b i = j₀) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      split_ifs at hi with h
      · exact (Fin.castSucc_ne_last j₀ hi.symm).elim
      · exact Fin.castSucc_injective k hi
    have heq_sum :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ (if i = i₀ then Fin.last k else (b i).castSucc) = j₀.castSucc),
            (x' i : ℝ) =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ (if i = i₀ then Fin.last k else (b i).castSucc) = j₀.castSucc),
            (x i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hne : i ≠ i₀ := by
        intro heq; subst heq; simp only [↓reduceIte] at hi
        exact Fin.castSucc_ne_last j₀ hi.symm
      rw [← hagree i hne]
    rw [heq_sum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (x i).2.1).trans (hb j₀)

/-- On `[0, 1]^n`, the bin packing number has bounded differences with constants `1`. -/
theorem binPackingNum_hasBoundedDifferences {n : ℕ} :
    HasBoundedDifferences
      (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦ (binPackingNum (fun i ↦ (x i : ℝ)) : ℝ))
      (fun _ ↦ 1) := by
  rw [hasBoundedDifferences_iff]
  intro i x x' hagree
  have h1 : (binPackingNum (fun j ↦ (x j : ℝ)) : ℝ) ≤
      (binPackingNum (fun j ↦ (x' j : ℝ)) : ℝ) + 1 := by
    exact_mod_cast binPackingNum_le_add_one_of_agree_ne fun j hj ↦ (hagree j hj).symm
  have h2 : (binPackingNum (fun j ↦ (x' j : ℝ)) : ℝ) ≤
      (binPackingNum (fun j ↦ (x j : ℝ)) : ℝ) + 1 := by
    exact_mod_cast binPackingNum_le_add_one_of_agree_ne hagree
  rw [abs_le]; constructor <;> linarith

/-- Measurability of the bin packing number on `[0, 1]^n`. -/
theorem measurable_binPackingNum {n : ℕ} :
    Measurable
      (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦ (binPackingNum (fun i ↦ (x i : ℝ)) : ℝ)) := by
  have hcan : ∀ k : ℕ,
      MeasurableSet {x : Fin n → Set.Icc (0 : ℝ) 1 | CanPackBins (fun i ↦ (x i : ℝ)) k} :=
    fun k ↦ by
      have hset : {x : Fin n → Set.Icc (0 : ℝ) 1 | CanPackBins (fun i ↦ (x i : ℝ)) k} =
          ⋃ b : Fin n → Fin k, ⋂ j : Fin k,
            {x : Fin n → Set.Icc (0 : ℝ) 1 |
              (∑ i ∈ Finset.univ.filter (fun i ↦ b i = j), (x i : ℝ)) ≤ 1} := by
        ext x; simp [CanPackBins]
      rw [hset]
      refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iInter fun j ↦ ?_
      exact measurableSet_le
        (Finset.measurable_sum _ fun i _ ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
        measurable_const
  have hnat : Measurable (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦
      binPackingNum (fun i ↦ (x i : ℝ))) := by
    intro s _
    rw [show (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦ binPackingNum (fun i ↦ (x i : ℝ))) ⁻¹' s =
      ⋃ m ∈ s, (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦
        binPackingNum (fun i ↦ (x i : ℝ))) ⁻¹' {m} by ext x; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ ?_
    have hfiber : (fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦
        binPackingNum (fun i ↦ (x i : ℝ))) ⁻¹' {m} =
        {x | CanPackBins (fun i ↦ (x i : ℝ)) m} ∩
          ⋂ k : Fin m, {x | CanPackBins (fun i ↦ (x i : ℝ)) k}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hm
        refine ⟨hm ▸ canPackBins_binPackingNum (fun i ↦ (x i).2.2), fun k hk ↦ ?_⟩
        have hle : binPackingNum (fun i ↦ (x i : ℝ)) ≤ k := by
          rw [binPackingNum_def]; exact Nat.sInf_le hk
        omega
      · rintro ⟨hm, hlt⟩
        have hle : binPackingNum (fun i ↦ (x i : ℝ)) ≤ m := by
          rw [binPackingNum_def]; exact Nat.sInf_le hm
        have hge : m ≤ binPackingNum (fun i ↦ (x i : ℝ)) := by
          by_contra h
          push Not at h
          exact hlt ⟨binPackingNum (fun i ↦ (x i : ℝ)), h⟩
            (canPackBins_binPackingNum (fun i ↦ (x i).2.2))
        omega
    rw [hfiber]; exact (hcan m).inter (MeasurableSet.iInter fun k ↦ (hcan k).compl)
  exact Measurable.of_discrete.comp hnat

/-- Variance bound for the optimal bin packing number of `n` independent items in `[0, 1]`:
`Var[binPackingNum; Measure.pi μ] ≤ n / 4`. -/
theorem binPackingNum_variance_le {n : ℕ}
    (μ : ∀ _ : Fin n, Measure (Set.Icc (0 : ℝ) 1))
    [∀ i, IsProbabilityMeasure (μ i)] :
    Var[fun x : Fin n → Set.Icc (0 : ℝ) 1 ↦
      (binPackingNum (fun i ↦ (x i : ℝ)) : ℝ); Measure.pi μ] ≤ (n : ℝ) / 4 := by
  have h := boundedDiff_variance_le_quarter_sum_sq μ measurable_binPackingNum
    binPackingNum_hasBoundedDifferences
  simpa [div_eq_mul_inv, mul_comm] using h

end BinPacking

section KernelDensityError

/-- `L¹` estimation error of the kernel density estimator with kernel `K`, bandwidth `h`, and
target density `f₀` evaluated at sample `x : Fin n → ℝ`. -/
noncomputable def kdeL1Error {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (f₀ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ t : ℝ, |(1 / ((n : ℝ) * h)) * (∑ i : Fin n, K ((t - x i) / h)) - f₀ t|

/-- Definitional expansion of `kdeL1Error`. -/
theorem kdeL1Error_def {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (f₀ : ℝ → ℝ) :
    kdeL1Error K h f₀ =
      fun x : Fin n → ℝ ↦
        ∫ t : ℝ, |(1 / ((n : ℝ) * h)) * (∑ i : Fin n, K ((t - x i) / h)) - f₀ t| := by rfl

/-- Pointwise evaluation of `kdeL1Error`. -/
@[simp, grind =]
theorem kdeL1Error_apply {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (f₀ : ℝ → ℝ) (x : Fin n → ℝ) :
    kdeL1Error K h f₀ x =
      ∫ t : ℝ, |(1 / ((n : ℝ) * h)) * (∑ i : Fin n, K ((t - x i) / h)) - f₀ t| := by rfl

private lemma integrable_kernel_shift_scale {K : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hK : Integrable K volume) (a : ℝ) :
    Integrable (fun t : ℝ ↦ K ((t - a) / h)) volume := by
  have h2 : Integrable (fun t : ℝ ↦ K (h⁻¹ * (t - a))) volume :=
    (hK.comp_mul_left' (inv_ne_zero hh.ne')).comp_sub_right a
  simpa only [div_eq_inv_mul] using h2

private lemma integral_abs_kernel_shift_scale {K : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ t : ℝ, |K ((t - a) / h)| = h * ∫ u : ℝ, |K u| := by
  have h1 : (fun t : ℝ ↦ |K ((t - a) / h)|) = fun t ↦ |K (h⁻¹ * (t - a))| := by
    ext t; rw [div_eq_inv_mul]
  rw [h1, integral_sub_right_eq_self (fun t : ℝ ↦ |K (h⁻¹ * t)|) a,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ |K u|) h⁻¹,
    inv_inv, abs_of_pos hh, smul_eq_mul]

/-- The kernel density `L¹` estimation error has bounded differences with constants
`(2 / n) * ∫ |K u| du`. -/
theorem kdeL1Error_hasBoundedDifferences {n : ℕ} (hn : 0 < n) {K f₀ : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hK : Integrable K volume) (hf₀ : Integrable f₀ volume) :
    HasBoundedDifferences (kdeL1Error K h f₀) (fun _ : Fin n ↦ (2 / (n : ℝ)) * ∫ u : ℝ, |K u|) := by
  rw [hasBoundedDifferences_iff]
  intro i₀ x x' hagree
  set c : ℝ := 1 / ((n : ℝ) * h)
  have hc_pos : 0 < c := by positivity
  set g : (Fin n → ℝ) → ℝ → ℝ := fun z t ↦ c * (∑ i : Fin n, K ((t - z i) / h)) - f₀ t
  have hg_int : ∀ z : Fin n → ℝ, Integrable (g z) volume := fun z ↦
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_kernel_shift_scale hh hK (z i)).const_mul c).sub hf₀
  have hdiff_eq : ∀ t : ℝ, g x t - g x' t =
      c * (K ((t - x i₀) / h) - K ((t - x' i₀) / h)) := fun t ↦ by
    have hsum : (∑ i : Fin n, K ((t - x i) / h)) - (∑ i : Fin n, K ((t - x' i) / h)) =
        K ((t - x i₀) / h) - K ((t - x' i₀) / h) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hagree j hj, sub_self])
          (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)]
    calc g x t - g x' t
        = c * ((∑ i : Fin n, K ((t - x i) / h)) - (∑ i : Fin n, K ((t - x' i) / h))) := by
          simp only [g]; ring
      _ = c * (K ((t - x i₀) / h) - K ((t - x' i₀) / h)) := by rw [hsum]
  have hbound : ∀ t : ℝ, |(|g x t| - |g x' t|)| ≤
      c * (|K ((t - x i₀) / h)| + |K ((t - x' i₀) / h)|) := fun t ↦ by
    calc |(|g x t| - |g x' t|)| ≤ |g x t - g x' t| := abs_abs_sub_abs_le (g x t) (g x' t)
      _ = |c * (K ((t - x i₀) / h) - K ((t - x' i₀) / h))| := by rw [hdiff_eq t]
      _ = c * |K ((t - x i₀) / h) - K ((t - x' i₀) / h)| := by
          rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ c * (|K ((t - x i₀) / h)| + |K ((t - x' i₀) / h)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hc_pos.le
  have hrhs_int : Integrable (fun t : ℝ ↦ c * (|K ((t - x i₀) / h)| + |K ((t - x' i₀) / h)|))
      volume :=
    (((integrable_kernel_shift_scale hh hK (x i₀)).abs).add
      ((integrable_kernel_shift_scale hh hK (x' i₀)).abs)).const_mul c
  have h1 : |kdeL1Error K h f₀ x - kdeL1Error K h f₀ x'| =
      |∫ t : ℝ, (|g x t| - |g x' t|)| := by
    simp only [kdeL1Error_apply, g, c]
    rw [integral_sub (hg_int x).abs (hg_int x').abs]
  calc |kdeL1Error K h f₀ x - kdeL1Error K h f₀ x'|
      = |∫ t : ℝ, (|g x t| - |g x' t|)| := h1
    _ ≤ ∫ t : ℝ, |(|g x t| - |g x' t|)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ |g x t| - |g x' t|)
    _ ≤ ∫ t : ℝ, c * (|K ((t - x i₀) / h)| + |K ((t - x' i₀) / h)|) :=
        integral_mono ((hg_int x).abs.sub (hg_int x').abs).abs hrhs_int hbound
    _ = c * ((∫ t : ℝ, |K ((t - x i₀) / h)|) + (∫ t : ℝ, |K ((t - x' i₀) / h)|)) := by
        rw [integral_const_mul, integral_add (integrable_kernel_shift_scale hh hK (x i₀)).abs
          (integrable_kernel_shift_scale hh hK (x' i₀)).abs]
    _ = c * (h * (∫ u : ℝ, |K u|) + h * (∫ u : ℝ, |K u|)) := by
        rw [integral_abs_kernel_shift_scale hh (x i₀), integral_abs_kernel_shift_scale hh (x' i₀)]
    _ = (2 / (n : ℝ)) * ∫ u : ℝ, |K u| := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hh' : h ≠ 0 := hh.ne'
        simp only [c]; field_simp; ring

/-- Measurability of the kernel density `L¹` estimation error for measurable `K` and `f₀`. -/
theorem measurable_kdeL1Error {n : ℕ} {K f₀ : ℝ → ℝ} (h : ℝ)
    (hK : Measurable K) (hf₀ : Measurable f₀) :
    Measurable (kdeL1Error (n := n) K h f₀) := by
  rw [kdeL1Error_def]
  have hsum : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin n, K ((p.2 - p.1 i) / h)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ by
      have harg : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ (p.2 - p.1 i) / h) := by fun_prop
      exact hK.comp harg
  have hjoint : Measurable (fun p : (Fin n → ℝ) × ℝ ↦
      |(1 / ((n : ℝ) * h)) * (∑ i : Fin n, K ((p.2 - p.1 i) / h)) - f₀ p.2|) :=
    continuous_abs.measurable.comp
      ((measurable_const.mul hsum).sub (hf₀.comp measurable_snd))
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- Variance bound for the kernel density `L¹` estimation error:
`Var[kdeL1Error K h f₀; Measure.pi μ] ≤ (∫ |K u| du) ^ 2 / n`. -/
theorem kdeL1Error_variance_le {n : ℕ} (hn : 0 < n)
    (μ : ∀ _ : Fin n, Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {K f₀ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hKm : Measurable K) (hK : Integrable K volume)
    (hf₀m : Measurable f₀) (hf₀ : Integrable f₀ volume) :
    Var[kdeL1Error K h f₀; Measure.pi μ] ≤ (∫ u : ℝ, |K u|) ^ 2 / (n : ℝ) := by
  have hle := boundedDiff_variance_le_quarter_sum_sq μ (measurable_kdeL1Error h hKm hf₀m)
    (kdeL1Error_hasBoundedDifferences hn hh hK hf₀)
  have hsum : (1 / 4 : ℝ) * ∑ _ : Fin n, ((2 / (n : ℝ)) * ∫ u : ℝ, |K u|) ^ 2 =
      (∫ u : ℝ, |K u|) ^ 2 / (n : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  exact hle.trans_eq hsum

end KernelDensityError

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity and strict-positivity witness for the Efron--Stein--Steele suite:
exact evaluations of `lcsLen` and `binPackingNum`, together with a strictly positive variance
product-measure example on `Fin 2 → Bool` satisfying `efronStein_resampled_eq`. -/
theorem exists_efronStein_steele_witness :
    lcsLen ![true, false] ![true, false] = 2 ∧
    lcsLen ![true, true] ![false, false] = 0 ∧
    binPackingNum ![(3 / 5 : ℝ), 3 / 5] = 2 ∧
    binPackingNum ![(2 / 5 : ℝ), 2 / 5] = 1 ∧
    ∃ (μ : ∀ _ : Fin 2, Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (f : (Fin 2 → Bool) → ℝ),
      Measurable f ∧ MemLp f 2 (Measure.pi μ) ∧
      0 < Var[f; Measure.pi μ] ∧
      ∑ i : Fin 2, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ =
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∫ x, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂μ i
          ∂Measure.pi μ := by
  have hlcs2 : lcsLen ![true, false] ![true, false] = 2 := by
    apply le_antisymm
    · exact (lcsLen_le_min _ _).trans (by decide)
    · exact le_lcsLen_of_hasCommonSubseq ⟨RelEmbedding.refl _, RelEmbedding.refl _, fun _ ↦ rfl⟩
  have hlcs0 : lcsLen ![true, true] ![false, false] = 0 := by
    by_contra hne
    have hpos : 0 < lcsLen ![true, true] ![false, false] := Nat.pos_of_ne_zero hne
    obtain ⟨φ, ψ, hEq⟩ := hasCommonSubseq_lcsLen ![true, true] ![false, false]
    have h0 := hEq ⟨0, hpos⟩
    have hL : ∀ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := fun j ↦ by
      fin_cases j <;> rfl
    have hR : ∀ j : Fin 2, (![false, false] : Fin 2 → Bool) j = false := fun j ↦ by
      fin_cases j <;> rfl
    rw [hL, hR] at h0; exact Bool.noConfusion h0
  have hbin2 : binPackingNum ![(3 / 5 : ℝ), 3 / 5] = 2 := by
    apply le_antisymm
    · exact binPackingNum_le_card fun i ↦ by fin_cases i <;> norm_num
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hb⟩ := canPackBins_binPackingNum (x := ![(3 / 5 : ℝ), 3 / 5])
        fun i ↦ by fin_cases i <;> norm_num
      have hcard : binPackingNum ![(3 / 5 : ℝ), 3 / 5] = 0 ∨
          binPackingNum ![(3 / 5 : ℝ), 3 / 5] = 1 := by omega
      rcases hcard with h0 | h1
      · exact Fin.elim0 (h0 ▸ b 0)
      · have h0eq : b 0 = b 1 := by
          have := (b 0).isLt; have := (b 1).isLt; ext; omega
        have hsum := hb (b 0)
        have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ b i = b 0) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases i
          · rfl
          · exact h0eq.symm
        rw [hfilt, Fin.sum_univ_two] at hsum; norm_num at hsum
  have hbin1 : binPackingNum ![(2 / 5 : ℝ), 2 / 5] = 1 := by
    apply le_antisymm
    · rw [binPackingNum_def]
      refine Nat.sInf_le ⟨fun _ ↦ 0, fun j ↦ ?_⟩
      fin_cases j
      have hfilt : Finset.univ.filter (fun _ : Fin 2 ↦ (0 : Fin 1) = ⟨0, by decide⟩) =
          Finset.univ := by ext i; simp
      change (∑ i ∈ Finset.univ.filter (fun _ : Fin 2 ↦ (0 : Fin 1) = ⟨0, by decide⟩),
        (![(2 / 5 : ℝ), 2 / 5] i)) ≤ 1
      rw [hfilt, Fin.sum_univ_two]; norm_num
    · by_contra hlt
      push Not at hlt
      have h0 : binPackingNum ![(2 / 5 : ℝ), 2 / 5] = 0 := by omega
      obtain ⟨b, _⟩ := canPackBins_binPackingNum (x := ![(2 / 5 : ℝ), 2 / 5])
        fun i ↦ by fin_cases i <;> norm_num
      exact Fin.elim0 (h0 ▸ b 0)
  refine ⟨hlcs2, hlcs0, hbin2, hbin1, ?_⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : ∀ _ : Fin 2, Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
  have hf : Measurable f := Measurable.of_discrete
  have hL : MemLp f 2 (Measure.pi μ) := by
    refine MemLp.of_bound hf.aestronglyMeasurable 2 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [f]; cases x 0 <;> cases x 1 <;> norm_num
  have hvar_pos : 0 < Var[f; Measure.pi μ] := by
    have hsing : ∀ b : Bool, (bernoulliMeasure true false p {b}).toReal = (1 / 2 : ℝ) := fun b ↦ by
      cases b
      · simp [bernoulliMeasure, p]; norm_num
      · simp [bernoulliMeasure, p]
    have hpi_sing : ∀ x : Fin 2 → Bool, (Measure.pi μ {x}).toReal = (1 / 4 : ℝ) := fun x ↦ by
      rw [Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_two]
      simp only [μ, hsing]; norm_num
    have hsum_bool : ∀ g : (Fin 2 → Bool) → ℝ,
        ∑ x : Fin 2 → Bool, g x =
          g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := fun g ↦ by
      let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
        { toFun := fun q ↦ ![q.1, q.2]
          invFun := fun x ↦ (x 0, x 1)
          left_inv := fun q ↦ by cases q; rfl
          right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring
    have hint1 : ∫ x, f x ∂Measure.pi μ = 1 := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Measure.real, hpi_sing, smul_eq_mul, hsum_bool,
        f, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hint2 : ∫ x, (f x) ^ 2 ∂Measure.pi μ = 3 / 2 := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Measure.real, hpi_sing, smul_eq_mul, hsum_bool,
        f, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hvar : Var[f; Measure.pi μ] = 1 / 2 := by
      rw [variance_eq_sub hL]
      change (∫ x, (f x) ^ 2 ∂Measure.pi μ) - (∫ x, f x ∂Measure.pi μ) ^ 2 = 1 / 2
      rw [hint1, hint2]; norm_num
    linarith
  exact ⟨μ, inferInstance, f, hf, hL, hvar_pos, efronStein_resampled_eq μ hf hL⟩

end Witnesses

end ProbabilityTheory.ProductEntropyMethod
