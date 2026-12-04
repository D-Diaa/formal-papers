/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Statistics.Sequential.EProcess

import Mathlib.Probability.Distributions.Bernoulli
import PaperLib.Probability.PacBayes.Basic
import PaperLib.Statistics.CoinBetting.MixtureMartingale
import PaperLib.Statistics.Sequential.ConfidenceSequence
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Time-Uniform PAC-Bayes Supermartingale and Cumulant Inequalities

This module develops time-uniform anytime-valid PAC-Bayes inequalities for families of
supermartingales and exponential cumulant processes on general filtered probability spaces,
combining prior-mixture test supermartingales, Ville's maximal inequality, and the
Donsker–Varadhan variational formula. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Prior-mixture test supermartingales and anytime-valid bounds**: for a jointly measurable
  family `Q : ℕ → Θ → Ω → ℝ` of nonnegative `(ℱ, P)`-supermartingales with `∫ ω, Q 0 θ ω ∂P ≤ 1`,
  the prior integral process `n ω ↦ ∫ θ, Q n θ ω ∂ν` is a test supermartingale
  (`isTestSupermartingale_integral_prior`), `θ ↦ Q n θ ω` is `ν`-integrable simultaneously for
  all `n` for `P`-a.e. `ω` (`ae_integrable_prior_of_isTestSupermartingale`), and for every
  `0 < α` there is a measurable event `E` with `1 - α ≤ P.real E` on which `∫ θ, Q n θ ω ∂ν ≤
  1 / α` and `ν`-integrability hold simultaneously for all `n`
  (`exists_event_forall_integral_prior_le`).
- **Master time-uniform PAC-Bayes supermartingale inequalities**: on the event `E` above,
  simultaneously for all `ω ∈ E`, all times `n`, and all probability measures `ρ` on `Θ` with
  `klDiv ρ ν ≠ ∞`, `∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α)` in
  both the nonnegative (`pacBayes_supermartingale_of_nonneg`) and strictly positive
  (`pacBayes_supermartingale`) regimes, together with a shifted `n ≥ 1` variant
  (`pacBayes_supermartingale_from_one`).
- **Multiplicative test supermartingales and cumulant PAC-Bayes bounds**: finite products of
  nonnegative `ℱ (k + 1)`-measurable factors `Y k` with `P[Y k | ℱ k] ≤ᵐ[P] 1` form test
  supermartingales without auxiliary product-integrability assumptions
  (`isTestSupermartingale_prod_nonneg`, `isTestSupermartingale_prod_nonneg_Icc`), yielding
  exponential cumulant test supermartingales (`isTestSupermartingale_expProd`) and time-uniform
  PAC-Bayes cumulant inequalities (`pacBayes_cumulant_supermartingale`,
  `pacBayes_cumulant_supermartingale_of_exp_sub`,
  `pacBayes_cumulant_supermartingale_integral_sum`,
  `pacBayes_cumulant_supermartingale_integral_sum_of_exp_sub`).

## Main results

- `PaperLib.ProbabilityTheory.isTestSupermartingale_integral_prior`
- `PaperLib.ProbabilityTheory.ae_integrable_prior_of_isTestSupermartingale`
- `PaperLib.ProbabilityTheory.exists_event_forall_integral_prior_le`
- `PaperLib.ProbabilityTheory.pacBayes_supermartingale_of_nonneg`
- `PaperLib.ProbabilityTheory.pacBayes_supermartingale`
- `PaperLib.ProbabilityTheory.pacBayes_supermartingale_from_one`
- `PaperLib.ProbabilityTheory.isTestSupermartingale_prod_nonneg`
- `PaperLib.ProbabilityTheory.isTestSupermartingale_prod_nonneg_Icc`
- `PaperLib.ProbabilityTheory.isTestSupermartingale_expProd`
- `PaperLib.ProbabilityTheory.pacBayes_cumulant_supermartingale_integral_sum_of_exp_sub`
- `PaperLib.ProbabilityTheory.pacBayes_cumulant_supermartingale_of_exp_sub`
- `PaperLib.ProbabilityTheory.pacBayes_cumulant_supermartingale`
- `PaperLib.ProbabilityTheory.pacBayes_cumulant_supermartingale_integral_sum`

## References

- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.
- O. Kallenberg, *Foundations of Modern Probability* (2021), 3rd ed., Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
- S. R. Howard, A. Ramdas, J. McAuliffe, and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences* (2021), The Annals of Statistics 49(2), 1055-1080,
  doi:10.1214/20-aos1991.
- A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer, *Game-Theoretic Statistics and Safe
  Anytime-Valid Inference* (2023), Statistical Science 38(4), 576-601, doi:10.1214/23-sts894.

## Tags

PAC-Bayes, test supermartingale, e-process, Donsker-Varadhan, Ville inequality, cumulant inequality
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Prior-Mixture Test Supermartingales and Finite-Integral Events -/

section PriorIntegral

private lemma measurable_slice_left {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {f : Θ → Ω → ℝ} (hf : Measurable[mΘ.prod mΩ] (Function.uncurry f))
    (ω : Ω) : Measurable (fun θ ↦ f θ ω) := by
  let _ : MeasurableSpace Ω := mΩ
  exact hf.comp (measurable_id.prodMk measurable_const)

private lemma measurable_slice_right {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {f : Θ → Ω → ℝ} (hf : Measurable[mΘ.prod mΩ] (Function.uncurry f))
    (θ : Θ) : Measurable[mΩ] (fun ω ↦ f θ ω) := by
  let _ : MeasurableSpace Ω := mΩ
  exact hf.comp (measurable_const.prodMk measurable_id)

private lemma integral_prior_eq_mixtureProcess {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} (ν : Measure Θ) {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω) :
    (fun n ω ↦ ∫ θ, Q n θ ω ∂ν) = mixtureProcess ν (fun θ n ω ↦ Q n θ ω) := by
  ext n ω
  have hslice : Measurable (fun θ ↦ Q n θ ω) := measurable_slice_left (hQ_meas n) ω
  have hnn : 0 ≤ᵐ[ν] fun θ ↦ Q n θ ω := Eventually.of_forall (hQ_nn n · ω)
  by_cases htop : mixtureLProcess ν (fun θ n ω ↦ Q n θ ω) n ω = ⊤
  · have hnot_int : ¬ Integrable (fun θ ↦ Q n θ ω) ν := by
      rw [← lintegral_ofReal_ne_top_iff_integrable hslice.aestronglyMeasurable hnn]
      exact not_not.mpr htop
    rw [integral_undef hnot_int, mixtureProcess_apply, htop, ENNReal.toReal_top]
  · have hint : Integrable (fun θ ↦ Q n θ ω) ν :=
      (lintegral_ofReal_ne_top_iff_integrable hslice.aestronglyMeasurable hnn).mp htop
    rw [mixtureProcess_apply, mixtureLProcess_apply,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg (hQ_nn n · ω))]

private lemma integrable_prior_of_mixtureLProcess_ne_top {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} (ν : Measure Θ) {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω) {n : ℕ} {ω : Ω}
    (hfin : mixtureLProcess ν (fun θ n ω ↦ Q n θ ω) n ω ≠ ⊤) :
    Integrable (fun θ ↦ Q n θ ω) ν :=
  (lintegral_ofReal_ne_top_iff_integrable
    (measurable_slice_left (hQ_meas n) ω).aestronglyMeasurable
    (Eventually.of_forall (hQ_nn n · ω))).mp hfin

private lemma isTestSupermartingale_family {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {Q : ℕ → Θ → Ω → ℝ}
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1) (θ : Θ) :
    IsTestSupermartingale (fun n ω ↦ Q n θ ω) ℱ P :=
  ⟨hQ_sup θ, fun n ↦ Eventually.of_forall (hQ_nn n θ), hQ_init θ⟩

/-- The prior integral process `n ω ↦ ∫ θ, Q n θ ω ∂ν` of a jointly measurable family of
nonnegative `(ℱ, P)`-supermartingales with `∫ ω, Q 0 θ ω ∂P ≤ 1` is a test supermartingale on
`(Ω, ℱ, P)`. -/
theorem isTestSupermartingale_integral_prior {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ ∫ θ, Q n θ ω ∂ν) ℱ P := by
  rw [integral_prior_eq_mixtureProcess ν hQ_meas hQ_nn]
  exact isTestSupermartingale_mixtureProcess hQ_meas
    (isTestSupermartingale_family hQ_nn hQ_sup hQ_init)

/-- For `P`-almost every `ω`, the slice `θ ↦ Q n θ ω` is `ν`-integrable simultaneously for every
time `n : ℕ`. -/
theorem ae_integrable_prior_of_isTestSupermartingale {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, Integrable (fun θ ↦ Q n θ ω) ν := by
  have hM := isTestSupermartingale_family hQ_nn hQ_sup hQ_init
  filter_upwards [ae_forall_mixtureLProcess_ne_top (π := ν) hQ_meas hM] with ω hfin n
  exact integrable_prior_of_mixtureLProcess_ne_top ν hQ_meas hQ_nn (hfin n)

/-- Anytime-valid level-`α` finite-integral event for the prior mixture: for any `0 < α`, there
exists a measurable event `E` with `1 - α ≤ P.real E` such that simultaneously for all `ω ∈ E`
and all `n : ℕ`, `θ ↦ Q n θ ω` is `ν`-integrable and `∫ θ, Q n θ ω ∂ν ≤ 1 / α`. -/
theorem exists_event_forall_integral_prior_le {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, Integrable (fun θ ↦ Q n θ ω) ν ∧ ∫ θ, Q n θ ω ∂ν ≤ 1 / α := by
  have hM := isTestSupermartingale_family hQ_nn hQ_sup hQ_init
  let M : Θ → ℕ → Ω → ℝ := fun θ n ω ↦ Q n θ ω
  let E : Set Ω := {ω | ∀ n : ℕ, mixtureLProcess ν M n ω ≤ ENNReal.ofReal (1 / α)}
  have hE_meas : MeasurableSet E :=
    measurableSet_forall_mixtureLProcess_le (π := ν) hQ_meas (ENNReal.ofReal (1 / α))
  have hE_prob : 1 - α ≤ P.real E :=
    one_sub_le_measureReal_forall_mixtureLProcess_le (π := ν) hQ_meas hM hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω n ↦ ?_⟩
  have hle : mixtureLProcess ν M n ω ≤ ENNReal.ofReal (1 / α) := hω n
  have hfin : mixtureLProcess ν M n ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hint := integrable_prior_of_mixtureLProcess_ne_top ν hQ_meas hQ_nn hfin
  have heq : ∫ θ, Q n θ ω ∂ν = (mixtureLProcess ν M n ω).toReal := by
    have := congrFun (congrFun (integral_prior_eq_mixtureProcess ν hQ_meas hQ_nn) n) ω
    simpa [M, mixtureProcess_apply] using this
  have hbound : ∫ θ, Q n θ ω ∂ν ≤ 1 / α := by
    rw [heq, ← ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact ⟨hint, hbound⟩

end PriorIntegral

/-! ### 2. Time-Uniform PAC-Bayes Supermartingale Master Inequalities -/

section PacBayesSupermartingale

private lemma abs_log_add_le_of_pos {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    |Real.log (x + ε)| ≤ |Real.log x| + Real.log (1 + ε) := by
  have hlog_1ε : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ Real.log (x + ε) := Real.log_le_log hx (by linarith)
  rcases le_total x 1 with hx1 | hx1
  · have hup : Real.log (x + ε) ≤ Real.log (1 + ε) :=
      Real.log_le_log (by linarith) (by linarith)
    have habs : |Real.log (x + ε)| ≤ max |Real.log x| |Real.log (1 + ε)| :=
      abs_le_max_abs_abs hlog_le hup
    rw [abs_of_nonneg hlog_1ε] at habs
    exact habs.trans (max_le_add_of_nonneg (abs_nonneg _) hlog_1ε)
  · have hx_pos_log : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hf_nonneg : 0 ≤ Real.log (x + ε) := hx_pos_log.trans hlog_le
    have hprod : x + ε ≤ x * (1 + ε) := by nlinarith
    have hup : Real.log (x + ε) ≤ Real.log x + Real.log (1 + ε) := by
      calc Real.log (x + ε) ≤ Real.log (x * (1 + ε)) :=
            Real.log_le_log (by linarith) hprod
        _ = Real.log x + Real.log (1 + ε) := Real.log_mul hx.ne' (by linarith)
    rw [abs_of_nonneg hf_nonneg, abs_of_nonneg hx_pos_log]
    exact hup

/-- **Time-uniform PAC-Bayes supermartingale master inequality (nonnegative regime)**: for a
jointly measurable family of nonnegative `(ℱ, P)`-supermartingales `Q : ℕ → Θ → Ω → ℝ` with
`∫ ω, Q 0 θ ω ∂P ≤ 1` for all `θ`, and any `0 < α`, there exists a measurable event `E` with
`1 - α ≤ P.real E` such that simultaneously for all `ω ∈ E`, all `n : ℕ`, and all probability
measures `ρ` on `Θ` with `klDiv ρ ν ≠ ∞`, `0 < Q n θ ω` `ρ`-a.e., and
`Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ`,
`∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_supermartingale_of_nonneg {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_nn : ∀ n θ ω, 0 ≤ Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ → (∀ᵐ θ ∂ρ, 0 < Q n θ ω) →
        Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ →
        ∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    exists_event_forall_integral_prior_le ν hQ_meas hQ_nn hQ_sup hQ_init hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω n ρ _ hkl hρ_pos hlog_int ↦ ?_⟩
  obtain ⟨hQ_int, hQ_le⟩ := hE_bd ω hω n
  have hslice : Measurable (fun θ ↦ Q n θ ω) := measurable_slice_left (hQ_meas n) ω
  have hstep : ∀ ε ∈ Set.Ioi (0 : ℝ),
      ∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α + ε) := by
    intro ε (hε : 0 < ε)
    let fε : Θ → ℝ := fun θ ↦ Real.log (Q n θ ω + ε)
    have hfε_meas : Measurable fε := (hslice.add measurable_const).log
    have hfε_int : Integrable fε ρ := by
      refine (hlog_int.norm.add (integrable_const (Real.log (1 + ε)))).mono'
        hfε_meas.aestronglyMeasurable ?_
      filter_upwards [hρ_pos] with θ hθ
      simpa only [Real.norm_eq_abs, Pi.add_apply, fε] using abs_log_add_le_of_pos hθ hε
    have hexp_eq : (fun θ ↦ Real.exp (fε θ)) = fun θ ↦ Q n θ ω + ε := by
      ext θ; exact Real.exp_log (by linarith [hQ_nn n θ ω])
    have hexp_int : Integrable (fun θ ↦ Real.exp (fε θ)) ν := by
      rw [hexp_eq]; exact hQ_int.add (integrable_const ε)
    have hexp_int_pos : 0 < ∫ θ, Real.exp (fε θ) ∂ν := by
      rw [hexp_eq]
      calc (0 : ℝ) < ε := hε
        _ = ∫ _ : Θ, ε ∂ν := by simp
        _ ≤ ∫ θ, (Q n θ ω + ε) ∂ν :=
            integral_mono (integrable_const ε) (hQ_int.add (integrable_const ε))
              fun θ ↦ by linarith [hQ_nn n θ ω]
    have hexp_int_le : ∫ θ, Real.exp (fε θ) ∂ν ≤ 1 / α + ε := by
      rw [hexp_eq, integral_add hQ_int (integrable_const ε)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith [hQ_le]
    have hdv := donskerVaradhan_integral_le hfε_int hexp_int hkl
    have hmono : ∫ θ, Real.log (Q n θ ω) ∂ρ ≤ ∫ θ, fε θ ∂ρ := by
      refine integral_mono_ae hlog_int hfε_int ?_
      filter_upwards [hρ_pos] with θ hθ
      exact Real.log_le_log hθ (by linarith)
    have hlog_bd : Real.log (∫ θ, Real.exp (fε θ) ∂ν) ≤ Real.log (1 / α + ε) :=
      Real.log_le_log hexp_int_pos hexp_int_le
    linarith
  have htend : Tendsto (fun ε : ℝ ↦ (klDiv ρ ν).toReal + Real.log (1 / α + ε))
      (𝓝[>] 0) (𝓝 ((klDiv ρ ν).toReal + Real.log (1 / α))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (klDiv ρ ν).toReal + Real.log (1 / α + ε)) 0 := by
      refine continuousAt_const.add ?_
      refine (Real.continuousAt_log ?_).comp (continuousAt_const.add continuousAt_id)
      simpa using (one_div_pos.mpr hα).ne'
    simpa only [add_zero] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hstep)

/-- **Time-uniform PAC-Bayes supermartingale master inequality**: for a jointly measurable family
of strictly positive `(ℱ, P)`-supermartingales `Q : ℕ → Θ → Ω → ℝ` with `∫ ω, Q 0 θ ω ∂P ≤ 1` for
all `θ`, and any `0 < α`, there exists a measurable event `E` with `1 - α ≤ P.real E` such that
simultaneously for all `ω ∈ E`, all `n : ℕ`, and all probability measures `ρ` on `Θ` with
`klDiv ρ ν ≠ ∞` and `Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ`,
`∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_supermartingale {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_pos : ∀ n θ ω, 0 < Q n θ ω)
    (hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P)
    (hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ → Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ →
        ∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_supermartingale_of_nonneg ν hQ_meas (fun n θ ω ↦ (hQ_pos n θ ω).le)
      hQ_sup hQ_init hα
  exact ⟨E, hE_meas, hE_prob, fun ω hω n ρ _ hkl hlog_int ↦
    hE_bd ω hω n ρ hkl (Eventually.of_forall (hQ_pos n · ω)) hlog_int⟩

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij 1)
  le' k := ℱ.le (k + 1)

/-- **Time-uniform PAC-Bayes supermartingale inequality starting from `n ≥ 1`**: if
`Q : ℕ → Θ → Ω → ℝ` is jointly measurable, strictly positive, integrable, and satisfies
`P[fun ω ↦ Q (n + 1) θ ω | ℱ n] ≤ᵐ[P] fun ω ↦ Q n θ ω` for all `n ≥ 1` with
`∫ ω, Q 1 θ ω ∂P ≤ 1`, then for any `0 < α` there exists a measurable event `E` with
`1 - α ≤ P.real E` such that for all `ω ∈ E`, all `n ≥ 1`, and all probability measures `ρ` on
`Θ` with `klDiv ρ ν ≠ ∞` and `Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ`,
`∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_supermartingale_from_one {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Q : ℕ → Θ → Ω → ℝ}
    (hQ_meas : ∀ n ≥ 1, Measurable[mΘ.prod (ℱ n)] (Function.uncurry (Q n)))
    (hQ_pos : ∀ n ≥ 1, ∀ θ ω, 0 < Q n θ ω)
    (hQ_int : ∀ n ≥ 1, ∀ θ, Integrable (fun ω ↦ Q n θ ω) P)
    (hQ_cond : ∀ n ≥ 1, ∀ θ, P[fun ω ↦ Q (n + 1) θ ω | ℱ n] ≤ᵐ[P] fun ω ↦ Q n θ ω)
    (hQ_init : ∀ θ, ∫ ω, Q 1 θ ω ∂P ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ n ≥ 1, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ → Integrable (fun θ ↦ Real.log (Q n θ ω)) ρ →
        ∫ θ, Real.log (Q n θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / α) := by
  let ℱ' := shiftFiltration ℱ
  let Q' : ℕ → Θ → Ω → ℝ := fun k θ ω ↦ Q (k + 1) θ ω
  have hQ'_meas : ∀ k, Measurable[mΘ.prod (ℱ' k)] (Function.uncurry (Q' k)) :=
    fun k ↦ hQ_meas (k + 1) (Nat.succ_pos k)
  have hQ'_pos : ∀ k θ ω, 0 < Q' k θ ω := fun k ↦ hQ_pos (k + 1) (Nat.succ_pos k)
  have hQ'_sup : ∀ θ, Supermartingale (fun k ω ↦ Q' k θ ω) ℱ' P := fun θ ↦
    supermartingale_nat (fun k ↦ (measurable_slice_right (hQ'_meas k) θ).stronglyMeasurable)
      (fun k ↦ hQ_int (k + 1) (Nat.succ_pos k) θ)
      (fun k ↦ hQ_cond (k + 1) (Nat.succ_pos k) θ)
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_supermartingale ν hQ'_meas hQ'_pos hQ'_sup hQ_init hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω n hn ρ _ hkl hlog_int ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hE_bd ω hω k ρ hkl hlog_int

end PacBayesSupermartingale

/-! ### 3. Multiplicative Nonnegative Supermartingales and Cumulant PAC-Bayes Bounds -/

section CumulantSupermartingale

/-- Any sequence of `ℱ (n + 1)`-measurable nonnegative `P`-integrable factors `Y n` satisfying
`P[Y n | ℱ n] ≤ᵐ[P] 1` generates a test supermartingale `n ω ↦ ∏ k ∈ Finset.range n, Y k ω` on
`(Ω, ℱ, P)` without needing auxiliary integrability hypotheses on the products. -/
theorem isTestSupermartingale_prod_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n))
    (hY_nn : ∀ n, 0 ≤ᵐ[P] Y n)
    (hY_int : ∀ n, Integrable (Y n) P)
    (hY_cond : ∀ n, P[Y n | ℱ n] ≤ᵐ[P] 1) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ Finset.range n, Y k ω) ℱ P := by
  have heq : (fun n ω ↦ ∏ k ∈ Finset.range n, Y k ω) = bettingWealthProcess Y 1 1 := by
    ext n ω
    rw [bettingWealthProcess_eq_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  rw [heq]
  refine isTestSupermartingale_bettingWealthProcess hY_meas hY_int
    (fun _ ↦ stronglyMeasurable_const) ?_ (fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one)
    hY_cond
  intro n
  filter_upwards [hY_nn n] with ω hω
  simpa using hω

/-- Indexed-from-1 variant of `isTestSupermartingale_prod_nonneg`: for `Y i` (`i ≥ 1`) that are
`ℱ i`-measurable, `P`-a.e. nonnegative, `P`-integrable, and satisfy `P[Y i | ℱ (i - 1)] ≤ᵐ[P] 1`,
`t ω ↦ ∏ i ∈ Finset.Icc 1 t, Y i ω` is a test supermartingale. -/
theorem isTestSupermartingale_prod_nonneg_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (Y i))
    (hY_nn : ∀ i ≥ 1, 0 ≤ᵐ[P] Y i)
    (hY_int : ∀ i ≥ 1, Integrable (Y i) P)
    (hY_cond : ∀ i ≥ 1, P[Y i | ℱ (i - 1)] ≤ᵐ[P] 1) :
    IsTestSupermartingale (fun t ω ↦ ∏ i ∈ Finset.Icc 1 t, Y i ω) ℱ P := by
  have heq : (fun t ω ↦ ∏ i ∈ Finset.Icc 1 t, Y i ω) =
      fun t ω ↦ ∏ k ∈ Finset.range t, Y (k + 1) ω := by
    ext t ω
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos t), Finset.prod_range_succ, ih]
  rw [heq]
  exact isTestSupermartingale_prod_nonneg (fun k ↦ hY_meas (k + 1) (Nat.succ_pos k))
    (fun k ↦ hY_nn (k + 1) (Nat.succ_pos k)) (fun k ↦ hY_int (k + 1) (Nat.succ_pos k))
    (fun k ↦ hY_cond (k + 1) (Nat.succ_pos k))

private lemma integrable_exp_sub_and_condExp_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f ψ : Ω → ℝ} (hf_meas : StronglyMeasurable[mΩ] f)
    (hψ_meas : StronglyMeasurable[m] ψ)
    (hexp_int : Integrable (fun ω ↦ Real.exp (f ω)) P)
    (hcond : P[fun ω ↦ Real.exp (f ω) | m] ≤ᵐ[P] fun ω ↦ Real.exp (ψ ω)) :
    Integrable (fun ω ↦ Real.exp (f ω - ψ ω)) P ∧
      P[fun ω ↦ Real.exp (f ω - ψ ω) | m] ≤ᵐ[P] 1 := by
  let g : Ω → ℝ := fun ω ↦ Real.exp (f ω - ψ ω)
  have hg_meas : StronglyMeasurable[mΩ] g :=
    Real.continuous_exp.comp_stronglyMeasurable (hf_meas.sub (hψ_meas.mono hm))
  have hg_pos : ∀ ω, 0 < g ω := fun _ ↦ Real.exp_pos _
  -- Step 1: Truncate below via `A k = {-k ≤ ψ}` so `exp (-ψ)` is bounded on `s ∩ A k`.
  let A : ℕ → Set Ω := fun k ↦ {ω | -(k : ℝ) ≤ ψ ω}
  have hA_meas (k : ℕ) : MeasurableSet[m] (A k) :=
    measurableSet_le measurable_const hψ_meas.measurable
  have hA_union : ∀ ω, ∃ k : ℕ, ω ∈ A k := fun ω ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge (-ψ ω)
    exact ⟨k, neg_le.mp hk⟩
  have htrunc_step (s : Set Ω) (hs : MeasurableSet[m] s) (k : ℕ) :
      Integrable ((s ∩ A k).indicator g) P ∧
        ∫ ω, (s ∩ A k).indicator g ω ∂P ≤ P.real s := by
    let w : Ω → ℝ := (s ∩ A k).indicator (fun ω ↦ Real.exp (-ψ ω))
    have hw_meas : StronglyMeasurable[m] w :=
      (Real.continuous_exp.comp_stronglyMeasurable hψ_meas.neg).indicator (hs.inter (hA_meas k))
    have hw_bdd : ∀ ω, ‖w ω‖ ≤ Real.exp k := fun ω ↦ by
      by_cases hω : ω ∈ s ∩ A k
      · simp only [w, Set.indicator_of_mem hω, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.exp_le_exp]
        exact neg_le.mp hω.2
      · simp only [w, Set.indicator_of_notMem hω, norm_zero]
        exact (Real.exp_pos _).le
    have hprod_eq : (s ∩ A k).indicator g = w * fun ω ↦ Real.exp (f ω) := by
      ext ω
      by_cases hω : ω ∈ s ∩ A k
      · simp only [w, g, Set.indicator_of_mem hω, Pi.mul_apply, ← Real.exp_add]
        congr 1; ring
      · simp [w, hω]
    have hprod_int : Integrable (w * fun ω ↦ Real.exp (f ω)) P :=
      hexp_int.bdd_mul (hw_meas.mono hm).aestronglyMeasurable (Eventually.of_forall hw_bdd)
    have hint_ind : Integrable ((s ∩ A k).indicator g) P := hprod_eq ▸ hprod_int
    refine ⟨hint_ind, ?_⟩
    rw [hprod_eq, ← integral_condExp hm (f := w * fun ω ↦ Real.exp (f ω))]
    have hpull := condExp_mul_of_stronglyMeasurable_left hw_meas hprod_int hexp_int
    calc ∫ ω, P[w * fun x ↦ Real.exp (f x) | m] ω ∂P
        = ∫ ω, w ω * P[fun x ↦ Real.exp (f x) | m] ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, (s ∩ A k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          refine integral_mono_ae (integrable_condExp.congr hpull) ?_ ?_
          · exact (integrable_const (1 : ℝ)).indicator (hm _ (hs.inter (hA_meas k)))
          · filter_upwards [hcond] with ω hω
            by_cases hmem : ω ∈ s ∩ A k
            · simp only [w, Set.indicator_of_mem hmem]
              calc Real.exp (-ψ ω) * P[fun x ↦ Real.exp (f x) | m] ω
                  ≤ Real.exp (-ψ ω) * Real.exp (ψ ω) :=
                    mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            · simp [w, hmem]
      _ = P.real (s ∩ A k) := by rw [integral_indicator (hm _ (hs.inter (hA_meas k)))]; simp
      _ ≤ P.real s := measureReal_mono Set.inter_subset_left (measure_ne_top P _)
  -- Step 2: Pass to `lintegral` via monotone convergence to obtain `Integrable g P`.
  have hlint_le (s : Set Ω) (hs : MeasurableSet[m] s) :
      ∫⁻ ω in s, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal (P.real s) := by
    have hind_eq : (fun ω ↦ s.indicator (fun x ↦ ENNReal.ofReal (g x)) ω) =
        fun ω ↦ ENNReal.ofReal (s.indicator g ω) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [← lintegral_indicator (hm s hs), hind_eq]
    have hsup : (fun ω ↦ ENNReal.ofReal (s.indicator g ω)) =
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((s ∩ A k).indicator g ω) := by
      ext ω
      by_cases hω : ω ∈ s
      · obtain ⟨k₀, hk₀⟩ := hA_union ω
        have hmem₀ : ω ∈ s ∩ A k₀ := ⟨hω, hk₀⟩
        rw [Set.indicator_of_mem hω]
        refine le_antisymm (Set.indicator_of_mem hmem₀ g ▸
          le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((s ∩ A k).indicator g ω)) k₀) (iSup_le fun k ↦ ?_)
        by_cases hmem : ω ∈ s ∩ A k
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]; exact bot_le
      · simp [hω, show ∀ k, ω ∉ s ∩ A k from fun _ hk ↦ hω hk.1]
    have hmeas_seq (k : ℕ) :
        Measurable[mΩ] (fun ω ↦ ENNReal.ofReal ((s ∩ A k).indicator g ω)) :=
      (hg_meas.indicator (hm _ (hs.inter (hA_meas k)))).measurable.ennreal_ofReal
    have hmono : Monotone (fun (k : ℕ) ω ↦ ENNReal.ofReal ((s ∩ A k).indicator g ω)) := by
      intro i j hij ω
      dsimp only
      by_cases hi : ω ∈ s ∩ A i
      · have hij' : -(j : ℝ) ≤ -(i : ℝ) := neg_le_neg (Nat.cast_le.2 hij)
        have hi2 : -(i : ℝ) ≤ ψ ω := hi.2
        have hj : ω ∈ s ∩ A j := ⟨hi.1, hij'.trans hi2⟩
        rw [Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hi, ENNReal.ofReal_zero]; exact bot_le
    rw [hsup, lintegral_iSup hmeas_seq hmono]
    refine iSup_le fun k ↦ ?_
    obtain ⟨hk_int, hk_le⟩ := htrunc_step s hs k
    have hk_nn : 0 ≤ᵐ[P] (s ∩ A k).indicator g :=
      Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (hg_pos _).le) ω
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int hk_nn]
    exact ENNReal.ofReal_le_ofReal hk_le
  have hg_int : Integrable g P := by
    refine ⟨hg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ (hg_pos ω).le)).mpr ?_⟩
    simpa only [setLIntegral_univ] using
      (hlint_le Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  -- Step 3: Deduce `P[g | m] ≤ᵐ[P] 1` from set-integral domination over `s ∈ m` on `P.trim hm`.
  have hcond_meas : StronglyMeasurable[m] (P[g | m]) := stronglyMeasurable_condExp
  have hcond_trim : Integrable (P[g | m]) (P.trim hm) := integrable_condExp.trim hm hcond_meas
  have h1_trim : Integrable (fun _ : Ω ↦ (1 : ℝ)) (P.trim hm) := integrable_const 1
  have htrim_le : P[g | m] ≤ᵐ[P.trim hm] (1 : Ω → ℝ) := by
    refine ae_le_of_forall_setIntegral_le hcond_trim h1_trim fun s hs _ ↦ ?_
    change ∫ x in s, P[g | m] x ∂P.trim hm ≤ ∫ _ in s, (1 : ℝ) ∂P.trim hm
    have hconst_meas : StronglyMeasurable[m] fun _ : Ω ↦ (1 : ℝ) := stronglyMeasurable_const
    rw [← setIntegral_trim hm hcond_meas hs, ← setIntegral_trim hm hconst_meas hs,
      setIntegral_condExp hm hg_int hs]
    have hs_set := hlint_le s hs
    have hnn_s : 0 ≤ᵐ[P.restrict s] g := Eventually.of_forall fun _ ↦ (hg_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn hnn_s,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hs_set
    simpa using hs_set
  have hmeas_bad : MeasurableSet[m] {ω | ¬ P[g | m] ω ≤ (1 : ℝ)} :=
    (measurableSet_le hcond_meas.measurable measurable_const).compl
  rw [EventuallyLE, ae_iff]
  rw [EventuallyLE, ae_iff] at htrim_le
  change P {ω | ¬ P[g | m] ω ≤ (1 : ℝ)} = 0
  rwa [← trim_measurableSet_eq hm hmeas_bad]

/-- **Exponential cumulant test supermartingale**: if `f i` is `ℱ i`-measurable, `ψ i` is
`ℱ (i - 1)`-measurable, `exp (f i)` is `P`-integrable, and
`P[fun ω ↦ exp (f i ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ exp (ψ i ω)` for all `i ≥ 1`, then
`t ω ↦ ∏ i ∈ Finset.Icc 1 t, Real.exp (f i ω - ψ i ω)` is a test supermartingale on `(Ω, ℱ, P)`.
-/
theorem isTestSupermartingale_expProd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {f ψ : ℕ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (f i))
    (hψ_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (ψ i))
    (hexp_int : ∀ i ≥ 1, Integrable (fun ω ↦ Real.exp (f i ω)) P)
    (hcond : ∀ i ≥ 1, P[fun ω ↦ Real.exp (f i ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ Real.exp (ψ i ω)) :
    IsTestSupermartingale (fun t ω ↦ ∏ i ∈ Finset.Icc 1 t, Real.exp (f i ω - ψ i ω)) ℱ P := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ Real.exp (f i ω - ψ i ω)
  have hY_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (Y i) := fun i hi ↦
    Real.continuous_exp.comp_stronglyMeasurable
      ((hf_meas i hi).sub ((hψ_meas i hi).mono (ℱ.mono (Nat.sub_le i 1))))
  have hY_nn : ∀ i ≥ 1, 0 ≤ᵐ[P] Y i := fun _ _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hpair (i : ℕ) (hi : i ≥ 1) := integrable_exp_sub_and_condExp_le_one (ℱ.le (i - 1))
    ((hf_meas i hi).mono (ℱ.le i)) (hψ_meas i hi) (hexp_int i hi) (hcond i hi)
  exact isTestSupermartingale_prod_nonneg_Icc hY_meas hY_nn (fun i hi ↦ (hpair i hi).1)
    (fun i hi ↦ (hpair i hi).2)

private lemma measurable_expProd_Icc {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {f ψ : ℕ → Θ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ i)] (Function.uncurry (f i)))
    (hψ_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ (i - 1))] (Function.uncurry (ψ i))) :
    ∀ t, Measurable[mΘ.prod (ℱ t)]
      (Function.uncurry fun θ ω ↦ ∏ i ∈ Finset.Icc 1 t, Real.exp (f i θ ω - ψ i θ ω)) := by
  intro t
  induction t with
  | zero =>
    have heq : (Function.uncurry fun (θ : Θ) (ω : Ω) ↦
        ∏ i ∈ Finset.Icc 1 0, Real.exp (f i θ ω - ψ i θ ω)) = fun _ ↦ 1 := by
      ext ⟨θ, ω⟩; simp
    let _ : MeasurableSpace (Θ × Ω) := mΘ.prod (ℱ 0)
    rw [heq]
    exact measurable_const
  | succ t ih =>
    have hstep_meas : Measurable[mΘ.prod (ℱ (t + 1))]
        (Function.uncurry fun θ ω ↦ Real.exp (f (t + 1) θ ω - ψ (t + 1) θ ω)) := by
      let _ : MeasurableSpace Ω := ℱ (t + 1)
      have hf' := hf_meas (t + 1) (Nat.succ_pos t)
      have hψ' := (hψ_meas (t + 1) (Nat.succ_pos t)).mono
        (MeasurableSpace.prod_mono le_rfl (ℱ.mono t.le_succ)) le_rfl
      exact (hf'.sub hψ').exp
    have hprev_meas : Measurable[mΘ.prod (ℱ (t + 1))]
        (Function.uncurry fun θ ω ↦ ∏ i ∈ Finset.Icc 1 t, Real.exp (f i θ ω - ψ i θ ω)) :=
      ih.mono (MeasurableSpace.prod_mono le_rfl (ℱ.mono t.le_succ)) le_rfl
    have heq : (Function.uncurry fun θ ω ↦
        ∏ i ∈ Finset.Icc 1 (t + 1), Real.exp (f i θ ω - ψ i θ ω)) =
        fun p : Θ × Ω ↦
          (∏ i ∈ Finset.Icc 1 t, Real.exp (f i p.1 p.2 - ψ i p.1 p.2)) *
            Real.exp (f (t + 1) p.1 p.2 - ψ (t + 1) p.1 p.2) := by
      ext ⟨θ, ω⟩
      change (∏ i ∈ Finset.Icc 1 (t + 1), Real.exp (f i θ ω - ψ i θ ω)) = _
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos t)]
    let _ : MeasurableSpace Ω := ℱ (t + 1)
    rw [heq]
    exact hprev_meas.mul hstep_meas

private lemma log_expProd_Icc_eq {Θ Ω : Type*} (f ψ : ℕ → Θ → Ω → ℝ) (t : ℕ) (θ : Θ) (ω : Ω) :
    Real.log (∏ i ∈ Finset.Icc 1 t, Real.exp (f i θ ω - ψ i θ ω)) =
      (∑ i ∈ Finset.Icc 1 t, f i θ ω) - ∑ i ∈ Finset.Icc 1 t, ψ i θ ω := by
  rw [← Real.exp_sum, Real.log_exp, Finset.sum_sub_distrib]

/-- **Time-uniform PAC-Bayes cumulant inequality (ratio, integral-of-sum form)**: if `f i` is
`mΘ.prod (ℱ i)`-measurable, `ψ i` is `mΘ.prod (ℱ (i - 1))`-measurable,
`exp (f i θ - ψ i θ)` is `P`-integrable, and
`P[fun ω ↦ exp (f i θ ω - ψ i θ ω) | ℱ (i - 1)] ≤ᵐ[P] 1` for all `i ≥ 1` and `θ`, then for any
`0 < α` there exists a measurable event `E` with `1 - α ≤ P.real E` such that for all `ω ∈ E`,
all `t : ℕ`, and all probability measures `ρ` on `Θ` with `klDiv ρ ν ≠ ∞` and
`ρ`-integrability of `∑ i ∈ Finset.Icc 1 t, f i · ω` and `∑ i ∈ Finset.Icc 1 t, ψ i · ω`,
`∫ θ, (∑ i ∈ Finset.Icc 1 t, f i θ ω) ∂ρ ≤`
`∫ θ, (∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_cumulant_supermartingale_integral_sum_of_exp_sub
    {Θ Ω : Type*} [mΘ : MeasurableSpace Θ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f ψ : ℕ → Θ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ i)] (Function.uncurry (f i)))
    (hψ_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ (i - 1))] (Function.uncurry (ψ i)))
    (hexp_int : ∀ i ≥ 1, ∀ θ, Integrable (fun ω ↦ Real.exp (f i θ ω - ψ i θ ω)) P)
    (hcond : ∀ i ≥ 1, ∀ θ, P[fun ω ↦ Real.exp (f i θ ω - ψ i θ ω) | ℱ (i - 1)] ≤ᵐ[P] 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ t : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ →
        Integrable (fun θ ↦ ∑ i ∈ Finset.Icc 1 t, f i θ ω) ρ →
        Integrable (fun θ ↦ ∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ρ →
        ∫ θ, (∑ i ∈ Finset.Icc 1 t, f i θ ω) ∂ρ ≤
          ∫ θ, (∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α) := by
  let Q : ℕ → Θ → Ω → ℝ := fun t θ ω ↦ ∏ i ∈ Finset.Icc 1 t, Real.exp (f i θ ω - ψ i θ ω)
  have hQ_meas : ∀ t, Measurable[mΘ.prod (ℱ t)] (Function.uncurry (Q t)) :=
    measurable_expProd_Icc hf_meas hψ_meas
  have hQ_pos : ∀ t θ ω, 0 < Q t θ ω := fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hQ_sup : ∀ θ, Supermartingale (fun t ω ↦ Q t θ ω) ℱ P := fun θ ↦ by
    have hY_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (fun ω ↦ Real.exp (f i θ ω - ψ i θ ω)) :=
      fun i hi ↦ Real.continuous_exp.comp_stronglyMeasurable
        ((measurable_slice_right (hf_meas i hi) θ).stronglyMeasurable.sub
          ((measurable_slice_right (hψ_meas i hi) θ).stronglyMeasurable.mono
            (ℱ.mono (Nat.sub_le i 1))))
    exact (isTestSupermartingale_prod_nonneg_Icc hY_meas
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (fun i hi ↦ hexp_int i hi θ)
      (fun i hi ↦ hcond i hi θ)).supermartingale
  have hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1 := fun θ ↦ by simp [Q]
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_supermartingale ν hQ_meas hQ_pos hQ_sup hQ_init hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω t ρ _ hkl hf_int hψ_int ↦ ?_⟩
  have hlog_int : Integrable (fun θ ↦ Real.log (Q t θ ω)) ρ := by
    simp_rw [Q, log_expProd_Icc_eq]; exact hf_int.sub hψ_int
  have hbd := hE_bd ω hω t ρ hkl hlog_int
  simp_rw [Q, log_expProd_Icc_eq] at hbd
  rw [integral_sub hf_int hψ_int] at hbd
  linarith

/-- **Time-uniform PAC-Bayes cumulant inequality (ratio form)**: if `f i` is
`mΘ.prod (ℱ i)`-measurable, `ψ i` is `mΘ.prod (ℱ (i - 1))`-measurable,
`exp (f i θ - ψ i θ)` is `P`-integrable, and
`P[fun ω ↦ exp (f i θ ω - ψ i θ ω) | ℱ (i - 1)] ≤ᵐ[P] 1` for all `i ≥ 1` and `θ`, then for any
`0 < α` there exists a measurable event `E` with `1 - α ≤ P.real E` such that for all `ω ∈ E`,
all `t : ℕ`, and all probability measures `ρ` on `Θ` with `klDiv ρ ν ≠ ∞` and
`ρ`-integrability of `f i · ω` and `ψ i · ω` for `i ∈ Finset.Icc 1 t`,
`∑ i ∈ Finset.Icc 1 t, ∫ θ, f i θ ω ∂ρ ≤`
`∑ i ∈ Finset.Icc 1 t, ∫ θ, ψ i θ ω ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_cumulant_supermartingale_of_exp_sub {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f ψ : ℕ → Θ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ i)] (Function.uncurry (f i)))
    (hψ_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ (i - 1))] (Function.uncurry (ψ i)))
    (hexp_int : ∀ i ≥ 1, ∀ θ, Integrable (fun ω ↦ Real.exp (f i θ ω - ψ i θ ω)) P)
    (hcond : ∀ i ≥ 1, ∀ θ, P[fun ω ↦ Real.exp (f i θ ω - ψ i θ ω) | ℱ (i - 1)] ≤ᵐ[P] 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ t : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ →
        (∀ i ∈ Finset.Icc 1 t, Integrable (fun θ ↦ f i θ ω) ρ) →
        (∀ i ∈ Finset.Icc 1 t, Integrable (fun θ ↦ ψ i θ ω) ρ) →
        ∑ i ∈ Finset.Icc 1 t, ∫ θ, f i θ ω ∂ρ ≤
          ∑ i ∈ Finset.Icc 1 t, ∫ θ, ψ i θ ω ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_cumulant_supermartingale_integral_sum_of_exp_sub
      ν hf_meas hψ_meas hexp_int hcond hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω t ρ _ hkl hf_int hψ_int ↦ ?_⟩
  have hbd := hE_bd ω hω t ρ hkl (integrable_finsetSum _ hf_int) (integrable_finsetSum _ hψ_int)
  rw [integral_finsetSum _ hf_int, integral_finsetSum _ hψ_int] at hbd
  exact hbd

/-- **Time-uniform PAC-Bayes cumulant inequality (integral-of-sum form)**: under conditional
exponential moment bounds `P[fun ω ↦ exp (f i θ ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ exp (ψ i θ ω)`,
on a measurable event `E` with `1 - α ≤ P.real E`, whenever `∑ i ∈ Finset.Icc 1 t, f i · ω` and
`∑ i ∈ Finset.Icc 1 t, ψ i · ω` are `ρ`-integrable,
`∫ θ, (∑ i ∈ Finset.Icc 1 t, f i θ ω) ∂ρ ≤`
`∫ θ, (∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_cumulant_supermartingale_integral_sum {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f ψ : ℕ → Θ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ i)] (Function.uncurry (f i)))
    (hψ_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ (i - 1))] (Function.uncurry (ψ i)))
    (hexp_int : ∀ i ≥ 1, ∀ θ, Integrable (fun ω ↦ Real.exp (f i θ ω)) P)
    (hcond : ∀ i ≥ 1, ∀ θ,
      P[fun ω ↦ Real.exp (f i θ ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ Real.exp (ψ i θ ω))
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ t : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ →
        Integrable (fun θ ↦ ∑ i ∈ Finset.Icc 1 t, f i θ ω) ρ →
        Integrable (fun θ ↦ ∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ρ →
        ∫ θ, (∑ i ∈ Finset.Icc 1 t, f i θ ω) ∂ρ ≤
          ∫ θ, (∑ i ∈ Finset.Icc 1 t, ψ i θ ω) ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α) := by
  have hpair (i : ℕ) (hi : i ≥ 1) (θ : Θ) :=
    integrable_exp_sub_and_condExp_le_one (ℱ.le (i - 1))
      ((measurable_slice_right (hf_meas i hi) θ).stronglyMeasurable.mono (ℱ.le i))
      (measurable_slice_right (hψ_meas i hi) θ).stronglyMeasurable
      (hexp_int i hi θ) (hcond i hi θ)
  exact pacBayes_cumulant_supermartingale_integral_sum_of_exp_sub
    ν hf_meas hψ_meas (fun i hi θ ↦ (hpair i hi θ).1) (fun i hi θ ↦ (hpair i hi θ).2) hα

/-- **Time-uniform PAC-Bayes cumulant inequality**: for `f, ψ : ℕ → Θ → Ω → ℝ` with `f i`
`mΘ.prod (ℱ i)`-measurable, `ψ i` `mΘ.prod (ℱ (i - 1))`-measurable, `exp (f i θ)` `P`-integrable,
and `P[fun ω ↦ exp (f i θ ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ exp (ψ i θ ω)` for all `i ≥ 1` and `θ`,
for any `0 < α` there exists a measurable event `E` with `1 - α ≤ P.real E` such that
simultaneously for all `ω ∈ E`, all `t : ℕ`, and all probability measures `ρ` on `Θ` with
`klDiv ρ ν ≠ ∞` and `ρ`-integrability of `f i · ω` and `ψ i · ω` for `i ∈ Finset.Icc 1 t`,
`∑ i ∈ Finset.Icc 1 t, ∫ θ, f i θ ω ∂ρ ≤`
`∑ i ∈ Finset.Icc 1 t, ∫ θ, ψ i θ ω ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α)`. -/
theorem pacBayes_cumulant_supermartingale {Θ Ω : Type*} [mΘ : MeasurableSpace Θ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f ψ : ℕ → Θ → Ω → ℝ}
    (hf_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ i)] (Function.uncurry (f i)))
    (hψ_meas : ∀ i ≥ 1, Measurable[mΘ.prod (ℱ (i - 1))] (Function.uncurry (ψ i)))
    (hexp_int : ∀ i ≥ 1, ∀ θ, Integrable (fun ω ↦ Real.exp (f i θ ω)) P)
    (hcond : ∀ i ≥ 1, ∀ θ,
      P[fun ω ↦ Real.exp (f i θ ω) | ℱ (i - 1)] ≤ᵐ[P] fun ω ↦ Real.exp (ψ i θ ω))
    {α : ℝ} (hα : 0 < α) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ P.real E ∧
      ∀ ω ∈ E, ∀ t : ℕ, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        klDiv ρ ν ≠ ∞ →
        (∀ i ∈ Finset.Icc 1 t, Integrable (fun θ ↦ f i θ ω) ρ) →
        (∀ i ∈ Finset.Icc 1 t, Integrable (fun θ ↦ ψ i θ ω) ρ) →
        ∑ i ∈ Finset.Icc 1 t, ∫ θ, f i θ ω ∂ρ ≤
          ∑ i ∈ Finset.Icc 1 t, ∫ θ, ψ i θ ω ∂ρ + (klDiv ρ ν).toReal + Real.log (1 / α) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_cumulant_supermartingale_integral_sum ν hf_meas hψ_meas hexp_int hcond hα
  refine ⟨E, hE_meas, hE_prob, fun ω hω t ρ _ hkl hf_int hψ_int ↦ ?_⟩
  have hbd := hE_bd ω hω t ρ hkl (integrable_finsetSum _ hf_int) (integrable_finsetSum _ hψ_int)
  rw [integral_finsetSum _ hf_int, integral_finsetSum _ hψ_int] at hbd
  exact hbd

end CumulantSupermartingale

/-! ### 4. Nontrivial Non-Vacuity Witness on `Bool × Bool` -/

section Witness

private lemma isProbabilityMeasure_boolMix {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

private noncomputable abbrev pbFairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_pbFairCoin (g : Bool → ℝ) :
    ∫ b, g b ∂pbFairCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [pbFairCoin, integral_bernoulliMeasure, smul_eq_mul]; ring

private lemma integral_boolMix {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → ℝ) :
    ∫ b, f b ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  rw [integral_fintype (f := f) (μ := μ) Integrable.of_finite, Fintype.sum_bool]
  simp [smul_eq_mul]

private def pbRevealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private lemma measurable_prod_top_bool (g : Bool → Bool → ℝ) :
    Measurable[(inferInstance : MeasurableSpace Bool).prod ⊤] (Function.uncurry g) := by
  have htop : (inferInstance : MeasurableSpace Bool).prod (⊤ : MeasurableSpace Bool) = ⊤ := by
    ext t; constructor <;> intro _
    · trivial
    · rw [show t = ⋃ p ∈ t, {p} by ext x; simp]
      exact MeasurableSet.biUnion (Set.toFinite t).countable fun p _ ↦ by
        rw [show ({p} : Set (Bool × Bool)) = {p.1} ×ˢ {p.2} by ext ⟨a, b⟩; simp [Prod.ext_iff]]
        exact MeasurableSet.prod trivial trivial
  rw [htop]
  intro _ _; trivial

private lemma measurable_prod_bot_const_bool (g : Bool → Bool → ℝ)
    (hc : ∀ θ, g θ true = g θ false) :
    Measurable[(inferInstance : MeasurableSpace Bool).prod ⊥] (Function.uncurry g) := by
  have heq : Function.uncurry g = fun p : Bool × Bool ↦ g p.1 true := by
    ext ⟨θ, ω⟩; cases ω <;> simp [hc θ]
  rw [heq]
  exact (show Measurable (fun θ : Bool ↦ g θ true) from .of_discrete).comp
    (@measurable_fst Bool Bool inferInstance ⊥)

private theorem exists_nontrivial_pacBayesSupermartingale_witness :
    Nontrivial Bool ∧
      ∃ (P ν ρ : Measure Bool)
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (f ψ Q : ℕ → Bool → Bool → ℝ),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ρ ∧
        ν ≠ ρ ∧ klDiv ρ ν ≠ ∞ ∧ 0 < (klDiv ρ ν).toReal ∧
        (∀ n θ ω, 0 < Q n θ ω) ∧
        Q 1 true true ≠ Q 1 true false ∧
        (∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) ℱ P) ∧
        (∀ θ, ¬ Martingale (fun n ω ↦ Q n θ ω) ℱ P) ∧
        (0 < ∑ i ∈ Finset.Icc 1 1, ∫ θ, f i θ true ∂ρ) ∧
        (∃ E : Set Bool, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧ E.Nonempty ∧
          ∀ ω ∈ E, ∀ t : ℕ,
            ∫ θ, Real.log (Q t θ ω) ∂ρ ≤ (klDiv ρ ν).toReal + Real.log (1 / (1 / 4)) ∧
            ∑ i ∈ Finset.Icc 1 t, ∫ θ, f i θ ω ∂ρ ≤
              ∑ i ∈ Finset.Icc 1 t, ∫ θ, ψ i θ ω ∂ρ +
                (klDiv ρ ν).toReal + Real.log (1 / (1 / 4))) := by
  let P : Measure Bool := pbFairCoin
  let ν : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let ρ : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_boolMix (by norm_num)
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_boolMix (by norm_num)
  have hνρ_ne : ν ≠ ρ := fun heq ↦ by
    have h1 := congrArg (fun m : Measure Bool ↦ m.real {true}) heq
    simp only [ν, ρ, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.mem_singleton_iff, Bool.false_eq_true,
      Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, ENNReal.smul_def,
      smul_eq_mul, mul_zero, add_zero] at h1
    norm_num at h1
  have hν_pos : ∀ b : Bool, ν {b} ≠ 0 := fun b ↦ by cases b <;> simp [ν]
  have hkl_eq : klDiv ρ ν = ENNReal.ofReal
      ((∑ b : Bool, ρ.real {b} * Real.log (ρ.real {b} / ν.real {b})) +
        ν.real Set.univ - ρ.real Set.univ) :=
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos
  have hkl_ne_top : klDiv ρ ν ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv ρ ν).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hνρ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let f : ℕ → Bool → Bool → ℝ
    | 0, _, _ => 0
    | 1, θ, ω => if θ == ω then Real.log (3 / 2) else Real.log (1 / 2)
    | i + 2, _, _ => -((1 / 2 : ℝ) ^ (i + 2))
  let ψ : ℕ → Bool → Bool → ℝ := fun _ _ _ ↦ 0
  let Q : ℕ → Bool → Bool → ℝ := fun t θ ω ↦
    ∏ i ∈ Finset.Icc 1 t, Real.exp (f i θ ω - ψ i θ ω)
  have hf_meas : ∀ i ≥ 1,
      Measurable[(inferInstance : MeasurableSpace Bool).prod (pbRevealFiltration i)]
        (Function.uncurry (f i)) := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    change Measurable[(inferInstance : MeasurableSpace Bool).prod ⊤]
      (Function.uncurry (f (k + 1)))
    exact measurable_prod_top_bool (f (k + 1))
  have hψ_meas : ∀ i ≥ 1,
      Measurable[(inferInstance : MeasurableSpace Bool).prod (pbRevealFiltration (i - 1))]
        (Function.uncurry (ψ i)) := fun i _ ↦ by
    cases i with
    | zero => exact measurable_prod_bot_const_bool (ψ 0) (fun _ ↦ rfl)
    | succ k =>
      cases k with
      | zero => exact measurable_prod_bot_const_bool (ψ 1) (fun _ ↦ rfl)
      | succ j => exact measurable_prod_top_bool (ψ (j + 2))
  have hexp_int : ∀ i ≥ 1, ∀ θ, Integrable (fun ω ↦ Real.exp (f i θ ω)) P :=
    fun _ _ _ ↦ Integrable.of_finite
  have hcond : ∀ i ≥ 1, ∀ θ,
      P[fun ω ↦ Real.exp (f i θ ω) | pbRevealFiltration (i - 1)] ≤ᵐ[P]
        fun ω ↦ Real.exp (ψ i θ ω) := fun i hi θ ↦ by
    cases i with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        change P[fun ω ↦ Real.exp (f 1 θ ω) | ⊥] ≤ᵐ[P] fun _ ↦ Real.exp 0
        rw [condExp_bot (μ := P) (fun ω ↦ Real.exp (f 1 θ ω)), Real.exp_zero]
        refine Eventually.of_forall fun _ ↦ ?_
        rw [integral_pbFairCoin]
        have htrue : Real.exp (f 1 true true) = 3 / 2 ∧ Real.exp (f 1 false false) = 3 / 2 := by
          simp [f, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
        have hfalse : Real.exp (f 1 true false) = 1 / 2 ∧ Real.exp (f 1 false true) = 1 / 2 := by
          simp [f, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        cases θ
        · rw [hfalse.2, htrue.2]; norm_num
        · rw [htrue.1, hfalse.1]; norm_num
      | succ j =>
        change P[fun ω ↦ Real.exp (f (j + 2) θ ω) | ⊤] ≤ᵐ[P] fun _ ↦ Real.exp 0
        have hconst : (fun ω : Bool ↦ Real.exp (f (j + 2) θ ω)) =
            fun _ ↦ Real.exp (-((1 / 2 : ℝ) ^ (j + 2))) := rfl
        rw [hconst, condExp_const le_rfl, Real.exp_zero]
        refine Eventually.of_forall fun _ ↦ ?_
        rw [Real.exp_le_one_iff]
        have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 2) := by positivity
        linarith
  have hQ_meas : ∀ t,
      Measurable[(inferInstance : MeasurableSpace Bool).prod (pbRevealFiltration t)]
        (Function.uncurry (Q t)) :=
    measurable_expProd_Icc hf_meas hψ_meas
  have hQ_pos : ∀ n θ ω, 0 < Q n θ ω := fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hQ_sup : ∀ θ, Supermartingale (fun n ω ↦ Q n θ ω) pbRevealFiltration P := fun θ ↦
    (isTestSupermartingale_expProd
      (fun i hi ↦ (measurable_slice_right (hf_meas i hi) θ).stronglyMeasurable)
      (fun i hi ↦ (measurable_slice_right (hψ_meas i hi) θ).stronglyMeasurable)
      (fun i hi ↦ hexp_int i hi θ) (fun i hi ↦ hcond i hi θ)).supermartingale
  have hQ_init : ∀ θ, ∫ ω, Q 0 θ ω ∂P ≤ 1 := fun θ ↦ by simp [Q]
  have hQ1_ne : Q 1 true true ≠ Q 1 true false := by
    have h1 : Q 1 true true = 3 / 2 := by
      simp [Q, f, ψ, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    have h2 : Q 1 true false = 1 / 2 := by
      simp [Q, f, ψ, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [h1, h2]; norm_num
  have hQ_not_mart : ∀ θ, ¬ Martingale (fun n ω ↦ Q n θ ω) pbRevealFiltration P := by
    intro θ hmart
    have h12 : ∫ ω, Q 1 θ ω ∂P = ∫ ω, Q 2 θ ω ∂P := by
      simpa only [setIntegral_univ] using hmart.setIntegral_eq (show 1 ≤ 2 by omega)
        MeasurableSet.univ
    have hq1_val : ∀ ω, Q 1 θ ω = if θ == ω then 3 / 2 else 1 / 2 := fun ω ↦ by
      cases θ <;> cases ω
      · simp [Q, f, ψ, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
      · simp [Q, f, ψ, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      · simp [Q, f, ψ, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      · simp [Q, f, ψ, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    have hq2_val : ∀ ω, Q 2 θ ω = Q 1 θ ω * Real.exp (-(1 / 4 : ℝ)) := fun ω ↦ by
      have heq2 : Finset.Icc 1 2 = {1, 2} := by decide
      simp only [Q, heq2]
      rw [Finset.prod_pair (by omega), Finset.Icc_self, Finset.prod_singleton]
      congr 1
      simp only [f, ψ, sub_zero]
      norm_num
    have hq1_int : ∫ ω, Q 1 θ ω ∂P = 1 := by
      rw [integral_pbFairCoin]
      cases θ
      · rw [hq1_val true, hq1_val false]; norm_num
      · rw [hq1_val true, hq1_val false]; norm_num
    have hq2_int : ∫ ω, Q 2 θ ω ∂P = Real.exp (-(1 / 4 : ℝ)) := by
      have heq_fun : (fun ω ↦ Q 2 θ ω) = fun ω ↦ Real.exp (-(1 / 4 : ℝ)) * Q 1 θ ω := by
        ext ω; rw [hq2_val, mul_comm]
      rw [heq_fun, integral_const_mul, hq1_int, mul_one]
    rw [hq1_int, hq2_int] at h12
    have hlt : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 1, ∫ θ, f i θ true ∂ρ := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [integral_boolMix]
    have hρ_true : ρ.real {true} = 2 / 3 := by simp [ρ, Measure.real]
    have hρ_false : ρ.real {false} = 1 / 3 := by simp [ρ, Measure.real]
    have hf_true : f 1 true true = Real.log (3 / 2) := rfl
    have hf_false : f 1 false true = Real.log (1 / 2) := rfl
    rw [hρ_true, hρ_false, hf_true, hf_false]
    have hlog98 : 0 < Real.log ((3 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    have hid : 2 / 3 * Real.log (3 / 2) + 1 / 3 * Real.log (1 / 2) =
        1 / 3 * Real.log ((3 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    linarith
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁_bd⟩ :=
    pacBayes_supermartingale ν hQ_meas hQ_pos hQ_sup hQ_init (α := 1 / 4) (by norm_num)
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
    pacBayes_cumulant_supermartingale ν hf_meas hψ_meas hexp_int hcond (α := 1 / 4) (by norm_num)
  let E : Set Bool := E₁ ∩ E₂
  have hE_meas : MeasurableSet E := hE₁_meas.inter hE₂_meas
  have hE_prob : 1 / 2 ≤ P.real E := by
    have hc1 : P.real E₁ᶜ ≤ 1 / 4 := by rw [measureReal_compl hE₁_meas, probReal_univ]; linarith
    have hc2 : P.real E₂ᶜ ≤ 1 / 4 := by rw [measureReal_compl hE₂_meas, probReal_univ]; linarith
    have hcompl : P.real Eᶜ ≤ 1 / 2 := by
      dsimp [E]
      rw [Set.compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [measureReal_compl hE_meas, probReal_univ] at hcompl
    linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob
    norm_num at hE_prob
  refine ⟨inferInstance, P, ν, ρ, pbRevealFiltration, f, ψ, Q, inferInstance, hν_prob, hρ_prob,
    hνρ_ne, hkl_ne_top, hkl_pos, hQ_pos, hQ1_ne, hQ_sup, hQ_not_mart, hsum_pos,
    E, hE_meas, hE_prob, hE_ne, ?_⟩
  rintro ω ⟨hω₁, hω₂⟩ t
  exact ⟨hE₁_bd ω hω₁ t ρ hkl_ne_top Integrable.of_finite,
    hE₂_bd ω hω₂ t ρ hkl_ne_top (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)⟩

end Witness

end PaperLib.ProbabilityTheory
