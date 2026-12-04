/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Bayesian.GibbsPosterior

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Mean-Field Variational Inference, ELBO Decomposition, and Coordinate Ascent

Variational evidence lower bound (ELBO), Kullback--Leibler divergence decomposition and optimality,
mean-field product density factorization, differential-entropy additivity, coordinate ascent
variational inference (CAVI) marginal potentials and coordinate updates, CAVI monotonicity and
strict ascent, and a concrete coupled binary-spin witness on `Fin 2 → Bool`. All definitions and
theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.variationalELBO`: variational evidence lower bound
  $\mathrm{ELBO}(q; f, \Phi) = -\bigl(\int_X \Phi\,\mathrm{d}q + \int_X \log f\,\mathrm{d}q\bigr)$.
* `ProbabilityTheory.caviMarginalPotential`: coordinate-wise conditional potential
  $\Psi_i^{(q)}(y) = \int \Phi(\mathrm{update}(x, i, y))\,\mathrm{d}(\bigotimes_j q_j)(x)$.
* `ProbabilityTheory.caviUpdateMeasure`: Boltzmann--Gibbs coordinate update measure
  $q_i^\star = (\mu_i)_{\Psi_i^{(q)}}$.

## Main results

* `ProbabilityTheory.ae_pos_of_eq_withDensity`,
  `ProbabilityTheory.absolutelyContinuous_gibbsPosterior_of_pos`,
  `ProbabilityTheory.absolutelyContinuous_gibbsPosterior`,
  `ProbabilityTheory.withDensity_absolutelyContinuous_gibbsPosterior`,
  `ProbabilityTheory.rnDeriv_withDensity_gibbsPosterior`,
  `ProbabilityTheory.llr_withDensity_gibbsPosterior`,
  `ProbabilityTheory.integrable_llr_withDensity_gibbsPosterior`,
  `ProbabilityTheory.variationalELBO_eq_log_gibbsPartition_sub_klDiv`,
  `ProbabilityTheory.variationalELBO_le_log_gibbsPartition`,
  `ProbabilityTheory.variationalELBO_eq_log_gibbsPartition_iff`,
  `ProbabilityTheory.variationalELBO_gibbsPosterior_eq_log_gibbsPartition`: automatic $q$-a.e.
  positivity of `withDensity` densities, Radon--Nikodym log-likelihood ratio formulas, exact
  $\mathrm{ELBO} = \log Z - \mathrm{KL}(q \,\|\, \mu_\Phi)$ identity, and Gibbs optimality.
* `ProbabilityTheory.pi_withDensity_eq_withDensity_pi`,
  `ProbabilityTheory.integral_log_prod_pi`,
  `ProbabilityTheory.integral_log_prod_pi_withDensity`,
  `ProbabilityTheory.variationalELBO_pi_eq_log_gibbsPartition_sub_klDiv`: product-measure density
  factorization, differential-entropy additivity, and mean-field ELBO--KL decomposition.
* `ProbabilityTheory.stronglyMeasurable_caviMarginalPotential`,
  `ProbabilityTheory.measurable_caviMarginalPotential`,
  `ProbabilityTheory.caviMarginalPotential_update_self`,
  `ProbabilityTheory.integrable_caviMarginalPotential`,
  `ProbabilityTheory.integral_caviMarginalPotential_eq_integral_pi`,
  `ProbabilityTheory.isProbabilityMeasure_caviUpdateMeasure`,
  `ProbabilityTheory.variationalELBO_pi_update_eq`,
  `ProbabilityTheory.variationalELBO_caviUpdate_eq_add_klDiv`,
  `ProbabilityTheory.variationalELBO_caviUpdate_ge`,
  `ProbabilityTheory.variationalELBO_caviUpdate_eq_iff`,
  `ProbabilityTheory.variationalELBO_caviUpdate_gt`: CAVI coordinate reduction, exact KL gain,
  ELBO monotonicity, fixed-point optimality characterization, and strict ascent.
* `ProbabilityTheory.exists_finTwo_bool_cavi_strict_improvement`: concrete coupled binary-spin
  witness on `Fin 2 → Bool` exhibiting strict CAVI improvement.

## References

* D. M. Blei, A. Kucukelbir, and J. D. McAuliffe, "Variational Inference: A Review for
  Statisticians," *J. Amer. Statist. Assoc.* **112** (2017), no. 518, 859--877,
  `doi:10.1080/01621459.2017.1285773`.
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006,
  ISBN `978-0-387-31073-2`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.

## Tags

variational inference, ELBO, mean-field, coordinate ascent, CAVI, Gibbs posterior,
Kullback--Leibler divergence
-/

public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Variational ELBO and Kullback--Leibler decomposition -/

section VariationalELBO

variable {X : Type*} [MeasurableSpace X]

/-- The variational evidence lower bound (ELBO)
$\mathrm{ELBO}(q; f, \Phi) = -\bigl(\int_X \Phi\,\mathrm{d}q + \int_X \log f\,\mathrm{d}q\bigr)$
associated with reference measure `μ`, variational measure `q`, density `f` relative to `μ`, and
potential `Φ`. -/
@[expose] noncomputable def variationalELBO (_μ q : Measure X) (f Φ : X → ℝ) : ℝ :=
  -(∫ x, Φ x ∂q + ∫ x, Real.log (f x) ∂q)

/-- Unfolding equation for `ProbabilityTheory.variationalELBO`. -/
theorem variationalELBO_def (μ q : Measure X) (f Φ : X → ℝ) :
    variationalELBO μ q f Φ = -(∫ x, Φ x ∂q + ∫ x, Real.log (f x) ∂q) := rfl

/-- If `q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` with `AEMeasurable f μ`, then `0 < f x`
holds `q`-almost everywhere automatically, since `{x | f x ≤ 0}` carries zero `q`-mass. -/
theorem ae_pos_of_eq_withDensity {μ q : Measure X} {f : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂q, 0 < f x := by
  rw [hq, ae_withDensity_iff' hf.ennreal_ofReal]
  filter_upwards with x hx
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)

/-- If `q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` and the total `ENNReal.ofReal (f x)` mass
is `1`, then `q` is a probability measure. -/
private theorem isProbabilityMeasure_withDensity_ofReal {μ q : Measure X} {f : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) :
    IsProbabilityMeasure q :=
  ⟨by rw [hq, withDensity_apply _ .univ, Measure.restrict_univ, h1]⟩

private lemma aemeasurable_of_integrable_exp_neg {μ : Measure X} {Φ : X → ℝ}
    (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ) : AEMeasurable Φ μ := by
  have h1 : AEMeasurable (fun x ↦ -Real.log (Real.exp (-Φ x))) μ :=
    (Real.measurable_log.comp_aemeasurable hL.aestronglyMeasurable.aemeasurable).neg
  simpa only [Real.log_exp, neg_neg] using h1

private lemma gibbsDensity_pos_of_partition_pos {μ : Measure X} {Φ : X → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (x : X) : 0 < gibbsDensity μ Φ x :=
  gibbsDensity_apply μ Φ x ▸ mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

private lemma log_gibbsDensity_eq {μ : Measure X} {Φ : X → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (x : X) :
    Real.log (gibbsDensity μ Φ x) = -Real.log (gibbsPartition μ Φ) - Φ x := by
  rw [gibbsDensity_apply, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

private lemma aemeasurable_gibbsDensity {μ : Measure X} {Φ : X → ℝ}
    (hΦ : AEMeasurable Φ μ) : AEMeasurable (gibbsDensity μ Φ) μ := by
  have h : gibbsDensity μ Φ = fun x ↦ (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ x) :=
    funext (gibbsDensity_apply μ Φ)
  rw [h]
  exact (Real.continuous_exp.measurable.comp_aemeasurable hΦ.neg).const_mul _

private lemma gibbsPosterior_eq_withDensity (μ : Measure X) (Φ : X → ℝ) :
    gibbsPosterior μ Φ = μ.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity μ Φ x)) := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]

/-- Whenever `Φ` is `μ`-almost-everywhere measurable and `0 < gibbsPartition μ Φ`, the reference
measure `μ` is absolutely continuous with respect to `gibbsPosterior μ Φ`. -/
theorem absolutelyContinuous_gibbsPosterior_of_pos {μ : Measure X} {Φ : X → ℝ}
    (hΦ : AEMeasurable Φ μ) (hZ : 0 < gibbsPartition μ Φ) :
    μ ≪ gibbsPosterior μ Φ := by
  rw [gibbsPosterior_eq_withDensity]
  refine withDensity_absolutelyContinuous' (aemeasurable_gibbsDensity hΦ).ennreal_ofReal ?_
  filter_upwards with x
  exact ENNReal.ofReal_ne_zero_iff.mpr (gibbsDensity_pos_of_partition_pos hZ x)

/-- On a nonzero measure space `μ`, if `exp (-Φ)` is integrable against `μ`, then
`μ ≪ gibbsPosterior μ Φ`. -/
theorem absolutelyContinuous_gibbsPosterior {μ : Measure X} [NeZero μ] {Φ : X → ℝ}
    (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ) :
    μ ≪ gibbsPosterior μ Φ :=
  absolutelyContinuous_gibbsPosterior_of_pos (aemeasurable_of_integrable_exp_neg hL)
    (gibbsPartition_pos hL)

/-- Any measure `q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is absolutely continuous with
respect to `gibbsPosterior μ Φ` whenever `Φ` is `μ`-a.e. measurable and
`0 < gibbsPartition μ Φ`. -/
theorem withDensity_absolutelyContinuous_gibbsPosterior {μ q : Measure X} {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hΦ : AEMeasurable Φ μ) (hZ : 0 < gibbsPartition μ Φ) :
    q ≪ gibbsPosterior μ Φ :=
  (hq ▸ withDensity_absolutelyContinuous μ _).trans
    (absolutelyContinuous_gibbsPosterior_of_pos hΦ hZ)

/-- Radon--Nikodym derivative of `q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` with respect
to `gibbsPosterior μ Φ` under `σ`-finiteness of `μ` and positivity of `gibbsPartition μ Φ`. -/
theorem rnDeriv_withDensity_gibbsPosterior {μ q : Measure X} [SigmaFinite μ] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hΦ : AEMeasurable Φ μ) (hZ : 0 < gibbsPartition μ Φ) :
    q.rnDeriv (gibbsPosterior μ Φ) =ᵐ[q] fun x ↦ ENNReal.ofReal (f x / gibbsDensity μ Φ x) := by
  have hq_ac : q ≪ μ := hq ▸ withDensity_absolutelyContinuous μ _
  have : SigmaFinite q := hq ▸ SigmaFinite.withDensity_ofReal _
  refine hq_ac.ae_eq ?_
  have hdens : AEMeasurable (fun x ↦ ENNReal.ofReal (gibbsDensity μ Φ x)) μ :=
    (aemeasurable_gibbsDensity hΦ).ennreal_ofReal
  have hne0 : ∀ᵐ x ∂μ, ENNReal.ofReal (gibbsDensity μ Φ x) ≠ 0 :=
    ae_of_all μ fun x ↦ ENNReal.ofReal_ne_zero_iff.mpr (gibbsDensity_pos_of_partition_pos hZ x)
  have hnetop : ∀ᵐ x ∂μ, ENNReal.ofReal (gibbsDensity μ Φ x) ≠ ∞ :=
    ae_of_all μ fun _ ↦ ENNReal.ofReal_ne_top
  have hr : q.rnDeriv (gibbsPosterior μ Φ) =ᵐ[μ]
      fun x ↦ (ENNReal.ofReal (gibbsDensity μ Φ x))⁻¹ * q.rnDeriv μ x := by
    rw [gibbsPosterior_eq_withDensity]
    exact Measure.rnDeriv_withDensity_right q μ hdens hne0 hnetop
  have hl : q.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) := by
    rw [hq]; exact Measure.rnDeriv_withDensity₀ μ hf.ennreal_ofReal
  filter_upwards [hr, hl] with x hrx hlx
  rw [hrx, hlx, ← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos (gibbsDensity_pos_of_partition_pos hZ x)]

/-- Log-likelihood ratio `llr q (gibbsPosterior μ Φ)` equals `log (f x) + Φ x + log Z` `q`-almost
everywhere. -/
theorem llr_withDensity_gibbsPosterior {μ q : Measure X} [SigmaFinite μ] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hΦ : AEMeasurable Φ μ) (hZ : 0 < gibbsPartition μ Φ) :
    llr q (gibbsPosterior μ Φ) =ᵐ[q]
      fun x ↦ Real.log (f x) + Φ x + Real.log (gibbsPartition μ Φ) := by
  filter_upwards [rnDeriv_withDensity_gibbsPosterior hq hf hΦ hZ,
    ae_pos_of_eq_withDensity hq hf] with x hgx hfx
  have hdens : 0 < gibbsDensity μ Φ x := gibbsDensity_pos_of_partition_pos hZ x
  rw [llr_def]
  dsimp only
  rw [hgx, ENNReal.toReal_ofReal (div_nonneg hfx.le hdens.le),
    Real.log_div hfx.ne' hdens.ne', log_gibbsDensity_eq hZ]
  ring

/-- Integrability of `Φ` and `log ∘ f` against `q` implies integrability of the log-likelihood
ratio `llr q (gibbsPosterior μ Φ)` against `q`. -/
theorem integrable_llr_withDensity_gibbsPosterior {μ q : Measure X} [SigmaFinite μ]
    [IsProbabilityMeasure q] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hΦ : AEMeasurable Φ μ) (hZ : 0 < gibbsPartition μ Φ)
    (hΦ_int : Integrable Φ q) (hf_log : Integrable (fun x ↦ Real.log (f x)) q) :
    Integrable (llr q (gibbsPosterior μ Φ)) q := by
  rw [integrable_congr (llr_withDensity_gibbsPosterior hq hf hΦ hZ)]
  exact (hf_log.add hΦ_int).add (integrable_const _)

/-- **ELBO--KL decomposition**: for any probability measure `q` with density `f` relative to a
`σ`-finite nonzero measure `μ` and integrable Gibbs weight `exp (-Φ)`,
$\mathrm{ELBO}(q; f, \Phi) = \log Z_\mu(\Phi) - \mathrm{KL}(q \,\|\, \mu_\Phi)$. -/
theorem variationalELBO_eq_log_gibbsPartition_sub_klDiv {μ q : Measure X} [SigmaFinite μ]
    [NeZero μ] [IsProbabilityMeasure q] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ)
    (hΦ_int : Integrable Φ q) (hf_log : Integrable (fun x ↦ Real.log (f x)) q) :
    variationalELBO μ q f Φ =
      Real.log (gibbsPartition μ Φ) - (InformationTheory.klDiv q (gibbsPosterior μ Φ)).toReal := by
  have hΦ_meas : AEMeasurable Φ μ := aemeasurable_of_integrable_exp_neg hL
  have hZ : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  have h_prob : IsProbabilityMeasure (gibbsPosterior μ Φ) :=
    isProbabilityMeasure_gibbsPosterior hL
  have h_ac : q ≪ gibbsPosterior μ Φ :=
    withDensity_absolutelyContinuous_gibbsPosterior hq hΦ_meas hZ
  have h_eq_univ : q Set.univ = gibbsPosterior μ Φ Set.univ := by
    rw [measure_univ, measure_univ]
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac h_eq_univ,
    integral_congr_ae (llr_withDensity_gibbsPosterior hq hf hΦ_meas hZ),
    integral_add (f := fun x ↦ Real.log (f x) + Φ x) (g := fun _ ↦ Real.log (gibbsPartition μ Φ))
      (hf_log.add hΦ_int) (integrable_const _),
    integral_add (f := fun x ↦ Real.log (f x)) (g := Φ) hf_log hΦ_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul, variationalELBO_def]
  ring

/-- **ELBO upper bound**: $\mathrm{ELBO}(q; f, \Phi) \le \log Z_\mu(\Phi)$. -/
theorem variationalELBO_le_log_gibbsPartition {μ q : Measure X} [SigmaFinite μ]
    [NeZero μ] [IsProbabilityMeasure q] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ)
    (hΦ_int : Integrable Φ q) (hf_log : Integrable (fun x ↦ Real.log (f x)) q) :
    variationalELBO μ q f Φ ≤ Real.log (gibbsPartition μ Φ) := by
  rw [variationalELBO_eq_log_gibbsPartition_sub_klDiv hq hf hL hΦ_int hf_log]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- **ELBO optimality characterization**: $\mathrm{ELBO}(q; f, \Phi) = \log Z_\mu(\Phi)$ if and
only if $q = \mu_\Phi$. -/
theorem variationalELBO_eq_log_gibbsPartition_iff {μ q : Measure X} [SigmaFinite μ]
    [NeZero μ] [IsProbabilityMeasure q] {f Φ : X → ℝ}
    (hq : q = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f μ) (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ)
    (hΦ_int : Integrable Φ q) (hf_log : Integrable (fun x ↦ Real.log (f x)) q) :
    variationalELBO μ q f Φ = Real.log (gibbsPartition μ Φ) ↔ q = gibbsPosterior μ Φ := by
  have hΦ_meas : AEMeasurable Φ μ := aemeasurable_of_integrable_exp_neg hL
  have hZ : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  have h_prob : IsProbabilityMeasure (gibbsPosterior μ Φ) :=
    isProbabilityMeasure_gibbsPosterior hL
  have h_ac : q ≪ gibbsPosterior μ Φ :=
    withDensity_absolutelyContinuous_gibbsPosterior hq hΦ_meas hZ
  have h_llr : Integrable (llr q (gibbsPosterior μ Φ)) q :=
    integrable_llr_withDensity_gibbsPosterior hq hf hΦ_meas hZ hΦ_int hf_log
  have h_ne_top : InformationTheory.klDiv q (gibbsPosterior μ Φ) ≠ ∞ :=
    InformationTheory.klDiv_ne_top h_ac h_llr
  rw [variationalELBO_eq_log_gibbsPartition_sub_klDiv hq hf hL hΦ_int hf_log,
    sub_eq_self, ENNReal.toReal_eq_zero_iff, or_iff_left h_ne_top]
  exact InformationTheory.klDiv_eq_zero_iff

/-- At the Gibbs posterior `q = gibbsPosterior μ Φ` with density `gibbsDensity μ Φ`, the ELBO
attains `Real.log (gibbsPartition μ Φ)`. -/
theorem variationalELBO_gibbsPosterior_eq_log_gibbsPartition {μ : Measure X} [NeZero μ]
    {Φ : X → ℝ} (hL : Integrable (fun x ↦ Real.exp (-Φ x)) μ)
    (hΦ_int : Integrable Φ (gibbsPosterior μ Φ)) :
    variationalELBO μ (gibbsPosterior μ Φ) (gibbsDensity μ Φ) Φ =
      Real.log (gibbsPartition μ Φ) := by
  have hZ : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  have h_prob : IsProbabilityMeasure (gibbsPosterior μ Φ) :=
    isProbabilityMeasure_gibbsPosterior hL
  have hlog_eq : (fun x ↦ Real.log (gibbsDensity μ Φ x)) =
      fun x ↦ -Real.log (gibbsPartition μ Φ) - Φ x :=
    funext (log_gibbsDensity_eq hZ)
  rw [variationalELBO_def, hlog_eq, integral_sub (integrable_const _) hΦ_int,
    integral_const, @probReal_univ _ _ (gibbsPosterior μ Φ) h_prob, smul_eq_mul, one_mul]
  ring

end VariationalELBO

/-! ### Mean-field product factorization and entropy additivity -/

section MeanFieldProduct

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Product of `withDensity` measures equals `withDensity` of the product density against the
product reference measure. -/
theorem pi_withDensity_eq_withDensity_pi {μ q : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ}
    (hq : ∀ i, q i = (μ i).withDensity (fun y ↦ ENNReal.ofReal (f i y)))
    (hf_meas : ∀ i, AEMeasurable (f i) (μ i)) (hf_nn : ∀ i, 0 ≤ᵐ[μ i] f i) :
    Measure.pi q = (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  have hsf : ∀ i, SigmaFinite (q i) := fun i ↦ hq i ▸ SigmaFinite.withDensity_ofReal _
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hae_nn : ∀ᵐ x ∂Measure.pi μ, ∀ i, 0 ≤ f i (x i) :=
    Filter.eventually_all.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually (hf_nn i)
  have hae_eq : (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) =ᵐ[Measure.pi μ]
      fun x ↦ ∏ i, (s i).indicator (fun y ↦ ENNReal.ofReal (f i y)) (x i) := by
    filter_upwards [hae_nn] with x hx
    by_cases hx_mem : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx_mem, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hx i]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx_mem i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx_mem]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx_mem
      rcases hx_mem with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [lintegral_congr_ae hae_eq, TauCeti.lintegral_fintype_prod_eq_prod₀ μ
    fun i ↦ (hf_meas i).ennreal_ofReal.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← hq i]

/-- Product-measure log-density splits as the sum of marginal log-density expectations. -/
theorem integral_log_prod_pi {q : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (q i)]
    {f : ∀ i, α i → ℝ} (hf_ne : ∀ i, ∀ᵐ y ∂(q i), f i y ≠ 0)
    (hf_log : ∀ i, Integrable (fun y ↦ Real.log (f i y)) (q i)) :
    ∫ x, Real.log (∏ i, f i (x i)) ∂(Measure.pi q) = ∑ i, ∫ y, Real.log (f i y) ∂(q i) := by
  have hae_ne : ∀ᵐ x ∂Measure.pi q, ∀ i, f i (x i) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually (hf_ne i)
  have hae_log : (fun x : ∀ i, α i ↦ Real.log (∏ i, f i (x i))) =ᵐ[Measure.pi q]
      fun x ↦ ∑ i, Real.log (f i (x i)) :=
    hae_ne.mono fun x hx ↦ Real.log_prod fun i _ ↦ hx i
  have hint : ∀ i, Integrable (fun x : ∀ j, α j ↦ Real.log (f i (x i))) (Measure.pi q) :=
    fun i ↦ integrable_comp_eval (hf_log i)
  rw [integral_congr_ae hae_log, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_comp_eval (hf_log i).aestronglyMeasurable

/-- Product-measure log-density split for a family of `withDensity` probability measures. -/
theorem integral_log_prod_pi_withDensity {μ q : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (q i)] {f : ∀ i, α i → ℝ}
    (hq : ∀ i, q i = (μ i).withDensity (fun y ↦ ENNReal.ofReal (f i y)))
    (hf_meas : ∀ i, AEMeasurable (f i) (μ i))
    (hf_log : ∀ i, Integrable (fun y ↦ Real.log (f i y)) (q i)) :
    ∫ x, Real.log (∏ i, f i (x i)) ∂(Measure.pi q) = ∑ i, ∫ y, Real.log (f i y) ∂(q i) :=
  integral_log_prod_pi
    (fun i ↦ (ae_pos_of_eq_withDensity (hq i) (hf_meas i)).mono fun _ h ↦ h.ne') hf_log

private lemma neZero_pi {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)] :
    NeZero (Measure.pi μ) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : (Measure.pi μ) Set.univ = 0 := by rw [h]; rfl
  rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at h1
  rcases h1 with ⟨i, _, hi⟩
  exact NeZero.ne (μ i) (Measure.measure_univ_eq_zero.mp hi)

/-- **Mean-field ELBO--KL decomposition**: for a product variational family
`q i = (μ i).withDensity (ENNReal.ofReal ∘ f i)` of probability measures,
$\mathrm{ELBO}(\prod_i q_i; \prod_i f_i, \Phi) = \log Z_{\prod \mu_i}(\Phi) -
\mathrm{KL}(\prod_i q_i \,\|\, \mu_\Phi)$. -/
theorem variationalELBO_pi_eq_log_gibbsPartition_sub_klDiv {μ q : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, NeZero (μ i)] [∀ i, IsProbabilityMeasure (q i)]
    {f : ∀ i, α i → ℝ} {Φ : (∀ i, α i) → ℝ}
    (hq : ∀ i, q i = (μ i).withDensity (fun y ↦ ENNReal.ofReal (f i y)))
    (hf_meas : ∀ i, AEMeasurable (f i) (μ i)) (hf_nn : ∀ i, 0 ≤ᵐ[μ i] f i)
    (hL : Integrable (fun x ↦ Real.exp (-Φ x)) (Measure.pi μ))
    (hΦ_int : Integrable Φ (Measure.pi q))
    (hf_log : ∀ i, Integrable (fun y ↦ Real.log (f i y)) (q i)) :
    variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ i, f i (x i)) Φ =
      Real.log (gibbsPartition (Measure.pi μ) Φ) -
        (InformationTheory.klDiv (Measure.pi q) (gibbsPosterior (Measure.pi μ) Φ)).toReal := by
  have hne0 : NeZero (Measure.pi μ) := neZero_pi
  have hpi_q : Measure.pi q =
      (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) :=
    pi_withDensity_eq_withDensity_pi hq hf_meas hf_nn
  have hprod_meas : AEMeasurable (fun x : ∀ i, α i ↦ ∏ i, f i (x i)) (Measure.pi μ) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦
      (hf_meas i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ i)
  have hne : ∀ i, ∀ᵐ y ∂(q i), f i y ≠ 0 :=
    fun i ↦ (ae_pos_of_eq_withDensity (hq i) (hf_meas i)).mono fun _ h ↦ h.ne'
  have hae_ne : ∀ᵐ x ∂Measure.pi q, ∀ i, f i (x i) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually (hne i)
  have hae_log : (fun x : ∀ i, α i ↦ Real.log (∏ i, f i (x i))) =ᵐ[Measure.pi q]
      fun x ↦ ∑ i, Real.log (f i (x i)) :=
    hae_ne.mono fun x hx ↦ Real.log_prod fun i _ ↦ hx i
  have hlog_int : Integrable (fun x : ∀ i, α i ↦ Real.log (∏ i, f i (x i))) (Measure.pi q) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (hf_log i)).congr hae_log.symm
  exact variationalELBO_eq_log_gibbsPartition_sub_klDiv hpi_q hprod_meas hL hΦ_int hlog_int

end MeanFieldProduct

/-! ### CAVI marginal potentials, coordinate updates, and monotonicity -/

section CAVI

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

omit [Fintype ι] in
private lemma sigmaFinite_update (q : ∀ j, Measure (α j)) [∀ j, SigmaFinite (q j)]
    (i : ι) (q_i' : Measure (α i)) [SigmaFinite q_i'] (j : ι) :
    SigmaFinite (Function.update q i q_i' j) := by
  by_cases hj : j = i
  · subst hj; simpa
  · simpa [Function.update_of_ne hj] using inferInstanceAs (SigmaFinite (q j))

omit [Fintype ι] in
private lemma isProbabilityMeasure_update (q : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (q j)]
    (i : ι) (q_i' : Measure (α i)) [IsProbabilityMeasure q_i'] (j : ι) :
    IsProbabilityMeasure (Function.update q i q_i' j) := by
  by_cases hj : j = i
  · subst hj; simpa
  · simpa [Function.update_of_ne hj] using inferInstanceAs (IsProbabilityMeasure (q j))

/-- The CAVI marginal potential for coordinate `i`:
$\Psi_i^{(q)}(y) = \int \Phi(\mathrm{update}(x, i, y))\,\mathrm{d}(\bigotimes_j q_j)(x)$. -/
@[expose] noncomputable def caviMarginalPotential (q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ)
    (i : ι) (y : α i) : ℝ :=
  ∫ x, Φ (Function.update x i y) ∂(Measure.pi q)

/-- Unfolding equation for `ProbabilityTheory.caviMarginalPotential`. -/
theorem caviMarginalPotential_def (q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ) (i : ι) :
    caviMarginalPotential q Φ i = fun y ↦ ∫ x, Φ (Function.update x i y) ∂(Measure.pi q) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.caviMarginalPotential`. -/
@[simp, grind =]
theorem caviMarginalPotential_apply (q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ) (i : ι)
    (y : α i) :
    caviMarginalPotential q Φ i y = ∫ x, Φ (Function.update x i y) ∂(Measure.pi q) := rfl

/-- Strong measurability of `ProbabilityTheory.caviMarginalPotential` when `Φ` is measurable and
each `q j` is `σ`-finite. -/
theorem stronglyMeasurable_caviMarginalPotential (q : ∀ j, Measure (α j))
    [∀ j, SigmaFinite (q j)] {Φ : (∀ j, α j) → ℝ} (hΦ : Measurable Φ) (i : ι) :
    StronglyMeasurable (caviMarginalPotential q Φ i) := by
  have hm : StronglyMeasurable (fun p : (∀ j, α j) × α i ↦ Φ (Function.update p.1 i p.2)) :=
    (hΦ.comp measurable_update').stronglyMeasurable
  simpa only [caviMarginalPotential_def] using hm.integral_prod_left'

/-- Measurability of `ProbabilityTheory.caviMarginalPotential` when `Φ` is measurable and each
`q j` is `σ`-finite. -/
@[fun_prop]
theorem measurable_caviMarginalPotential (q : ∀ j, Measure (α j))
    [∀ j, SigmaFinite (q j)] {Φ : (∀ j, α j) → ℝ} (hΦ : Measurable Φ) (i : ι) :
    Measurable (caviMarginalPotential q Φ i) :=
  (stronglyMeasurable_caviMarginalPotential q hΦ i).measurable

private lemma map_update_pi_eq_pi_update_dirac (q : ∀ j, Measure (α j)) [∀ j, SigmaFinite (q j)]
    (i : ι) [IsProbabilityMeasure (q i)] (y : α i) :
    (Measure.pi q).map (fun x ↦ Function.update x i y) =
      Measure.pi (Function.update q i (Measure.dirac y)) := by
  have hsf := sigmaFinite_update q i (Measure.dirac y)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun x : ∀ j, α j ↦ Function.update x i y) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  by_cases hy : y ∈ s i
  · have hpre : (fun x : ∀ j, α j ↦ Function.update x i y) ⁻¹' Set.univ.pi s =
        Set.univ.pi (Function.update s i Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h j
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · intro h j
        by_cases hj : j = i
        · subst hj; simpa using hy
        · simpa [Function.update_of_ne hj] using h j
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [Function.update_self, Measure.dirac_apply' _ (hs j), hy]
    · simp [Function.update_of_ne hj]
  · have hpre : (fun x : ∀ j, α j ↦ Function.update x i y) ⁻¹' Set.univ.pi s = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_empty_iff_false,
        iff_false, not_forall]
      refine ⟨i, ?_⟩
      simpa [Function.update_self] using hy
    rw [hpre, measure_empty]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Function.update_self, Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hy]

/-- Replacing coordinate `i` of `q` leaves `caviMarginalPotential q Φ i` unchanged. -/
theorem caviMarginalPotential_update_self (q : ∀ j, Measure (α j))
    [∀ j, SigmaFinite (q j)] (i : ι) [IsProbabilityMeasure (q i)] (q_i' : Measure (α i))
    [IsProbabilityMeasure q_i'] {Φ : (∀ j, α j) → ℝ} (hΦ : Measurable Φ) :
    caviMarginalPotential (Function.update q i q_i') Φ i = caviMarginalPotential q Φ i := by
  ext y
  have hsf := sigmaFinite_update q i q_i'
  have hprob : IsProbabilityMeasure (Function.update q i q_i' i) := by
    simpa only [Function.update_self]
  have hm : Measurable (fun x : ∀ j, α j ↦ Function.update x i y) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  rw [caviMarginalPotential_apply, caviMarginalPotential_apply,
    ← integral_map hm.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map hm.aemeasurable hΦ.aestronglyMeasurable,
    map_update_pi_eq_pi_update_dirac q i y,
    map_update_pi_eq_pi_update_dirac (Function.update q i q_i') i y,
    Function.update_idem]

/-- Integrability of `caviMarginalPotential q Φ i` with respect to `q i` whenever `Φ` is
integrable against `Measure.pi q`. -/
theorem integrable_caviMarginalPotential (q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) {Φ : (∀ j, α j) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi q)) :
    Integrable (caviMarginalPotential q Φ i) (q i) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi q i
  have hcomp : Integrable (fun p : (∀ j, α j) × α i ↦ Φ (Function.update p.1 i p.2))
      ((Measure.pi q).prod (q i)) := hmp.integrable_comp_of_integrable hΦ_int
  have hcomp' : Integrable (fun p : α i × (∀ j, α j) ↦ Φ (Function.update p.2 i p.1))
      ((q i).prod (Measure.pi q)) :=
    (Measure.measurePreserving_swap).integrable_comp_of_integrable hcomp
  simpa only [caviMarginalPotential_def] using hcomp'.integral_prod_left

/-- Expectation of `caviMarginalPotential q Φ i` under `q i` equals the full expectation of `Φ`
under `Measure.pi q`. -/
theorem integral_caviMarginalPotential_eq_integral_pi (q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) {Φ : (∀ j, α j) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi q)) :
    ∫ y, caviMarginalPotential q Φ i y ∂(q i) = ∫ x, Φ x ∂(Measure.pi q) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi q i
  have hcomp : Integrable (fun p : (∀ j, α j) × α i ↦ Φ (Function.update p.1 i p.2))
      ((Measure.pi q).prod (q i)) := hmp.integrable_comp_of_integrable hΦ_int
  rw [← TauCeti.integral_integral_update_pi q i hΦ_int,
    integral_integral_swap hcomp]
  rfl

/-- The CAVI coordinate update measure at coordinate `i`:
$q_i^\star = \mu_{\Psi_i^{(q)}}$ relative to the prior coordinate measure `μ i`. -/
@[expose] noncomputable def caviUpdateMeasure (μ q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ)
    (i : ι) : Measure (α i) :=
  gibbsPosterior (μ i) (caviMarginalPotential q Φ i)

/-- Unfolding equation for `ProbabilityTheory.caviUpdateMeasure`. -/
theorem caviUpdateMeasure_def (μ q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ) (i : ι) :
    caviUpdateMeasure μ q Φ i = gibbsPosterior (μ i) (caviMarginalPotential q Φ i) := rfl

/-- Evaluation of `ProbabilityTheory.caviUpdateMeasure` on a measurable set. -/
theorem caviUpdateMeasure_apply (μ q : ∀ i, Measure (α i)) (Φ : (∀ i, α i) → ℝ) (i : ι)
    {s : Set (α i)} (hs : MeasurableSet s) :
    caviUpdateMeasure μ q Φ i s =
      ∫⁻ y in s, ENNReal.ofReal (gibbsDensity (μ i) (caviMarginalPotential q Φ i) y) ∂(μ i) :=
  gibbsPosterior_apply (μ i) (caviMarginalPotential q Φ i) hs

/-- Whenever `μ i` is nonzero and `exp (-caviMarginalPotential q Φ i)` is integrable against `μ i`,
`caviUpdateMeasure μ q Φ i` is a probability measure. -/
theorem isProbabilityMeasure_caviUpdateMeasure (μ q : ∀ j, Measure (α j)) (Φ : (∀ j, α j) → ℝ)
    (i : ι) [NeZero (μ i)]
    (hL : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ i y)) (μ i)) :
    IsProbabilityMeasure (caviUpdateMeasure μ q Φ i) :=
  isProbabilityMeasure_gibbsPosterior hL

/-- **CAVI coordinate reduction**: updating factor `i` of a product family `(q, f)` to
`(q_i', f_i')` reduces the joint ELBO to the one-dimensional ELBO of `(q_i', f_i')` against
`caviMarginalPotential q Φ i`, up to the additive differential-entropy constant of the remaining
coordinates. -/
theorem variationalELBO_pi_update_eq (μ q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) (q_i' : Measure (α i)) [IsProbabilityMeasure q_i']
    (f : ∀ j, α j → ℝ) (f_i' : α i → ℝ) {Φ : (∀ j, α j) → ℝ}
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi (Function.update q i q_i')))
    (hf_ne : ∀ j, j ≠ i → ∀ᵐ y ∂(q j), f j y ≠ 0)
    (hf_i'_ne : ∀ᵐ y ∂q_i', f_i' y ≠ 0)
    (hf_log : ∀ j, j ≠ i → Integrable (fun y ↦ Real.log (f j y)) (q j))
    (hf_i'_log : Integrable (fun y ↦ Real.log (f_i' y)) q_i') :
    variationalELBO (Measure.pi μ) (Measure.pi (Function.update q i q_i'))
        (fun x ↦ ∏ j, Function.update f i f_i' j (x j)) Φ =
      variationalELBO (μ i) q_i' f_i' (caviMarginalPotential q Φ i) -
        ∑ j ∈ Finset.univ.erase i, ∫ y, Real.log (f j y) ∂(q j) := by
  let q' := Function.update q i q_i'
  let f' := Function.update f i f_i'
  have hq'_prob := isProbabilityMeasure_update q i q_i'
  have hf'_ne : ∀ j, ∀ᵐ y ∂(q' j), f' j y ≠ 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [q', f'] using hf_i'_ne
    · simpa [q', f', Function.update_of_ne hj] using hf_ne j hj
  have hf'_log : ∀ j, Integrable (fun y ↦ Real.log (f' j y)) (q' j) := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [q', f'] using hf_i'_log
    · simpa [q', f', Function.update_of_ne hj] using hf_log j hj
  have hΦ_eq : ∫ x, Φ x ∂(Measure.pi q') = ∫ y, caviMarginalPotential q Φ i y ∂q_i' := by
    have h := integral_caviMarginalPotential_eq_integral_pi q' i hΦ_int
    simp only [q', Function.update_self] at h
    rw [← h, caviMarginalPotential_update_self q i q_i' hΦ_meas]
  have hlog_eq : ∫ x, Real.log (∏ j, f' j (x j)) ∂(Measure.pi q') =
      ∫ y, Real.log (f_i' y) ∂q_i' + ∑ j ∈ Finset.univ.erase i, ∫ y, Real.log (f j y) ∂(q j) := by
    rw [integral_log_prod_pi hf'_ne hf'_log,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [q', f']
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [q', f', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [variationalELBO_def, variationalELBO_def, hΦ_eq, hlog_eq]
  ring

/-- **Exact CAVI ELBO gain identity**: updating coordinate `i` to `caviUpdateMeasure μ q Φ i`
increases the ELBO by precisely
`(InformationTheory.klDiv (q i) (caviUpdateMeasure μ q Φ i)).toReal`. -/
theorem variationalELBO_caviUpdate_eq_add_klDiv (μ q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) [SigmaFinite (μ i)] [NeZero (μ i)]
    (f : ∀ j, α j → ℝ) {Φ : (∀ j, α j) → ℝ}
    (hq : ∀ j, q j = (μ j).withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hf_meas : ∀ j, AEMeasurable (f j) (μ j))
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi q))
    (hΦ_int_upd :
      Integrable Φ (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i))))
    (hL_i : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ i y)) (μ i))
    (hf_log : ∀ j, Integrable (fun y ↦ Real.log (f j y)) (q j)) :
    variationalELBO (Measure.pi μ)
        (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i)))
        (fun x ↦ ∏ j, Function.update f i
          (gibbsDensity (μ i) (caviMarginalPotential q Φ i)) j (x j)) Φ =
      variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ +
        (InformationTheory.klDiv (q i) (caviUpdateMeasure μ q Φ i)).toReal := by
  let q_star := caviUpdateMeasure μ q Φ i
  let f_star := gibbsDensity (μ i) (caviMarginalPotential q Φ i)
  have h_prob_star : IsProbabilityMeasure q_star :=
    isProbabilityMeasure_caviUpdateMeasure μ q Φ i hL_i
  have h_prob_upd := isProbabilityMeasure_update q i q_star
  have hZ : 0 < gibbsPartition (μ i) (caviMarginalPotential q Φ i) := gibbsPartition_pos hL_i
  have hf_ne : ∀ j, j ≠ i → ∀ᵐ y ∂(q j), f j y ≠ 0 :=
    fun j _ ↦ (ae_pos_of_eq_withDensity (hq j) (hf_meas j)).mono fun _ h ↦ h.ne'
  have hcur : variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ =
      variationalELBO (μ i) (q i) (f i) (caviMarginalPotential q Φ i) -
        ∑ j ∈ Finset.univ.erase i, ∫ y, Real.log (f j y) ∂(q j) := by
    have h := variationalELBO_pi_update_eq μ q i (q i) f (f i) hΦ_meas
      (by simpa [Function.update_eq_self] using hΦ_int)
      hf_ne ((ae_pos_of_eq_withDensity (hq i) (hf_meas i)).mono fun _ h ↦ h.ne')
      (fun j _ ↦ hf_log j) (hf_log i)
    simpa only [Function.update_eq_self] using h
  have hΨ_int_cur : Integrable (caviMarginalPotential q Φ i) (q i) :=
    integrable_caviMarginalPotential q i hΦ_int
  have hcur_kl : variationalELBO (μ i) (q i) (f i) (caviMarginalPotential q Φ i) =
      Real.log (gibbsPartition (μ i) (caviMarginalPotential q Φ i)) -
        (InformationTheory.klDiv (q i) q_star).toReal :=
    variationalELBO_eq_log_gibbsPartition_sub_klDiv (hq i) (hf_meas i) hL_i
      hΨ_int_cur (hf_log i)
  have hΨ_int_upd : Integrable (caviMarginalPotential q Φ i) q_star := by
    have h := integrable_caviMarginalPotential (Function.update q i q_star) i hΦ_int_upd
    rwa [Function.update_self, caviMarginalPotential_update_self q i q_star hΦ_meas] at h
  have hf_star_ne : ∀ᵐ y ∂q_star, f_star y ≠ 0 :=
    ae_of_all q_star fun y ↦ (gibbsDensity_pos_of_partition_pos hZ y).ne'
  have hf_star_log : Integrable (fun y ↦ Real.log (f_star y)) q_star := by
    have hlog : (fun y ↦ Real.log (f_star y)) =
        fun y ↦ -Real.log (gibbsPartition (μ i) (caviMarginalPotential q Φ i)) -
          caviMarginalPotential q Φ i y :=
      funext (log_gibbsDensity_eq hZ)
    rw [hlog]
    exact (integrable_const _).sub hΨ_int_upd
  have hupd : variationalELBO (Measure.pi μ) (Measure.pi (Function.update q i q_star))
        (fun x ↦ ∏ j, Function.update f i f_star j (x j)) Φ =
      variationalELBO (μ i) q_star f_star (caviMarginalPotential q Φ i) -
        ∑ j ∈ Finset.univ.erase i, ∫ y, Real.log (f j y) ∂(q j) :=
    variationalELBO_pi_update_eq μ q i q_star f f_star hΦ_meas hΦ_int_upd
      hf_ne hf_star_ne (fun j _ ↦ hf_log j) hf_star_log
  have hupd_elbo : variationalELBO (μ i) q_star f_star (caviMarginalPotential q Φ i) =
      Real.log (gibbsPartition (μ i) (caviMarginalPotential q Φ i)) :=
    variationalELBO_gibbsPosterior_eq_log_gibbsPartition hL_i hΨ_int_upd
  rw [hupd, hupd_elbo, hcur, hcur_kl]
  ring

/-- **CAVI monotonicity**: one coordinate update of a mean-field variational family never decreases
the ELBO. -/
theorem variationalELBO_caviUpdate_ge (μ q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) [SigmaFinite (μ i)] [NeZero (μ i)]
    (f : ∀ j, α j → ℝ) {Φ : (∀ j, α j) → ℝ}
    (hq : ∀ j, q j = (μ j).withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hf_meas : ∀ j, AEMeasurable (f j) (μ j))
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi q))
    (hΦ_int_upd :
      Integrable Φ (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i))))
    (hL_i : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ i y)) (μ i))
    (hf_log : ∀ j, Integrable (fun y ↦ Real.log (f j y)) (q j)) :
    variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ ≤
      variationalELBO (Measure.pi μ)
        (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i)))
        (fun x ↦ ∏ j, Function.update f i
          (gibbsDensity (μ i) (caviMarginalPotential q Φ i)) j (x j)) Φ := by
  rw [variationalELBO_caviUpdate_eq_add_klDiv μ q i f hq hf_meas hΦ_meas hΦ_int hΦ_int_upd
    hL_i hf_log]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **CAVI optimality characterization**: a CAVI coordinate update leaves the ELBO unchanged if
and only if the current coordinate factor `q i` already equals `caviUpdateMeasure μ q Φ i`. -/
theorem variationalELBO_caviUpdate_eq_iff (μ q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) [SigmaFinite (μ i)] [NeZero (μ i)]
    (f : ∀ j, α j → ℝ) {Φ : (∀ j, α j) → ℝ}
    (hq : ∀ j, q j = (μ j).withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hf_meas : ∀ j, AEMeasurable (f j) (μ j))
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi q))
    (hΦ_int_upd :
      Integrable Φ (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i))))
    (hL_i : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ i y)) (μ i))
    (hf_log : ∀ j, Integrable (fun y ↦ Real.log (f j y)) (q j)) :
    variationalELBO (Measure.pi μ)
        (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i)))
        (fun x ↦ ∏ j, Function.update f i
          (gibbsDensity (μ i) (caviMarginalPotential q Φ i)) j (x j)) Φ =
      variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ ↔
        q i = caviUpdateMeasure μ q Φ i := by
  let q_star := caviUpdateMeasure μ q Φ i
  have h_prob_star : IsProbabilityMeasure q_star :=
    isProbabilityMeasure_caviUpdateMeasure μ q Φ i hL_i
  have h_ac : q i ≪ q_star :=
    withDensity_absolutelyContinuous_gibbsPosterior (hq i)
      (aemeasurable_of_integrable_exp_neg hL_i) (gibbsPartition_pos hL_i)
  have h_llr : Integrable (llr (q i) q_star) (q i) :=
    integrable_llr_withDensity_gibbsPosterior (hq i) (hf_meas i)
      (aemeasurable_of_integrable_exp_neg hL_i) (gibbsPartition_pos hL_i)
      (integrable_caviMarginalPotential q i hΦ_int) (hf_log i)
  have h_ne_top : InformationTheory.klDiv (q i) q_star ≠ ∞ :=
    InformationTheory.klDiv_ne_top h_ac h_llr
  rw [variationalELBO_caviUpdate_eq_add_klDiv μ q i f hq hf_meas hΦ_meas hΦ_int hΦ_int_upd
    hL_i hf_log, add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left h_ne_top]
  exact InformationTheory.klDiv_eq_zero_iff

/-- **Strict CAVI improvement**: whenever `q i ≠ caviUpdateMeasure μ q Φ i`, updating coordinate `i`
strictly increases the variational ELBO. -/
theorem variationalELBO_caviUpdate_gt (μ q : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (q j)] (i : ι) [SigmaFinite (μ i)] [NeZero (μ i)]
    (f : ∀ j, α j → ℝ) {Φ : (∀ j, α j) → ℝ}
    (hq : ∀ j, q j = (μ j).withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hf_meas : ∀ j, AEMeasurable (f j) (μ j))
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi q))
    (hΦ_int_upd :
      Integrable Φ (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i))))
    (hL_i : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ i y)) (μ i))
    (hf_log : ∀ j, Integrable (fun y ↦ Real.log (f j y)) (q j))
    (hne : q i ≠ caviUpdateMeasure μ q Φ i) :
    variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ <
      variationalELBO (Measure.pi μ)
        (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i)))
        (fun x ↦ ∏ j, Function.update f i
          (gibbsDensity (μ i) (caviMarginalPotential q Φ i)) j (x j)) Φ := by
  have hge := variationalELBO_caviUpdate_ge μ q i f hq hf_meas hΦ_meas hΦ_int hΦ_int_upd
    hL_i hf_log
  have hne_elbo : variationalELBO (Measure.pi μ)
      (Measure.pi (Function.update q i (caviUpdateMeasure μ q Φ i)))
      (fun x ↦ ∏ j, Function.update f i
        (gibbsDensity (μ i) (caviMarginalPotential q Φ i)) j (x j)) Φ ≠
      variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ := by
    rwa [ne_eq, variationalELBO_caviUpdate_eq_iff μ q i f hq hf_meas hΦ_meas hΦ_int hΦ_int_upd
      hL_i hf_log]
  exact lt_of_le_of_ne hge hne_elbo.symm

end CAVI

/-! ### Non-vacuity witness: coupled binary Ising model on `Fin 2 → Bool` -/

section ConcreteWitness

private lemma lintegral_count_bool (g : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, g b ∂Measure.count = g true + g false := by
  rw [lintegral_fintype, Fintype.sum_bool]
  simp

private lemma withDensity_count_singleton (g : Bool → ℝ) (b : Bool) :
    (Measure.count : Measure Bool).withDensity (fun x ↦ ENNReal.ofReal (g x)) {b} =
      ENNReal.ofReal (g b) := by
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]

/-- Concrete coupled two-spin model on `Fin 2 → Bool` with counting reference measure and coupling
potential $\Phi(x) = 2\cdot\mathbf{1}_{x_0 \ne x_1}$, starting from asymmetric product factors and
strictly improving the ELBO in one CAVI update at coordinate `0`. -/
theorem exists_finTwo_bool_cavi_strict_improvement :
    let μ : Fin 2 → Measure Bool := fun _ ↦ Measure.count
    let Φ : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = x 1 then 0 else 2
    ∃ (f : Fin 2 → Bool → ℝ) (q : Fin 2 → Measure Bool),
      (∀ i, Measurable (f i) ∧ ∀ b, 0 < f i b) ∧
      (∀ i, q i = (μ i).withDensity (fun b ↦ ENNReal.ofReal (f i b))) ∧
      (∀ i, IsProbabilityMeasure (q i)) ∧
      IsProbabilityMeasure (caviUpdateMeasure μ q Φ 0) ∧
      q 0 ≠ caviUpdateMeasure μ q Φ 0 ∧
      variationalELBO (Measure.pi μ) (Measure.pi q) (fun x ↦ ∏ j, f j (x j)) Φ <
        variationalELBO (Measure.pi μ)
          (Measure.pi (Function.update q 0 (caviUpdateMeasure μ q Φ 0)))
          (fun x ↦ ∏ j, Function.update f 0
            (gibbsDensity (μ 0) (caviMarginalPotential q Φ 0)) j (x j)) Φ := by
  intro μ Φ
  let f : Fin 2 → Bool → ℝ :=
    ![fun b ↦ if b then 1 / 4 else 3 / 4, fun b ↦ if b then 3 / 4 else 1 / 4]
  let q : Fin 2 → Measure Bool := fun i ↦ (μ i).withDensity (fun b ↦ ENNReal.ofReal (f i b))
  have hf_meas : ∀ i, Measurable (f i) := fun _ ↦ measurable_of_finite _
  have hf_pos : ∀ i b, 0 < f i b := by
    intro i b
    fin_cases i <;> cases b <;> norm_num [f]
  have h1 : ∀ i, ∫⁻ b, ENNReal.ofReal (f i b) ∂(μ i) = 1 := by
    intro i
    dsimp [μ]
    rw [lintegral_count_bool]
    fin_cases i <;>
    · simp only [f]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hq_prob : ∀ i, IsProbabilityMeasure (q i) :=
    fun i ↦ isProbabilityMeasure_withDensity_ofReal rfl (h1 i)
  have hΦ_meas : Measurable Φ := measurable_of_finite _
  have hL : Integrable (fun y ↦ Real.exp (-caviMarginalPotential q Φ 0 y)) (μ 0) :=
    Integrable.of_finite
  have hupd_prob : IsProbabilityMeasure (caviUpdateMeasure μ q Φ 0) :=
    isProbabilityMeasure_caviUpdateMeasure μ q Φ 0 hL
  have hupd_all := isProbabilityMeasure_update q 0 (caviUpdateMeasure μ q Φ 0)
  have hΦ_int : Integrable Φ (Measure.pi q) := Integrable.of_finite
  have hΦ_int_upd : Integrable Φ (Measure.pi (Function.update q 0 (caviUpdateMeasure μ q Φ 0))) :=
    Integrable.of_finite
  have hf_log : ∀ j, Integrable (fun y ↦ Real.log (f j y)) (q j) := fun _ ↦ Integrable.of_finite
  have hne : q 0 ≠ caviUpdateMeasure μ q Φ 0 := by
    have hq_bool (i : Fin 2) (b : Bool) : q i {b} = ENNReal.ofReal (f i b) :=
      withDensity_count_singleton (f i) b
    have hq1_real (b : Bool) : (q 1).real {b} = f 1 b := by
      simp only [Measure.real, hq_bool, ENNReal.toReal_ofReal (hf_pos 1 b).le]
    have hmarg (b : Bool) : caviMarginalPotential q Φ 0 b = if b then 1 / 2 else 3 / 2 := by
      rw [caviMarginalPotential_apply]
      have hΦ_eq : (fun x : Fin 2 → Bool ↦ Φ (Function.update x 0 b)) =
          fun x ↦ (fun c : Bool ↦ if b = c then (0 : ℝ) else 2) (x 1) := by
        ext x
        simp only [Φ, Function.update_apply]
        cases b <;> cases hx1 : x 1 <;> simp
      rw [hΦ_eq, integral_comp_eval (μ := q) (i := (1 : Fin 2))
          (f := fun c : Bool ↦ if b = c then (0 : ℝ) else 2)
          (measurable_of_finite _).aestronglyMeasurable,
        integral_fintype Integrable.of_finite, Fintype.sum_bool, hq1_real true, hq1_real false]
      cases b <;> simp [f] <;> norm_num
    have hZ : 0 < gibbsPartition (μ 0) (caviMarginalPotential q Φ 0) := gibbsPartition_pos hL
    have hupd (b : Bool) : caviUpdateMeasure μ q Φ 0 {b} =
        ENNReal.ofReal (gibbsDensity (μ 0) (caviMarginalPotential q Φ 0) b) := by
      rw [caviUpdateMeasure_apply _ _ _ _ (measurableSet_singleton _), lintegral_singleton,
        show μ 0 = Measure.count from rfl, Measure.count_singleton, mul_one]
    intro heq
    have h_lt_q : q 0 {true} < q 0 {false} := by
      rw [hq_bool, hq_bool]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num [f]) |>.mpr (by norm_num [f])
    have h_lt_upd : caviUpdateMeasure μ q Φ 0 {false} < caviUpdateMeasure μ q Φ 0 {true} := by
      rw [hupd, hupd, ENNReal.ofReal_lt_ofReal_iff (gibbsDensity_pos_of_partition_pos hZ true)]
      rw [gibbsDensity_apply, gibbsDensity_apply, hmarg true, hmarg false]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (inv_pos.mpr hZ)
    rw [heq] at h_lt_q
    exact (lt_asymm h_lt_q h_lt_upd).elim
  exact ⟨f, q, fun i ↦ ⟨hf_meas i, hf_pos i⟩, fun _ ↦ rfl, hq_prob, hupd_prob, hne,
    variationalELBO_caviUpdate_gt μ q 0 f (fun _ ↦ rfl) (fun i ↦ (hf_meas i).aemeasurable)
      hΦ_meas hΦ_int hΦ_int_upd hL hf_log hne⟩

end ConcreteWitness

end ProbabilityTheory
