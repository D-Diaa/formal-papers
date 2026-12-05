module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Compact-Parameter Wald--Schwartz Posterior Consistency and Credible-Ball Contraction

Finite-sample likelihoods, log-likelihoods, and Bayes posterior measures; compact-domain
Wald--Schwartz uniform log-likelihood decay via `ProbabilityTheory.strong_law_ae_real`; consistency
of approximate MLE/MAP estimators and posteriors; and Hausdorff contraction of minimal
$(1 - \alpha)$-credible closed balls plus a constant-density non-identifiability counterexample.

## Main declarations

* `ProbabilityTheory.sampleLikelihood`, `ProbabilityTheory.sampleLogLikelihood`,
  `ProbabilityTheory.posteriorDensityMeasure`: $N$-sample product likelihood, log-likelihood, and
  normalized Bayes posterior measure with prior fallback.
* `ProbabilityTheory.integral_log_lt_of_withDensity_ne_ae`,
  `ProbabilityTheory.ae_exists_sampleLogLikelihood_sub_le`,
  `ProbabilityTheory.tendsto_estimator_of_logLikelihood_ae`,
  `ProbabilityTheory.tendsto_posteriorDensityMeasure_compl_ball_zero_ae`: strict KL optimality,
  Wald--Schwartz uniform decay, approximate MLE/MAP consistency, and Bayesian posterior consistency.
* `ProbabilityTheory.minimalCredibleRadius`, `ProbabilityTheory.coverage_minimalCredibleRadius`,
  `ProbabilityTheory.tendsto_minimalCredibleRadius_zero_ae`,
  `ProbabilityTheory.tendsto_hausdorffDist_credibleBall_singleton_zero_ae`,
  `ProbabilityTheory.not_posteriorConsistency_of_const_density`: minimal credible closed-ball
  radius, outer-continuity coverage, Hausdorff contraction, and non-identifiable sharpness.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section SampleLikelihood
variable {Ξ Θ : Type*}

/-- Product likelihood $L_N(\theta; s) := \prod_{i \in \mathrm{Fin}\,N} f(s_i, \theta)$. -/
def sampleLikelihood (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) (θ : Θ) : ℝ := ∏ i : Fin N, f (s i) θ

/-- Function-level unfolding for `ProbabilityTheory.sampleLikelihood`. -/
lemma sampleLikelihood_def (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) :
    sampleLikelihood f N s = fun θ ↦ ∏ i : Fin N, f (s i) θ := by rfl

/-- Pointwise evaluation for `ProbabilityTheory.sampleLikelihood`. -/
@[simp, grind =] lemma sampleLikelihood_apply (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) (θ : Θ) :
    sampleLikelihood f N s θ = ∏ i : Fin N, f (s i) θ := by rfl

/-- Empty-sample normalization $L_0(\theta; s) = 1$ for `sampleLikelihood`. -/
@[grind =] lemma sampleLikelihood_zero (f : Ξ → Θ → ℝ) (s : Fin 0 → Ξ) (θ : Θ) :
    sampleLikelihood f 0 s θ = 1 := by simp [sampleLikelihood_apply]

/-- One-step product recursion for `sampleLikelihood` on `Fin (N + 1)`. -/
lemma sampleLikelihood_succ (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin (N + 1) → Ξ) (θ : Θ) :
    sampleLikelihood f (N + 1) s θ =
      sampleLikelihood f N (fun i ↦ s i.castSucc) θ * f (s (Fin.last N)) θ := by
  simp [sampleLikelihood_apply, Fin.prod_univ_castSucc]

/-- Nonnegative component densities yield nonnegative `sampleLikelihood`. -/
theorem sampleLikelihood_nonneg {f : Ξ → Θ → ℝ} {N : ℕ} {s : Fin N → Ξ} {θ : Θ}
    (hf : ∀ i, 0 ≤ f (s i) θ) : 0 ≤ sampleLikelihood f N s θ := Finset.prod_nonneg fun i _ ↦ hf i

/-- Positive component densities yield positive `sampleLikelihood`. -/
theorem sampleLikelihood_pos {f : Ξ → Θ → ℝ} {N : ℕ} {s : Fin N → Ξ} {θ : Θ}
    (hf : ∀ i, 0 < f (s i) θ) : 0 < sampleLikelihood f N s θ := Finset.prod_pos fun i _ ↦ hf i

/-- Additive log-likelihood $\sum_{i \in \mathrm{Fin}\,N} \log f(s_i, \theta)$. -/
noncomputable def sampleLogLikelihood (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) (θ : Θ) : ℝ :=
  ∑ i : Fin N, Real.log (f (s i) θ)

/-- Function-level unfolding for `ProbabilityTheory.sampleLogLikelihood`. -/
lemma sampleLogLikelihood_def (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) :
    sampleLogLikelihood f N s = fun θ ↦ ∑ i : Fin N, Real.log (f (s i) θ) := by rfl

/-- Pointwise evaluation for `ProbabilityTheory.sampleLogLikelihood`. -/
@[simp, grind =] lemma sampleLogLikelihood_apply (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) (θ : Θ) :
    sampleLogLikelihood f N s θ = ∑ i : Fin N, Real.log (f (s i) θ) := by rfl

/-- Empty-sample normalization $\ell_0(\theta; s) = 0$ for `sampleLogLikelihood`. -/
@[grind =] lemma sampleLogLikelihood_zero (f : Ξ → Θ → ℝ) (s : Fin 0 → Ξ) (θ : Θ) :
    sampleLogLikelihood f 0 s θ = 0 := by simp [sampleLogLikelihood_apply]

/-- One-step additive recursion for `sampleLogLikelihood` on `Fin (N + 1)`. -/
lemma sampleLogLikelihood_succ (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin (N + 1) → Ξ) (θ : Θ) :
    sampleLogLikelihood f (N + 1) s θ =
      sampleLogLikelihood f N (fun i ↦ s i.castSucc) θ + Real.log (f (s (Fin.last N)) θ) := by
  simp [sampleLogLikelihood_apply, Fin.sum_univ_castSucc]

/-- When every $f(s_i, \theta) > 0$, $\exp(\ell_N(\theta; s)) = L_N(\theta; s)$. -/
theorem exp_sampleLogLikelihood {f : Ξ → Θ → ℝ} {N : ℕ} {s : Fin N → Ξ} {θ : Θ}
    (hf : ∀ i, 0 < f (s i) θ) :
    Real.exp (sampleLogLikelihood f N s θ) = sampleLikelihood f N s θ := by
  rw [sampleLogLikelihood_apply, sampleLikelihood_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hf i)
end SampleLikelihood

section PosteriorDensityMeasure
variable {Ξ Θ : Type*} [MeasurableSpace Θ]

/-- Normalized Bayes posterior measure updated from $\pi_0$ by `sampleLikelihood`, falling back to
$\pi_0$ when the marginal likelihood is zero or infinite. -/
noncomputable def posteriorDensityMeasure (π₀ : Measure Θ) (f : Ξ → Θ → ℝ) (N : ℕ)
    (s : Fin N → Ξ) : Measure Θ :=
  let Z : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (sampleLikelihood f N s θ) ∂π₀
  let _ := Classical.propDecidable (Z ≠ 0 ∧ Z ≠ ⊤)
  if Z ≠ 0 ∧ Z ≠ ⊤ then Z⁻¹ • π₀.withDensity (fun θ ↦ ENNReal.ofReal (sampleLikelihood f N s θ))
  else π₀

/-- Unfolding equation for `ProbabilityTheory.posteriorDensityMeasure`. -/
lemma posteriorDensityMeasure_def (π₀ : Measure Θ) (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) :
    posteriorDensityMeasure π₀ f N s =
      let Z : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (sampleLikelihood f N s θ) ∂π₀
      let _ := Classical.propDecidable (Z ≠ 0 ∧ Z ≠ ⊤)
      if Z ≠ 0 ∧ Z ≠ ⊤ then
        Z⁻¹ • π₀.withDensity (fun θ ↦ ENNReal.ofReal (sampleLikelihood f N s θ))
      else π₀ := by rfl

/-- When $\pi_0$ is a probability measure, `posteriorDensityMeasure` is a probability measure. -/
theorem isProbabilityMeasure_posteriorDensityMeasure (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) :
    IsProbabilityMeasure (posteriorDensityMeasure π₀ f N s) := by
  rw [posteriorDensityMeasure_def]; dsimp only; split_ifs with hZ
  · exact ⟨by rw [smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hZ.1 hZ.2]⟩
  · infer_instance

/-- Zero prior mass outside $S \subseteq \Theta$ is preserved by `posteriorDensityMeasure`. -/
theorem posteriorDensityMeasure_compl_eq_zero {π₀ : Measure Θ} {S : Set Θ} (hπS : π₀ Sᶜ = 0)
    (f : Ξ → Θ → ℝ) (N : ℕ) (s : Fin N → Ξ) : posteriorDensityMeasure π₀ f N s Sᶜ = 0 := by
  rw [posteriorDensityMeasure_def]; dsimp only; split_ifs with hZ
  · rw [smul_apply, smul_eq_mul, withDensity_absolutelyContinuous π₀ _ hπS, mul_zero]
  · exact hπS

/-- Real posterior mass identity on measurable $A$ under positive integrable marginal likelihood. -/
theorem posteriorDensityMeasure_real_apply {π₀ : Measure Θ} {f : Ξ → Θ → ℝ} {N : ℕ} {s : Fin N → Ξ}
    (hf_nn : ∀ᵐ θ ∂π₀, 0 ≤ sampleLikelihood f N s θ)
    (hf_int : Integrable (sampleLikelihood f N s) π₀)
    (hZ_pos : 0 < ∫ θ, sampleLikelihood f N s θ ∂π₀) {A : Set Θ} (hA : MeasurableSet A) :
    (posteriorDensityMeasure π₀ f N s).real A =
      (∫ θ in A, sampleLikelihood f N s θ ∂π₀) / (∫ θ, sampleLikelihood f N s θ ∂π₀) := by
  have hZ_eq := (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).symm
  have hZ_ne : (∫⁻ θ, ENNReal.ofReal (sampleLikelihood f N s θ) ∂π₀) ≠ 0 ∧
      (∫⁻ θ, ENNReal.ofReal (sampleLikelihood f N s θ) ∂π₀) ≠ ⊤ := by
    rw [hZ_eq]; exact ⟨(ENNReal.ofReal_pos.mpr hZ_pos).ne', ENNReal.ofReal_ne_top⟩
  have hA_eq : ∫⁻ θ in A, ENNReal.ofReal (sampleLikelihood f N s θ) ∂π₀ =
      ENNReal.ofReal (∫ θ in A, sampleLikelihood f N s θ ∂π₀) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn)).symm
  rw [posteriorDensityMeasure_def]; dsimp only
  rw [ite_eq_left hZ_ne, Measure.real, smul_apply, withDensity_apply _ hA, smul_eq_mul, hZ_eq,
    hA_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hf_nn)), div_eq_inv_mul]

/-- Ratio bound on real posterior mass of $A$ relative to $B$ of positive integrated likelihood. -/
theorem posteriorDensityMeasure_real_le_div {π₀ : Measure Θ} {f : Ξ → Θ → ℝ} {N : ℕ} {s : Fin N → Ξ}
    (hf_nn : ∀ᵐ θ ∂π₀, 0 ≤ sampleLikelihood f N s θ)
    (hf_int : Integrable (sampleLikelihood f N s) π₀) {A B : Set Θ}
    (hA : MeasurableSet A) (hB_pos : 0 < ∫ θ in B, sampleLikelihood f N s θ ∂π₀) :
    (posteriorDensityMeasure π₀ f N s).real A ≤
      (∫ θ in A, sampleLikelihood f N s θ ∂π₀) / (∫ θ in B, sampleLikelihood f N s θ ∂π₀) := by
  have hB_le := setIntegral_le_integral hf_int hf_nn (s := B)
  rw [posteriorDensityMeasure_real_apply hf_nn hf_int (hB_pos.trans_le hB_le) hA]
  exact div_le_div_of_nonneg_left (integral_nonneg_of_ae (ae_restrict_of_ae hf_nn)) hB_pos hB_le

/-- Under unit constant density $f(\xi, \theta) = 1$, the posterior equals $\pi_0$. -/
@[simp, grind =] theorem posteriorDensityMeasure_const_one (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] (N : ℕ) (s : Fin N → Ξ) :
    posteriorDensityMeasure π₀ (fun _ _ ↦ (1 : ℝ)) N s = π₀ := by
  have hlik : sampleLikelihood (fun _ : Ξ ↦ fun _ : Θ ↦ (1 : ℝ)) N s = fun _ ↦ 1 := by
    ext θ; simp [sampleLikelihood_apply]
  rw [posteriorDensityMeasure_def, hlik]; simp
end PosteriorDensityMeasure

section WaldSchwartz

private lemma slln_infinitePi_real {Ξ : Type*} [MeasurableSpace Ξ] (P₀ : Measure Ξ)
    [IsProbabilityMeasure P₀] {h : Ξ → ℝ} (hh : Integrable h P₀) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀),
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, h (ω i)) / (N : ℝ)) atTop (𝓝 (∫ ξ, h ξ ∂P₀)) := by
  let P : Measure (ℕ → Ξ) := Measure.infinitePi (fun _ : ℕ ↦ P₀); let h0 : Ξ → ℝ := hh.1.mk h
  have hh0_m : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  have hh0_ae : h =ᵐ[P₀] h0 := hh.1.ae_eq_mk; have hh0_int : Integrable h0 P₀ := hh.congr hh0_ae
  let Y : ℕ → (ℕ → Ξ) → ℝ := fun i ω ↦ h0 (ω i)
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P₀)
  have hslln := ProbabilityTheory.strong_law_ae_real Y
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) 0).integrable_comp_of_integrable hh0_int)
    (fun i j hij ↦ (hind.indepFun hij).comp hh0_m hh0_m)
    (fun i ↦ (Measure.identDistrib_eval_infinitePi P₀ i 0).comp hh0_m)
  have hmap : P.map (fun ω ↦ ω 0) = P₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) 0
  have hint : ∫ ω, Y 0 ω ∂P = ∫ ξ, h ξ ∂P₀ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable (by rw [hmap]; exact hh0_int.1), hmap]
    exact integral_congr_ae hh0_ae.symm
  filter_upwards [hslln, ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) i).quasiMeasurePreserving.ae_eq_comp hh0_ae]
    with ω hω h_eq
  exact (hint ▸ hω).congr fun N ↦
    congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ ↦ (h_eq i).symm)

private lemma sSup_ball_props {Ξ Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Ξ]
    {P₀ : Measure Ξ} [IsProbabilityMeasure P₀] {S : Set Θ} (hS : IsCompact S) {θ : Θ}
    (hθS : θ ∈ S) {φ : Ξ → Θ → ℝ} (hφ_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun τ ↦ φ ξ τ) S)
    (hφ_meas : ∀ τ ∈ S, AEMeasurable (fun ξ ↦ φ ξ τ) P₀) {g : Ξ → ℝ} (hg_int : Integrable g P₀)
    (hg_bdd : ∀ᵐ ξ ∂P₀, ∀ τ ∈ S, |φ ξ τ| ≤ 2 * g ξ) :
    (∀ r > 0, Integrable (fun ξ ↦ sSup (φ ξ '' (Metric.ball θ r ∩ S))) P₀) ∧
      Tendsto (fun k : ℕ ↦ ∫ ξ, sSup (φ ξ '' (Metric.ball θ (1 / ((k : ℝ) + 1)) ∩ S)) ∂P₀)
        atTop (𝓝 (∫ ξ, φ ξ θ ∂P₀)) ∧
      (∀ r > 0, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀),
        Tendsto (fun N : ℕ ↦
          (∑ i ∈ Finset.range N, sSup (φ (ω i) '' (Metric.ball θ r ∩ S))) / (N : ℝ)) atTop
          (𝓝 (∫ ξ, sSup (φ ξ '' (Metric.ball θ r ∩ S)) ∂P₀))) := by
  let B : Ξ → ℝ := fun ξ ↦ 2 * g ξ; have hB_int : Integrable B P₀ := hg_int.const_mul 2
  have h_norm : ∀ {r : ℝ}, 0 < r → ∀ {ξ : Ξ}, (∀ τ ∈ S, |φ ξ τ| ≤ B ξ) →
      ‖sSup (φ ξ '' (Metric.ball θ r ∩ S))‖ ≤ B ξ := fun {r} hr {ξ} hξ ↦ by
    have hU : (Metric.ball θ r ∩ S).Nonempty := ⟨θ, Metric.mem_ball_self hr, hθS⟩
    have hbdd : BddAbove (φ ξ '' (Metric.ball θ r ∩ S)) :=
      ⟨B ξ, by rintro _ ⟨τ, hτ, rfl⟩; exact (le_abs_self _).trans (hξ τ hτ.2)⟩
    rw [Real.norm_eq_abs, abs_le]; exact ⟨(neg_le_of_abs_le (hξ θ hθS)).trans
      (le_csSup hbdd (mem_image_of_mem _ ⟨Metric.mem_ball_self hr, hθS⟩)),
      csSup_le (hU.image _) fun _ ⟨τ, hτ, h_eq⟩ ↦ h_eq ▸ (le_abs_self _).trans (hξ τ hτ.2)⟩
  have h_int_r : ∀ r > 0, Integrable (fun ξ ↦ sSup (φ ξ '' (Metric.ball θ r ∩ S))) P₀ :=
    fun r hr ↦ by
      let U := Metric.ball θ r ∩ S; have hU_ne : U.Nonempty := ⟨θ, Metric.mem_ball_self hr, hθS⟩
      obtain ⟨D, hD_sub, hD_cnt, hU_cl⟩ :=
        (hS.isSeparable.mono inter_subset_right).exists_countable_dense_subset (s := U)
      have hD_ne : D.Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty.mp he, closure_empty, subset_empty_iff] at hU_cl
        exact hU_ne.ne_empty hU_cl
      have _ : Countable D := hD_cnt.to_subtype
      refine Integrable.mono' hB_int ((AEMeasurable.iSup fun d : D ↦
        hφ_meas d.1 (hD_sub d.2).2).congr ?_).aestronglyMeasurable (hg_bdd.mono fun _ ↦ h_norm hr)
      filter_upwards [hφ_cont, hg_bdd] with ξ hcont hξ
      have hbdd : BddAbove (φ ξ '' U) :=
        ⟨B ξ, by rintro _ ⟨τ, hτ, rfl⟩; exact (le_abs_self _).trans (hξ τ hτ.2)⟩
      rw [← sSup_image']; refine le_antisymm (csSup_le_csSup hbdd (hD_ne.image _)
        (image_mono hD_sub)) (csSup_le (hU_ne.image _) fun _ ⟨τ, hτU, h_eq⟩ ↦ h_eq ▸ ?_)
      refine closure_minimal (fun _ hy ↦ le_csSup (hbdd.mono (image_mono hD_sub)) hy) isClosed_Iic
        (mem_closure_iff_nhds.mpr fun V hV ↦ ?_)
      obtain ⟨W, hW, hτW, hWS⟩ := mem_nhdsWithin.mp ((hcont τ hτU.2).preimage_mem_nhdsWithin hV)
      obtain ⟨z, hzW, hzD⟩ := mem_closure_iff_nhds.mp (hU_cl hτU) W (hW.mem_nhds hτW)
      exact ⟨φ ξ z, hWS ⟨hzW, (hD_sub hzD).2⟩, mem_image_of_mem _ hzD⟩
  refine ⟨h_int_r, tendsto_integral_of_dominated_convergence B
    (fun k ↦ (h_int_r _ (by positivity)).1) hB_int
    (fun k ↦ hg_bdd.mono fun _ ↦ h_norm (by positivity)) ?_,
    fun r hr ↦ slln_infinitePi_real P₀ (h_int_r r hr)⟩
  filter_upwards [hφ_cont, hg_bdd] with ξ hcont hξ; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp (hcont θ hθS) (δ / 2) (half_pos hδ)
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hρ_pos; refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk_lt : 1 / ((k : ℝ) + 1) < ρ := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hk₀
  let U := Metric.ball θ (1 / ((k : ℝ) + 1)) ∩ S
  have hU_ne : U.Nonempty := ⟨θ, Metric.mem_ball_self (by positivity), hθS⟩
  have hbdd : BddAbove (φ ξ '' U) :=
    ⟨B ξ, by rintro _ ⟨τ, hτ, rfl⟩; exact (le_abs_self _).trans (hξ τ hτ.2)⟩
  have hge := le_csSup hbdd (mem_image_of_mem _ ⟨Metric.mem_ball_self (by positivity), hθS⟩)
  have hle : sSup (φ ξ '' U) ≤ φ ξ θ + δ / 2 :=
    csSup_le (hU_ne.image (φ ξ)) fun _ ⟨τ, hτ, h_eq⟩ ↦ by
      have hdτ := hρ hτ.2 (lt_trans hτ.1 hk_lt); rw [Real.dist_eq] at hdτ
      linarith [h_eq, (abs_lt.mp hdτ).2]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

/-- Strict population log-likelihood optimality (Gibbs's inequality) under `Measure.withDensity`
and almost-everywhere identifiability. -/
theorem integral_log_lt_of_withDensity_ne_ae {Ξ Θ : Type*} [MeasurableSpace Ξ] {ν P₀ : Measure Ξ}
    {S : Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ S) {f : Ξ → Θ → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun ξ ↦ ENNReal.ofReal (f ξ θ₀)))
    (hf_pos : ∀ θ ∈ S, ∀ᵐ ξ ∂ν, 0 < f ξ θ) (hf_meas : ∀ θ ∈ S, AEMeasurable (fun ξ ↦ f ξ θ) ν)
    (hf_int : ∀ θ ∈ S, Integrable (fun ξ ↦ f ξ θ) ν) (hf_le_one : ∀ θ ∈ S, ∫ ξ, f ξ θ ∂ν ≤ 1)
    (hf_θ₀_one : ∫ ξ, f ξ θ₀ ∂ν = 1)
    (hlog_int : ∀ θ ∈ S, Integrable (fun ξ ↦ Real.log (f ξ θ)) P₀)
    (hident : ∀ θ ∈ S, θ ≠ θ₀ → ¬ ((fun ξ ↦ f ξ θ) =ᵐ[ν] (fun ξ ↦ f ξ θ₀))) :
    ∀ θ ∈ S, θ ≠ θ₀ → ∫ ξ, Real.log (f ξ θ) ∂P₀ < ∫ ξ, Real.log (f ξ θ₀) ∂P₀ := by
  intro θ hθ hne
  have hd_m : AEMeasurable (fun ξ ↦ ENNReal.ofReal (f ξ θ₀)) ν := (hf_meas θ₀ hθ₀).ennreal_ofReal
  have hd_lt : ∀ᵐ ξ ∂ν, ENNReal.ofReal (f ξ θ₀) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hdiff_ν : Integrable (fun ξ ↦ f ξ θ₀ * (Real.log (f ξ θ₀) - Real.log (f ξ θ))) ν := by
    have h1 := (hlog_int θ₀ hθ₀).sub (hlog_int θ hθ)
    rw [hP₀, integrable_withDensity_iff_integrable_smul₀' hd_m hd_lt] at h1
    exact h1.congr ((hf_pos θ₀ hθ₀).mono fun _ h0 ↦ by simp [ENNReal.toReal_ofReal h0.le])
  let Δ : Ξ → ℝ := fun ξ ↦ (f ξ θ - f ξ θ₀) + f ξ θ₀ * (Real.log (f ξ θ₀) - Real.log (f ξ θ))
  have hsub_int : Integrable (fun ξ ↦ f ξ θ - f ξ θ₀) ν := (hf_int θ hθ).sub (hf_int θ₀ hθ₀)
  have hΔ_nn : 0 ≤ᵐ[ν] Δ := by
    filter_upwards [hf_pos θ hθ, hf_pos θ₀ hθ₀] with ξ hξ hξ0
    have hlog := Real.log_le_sub_one_of_pos (div_pos hξ hξ0)
    rw [Real.log_div hξ.ne' hξ0.ne'] at hlog
    have : f ξ θ₀ * (f ξ θ / f ξ θ₀ - 1) = f ξ θ - f ξ θ₀ := by field_simp [hξ0.ne']
    dsimp [Δ]; linarith [mul_le_mul_of_nonneg_left hlog hξ0.le]
  have hΔ_pos : 0 < ∫ ξ, Δ ξ ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae hΔ_nn (hsub_int.add hdiff_ν)]
    by_contra hsupp_le; apply hident θ hθ hne
    have hΔ0 : ∀ᵐ ξ ∂ν, Δ ξ = 0 := by rw [ae_iff]; exact nonpos_iff_eq_zero.mp (not_lt.mp hsupp_le)
    filter_upwards [hf_pos θ hθ, hf_pos θ₀ hθ₀, hΔ0] with ξ hξ hξ0 h0; by_contra hne_ξ
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos hξ hξ0)
      (fun hdiv ↦ hne_ξ ((div_eq_one_iff_eq hξ0.ne').mp hdiv))
    rw [Real.log_div hξ.ne' hξ0.ne'] at hstrict
    have : f ξ θ₀ * (f ξ θ / f ξ θ₀ - 1) = f ξ θ - f ξ θ₀ := by field_simp [hξ0.ne']
    dsimp [Δ] at h0; linarith [mul_lt_mul_of_pos_left hstrict hξ0]
  have hint_P₀ : ∫ ξ, (Real.log (f ξ θ₀) - Real.log (f ξ θ)) ∂P₀ =
      ∫ ξ, f ξ θ₀ * (Real.log (f ξ θ₀) - Real.log (f ξ θ)) ∂ν := by
    rw [hP₀, integral_withDensity_eq_integral_toReal_smul₀ hd_m hd_lt]
    exact integral_congr_ae ((hf_pos θ₀ hθ₀).mono fun _ h0 ↦ by simp [ENNReal.toReal_ofReal h0.le])
  have hint_Δ : ∫ ξ, Δ ξ ∂ν = (∫ ξ, f ξ θ ∂ν - ∫ ξ, f ξ θ₀ ∂ν) +
      ∫ ξ, f ξ θ₀ * (Real.log (f ξ θ₀) - Real.log (f ξ θ)) ∂ν := by
    change ∫ ξ, ((fun ξ ↦ f ξ θ - f ξ θ₀) ξ +
      (fun ξ ↦ f ξ θ₀ * (Real.log (f ξ θ₀) - Real.log (f ξ θ))) ξ) ∂ν = _
    rw [integral_add hsub_int hdiff_ν, integral_sub (hf_int θ hθ) (hf_int θ₀ hθ₀)]
  have hgap_pos : 0 < ∫ ξ, (Real.log (f ξ θ₀) - Real.log (f ξ θ)) ∂P₀ := by
    rw [hint_P₀]; linarith [hf_le_one θ hθ, hf_θ₀_one, hint_Δ, hΔ_pos]
  rw [integral_sub (hlog_int θ₀ hθ₀) (hlog_int θ hθ)] at hgap_pos; linarith

/-- **Wald--Schwartz Compact Uniform Log-Likelihood Ratio Decay**: on compact $S \subseteq \Theta$
around $\theta_0 \in S$, for every $\varepsilon > 0$ almost surely under
`Measure.infinitePi (fun _ : ℕ ↦ P₀)` there exist $\eta > 0$ and $N_0$ such that
$\ell_N(\theta) - \ell_N(\theta_0) \le -N \eta$ for all $N \ge N_0$ and $\theta \in S$ with
$d(\theta, \theta_0) \ge \varepsilon$. -/
theorem ae_exists_sampleLogLikelihood_sub_le {Ξ Θ : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Ξ] {P₀ : Measure Ξ} [IsProbabilityMeasure P₀]
    {S : Set Θ} (hS : IsCompact S) {θ₀ : Θ} (hθ₀ : θ₀ ∈ S) {f : Ξ → Θ → ℝ}
    (hf_pos : ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, 0 < f ξ θ) (hf_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun θ ↦ f ξ θ) S)
    (hf_meas : ∀ θ ∈ S, AEMeasurable (fun ξ ↦ f ξ θ) P₀)
    (hdom : ∃ g : Ξ → ℝ, Integrable g P₀ ∧ ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, |Real.log (f ξ θ)| ≤ g ξ)
    (hgap : ∀ θ ∈ S, θ ≠ θ₀ → ∫ ξ, Real.log (f ξ θ) ∂P₀ < ∫ ξ, Real.log (f ξ θ₀) ∂P₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀), ∃ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ ∈ S,
      ε ≤ dist θ θ₀ → sampleLogLikelihood f N (fun i ↦ ω i) θ -
        sampleLogLikelihood f N (fun i ↦ ω i) θ₀ ≤ -(N : ℝ) * η := by
  obtain ⟨g, hg_int, hg_bound⟩ := hdom
  let K : Set Θ := S \ Metric.ball θ₀ ε; have hK : IsCompact K := hS.diff Metric.isOpen_ball
  by_cases hK_ne : K.Nonempty
  · let φ : Ξ → Θ → ℝ := fun ξ θ ↦ Real.log (f ξ θ) - Real.log (f ξ θ₀)
    have hφ_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun θ ↦ φ ξ θ) S := by
      filter_upwards [hf_pos, hf_cont] with ξ hpos hcont
      exact (ContinuousOn.log hcont fun θ hθ ↦ (hpos θ hθ).ne').sub continuousOn_const
    have hφ_bdd : ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, |φ ξ θ| ≤ 2 * g ξ := by
      filter_upwards [hg_bound] with ξ hgb θ hθ
      linarith [abs_sub (Real.log (f ξ θ)) (Real.log (f ξ θ₀)), hgb θ hθ, hgb θ₀ hθ₀]
    have hlog_int : ∀ θ ∈ S, Integrable (fun ξ ↦ Real.log (f ξ θ)) P₀ := fun θ hθ ↦
      Integrable.mono' hg_int (hf_meas θ hθ).log.aestronglyMeasurable
        (hg_bound.mono fun ξ hξ ↦ hξ θ hθ)
    have h_loc : ∀ θ ∈ K, ∃ r > 0, Integrable (fun ξ ↦ sSup (φ ξ '' (Metric.ball θ r ∩ S))) P₀ ∧
        ∫ ξ, sSup (φ ξ '' (Metric.ball θ r ∩ S)) ∂P₀ < 0 := fun θ hθK ↦ by
      obtain ⟨h_int_r, h_lim, -⟩ := sSup_ball_props hS hθK.1 hφ_cont
        (fun τ hτ ↦ (hf_meas τ hτ).log.sub (hf_meas θ₀ hθ₀).log) hg_int hφ_bdd
      have hφ_neg : ∫ ξ, φ ξ θ ∂P₀ < 0 := by
        dsimp [φ]; rw [integral_sub (hlog_int θ hθK.1) (hlog_int θ₀ hθ₀)]
        linarith [hgap θ hθK.1 (fun h_eq ↦ hθK.2 (by simp [h_eq, hε]))]
      obtain ⟨k, hk⟩ := (h_lim.eventually (gt_mem_nhds hφ_neg)).exists
      exact ⟨1 / ((k : ℝ) + 1), by positivity, h_int_r _ (by positivity), hk⟩
    choose r hr_pos hr_Wint hr_int using h_loc
    obtain ⟨t, ht_cov⟩ := hK.elim_nhds_subcover' (fun θ hθ ↦ Metric.ball θ (r θ hθ))
      (fun θ hθ ↦ Metric.ball_mem_nhds θ (hr_pos θ hθ))
    have ht_ne : t.Nonempty := by
      rcases hK_ne with ⟨θ, hθ⟩; obtain ⟨x, hxt, _⟩ := mem_iUnion₂.mp (ht_cov hθ); exact ⟨x, hxt⟩
    let W : K → Ξ → ℝ := fun x ξ ↦ sSup (φ ξ '' (Metric.ball x.1 (r x.1 x.2) ∩ S))
    let μ_val : K → ℝ := fun x ↦ ∫ ξ, W x ξ ∂P₀
    obtain ⟨x_max, -, hx_max⟩ := t.exists_max_image μ_val ht_ne
    let η : ℝ := -μ_val x_max / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith [hr_int x_max.1 x_max.2]
    filter_upwards [ae_all_iff.mpr fun x : t ↦ slln_infinitePi_real P₀ (hr_Wint x.1.1 x.1.2),
      ae_all_iff.mpr fun i : ℕ ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) i).quasiMeasurePreserving.ae hφ_bdd]
      with ω hω_slln hω_bdd
    have hlt_η : ∀ x : t, μ_val x.1 < -η := fun x ↦ by
      have := hx_max x.1 x.2; dsimp [η]; linarith [hr_int x_max.1 x_max.2]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <| eventually_all.mpr fun x : t ↦
      (hω_slln x).eventually (gt_mem_nhds (hlt_η x))
    refine ⟨η, hη_pos, max N₀ 1, fun N hN θ hθS hdist ↦ ?_⟩
    have hN_pos : 0 < (N : ℝ) := by have : 1 ≤ N := (le_max_right N₀ 1).trans hN; positivity
    obtain ⟨x, hxt, hθ_ball⟩ :=
      mem_iUnion₂.mp (ht_cov ⟨hθS, by simpa [Metric.mem_ball] using hdist⟩)
    have hsum_le : ∑ i ∈ Finset.range N, W x (ω i) ≤ -(N : ℝ) * η := by
      have := (div_lt_iff₀ hN_pos).mp (hN₀ N ((le_max_left N₀ 1).trans hN) ⟨x, hxt⟩); linarith
    calc sampleLogLikelihood f N (fun i ↦ ω i) θ - sampleLogLikelihood f N (fun i ↦ ω i) θ₀
        = ∑ i : Fin N, φ (ω i) θ := by simp [sampleLogLikelihood_apply, φ, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin N, W x (ω i) := Finset.sum_le_sum fun i _ ↦ le_csSup
          ⟨2 * g (ω i), by rintro _ ⟨τ, hτ, rfl⟩; exact (le_abs_self _).trans (hω_bdd i τ hτ.2)⟩
          (mem_image_of_mem _ ⟨hθ_ball, hθS⟩)
      _ = ∑ i ∈ Finset.range N, W x (ω i) := Fin.sum_univ_eq_sum_range (fun j ↦ W x (ω j)) N
      _ ≤ -(N : ℝ) * η := hsum_le
  · refine .of_forall fun _ ↦ ⟨1, zero_lt_one, 0, fun _ _ θ hθS hdist ↦
      False.elim (hK_ne ⟨θ, hθS, by simpa [Metric.mem_ball] using hdist⟩)⟩

/-- **Strong Consistency of Approximate Maximum Likelihood and MAP Estimators**: on compact
$S \subseteq \Theta$ in a metric space, any $S$-valued estimator sequence $\hat{\theta}_N$ with
almost-surely bounded log-likelihood slack converges almost surely to $\theta_0$. -/
theorem tendsto_estimator_of_logLikelihood_ae {Ξ Θ : Type*} [MetricSpace Θ] [MeasurableSpace Ξ]
    {P₀ : Measure Ξ} [IsProbabilityMeasure P₀] {S : Set Θ} (hS : IsCompact S) {θ₀ : Θ}
    (hθ₀ : θ₀ ∈ S) {f : Ξ → Θ → ℝ} (hf_pos : ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, 0 < f ξ θ)
    (hf_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun θ ↦ f ξ θ) S)
    (hf_meas : ∀ θ ∈ S, AEMeasurable (fun ξ ↦ f ξ θ) P₀)
    (hdom : ∃ g : Ξ → ℝ, Integrable g P₀ ∧ ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, |Real.log (f ξ θ)| ≤ g ξ)
    (hgap : ∀ θ ∈ S, θ ≠ θ₀ → ∫ ξ, Real.log (f ξ θ) ∂P₀ < ∫ ξ, Real.log (f ξ θ₀) ∂P₀)
    {θHat : ℕ → (ℕ → Ξ) → Θ} (hθHat_mem : ∀ N ω, θHat N ω ∈ S)
    (hslack : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀), ∃ C : ℝ, ∀ᶠ N in atTop,
      sampleLogLikelihood f N (fun i ↦ ω i) θ₀ - C ≤
        sampleLogLikelihood f N (fun i ↦ ω i) (θHat N ω)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀), Tendsto (fun N ↦ θHat N ω) atTop (𝓝 θ₀) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ ae_exists_sampleLogLikelihood_sub_le hS hθ₀ hf_pos
    hf_cont hf_meas hdom hgap (ε := 1 / ((k : ℝ) + 1)) (by positivity), hslack] with ω hdec ⟨C, hC⟩
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := hdec k; obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C 0 / η)
  refine ⟨max (max N₀ N₁) N₂, fun N hN ↦ ?_⟩; by_contra hnot_lt
  have hup := hN₀ N ((le_max_left N₀ N₁).trans ((le_max_left _ N₂).trans hN))
    (θHat N ω) (hθHat_mem N ω) (hk.le.trans (not_lt.mp hnot_lt))
  have hlow := hN₁ N ((le_max_right N₀ N₁).trans ((le_max_left _ N₂).trans hN))
  have hN2 : N₂ ≤ N := (le_max_right _ N₂).trans hN
  have : C < (N : ℝ) * η :=
    (le_max_left C 0).trans_lt ((div_lt_iff₀ hη_pos).mp (hN₂.trans_le (by exact_mod_cast hN2)))
  linarith

/-- **Compact-Domain Wald--Schwartz Bayesian Posterior Consistency**: if $\pi_0$ is a probability
prior supported on compact $S \subseteq \Theta$ ($\pi_0(S^c) = 0$) assigning positive mass to every
relative open ball around $\theta_0 \in S$, the posterior mass outside $B(\theta_0, \varepsilon)$
converges to $0$ almost surely as $N \to \infty$. -/
theorem tendsto_posteriorDensityMeasure_compl_ball_zero_ae {Ξ Θ : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MeasurableSpace Ξ]
    {P₀ : Measure Ξ} [IsProbabilityMeasure P₀]
    {S : Set Θ} (hS : IsCompact S) (hS_meas : MeasurableSet S) {θ₀ : Θ} (hθ₀ : θ₀ ∈ S)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] (hπ_supp : π₀ Sᶜ = 0)
    (hπ_pos : ∀ r > 0, 0 < π₀ (Metric.ball θ₀ r ∩ S)) {f : Ξ → Θ → ℝ}
    (hf_pos : ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, 0 < f ξ θ) (hf_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun θ ↦ f ξ θ) S)
    (hf_meas : ∀ θ ∈ S, AEMeasurable (fun ξ ↦ f ξ θ) P₀)
    (hdom : ∃ g : Ξ → ℝ, Integrable g P₀ ∧ ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, |Real.log (f ξ θ)| ≤ g ξ)
    (hgap : ∀ θ ∈ S, θ ≠ θ₀ → ∫ ξ, Real.log (f ξ θ) ∂P₀ < ∫ ξ, Real.log (f ξ θ₀) ∂P₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P₀),
      Tendsto (fun N ↦ (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)).real (Metric.ball θ₀ ε)ᶜ)
        atTop (𝓝 0) := by
  obtain ⟨g, hg_int, hg_bound⟩ := hdom
  let ψ : Ξ → Θ → ℝ := fun ξ θ ↦ Real.log (f ξ θ₀) - Real.log (f ξ θ)
  have hψ_cont : ∀ᵐ ξ ∂P₀, ContinuousOn (fun θ ↦ ψ ξ θ) S := by
    filter_upwards [hf_pos, hf_cont] with ξ hpos hcont
    exact continuousOn_const.sub (ContinuousOn.log hcont fun θ hθ ↦ (hpos θ hθ).ne')
  have hψ_bdd : ∀ᵐ ξ ∂P₀, ∀ θ ∈ S, |ψ ξ θ| ≤ 2 * g ξ := by
    filter_upwards [hg_bound] with ξ hgb θ hθ
    linarith [abs_sub (Real.log (f ξ θ₀)) (Real.log (f ξ θ)), hgb θ₀ hθ₀, hgb θ hθ]
  obtain ⟨-, hG_lim_raw, hG_slln_r⟩ := sSup_ball_props hS hθ₀ hψ_cont
    (fun θ hθ ↦ (hf_meas θ₀ hθ₀).log.sub (hf_meas θ hθ).log) hg_int hψ_bdd
  let Gseq : ℕ → Ξ → ℝ := fun k ξ ↦ sSup (ψ ξ '' (Metric.ball θ₀ (1 / ((k : ℝ) + 1)) ∩ S))
  have hG_lim : Tendsto (fun k ↦ ∫ ξ, Gseq k ξ ∂P₀) atTop (𝓝 0) := by
    simpa [Gseq, ψ] using hG_lim_raw
  have hπ_res : π₀.restrict S = π₀ := Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have qmp := fun i : ℕ ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) i).quasiMeasurePreserving
  filter_upwards [ae_exists_sampleLogLikelihood_sub_le hS hθ₀ hf_pos hf_cont hf_meas
    ⟨g, hg_int, hg_bound⟩ hgap hε, ae_all_iff.mpr fun i ↦ (qmp i).ae hf_pos,
    ae_all_iff.mpr fun i ↦ (qmp i).ae hf_cont,
    ae_all_iff.mpr fun k : ℕ ↦ hG_slln_r (1 / ((k : ℝ) + 1)) (by positivity),
    ae_all_iff.mpr fun i ↦ (qmp i).ae hψ_bdd] with ω ⟨η, hη_pos, N₀, hN₀⟩ hpos_ω hcont_ω hGslln hψ_ω
  obtain ⟨k, hk_int⟩ := (hG_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).exists
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hGslln k).eventually (gt_mem_nhds (by linarith : ∫ ξ, Gseq k ξ ∂P₀ < η / 2)))
  let B : Set Θ := Metric.ball θ₀ (1 / ((k : ℝ) + 1)) ∩ S
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet.inter hS_meas
  have hπB_pos : 0 < π₀.real B :=
    ENNReal.toReal_pos (hπ_pos _ (by positivity)).ne' (measure_ne_top π₀ B)
  let A : Set Θ := (Metric.ball θ₀ ε)ᶜ ∩ S
  have hA_meas : MeasurableSet A := Metric.isOpen_ball.measurableSet.compl.inter hS_meas
  have h_up_lim :
      Tendsto (fun N : ℕ ↦ (π₀.real B)⁻¹ * Real.exp (-(N : ℝ) * (η / 2))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℕ ↦ -(N : ℝ) * (η / 2)) atTop atBot := by
      rw [← tendsto_neg_atTop_iff]
      simpa only [neg_mul, neg_neg] using
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hη_pos)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (π₀.real B)⁻¹
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h_up_lim
  rw [Filter.eventually_atTop]; refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN1 : N₁ ≤ N := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN_pos : 0 < (N : ℝ) := by have : 1 ≤ N := (le_max_right _ 1).trans hN; positivity
  let s : Fin N → Ξ := fun i ↦ ω i
  have hlik_int : Integrable (sampleLikelihood f N s) π₀ := by
    rw [← hπ_res, sampleLikelihood_def]
    exact (continuousOn_finsetProd (Finset.univ : Finset (Fin N)) fun i _ ↦
      hcont_ω i).integrableOn_of_subset_isCompact hS hS_meas Subset.rfl (measure_ne_top π₀ S)
  have hlik_nn : ∀ᵐ θ ∂π₀, 0 ≤ sampleLikelihood f N s θ := by
    rw [← hπ_res]; exact (ae_restrict_mem hS_meas).mono fun θ hθS ↦
      sampleLikelihood_nonneg fun i ↦ (hpos_ω i θ hθS).le
  have hL0_pos : 0 < sampleLikelihood f N s θ₀ := sampleLikelihood_pos fun i ↦ hpos_ω i θ₀ hθ₀
  have hB_low : π₀.real B * (sampleLikelihood f N s θ₀ * Real.exp (-(N : ℝ) * (η / 2))) ≤
      ∫ θ in B, sampleLikelihood f N s θ ∂π₀ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top π₀ B))
      hlik_int.integrableOn hB_meas fun θ hθB ↦ ?_
    have hsum_G : ∑ i ∈ Finset.range N, Gseq k (ω i) ≤ (N : ℝ) * (η / 2) := by
      have := (div_lt_iff₀ hN_pos).mp (hN₁ N hN1); linarith
    have hdiff : sampleLogLikelihood f N s θ₀ - sampleLogLikelihood f N s θ ≤ (N : ℝ) * (η / 2) :=
      calc sampleLogLikelihood f N s θ₀ - sampleLogLikelihood f N s θ
          = ∑ i : Fin N, ψ (ω i) θ := by
            simp [sampleLogLikelihood_apply, ψ, s, Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin N, Gseq k (ω i) := Finset.sum_le_sum fun i _ ↦ le_csSup
            ⟨2 * g (ω i), by rintro _ ⟨τ, hτ, rfl⟩; exact (le_abs_self _).trans (hψ_ω i τ hτ.2)⟩
            (mem_image_of_mem _ hθB)
        _ = ∑ i ∈ Finset.range N, Gseq k (ω i) :=
          Fin.sum_univ_eq_sum_range (fun j ↦ Gseq k (ω j)) N
        _ ≤ (N : ℝ) * (η / 2) := hsum_G
    rw [← exp_sampleLogLikelihood (fun i ↦ hpos_ω i θ₀ hθ₀),
      ← exp_sampleLogLikelihood (fun i ↦ hpos_ω i θ hθB.2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hB_pos : 0 < ∫ θ in B, sampleLikelihood f N s θ ∂π₀ :=
    (mul_pos hπB_pos (mul_pos hL0_pos (Real.exp_pos _))).trans_le hB_low
  have hA_pt : ∀ θ ∈ A,
      sampleLikelihood f N s θ ≤ sampleLikelihood f N s θ₀ * Real.exp (-(N : ℝ) * η) :=
    fun θ hθA ↦ by
      have hlog_up := hN₀ N hN0 θ hθA.2 (not_lt.mp (by simpa [Metric.mem_ball] using hθA.1))
      rw [← exp_sampleLogLikelihood (fun i ↦ hpos_ω i θ hθA.2),
        ← exp_sampleLogLikelihood (fun i ↦ hpos_ω i θ₀ hθ₀), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hA_up : ∫ θ in A, sampleLikelihood f N s θ ∂π₀ ≤
      sampleLikelihood f N s θ₀ * Real.exp (-(N : ℝ) * η) := by
    refine (setIntegral_mono_on hlik_int.integrableOn
      (integrableOn_const (hs := measure_ne_top π₀ A)) hA_meas hA_pt).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := π₀) (s := A))
      (mul_nonneg hL0_pos.le (Real.exp_pos _).le)
  let μN := posteriorDensityMeasure π₀ f N s
  have _ : IsProbabilityMeasure μN := isProbabilityMeasure_posteriorDensityMeasure π₀ f N s
  have hμN_eq : μN.real (Metric.ball θ₀ ε)ᶜ = μN.real A := by
    have hsub : (Metric.ball θ₀ ε)ᶜ ⊆ A ∪ Sᶜ := fun θ hθ ↦ by
      by_cases hθS : θ ∈ S; exacts [Or.inl ⟨hθ, hθS⟩, Or.inr hθS]
    have hle1 : μN (Metric.ball θ₀ ε)ᶜ ≤ μN A :=
      (measure_mono hsub).trans ((measure_union_le A Sᶜ).trans_eq
        (by rw [posteriorDensityMeasure_compl_eq_zero hπ_supp f N s, add_zero]))
    simp [Measure.real, le_antisymm hle1 (measure_mono inter_subset_left)]
  rw [hμN_eq]
  calc μN.real A ≤ (∫ θ in A, sampleLikelihood f N s θ ∂π₀) /
        (∫ θ in B, sampleLikelihood f N s θ ∂π₀) :=
      posteriorDensityMeasure_real_le_div hlik_nn hlik_int hA_meas hB_pos
    _ ≤ (sampleLikelihood f N s θ₀ * Real.exp (-(N : ℝ) * η)) /
        (π₀.real B * (sampleLikelihood f N s θ₀ * Real.exp (-(N : ℝ) * (η / 2)))) :=
      div_le_div₀ (by positivity) hA_up (mul_pos hπB_pos (mul_pos hL0_pos (Real.exp_pos _))) hB_low
    _ = (π₀.real B)⁻¹ * Real.exp (-(N : ℝ) * (η / 2)) := by
      have hexp : Real.exp (-(N : ℝ) * η) =
          Real.exp (-(N : ℝ) * (η / 2)) * Real.exp (-(N : ℝ) * (η / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; field_simp [hπB_pos.ne', hL0_pos.ne', (Real.exp_pos _).ne']
end WaldSchwartz

section CredibleRadius

private lemma measureReal_eq_one_of_compl_eq_zero {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {S : Set Θ} (hμS : μ Sᶜ = 0) : μ.real S = 1 := by
  have hle1 : 1 ≤ μ S := by
    calc (1 : ℝ≥0∞) = μ (S ∪ Sᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
      _ = μ S := by rw [hμS, add_zero]
  simp [Measure.real, le_antisymm prob_le_one hle1]

/-- Minimal nonnegative closed-ball radius around $\theta_c \in \Theta$ whose intersection with
$S \subseteq \Theta$ carries real posterior mass at least $1 - \alpha$. -/
noncomputable def minimalCredibleRadius {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) (S : Set Θ) (θ_c : Θ) (α : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ 1 - α ≤ μ.real (Metric.closedBall θ_c r ∩ S)}

/-- Unfolding equation for `ProbabilityTheory.minimalCredibleRadius`. -/
lemma minimalCredibleRadius_def {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) (S : Set Θ) (θ_c : Θ) (α : ℝ) :
    minimalCredibleRadius μ S θ_c α =
      sInf {r : ℝ | 0 ≤ r ∧ 1 - α ≤ μ.real (Metric.closedBall θ_c r ∩ S)} := by rfl

/-- Any nonnegative radius $r \ge 0$ achieving coverage $\ge 1 - \alpha$ upper-bounds
`ProbabilityTheory.minimalCredibleRadius`. -/
theorem minimalCredibleRadius_le_of_coverage {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Θ} {S : Set Θ} {θ_c : Θ} {α r : ℝ} (hr : 0 ≤ r)
    (hcov : 1 - α ≤ μ.real (Metric.closedBall θ_c r ∩ S)) :
    minimalCredibleRadius μ S θ_c α ≤ r := by
  rw [minimalCredibleRadius_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hr, hcov⟩

/-- When $\mu$ is a probability measure with $\mu(S^c) = 0$, $S$ is bounded around $\theta_c$, and
$\alpha \in (0, 1)$, `ProbabilityTheory.minimalCredibleRadius` is nonnegative. -/
theorem minimalCredibleRadius_nonneg {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {S : Set Θ} (hμS : μ Sᶜ = 0) {θ_c : Θ}
    (hbdd : ∃ R ≥ 0, S ⊆ Metric.closedBall θ_c R) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 ≤ minimalCredibleRadius μ S θ_c α := by
  obtain ⟨R, hR_nn, hSR⟩ := hbdd
  rw [minimalCredibleRadius_def]; refine le_csInf ⟨R, hR_nn, ?_⟩ fun _ hx ↦ hx.1
  rw [inter_eq_self_of_subset_right hSR, measureReal_eq_one_of_compl_eq_zero hμS]; linarith [hα.1]

/-- Outer continuity of finite measures guarantees $(1 - \alpha)$-credibility at the infimal radius
`ProbabilityTheory.minimalCredibleRadius`. -/
theorem coverage_minimalCredibleRadius {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] {S : Set Θ}
    (hS_closed : IsClosed S) (hμS : μ Sᶜ = 0) {θ_c : Θ}
    (hbdd : ∃ R ≥ 0, S ⊆ Metric.closedBall θ_c R) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ μ.real (Metric.closedBall θ_c (minimalCredibleRadius μ S θ_c α) ∩ S) := by
  set r₀ := minimalCredibleRadius μ S θ_c α; obtain ⟨R, hR_nn, hSR⟩ := hbdd
  have h_ne : {r : ℝ | 0 ≤ r ∧ 1 - α ≤ μ.real (Metric.closedBall θ_c r ∩ S)}.Nonempty :=
    ⟨R, hR_nn, by
      rw [inter_eq_self_of_subset_right hSR, measureReal_eq_one_of_compl_eq_zero hμS]
      linarith [hα.1]⟩
  let E : ℕ → Set Θ := fun k ↦ Metric.closedBall θ_c (r₀ + 1 / ((k : ℝ) + 1)) ∩ S
  have hE_meas : ∀ k, NullMeasurableSet (E k) μ := fun _ ↦
    (Metric.isClosed_closedBall.inter hS_closed).measurableSet.nullMeasurableSet
  have hE_anti : Antitone E := fun i j hij ↦
    inter_subset_inter_left S <| Metric.closedBall_subset_closedBall <| add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) r₀
  have hE_inter : (⋂ k : ℕ, E k) = Metric.closedBall θ_c r₀ ∩ S := by
    ext θ; simp only [E, mem_iInter, mem_inter_iff, Metric.mem_closedBall]
    refine ⟨fun h ↦ ⟨?_, (h 0).2⟩, fun h k ↦ ⟨by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [h.1], h.2⟩⟩
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [(h k).1]
  have h_lim : Tendsto (fun k ↦ μ.real (E k)) atTop (𝓝 (μ.real (Metric.closedBall θ_c r₀ ∩ S))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
      (hE_inter ▸ tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top μ _⟩)
  refine ge_of_tendsto' h_lim fun k ↦ ?_
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨r', hr'_mem, hr'_lt⟩ := exists_lt_of_csInf_lt h_ne (lt_add_of_pos_right r₀ hk_pos)
  exact hr'_mem.2.trans <| measureReal_mono
    (inter_subset_inter_left S (Metric.closedBall_subset_closedBall hr'_lt.le)) (measure_ne_top μ _)

/-- **Almost-Sure Contraction of Minimal Credible Radii**: when centers $\hat{\theta}_N$ converge
almost surely to $\theta_0$ on compact $S \subseteq \Theta$ and posterior consistency holds with
$\pi_0(S^c) = 0$, the minimal $(1 - \alpha)$-credible radii around $\hat{\theta}_N$ converge almost
surely to $0$. -/
theorem tendsto_minimalCredibleRadius_zero_ae {Ξ Θ : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Ξ] {P : Measure (ℕ → Ξ)}
    {S : Set Θ} (hS : IsCompact S) {θ₀ : Θ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (hπ_supp : π₀ Sᶜ = 0) {f : Ξ → Θ → ℝ} {θHat : ℕ → (ℕ → Ξ) → Θ}
    (hθHat_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ θHat N ω) atTop (𝓝 θ₀))
    (hpost_cons : ∀ r > 0, ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)).real (Metric.ball θ₀ r)ᶜ)
        atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦
      minimalCredibleRadius (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)) S (θHat N ω) α)
      atTop (𝓝 0) := by
  filter_upwards [hθHat_lim, ae_all_iff.mpr fun k : ℕ ↦
    hpost_cons (1 / ((k : ℝ) + 1) / 2) (by positivity)] with ω hlim hcons
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let δ : ℝ := 1 / ((k : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp hlim) (δ / 2) (half_pos hδ_pos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp <| (hcons k).eventually (gt_mem_nhds hα.1)
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  let μN := posteriorDensityMeasure π₀ f N (fun i ↦ ω i)
  have _ : IsProbabilityMeasure μN :=
    isProbabilityMeasure_posteriorDensityMeasure π₀ f N (fun i ↦ ω i)
  have hμS : μN Sᶜ = 0 := posteriorDensityMeasure_compl_eq_zero hπ_supp f N (fun i ↦ ω i)
  obtain ⟨R, hSR⟩ := hS.isBounded.subset_closedBall (θHat N ω)
  have hr_nn : 0 ≤ minimalCredibleRadius μN S (θHat N ω) α := minimalCredibleRadius_nonneg hμS
    ⟨max R 0, le_max_right R 0,
      hSR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))⟩ hα
  have h_ball_sub : Metric.ball θ₀ (δ / 2) ⊆ Metric.closedBall (θHat N ω) δ := fun θ hθ ↦ by
    rw [Metric.mem_ball] at hθ; rw [Metric.mem_closedBall]
    have := hN₀ N ((le_max_left N₀ N₁).trans hN)
    linarith [dist_triangle_right θ (θHat N ω) θ₀]
  have h_compl_lt : μN.real (Metric.closedBall (θHat N ω) δ ∩ S)ᶜ < α := by
    have h_sub : (Metric.closedBall (θHat N ω) δ ∩ S)ᶜ ⊆ (Metric.ball θ₀ (δ / 2))ᶜ ∪ Sᶜ :=
      fun _ hθ ↦ (not_and_or.mp hθ).imp (fun hnc hb ↦ hnc (h_ball_sub hb)) id
    have h_enn : μN (Metric.closedBall (θHat N ω) δ ∩ S)ᶜ ≤ μN (Metric.ball θ₀ (δ / 2))ᶜ :=
      (measure_mono h_sub).trans ((measure_union_le _ _).trans_eq (by rw [hμS, add_zero]))
    exact (ENNReal.toReal_mono (measure_ne_top μN _) h_enn).trans_lt
      (hN₁ N ((le_max_right N₀ N₁).trans hN))
  have h_cov : 1 - α ≤ μN.real (Metric.closedBall (θHat N ω) δ ∩ S) := by
    have henn : 1 ≤ μN (Metric.closedBall (θHat N ω) δ ∩ S) +
        μN (Metric.closedBall (θHat N ω) δ ∩ S)ᶜ := by
      calc (1 : ℝ≥0∞) = μN (Metric.closedBall (θHat N ω) δ ∩ S ∪
            (Metric.closedBall (θHat N ω) δ ∩ S)ᶜ) := by rw [union_compl_self, measure_univ]
        _ ≤ _ := measure_union_le _ _
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μN _, measure_ne_top μN _⟩) henn
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μN _) (measure_ne_top μN _)] at htr
    linarith [show μN.real _ + μN.real _ ≥ 1 from htr]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
  exact (minimalCredibleRadius_le_of_coverage hδ_pos.le h_cov).trans_lt hk

/-- **Hausdorff Contraction of Minimal Credible Closed Balls**: when $S$-valued centers
$\hat{\theta}_N$ converge almost surely to $\theta_0$ and the minimal $(1 - \alpha)$-credible
closed-ball radii converge almost surely to $0$, the Hausdorff distance between
$\overline{B}(\hat{\theta}_N, \hat{r}_N) \cap S$ and $\{\theta_0\}$ converges almost surely to
$0$. -/
theorem tendsto_hausdorffDist_credibleBall_singleton_zero_ae {Ξ Θ : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [MeasurableSpace Ξ] {P : Measure (ℕ → Ξ)}
    {S : Set Θ} (hS : IsCompact S) {θ₀ : Θ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (hπ_supp : π₀ Sᶜ = 0) {f : Ξ → Θ → ℝ} {θHat : ℕ → (ℕ → Ξ) → Θ}
    (hθHat_mem : ∀ N ω, θHat N ω ∈ S)
    (hθHat_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ θHat N ω) atTop (𝓝 θ₀)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hr_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦
      minimalCredibleRadius (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)) S (θHat N ω) α)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ Metric.hausdorffDist
      (Metric.closedBall (θHat N ω)
        (minimalCredibleRadius (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)) S (θHat N ω) α) ∩ S)
      {θ₀}) atTop (𝓝 0) := by
  filter_upwards [hθHat_lim, hr_lim] with ω hlim hr
  refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun N ↦ ?_)
    (by simpa using hr.add (tendsto_iff_dist_tendsto_zero.mp hlim))
  let μN := posteriorDensityMeasure π₀ f N (fun i ↦ ω i)
  have _ : IsProbabilityMeasure μN :=
    isProbabilityMeasure_posteriorDensityMeasure π₀ f N (fun i ↦ ω i)
  obtain ⟨R, hSR⟩ := hS.isBounded.subset_closedBall (θHat N ω)
  set rN := minimalCredibleRadius μN S (θHat N ω) α
  have hrN_nn : 0 ≤ rN := minimalCredibleRadius_nonneg
    (posteriorDensityMeasure_compl_eq_zero hπ_supp f N (fun i ↦ ω i))
    ⟨max R 0, le_max_right R 0,
      hSR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))⟩ hα
  refine Metric.hausdorffDist_le_of_mem_dist (add_nonneg hrN_nn dist_nonneg)
    (fun θ hθ ↦ ⟨θ₀, mem_singleton θ₀, (dist_triangle θ (θHat N ω) θ₀).trans
      (add_le_add_left (Metric.mem_closedBall.mp hθ.1) _)⟩) ?_
  intro y hy; rw [mem_singleton_iff.mp hy]
  refine ⟨θHat N ω, ⟨Metric.mem_closedBall_self hrN_nn, hθHat_mem N ω⟩, ?_⟩
  rw [dist_comm]; linarith [hrN_nn]
end CredibleRadius

section NonIdentifiableBenchmark

/-- **Sharpness of Identifiability for Posterior Consistency**: on $S = [0, 1] \subset \mathbb{R}$
around $\theta_0 = 0$ with Lebesgue probability prior $\pi_0 = \mathrm{volume}|_{[0, 1]}$, the
constant unit density $f(\xi, \theta) = 1$ satisfies positivity, continuity, and zero log-density
integrability while violating identifiability; the posterior mass outside $B(0, 1/2)$ equals $1/2$
for all $N$ and fails to converge to $0$. -/
theorem not_posteriorConsistency_of_const_density :
    let S : Set ℝ := Icc 0 1; let π₀ : Measure ℝ := volume.restrict S
    let f : Unit → ℝ → ℝ := fun _ _ ↦ 1
    IsCompact S ∧ (0 : ℝ) ∈ S ∧ IsProbabilityMeasure π₀ ∧ π₀ Sᶜ = 0 ∧
      (∀ r > 0, 0 < π₀ (Metric.ball (0 : ℝ) r ∩ S)) ∧ (∀ ξ : Unit, ∀ θ ∈ S, 0 < f ξ θ) ∧
      (∀ ξ : Unit, ContinuousOn (fun θ ↦ f ξ θ) S) ∧
      (∀ ω : ℕ → Unit, ∀ N : ℕ,
        (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)).real (Metric.ball (0 : ℝ) (1 / 2))ᶜ =
          1 / 2) ∧
      (∀ ω : ℕ → Unit, ¬ Tendsto (fun N : ℕ ↦
        (posteriorDensityMeasure π₀ f N (fun i ↦ ω i)).real (Metric.ball (0 : ℝ) (1 / 2))ᶜ)
        atTop (𝓝 0)) := by
  dsimp only
  have hπ_prob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Icc]; norm_num⟩
  have hπ_supp : (volume.restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl, compl_inter_self, measure_empty]
  have hπ_pos :
      ∀ r > 0, 0 < (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball (0 : ℝ) r ∩ Icc 0 1) := by
    intro r hr; let δ : ℝ := min r 1
    have hsub : Ico 0 δ ⊆ Metric.ball (0 : ℝ) r ∩ Icc 0 1 := fun x hx ↦
      ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2, min_le_left r 1]⟩,
        hx.1, hx.2.le.trans (min_le_right r 1)⟩
    have hmeas : (volume.restrict (Icc (0 : ℝ) 1)) (Ico 0 δ) = ENNReal.ofReal δ := by
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_right r 1))),
        Real.volume_Ico, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (lt_min hr zero_lt_one)).trans_le (hmeas ▸ measure_mono hsub)
  have hpost_half : ∀ ω : ℕ → Unit, ∀ N : ℕ,
      (posteriorDensityMeasure (volume.restrict (Icc (0 : ℝ) 1)) (fun _ _ ↦ 1) N
        (fun i ↦ ω i)).real (Metric.ball (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
    intro ω N; rw [posteriorDensityMeasure_const_one, Measure.real,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl]
    have hinter : (Metric.ball (0 : ℝ) (1 / 2))ᶜ ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext x; simp only [Real.ball_eq_Ioo, mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Icc]
      refine ⟨fun ⟨hnot, hx0, hx1⟩ ↦ ⟨?_, hx1⟩, fun ⟨hx_half, hx1⟩ ↦
        ⟨fun h ↦ by linarith [h.2], by linarith, hx1⟩⟩
      by_contra hlt; exact hnot ⟨by linarith, by linarith⟩
    rw [hinter, Real.volume_Icc]; norm_num
  refine ⟨isCompact_Icc, ⟨le_rfl, zero_le_one⟩, hπ_prob, hπ_supp, hπ_pos,
    fun _ _ _ ↦ zero_lt_one, fun _ ↦ continuousOn_const, hpost_half, fun ω hlim ↦ ?_⟩
  simp_rw [hpost_half ω] at hlim
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim; norm_num at heq
end NonIdentifiableBenchmark

end ProbabilityTheory
