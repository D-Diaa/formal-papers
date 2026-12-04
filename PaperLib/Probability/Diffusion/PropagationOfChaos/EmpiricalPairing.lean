module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Exponential-Moment Uniform Integrability and Empirical Pairing Weak Convergence

This module develops exponential-moment uniform integrability criteria, Fatou limit-integrability
transfer, and weak convergence of unbounded continuous empirical pairings for propagation of chaos
and mean-field limits:

1. **Exponential-Moment Uniform Integrability**: uniform `L¹`, `L²`, and cross-space tail-integral
   decay from uniform or eventual (`atTop`) exponential moment bounds, together with
   `MeasureTheory.UniformIntegrable` on finite measure spaces.
2. **Empirical Pairing Weak Convergence**: Fatou limit-integrability transfer for random
   probability measures and convergence in distribution `(X_n, ∫ φ dν_n) →ᵈ (X, ∫ φ dν)` (single
   and finite-family vector forms) for unbounded continuous `φ : γ → E` into finite-dimensional
   normed spaces under uniform tail-integrability.
3. **Examples and Sharpness**: standard Gaussian example of exponential-moment uniform
   integrability and the escaping-spike counterexample showing that convergence in distribution
   without uniform integrability fails to preserve expectations.

## Main results

* `PaperLib.ProbabilityTheory.uniform_moment_and_tail_of_exp_norm_le`: uniform `L¹`, `L²`, and
  cross-space tail-integral decay from a uniform exponential moment bound.
* `PaperLib.ProbabilityTheory.uniformIntegrable_one_of_exp_norm_le`: `L¹` uniform integrability on
  a finite measure space from a uniform exponential moment bound.
* `PaperLib.ProbabilityTheory.uniform_tail_of_eventually_exp_norm_le`: uniform tail-integral decay
  across a sequence from pointwise integrability and an eventual exponential moment bound.
* `PaperLib.ProbabilityTheory.uniformIntegrable_one_of_eventually_exp_norm_le`: `L¹` uniform
  integrability on a finite measure space from an eventual exponential moment bound.
* `PaperLib.ProbabilityTheory.measurable_probabilityMeasure_integral`: measurability of the
  empirical pairing `ν ↦ ∫ z, φ z ∂ν` for continuous `φ : γ → E` into a second-countable real
  normed space.
* `ae_integrable_and_integrable_integral_norm_of_tendstoInDistribution_of_tail` (in
  `PaperLib.ProbabilityTheory`): Fatou limit-integrability transfer for random probability measures
  converging in distribution under an eventual tail-integral bound.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_prodMk_integral_of_tail`: convergence in
  distribution of `(X_n, ∫ φ dν_n)` to `(X, ∫ φ dν)` under uniform tail-integrability.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_prodMk_pi_integral_of_tail`: finite-family
  vector form of empirical pairing convergence in distribution.
* `PaperLib.ProbabilityTheory.uniformIntegrable_id_gaussianReal`: standard Gaussian example of
  exponential-moment uniform integrability.
* `PaperLib.ProbabilityTheory.escapingSpike_tendstoInDistribution_zero_and_not_uniformIntegrable`:
  escaping-spike counterexample showing that weak convergence without uniform integrability fails
  to preserve expectations.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999.
  DOI: `10.1002/9780470316962`.
* A.-S. Sznitman, *Topics in propagation of chaos*, in *École d'Été de Probabilités de
  Saint-Flour XIX — 1989*, Lecture Notes in Mathematics 1464, Springer, 1991, pp. 165–251.
  DOI: `10.1007/bfb0085169`.
* N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields 162 (2015), no. 3–4, 707–738.
  DOI: `10.1007/s00440-014-0583-7`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section ExpMomentUniformIntegrability

private lemma norm_le_two_div_mul_exp_sub {c R x : ℝ} (hc : 0 < c) (hx : R ≤ x) :
    x ≤ (2 / c) * Real.exp (-c * R / 2) * Real.exp (c * x) := by
  have h1 : c * x / 2 ≤ Real.exp (c * x / 2) :=
    (Real.add_one_le_exp (c * x / 2)).trans' (by linarith)
  have hexp_split : Real.exp (-c * R / 2) * Real.exp (c * x) =
      Real.exp (c * x / 2 - c * R / 2) * Real.exp (c * x / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hge1 : 1 ≤ Real.exp (c * x / 2 - c * R / 2) := Real.one_le_exp (by nlinarith)
  rw [mul_assoc, hexp_split]
  calc x = (2 / c) * (c * x / 2) := by field_simp [hc.ne']
    _ ≤ (2 / c) * Real.exp (c * x / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (2 / c) * (Real.exp (c * x / 2 - c * R / 2) * Real.exp (c * x / 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (c * x / 2)]) (by positivity)

private lemma sq_le_eight_div_sq_mul_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 ≤ (8 / c ^ 2) * Real.exp (c * x) := by
  have h1 : c * x / 2 ≤ Real.exp (c * x / 2) :=
    (Real.add_one_le_exp (c * x / 2)).trans' (by linarith)
  have hsq : (c * x / 2) ^ 2 ≤ Real.exp (c * x) :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; ring_nf)
  calc x ^ 2 = (4 / c ^ 2) * (c * x / 2) ^ 2 := by field_simp [hc.ne']; ring
    _ ≤ (4 / c ^ 2) * Real.exp (c * x) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (8 / c ^ 2) * Real.exp (c * x) := by gcongr; norm_num

private lemma uniformIntegrable_one_of_tail_decay {ι Ω E : Type*} [NormedAddCommGroup E]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {Z : ι → Ω → E}
    (hZ_int : ∀ i, Integrable (Z i) μ)
    (htail : ∀ ε > 0, ∃ R > 0, ∀ i, ∫ ω in {ω | R ≤ ‖Z i ω‖}, ‖Z i ω‖ ∂μ ≤ ε) :
    UniformIntegrable Z 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun i ↦ (hZ_int i).aestronglyMeasurable) fun ε hε ↦ ?_
  by_cases hε_top : ε = ∞
  · exact ⟨0, fun i ↦ by simp [hε_top]⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨R, hR, hR_tail⟩ := htail ε.toReal hε_pos
    let C : ℝ≥0 := ⟨R, hR.le⟩
    refine ⟨C, fun i ↦ ?_⟩
    have hset : {x | C ≤ ‖Z i x‖₊} = {ω | R ≤ ‖Z i ω‖} := by
      ext ω
      change (C : ℝ) ≤ (‖Z i ω‖₊ : ℝ) ↔ R ≤ ‖Z i ω‖
      rfl
    rw [hset]
    have hA_null : NullMeasurableSet {ω | R ≤ ‖Z i ω‖} μ :=
      nullMeasurableSet_le aemeasurable_const (hZ_int i).aestronglyMeasurable.norm.aemeasurable
    have hind_meas : AEStronglyMeasurable ({ω | R ≤ ‖Z i ω‖}.indicator (Z i)) μ :=
      (hZ_int i).aestronglyMeasurable.indicator₀ hA_null
    have heq : (eLpNorm ({ω | R ≤ ‖Z i ω‖}.indicator (Z i)) 1 μ).toReal =
        ∫ ω in {ω | R ≤ ‖Z i ω‖}, ‖Z i ω‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hind_meas,
        ← integral_norm_eq_lintegral_eNorm hind_meas, ← integral_indicator₀ hA_null]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : R ≤ ‖Z i ω‖ <;> simp [hω])
    have hne_top : eLpNorm ({ω | R ≤ ‖Z i ω‖}.indicator (Z i)) 1 μ ≠ ∞ :=
      (memLp_one_iff_integrable.mpr ((hZ_int i).indicator₀ hA_null)).eLpNorm_ne_top
    rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_toReal hε_top, heq]
    exact ENNReal.ofReal_le_ofReal (hR_tail i)

/-- Exponential moment control implies uniform `L¹`, `L²`, and cross-space tail-integral decay:
for any family `Z : (i : ι) → Ω i → E` of almost-everywhere strongly measurable random vectors
satisfying `∫ ω, exp (c * ‖Z i ω‖) ∂(μ i) ≤ M` (`c > 0`), every `Z i` has uniformly bounded first
and second moments and uniformly decaying tail integrals
`∫ ω in {R ≤ ‖Z i ω‖}, ‖Z i ω‖ ∂(μ i) ≤ ε`. -/
theorem uniform_moment_and_tail_of_exp_norm_le {ι E : Type*} [NormedAddCommGroup E]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    {Z : (i : ι) → Ω i → E} {c M : ℝ}
    (hc : 0 < c)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) (μ i))
    (hexp_int : ∀ i, Integrable (fun ω ↦ Real.exp (c * ‖Z i ω‖)) (μ i))
    (hexp_le : ∀ i, ∫ ω, Real.exp (c * ‖Z i ω‖) ∂(μ i) ≤ M) :
    (∀ i, Integrable (Z i) (μ i)) ∧
      (∀ i, ∫ ω, ‖Z i ω‖ ∂(μ i) ≤ (2 / c) * max M 0) ∧
      (∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂(μ i) ≤ (8 / c ^ 2) * max M 0) ∧
      (∀ ε > 0, ∃ R > 0, ∀ i, ∫ ω in {ω | R ≤ ‖Z i ω‖}, ‖Z i ω‖ ∂(μ i) ≤ ε) := by
  have hZ_int : ∀ i, Integrable (Z i) (μ i) := fun i ↦ by
    refine ((hexp_int i).const_mul (2 / c)).mono' (hZ_meas i) (ae_of_all _ fun ω ↦ ?_)
    simpa using norm_le_two_div_mul_exp_sub hc (R := 0) (norm_nonneg (Z i ω))
  have hL1 : ∀ i, ∫ ω, ‖Z i ω‖ ∂(μ i) ≤ (2 / c) * max M 0 := fun i ↦ by
    calc ∫ ω, ‖Z i ω‖ ∂(μ i)
        ≤ ∫ ω, (2 / c) * Real.exp (c * ‖Z i ω‖) ∂(μ i) :=
          integral_mono (hZ_int i).norm ((hexp_int i).const_mul _) fun ω ↦ by
            simpa using norm_le_two_div_mul_exp_sub hc (R := 0) (norm_nonneg (Z i ω))
      _ = (2 / c) * ∫ ω, Real.exp (c * ‖Z i ω‖) ∂(μ i) := integral_const_mul _ _
      _ ≤ (2 / c) * max M 0 :=
          mul_le_mul_of_nonneg_left ((hexp_le i).trans (le_max_left M 0)) (by positivity)
  have hL2 : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂(μ i) ≤ (8 / c ^ 2) * max M 0 := fun i ↦ by
    have hsq_int : Integrable (fun ω ↦ ‖Z i ω‖ ^ 2) (μ i) :=
      ((hexp_int i).const_mul (8 / c ^ 2)).mono' ((hZ_meas i).norm.pow 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_eight_div_sq_mul_exp hc (norm_nonneg _))
    calc ∫ ω, ‖Z i ω‖ ^ 2 ∂(μ i)
        ≤ ∫ ω, (8 / c ^ 2) * Real.exp (c * ‖Z i ω‖) ∂(μ i) :=
          integral_mono hsq_int ((hexp_int i).const_mul _) fun ω ↦
            sq_le_eight_div_sq_mul_exp hc (norm_nonneg _)
      _ = (8 / c ^ 2) * ∫ ω, Real.exp (c * ‖Z i ω‖) ∂(μ i) := integral_const_mul _ _
      _ ≤ (8 / c ^ 2) * max M 0 :=
          mul_le_mul_of_nonneg_left ((hexp_le i).trans (le_max_left M 0)) (by positivity)
  refine ⟨hZ_int, hL1, hL2, fun ε hε ↦ ?_⟩
  have hdecay : Tendsto (fun R : ℝ ↦ (2 / c) * Real.exp (-c * R / 2) * (max M 0 + 1))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-c * R / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun R : ℝ ↦ (-c / 2) * R) atTop atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact (Real.tendsto_exp_atBot.comp hlin).congr fun R ↦ by
        simp only [Function.comp_apply]; congr 1; ring
    simpa using (hexp0.const_mul (2 / c)).mul_const (max M 0 + 1)
  obtain ⟨R, hR1, hRε⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hdecay.eventually_le_const hε)).exists
  refine ⟨R, hR1, fun i ↦ ?_⟩
  let A : Set (Ω i) := {ω | R ≤ ‖Z i ω‖}
  have hA_null : NullMeasurableSet A (μ i) :=
    nullMeasurableSet_le aemeasurable_const (hZ_meas i).norm.aemeasurable
  calc ∫ ω in A, ‖Z i ω‖ ∂(μ i)
      ≤ ∫ ω in A, (2 / c) * Real.exp (-c * R / 2) * Real.exp (c * ‖Z i ω‖) ∂(μ i) :=
        setIntegral_mono_on₀ (hZ_int i).norm.integrableOn (((hexp_int i).const_mul _).integrableOn)
          hA_null fun _ hω ↦ norm_le_two_div_mul_exp_sub hc hω
    _ = (2 / c) * Real.exp (-c * R / 2) * ∫ ω in A, Real.exp (c * ‖Z i ω‖) ∂(μ i) :=
        integral_const_mul _ _
    _ ≤ (2 / c) * Real.exp (-c * R / 2) * (max M 0 + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∫ ω in A, Real.exp (c * ‖Z i ω‖) ∂(μ i)
            ≤ ∫ ω, Real.exp (c * ‖Z i ω‖) ∂(μ i) :=
              setIntegral_le_integral (hexp_int i) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          _ ≤ max M 0 + 1 := by linarith [hexp_le i, le_max_left M 0]
    _ ≤ ε := hRε

/-- On a single finite measure space `(Ω, μ)`, a uniform exponential moment bound
`∫ ω, exp (c * ‖Z i ω‖) ∂μ ≤ M` (`c > 0`) implies `MeasureTheory.UniformIntegrable Z 1 μ`. -/
theorem uniformIntegrable_one_of_exp_norm_le {ι Ω E : Type*} [NormedAddCommGroup E]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ι → Ω → E} {c M : ℝ}
    (hc : 0 < c)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hexp_int : ∀ i, Integrable (fun ω ↦ Real.exp (c * ‖Z i ω‖)) μ)
    (hexp_le : ∀ i, ∫ ω, Real.exp (c * ‖Z i ω‖) ∂μ ≤ M) :
    UniformIntegrable Z 1 μ := by
  obtain ⟨hZ_int, _, _, htail⟩ :=
    uniform_moment_and_tail_of_exp_norm_le hc hZ_meas hexp_int hexp_le
  exact uniformIntegrable_one_of_tail_decay hZ_int htail

/-- Eventual (`atTop`) exponential moment bound together with pointwise integrability at each
index `n : ℕ` yields uniform tail-integral decay across the entire sequence `n : ℕ`. -/
theorem uniform_tail_of_eventually_exp_norm_le {E : Type*} [NormedAddCommGroup E]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
    {Z : (n : ℕ) → Ω n → E} {c M : ℝ}
    (hc : 0 < c)
    (hZ_int : ∀ n, Integrable (Z n) (μ n))
    (hexp : ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (c * ‖Z n ω‖)) (μ n) ∧
      ∫ ω, Real.exp (c * ‖Z n ω‖) ∂(μ n) ≤ M) :
    ∀ ε > 0, ∃ R > 0, ∀ n : ℕ, ∫ ω in {ω | R ≤ ‖Z n ω‖}, ‖Z n ω‖ ∂(μ n) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hexp
  intro ε hε
  have hge := uniform_moment_and_tail_of_exp_norm_le
    (ι := {n : ℕ // N₀ ≤ n}) (Ω := fun k ↦ Ω k.1) (μ := fun k ↦ μ k.1) (Z := fun k ↦ Z k.1) hc
    (fun k ↦ (hZ_int k.1).aestronglyMeasurable) (fun k ↦ (hN₀ k.1 k.2).1) (fun k ↦ (hN₀ k.1 k.2).2)
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hge.2.2.2 ε hε
  have hsingle : ∀ n : ℕ, ∃ Rn > 0, ∫ ω in {ω | Rn ≤ ‖Z n ω‖}, ‖Z n ω‖ ∂(μ n) ≤ ε := fun n ↦ by
    obtain ⟨M_n, hMn_nonneg, hMn_le⟩ :=
      (memLp_one_iff_integrable.mpr (hZ_int n)).integral_indicator_norm_ge_nonneg_le
        (ENNReal.ofReal_pos.mpr hε)
    refine ⟨M_n + 1, by linarith, ?_⟩
    have hA_null : NullMeasurableSet {ω | M_n ≤ ‖Z n ω‖} (μ n) :=
      nullMeasurableSet_le aemeasurable_const (hZ_int n).aestronglyMeasurable.norm.aemeasurable
    have hind_meas : AEStronglyMeasurable ({ω | M_n ≤ ‖Z n ω‖}.indicator (Z n)) (μ n) :=
      (hZ_int n).aestronglyMeasurable.indicator₀ hA_null
    have hsub : {ω | M_n + 1 ≤ ‖Z n ω‖} ⊆ {ω | M_n ≤ ‖Z n ω‖} :=
      fun _ hω ↦ (by linarith : M_n ≤ M_n + 1).trans hω
    calc ∫ ω in {ω | M_n + 1 ≤ ‖Z n ω‖}, ‖Z n ω‖ ∂(μ n)
        ≤ ∫ ω in {ω | M_n ≤ ‖Z n ω‖}, ‖Z n ω‖ ∂(μ n) :=
          setIntegral_mono_set (hZ_int n).norm.integrableOn
            (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub)
      _ = (∫⁻ ω, ‖({ω' | M_n ≤ ‖Z n ω'‖}).indicator (Z n) ω‖ₑ ∂(μ n)).toReal := by
          rw [← integral_indicator₀ hA_null]
          have hnorm_eq : (({ω' | M_n ≤ ‖Z n ω'‖}).indicator fun ω' ↦ ‖Z n ω'‖) =
              fun ω ↦ ‖({ω' | M_n ≤ ‖Z n ω'‖}).indicator (Z n) ω‖ := by
            ext ω; by_cases hω : M_n ≤ ‖Z n ω‖ <;> simp [hω]
          rw [hnorm_eq, integral_norm_eq_lintegral_eNorm hind_meas]
      _ ≤ ε := by
          have hset_eq : {x | M_n ≤ (‖Z n x‖₊ : ℝ)} = {ω' | M_n ≤ ‖Z n ω'‖} := rfl
          rw [hset_eq] at hMn_le
          have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMn_le
          rwa [ENNReal.toReal_ofReal hε.le] at hreal
  choose R_fn hR_fn_pos hR_fn_le using hsingle
  refine ⟨R₀ + ∑ k ∈ Finset.range N₀, R_fn k,
    add_pos_of_pos_of_nonneg hR₀_pos (Finset.sum_nonneg fun k _ ↦ (hR_fn_pos k).le), fun n ↦ ?_⟩
  set R : ℝ := R₀ + ∑ k ∈ Finset.range N₀, R_fn k
  rcases le_or_gt N₀ n with hn | hn
  · have hR_ge : R₀ ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ (hR_fn_pos k).le)
    exact (setIntegral_mono_set (hZ_int n).norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hω ↦ hR_ge.trans hω)).trans (hR₀ ⟨n, hn⟩)
  · have hR_ge : R_fn n ≤ R := by
      have hle_sum := Finset.single_le_sum (fun k _ ↦ (hR_fn_pos k).le) (Finset.mem_range.mpr hn)
      linarith
    exact (setIntegral_mono_set (hZ_int n).norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hω ↦ hR_ge.trans hω)).trans (hR_fn_le n)

/-- On a single finite measure space `(Ω, μ)`, pointwise integrability plus an eventual (`atTop`)
exponential moment bound implies `MeasureTheory.UniformIntegrable Z 1 μ`. -/
theorem uniformIntegrable_one_of_eventually_exp_norm_le {Ω E : Type*} [NormedAddCommGroup E]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → E} {c M : ℝ}
    (hc : 0 < c)
    (hZ_int : ∀ n, Integrable (Z n) μ)
    (hexp : ∀ᶠ n in atTop, Integrable (fun ω ↦ Real.exp (c * ‖Z n ω‖)) μ ∧
      ∫ ω, Real.exp (c * ‖Z n ω‖) ∂μ ≤ M) :
    UniformIntegrable Z 1 μ :=
  uniformIntegrable_one_of_tail_decay hZ_int (uniform_tail_of_eventually_exp_norm_le hc hZ_int hexp)

end ExpMomentUniformIntegrability

section EmpiricalPairingConvergence

/-- Smooth scalar radial cutoff `radialCutoff R φ z := (min 1 (max R 0 / ‖φ z‖)) • φ z`,
continuous and bounded in norm by `max R 0`, coinciding with `φ z` whenever `‖φ z‖ ≤ R`
(`R > 0`). -/
private def radialCutoff {γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (φ : γ → E) (z : γ) : E :=
  min (1 : ℝ) (max R 0 / ‖φ z‖) • φ z

private lemma continuous_radialCutoff {γ E : Type*} [TopologicalSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R)
    {φ : γ → E} (hφ : Continuous φ) :
    Continuous (radialCutoff R φ) := by
  have hmax : max R 0 = R := max_eq_left hR.le
  have h_aux : Continuous fun x : E ↦ min (1 : ℝ) (R / ‖x‖) • x := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = 0
    · rw [ContinuousAt, hx0]
      simp only [norm_zero, smul_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
      simp only [dist_zero_right, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
      calc min (1 : ℝ) (R / ‖y‖) * ‖y‖ ≤ 1 * ‖y‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg y)
        _ = ‖y‖ := one_mul _
        _ < ε := by simpa [dist_zero_right] using hy
    · exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx0))).smul continuousAt_id
  rw [show radialCutoff R φ = (fun x : E ↦ min (1 : ℝ) (R / ‖x‖) • x) ∘ φ by
    ext z; simp [radialCutoff, hmax]]
  exact h_aux.comp hφ

private lemma norm_radialCutoff_le {γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (φ : γ → E) (z : γ) :
    ‖radialCutoff R φ z‖ ≤ min R ‖φ z‖ := by
  have hmax : max R 0 = R := max_eq_left hR.le
  simp only [radialCutoff, hmax, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
  by_cases hz : ‖φ z‖ = 0
  · simp [hz, hR.le]
  · have hz_pos : 0 < ‖φ z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine le_min ?_ ?_
    · calc min (1 : ℝ) (R / ‖φ z‖) * ‖φ z‖
          ≤ (R / ‖φ z‖) * ‖φ z‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hz_pos.le
        _ = R := div_mul_cancel₀ R hz
    · calc min (1 : ℝ) (R / ‖φ z‖) * ‖φ z‖
          ≤ 1 * ‖φ z‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hz_pos.le
        _ = ‖φ z‖ := one_mul _

private lemma norm_sub_radialCutoff_le_indicator {γ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (φ : γ → E) (z : γ) :
    ‖φ z - radialCutoff R φ z‖ ≤ ({z' | R ≤ ‖φ z'‖}.indicator fun z' ↦ ‖φ z'‖) z := by
  have hmax : max R 0 = R := max_eq_left hR.le
  by_cases hge : R ≤ ‖φ z‖
  · rw [Set.indicator_of_mem hge]
    have hdiv_le : R / ‖φ z‖ ≤ 1 := (div_le_one (hR.trans_le hge)).mpr hge
    have hsub : φ z - radialCutoff R φ z = (1 - R / ‖φ z‖) • φ z := by
      simp only [radialCutoff, hmax, min_eq_right hdiv_le, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
    have hdiv_nonneg : 0 ≤ R / ‖φ z‖ := by positivity
    nlinarith
  · rw [Set.indicator_of_notMem hge]
    push Not at hge
    by_cases hz0 : φ z = 0
    · simp [radialCutoff, hz0]
    · have hdiv_ge : 1 ≤ R / ‖φ z‖ := (one_le_div (norm_pos_iff.mpr hz0)).mpr hge.le
      simp [radialCutoff, hmax, min_eq_left hdiv_ge]

private lemma continuous_integral_bounded_continuous_vec
    {γ E : Type*} [TopologicalSpace γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : γ → E} (hψ_cont : Continuous ψ) {C : ℝ} (hC : ∀ z, ‖ψ z‖ ≤ C) :
    Continuous (fun ν : ProbabilityMeasure γ ↦ ∫ z, ψ z ∂(ν : Measure γ)) := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFunL
  have h_int : ∀ ν : ProbabilityMeasure γ, Integrable ψ (ν : Measure γ) := fun ν ↦
    Integrable.of_bound hψ_cont.aestronglyMeasurable C (ae_of_all _ hC)
  have h_repr : (fun ν : ProbabilityMeasure γ ↦ ∫ z, ψ z ∂(ν : Measure γ)) =
      fun ν : ProbabilityMeasure γ ↦ e.symm (fun k ↦ ∫ z, e (ψ z) k ∂(ν : Measure γ)) := by
    ext ν
    apply e.injective
    rw [e.apply_symm_apply, ← e.integral_comp_comm]
    ext k
    exact ((ContinuousLinearMap.proj (R := ℝ) k).integral_comp_comm
      (e.toContinuousLinearMap.integrable_comp (h_int ν))).symm
  rw [h_repr]
  refine e.symm.continuous.comp (continuous_pi fun k ↦ ?_)
  let fk : γ →ᵇ ℝ :=
    { toFun := fun z ↦ e (ψ z) k
      continuous_toFun := (continuous_apply k).comp (e.continuous.comp hψ_cont)
      map_bounded' := ⟨2 * (‖e.toContinuousLinearMap‖ * max C 0), fun x y ↦ by
        rw [Real.dist_eq]
        have hbd : ∀ z, |e (ψ z) k| ≤ ‖e.toContinuousLinearMap‖ * max C 0 := fun z ↦
          (norm_le_pi_norm (e (ψ z)) k).trans <|
            (e.toContinuousLinearMap.le_opNorm (ψ z)).trans <|
              mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left C 0)) (norm_nonneg _)
        linarith [abs_sub (e (ψ x) k) (e (ψ y) k), hbd x, hbd y]⟩ }
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fk

/-- Measurability of the empirical pairing `ν ↦ ∫ z, φ z ∂ν` on `ProbabilityMeasure γ` for any
continuous `φ : γ → E` into a second-countable normed space (with Borel σ-algebra on `E`). -/
theorem measurable_probabilityMeasure_integral {γ E : Type*}
    [TopologicalSpace γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {φ : γ → E} (hφ : Continuous φ) :
    Measurable (fun ν : ProbabilityMeasure γ ↦ ∫ z, φ z ∂(ν : Measure γ)) := by
  let κ : _root_.ProbabilityTheory.Kernel (ProbabilityMeasure γ) γ :=
    { toFun := ProbabilityMeasure.toMeasure, measurable' := measurable_subtype_coe }
  exact (hφ.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private lemma integrable_tail_integral_of_integrable_norm
    {γ E Ω₀ : Type*} [TopologicalSpace γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]
    [NormedAddCommGroup E] {_ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀}
    {ν₀ : Ω₀ → ProbabilityMeasure γ} {φ : γ → E} (hφ : Continuous φ)
    (hν₀ : AEMeasurable ν₀ μ₀) (R : ℝ)
    (h_ae : ∀ᵐ ω ∂μ₀, Integrable φ (ν₀ ω : Measure γ))
    (h_norm : Integrable (fun ω ↦ ∫ z, ‖φ z‖ ∂(ν₀ ω : Measure γ)) μ₀) :
    Integrable (fun ω ↦ ∫ z in {z | R ≤ ‖φ z‖}, ‖φ z‖ ∂(ν₀ ω : Measure γ)) μ₀ := by
  let κ : _root_.ProbabilityTheory.Kernel (ProbabilityMeasure γ) γ :=
    { toFun := ProbabilityMeasure.toMeasure, measurable' := measurable_subtype_coe }
  have hA : MeasurableSet {z : γ | R ≤ ‖φ z‖} :=
    measurableSet_le measurable_const hφ.norm.measurable
  have hsm : AEStronglyMeasurable
      (fun ω ↦ ∫ z in {z | R ≤ ‖φ z‖}, ‖φ z‖ ∂(ν₀ ω : Measure γ)) μ₀ :=
    (((hφ.norm.stronglyMeasurable.indicator hA).integral_kernel
      (κ := κ)).aestronglyMeasurable.comp_aemeasurable hν₀).congr <|
        ae_of_all _ fun ω ↦ by
          change ∫ z, ({z' | R ≤ ‖φ z'‖}.indicator fun z' ↦ ‖φ z'‖) z ∂(ν₀ ω : Measure γ) =
            ∫ z in {z | R ≤ ‖φ z‖}, ‖φ z‖ ∂(ν₀ ω : Measure γ)
          exact integral_indicator hA
  refine h_norm.mono' hsm ?_
  filter_upwards [h_ae] with ω hω
  rw [Real.norm_of_nonneg (setIntegral_nonneg hA fun _ _ ↦ norm_nonneg _)]
  exact setIntegral_le_integral hω.norm (ae_of_all _ fun _ ↦ norm_nonneg _)

private lemma integrable_comp_of_dist_le
    {β Ω₀ : Type*} [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {_ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {H : β → ℝ} (hH_cont : Continuous H) {C_H : ℝ} (hH_bd : ∀ x y, dist (H x) (H y) ≤ C_H)
    {f : Ω₀ → β} (hf : AEMeasurable f μ₀) :
    Integrable (fun ω ↦ H (f ω)) μ₀ := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ₀
  refine Integrable.of_bound (hH_cont.aestronglyMeasurable.comp_aemeasurable hf)
    (|H (f ω₀)| + C_H) (ae_of_all _ fun ω ↦ ?_)
  have hbd := hH_bd (f ω) (f ω₀)
  rw [Real.dist_eq] at hbd
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (H (f ω)) (H (f ω₀))]

/-- **Fatou limit-integrability transfer for random probability measures**: if `ν_n` converges in
distribution to `ν` in `ProbabilityMeasure γ` and the expected tail integrals of a continuous
`φ : γ → E` are eventually bounded (`≤ 1` above some threshold `R₀ > 0`), with integrability of
`φ` under `ν_n ω` and of the outer tail integral eventually holding, then `φ` is `(ν ω)`-integrable
for `μ'`-almost every `ω` AND `ω ↦ ∫ ‖φ z‖ ∂(ν ω)` is `μ'`-integrable. -/
theorem ae_integrable_and_integrable_integral_norm_of_tendstoInDistribution_of_tail
    {γ E Ω' : Type*} {Ω : ℕ → Type*}
    [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    [MeasurableSpace γ] [BorelSpace γ] [SecondCountableTopology γ] [StandardBorelSpace γ]
    [NormedAddCommGroup E]
    {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ν_seq : (n : ℕ) → Ω n → ProbabilityMeasure γ} {ν : Ω' → ProbabilityMeasure γ}
    {φ : γ → E} (hφ : Continuous φ)
    (hconv : TendstoInDistribution ν_seq atTop ν μ μ')
    (htail : ∃ R₀ > 0, ∀ᶠ n in atTop,
      (∀ᵐ ω ∂(μ n), Integrable φ (ν_seq n ω : Measure γ)) ∧
        Integrable (fun ω ↦ ∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) (μ n) ∧
        ∫ ω, (∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) ≤ 1) :
    (∀ᵐ ω ∂μ', Integrable φ (ν ω : Measure γ)) ∧
      Integrable (fun ω ↦ ∫ z, ‖φ z‖ ∂(ν ω : Measure γ)) μ' := by
  obtain ⟨R₀, hR₀_pos, hR₀_ev⟩ := htail
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hR₀_ev
  let M : ℝ := R₀ + 1
  let g : ℕ → γ →ᵇ ℝ := fun k ↦
    { toFun := fun z ↦ min (k : ℝ) ‖φ z‖
      continuous_toFun := continuous_const.min hφ.norm
      map_bounded' := ⟨k, fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ min (k : ℝ) ‖φ x‖ := le_min (Nat.cast_nonneg k) (norm_nonneg _)
        have hy0 : 0 ≤ min (k : ℝ) ‖φ y‖ := le_min (Nat.cast_nonneg k) (norm_nonneg _)
        exact abs_sub_le_iff.mpr
          ⟨by linarith [min_le_left (k : ℝ) ‖φ x‖], by linarith [min_le_left (k : ℝ) ‖φ y‖]⟩⟩ }
  let F : ℕ → (ProbabilityMeasure γ →ᵇ ℝ) := fun k ↦
    { toFun := fun ρ ↦ ∫ z, g k z ∂(ρ : Measure γ)
      continuous_toFun := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g k)
      map_bounded' := ⟨k, fun ρ₁ ρ₂ ↦ by
        rw [Real.dist_eq]
        have hbd : ∀ ρ : ProbabilityMeasure γ,
            0 ≤ ∫ z, g k z ∂(ρ : Measure γ) ∧ ∫ z, g k z ∂(ρ : Measure γ) ≤ k := fun ρ ↦ by
          refine ⟨integral_nonneg fun z ↦ le_min (Nat.cast_nonneg k) (norm_nonneg _), ?_⟩
          calc ∫ z, g k z ∂(ρ : Measure γ) ≤ ∫ _z, (k : ℝ) ∂(ρ : Measure γ) :=
                integral_mono ((g k).integrable _) (integrable_const _) fun z ↦ min_le_left _ _
            _ = k := by rw [integral_const, probReal_univ, one_smul]
        exact abs_sub_le_iff.mpr
          ⟨by linarith [hbd ρ₁, hbd ρ₂], by linarith [hbd ρ₁, hbd ρ₂]⟩⟩ }
  have hFk_nonneg : ∀ k (ρ : ProbabilityMeasure γ), 0 ≤ F k ρ := fun k ρ ↦
    integral_nonneg fun z ↦ le_min (Nat.cast_nonneg k) (norm_nonneg _)
  have hFk_le : ∀ k (ρ : ProbabilityMeasure γ), F k ρ ≤ k := fun k ρ ↦
    (integral_mono ((g k).integrable _) (integrable_const _) fun z ↦ min_le_left _ _).trans_eq <|
      by rw [integral_const, probReal_univ, one_smul]
  have hFk_lim : ∀ k : ℕ, ∫ ω, F k (ν ω) ∂μ' ≤ M := fun k ↦ by
    have htend : Tendsto (fun n ↦ ∫ ω, F k (ν_seq n ω) ∂(μ n)) atTop (𝓝 (∫ ω, F k (ν ω) ∂μ')) :=
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv (F k)
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    obtain ⟨hint_n, htail_int, htail_le⟩ := hN₀ n hn
    have hpt : ∀ᵐ ω ∂(μ n), F k (ν_seq n ω) ≤
        R₀ + ∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ) := by
      filter_upwards [hint_n] with ω hω_int
      dsimp only [BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk, F, g]
      have hA : MeasurableSet {z : γ | R₀ ≤ ‖φ z‖} :=
        measurableSet_le measurable_const hφ.norm.measurable
      have hg_int : Integrable (fun z ↦ min (k : ℝ) ‖φ z‖) (ν_seq n ω : Measure γ) :=
        (g k).integrable _
      rw [← integral_add_compl hA hg_int]
      have h1 : ∫ z in {z | R₀ ≤ ‖φ z‖}, min (k : ℝ) ‖φ z‖ ∂(ν_seq n ω : Measure γ) ≤
          ∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ) :=
        setIntegral_mono hg_int.integrableOn hω_int.norm.integrableOn fun z ↦ min_le_right _ _
      have h2 : ∫ z in {z | R₀ ≤ ‖φ z‖}ᶜ, min (k : ℝ) ‖φ z‖ ∂(ν_seq n ω : Measure γ) ≤ R₀ := by
        calc ∫ z in {z | R₀ ≤ ‖φ z‖}ᶜ, min (k : ℝ) ‖φ z‖ ∂(ν_seq n ω : Measure γ)
            ≤ ∫ _z in {z | R₀ ≤ ‖φ z‖}ᶜ, R₀ ∂(ν_seq n ω : Measure γ) :=
              setIntegral_mono_on hg_int.integrableOn integrableOn_const hA.compl fun z hz ↦
                (min_le_right _ _).trans (not_le.mp hz).le
          _ = ((ν_seq n ω : Measure γ).real {z | R₀ ≤ ‖φ z‖}ᶜ) * R₀ := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * R₀ := mul_le_mul_of_nonneg_right measureReal_le_one hR₀_pos.le
          _ = R₀ := one_mul _
      linarith
    have hFk_int_n : Integrable (fun ω ↦ F k (ν_seq n ω)) (μ n) :=
      Integrable.of_bound
        ((F k).continuous.aestronglyMeasurable.comp_aemeasurable (hconv.forall_aemeasurable n))
        (k : ℝ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hFk_nonneg k _)]; exact hFk_le k _)
    calc ∫ ω, F k (ν_seq n ω) ∂(μ n)
        ≤ ∫ ω, (R₀ + ∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) :=
          integral_mono_ae hFk_int_n ((integrable_const R₀).add htail_int) hpt
      _ = R₀ + ∫ ω, (∫ z in {z | R₀ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) := by
          rw [integral_add (integrable_const R₀) htail_int, integral_const, probReal_univ, one_smul]
      _ ≤ M := by linarith
  have hsup_eq : ∀ ρ : ProbabilityMeasure γ,
      (⨆ k : ℕ, ENNReal.ofReal (F k ρ)) = ∫⁻ z, ‖φ z‖ₑ ∂(ρ : Measure γ) := fun ρ ↦ by
    have hstep : ∀ k : ℕ, ENNReal.ofReal (F k ρ) =
        ∫⁻ z, ENNReal.ofReal (min (k : ℝ) ‖φ z‖) ∂(ρ : Measure γ) := fun k ↦
      ofReal_integral_eq_lintegral_ofReal ((g k).integrable _)
        (ae_of_all _ fun z ↦ le_min (Nat.cast_nonneg k) (norm_nonneg _))
    simp_rw [hstep]
    rw [← lintegral_iSup (f := fun k z ↦ ENNReal.ofReal (min (k : ℝ) ‖φ z‖))
      (fun k ↦ (ENNReal.continuous_ofReal.comp (continuous_const.min hφ.norm)).measurable)
      (fun k₁ k₂ hk z ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hk)))]
    refine lintegral_congr fun z ↦ le_antisymm
      (iSup_le fun k ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖φ z‖
    refine le_trans ?_ (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (min (k : ℝ) ‖φ z‖)) k)
    rw [min_eq_right hk, ofReal_norm]
  have hlint_lt : ∫⁻ ω, (∫⁻ z, ‖φ z‖ₑ ∂(ν ω : Measure γ)) ∂μ' < ∞ := by
    rw [show (fun ω ↦ ∫⁻ z, ‖φ z‖ₑ ∂(ν ω : Measure γ)) =
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (F k (ν ω)) from funext fun ω ↦ (hsup_eq (ν ω)).symm,
      lintegral_iSup' (f := fun k ω ↦ ENNReal.ofReal (F k (ν ω)))
        (fun k ↦ (ENNReal.continuous_ofReal.comp (F k).continuous).measurable.comp_aemeasurable
          hconv.aemeasurable_limit)
        (ae_of_all _ fun ω k₁ k₂ hk ↦ ENNReal.ofReal_le_ofReal <|
          integral_mono ((g k₁).integrable _) ((g k₂).integrable _) fun z ↦
            min_le_min_right _ (Nat.cast_le.mpr hk))]
    refine lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
    have hFk_int : Integrable (fun ω ↦ F k (ν ω)) μ' :=
      Integrable.of_bound
        ((F k).continuous.aestronglyMeasurable.comp_aemeasurable hconv.aemeasurable_limit)
        (k : ℝ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hFk_nonneg k _)]; exact hFk_le k _)
    rw [← ofReal_integral_eq_lintegral_ofReal hFk_int (ae_of_all _ fun ω ↦ hFk_nonneg k (ν ω))]
    exact ENNReal.ofReal_le_ofReal (hFk_lim k)
  have hae_fin : ∀ᵐ ω ∂μ', ∫⁻ z, ‖φ z‖ₑ ∂(ν ω : Measure γ) < ∞ :=
    ae_lt_top' ((AEMeasurable.iSup fun k ↦
      (ENNReal.continuous_ofReal.comp (F k).continuous).measurable.comp_aemeasurable
        hconv.aemeasurable_limit).congr (ae_of_all _ fun ω ↦ hsup_eq (ν ω))) hlint_lt.ne
  have hae_int : ∀ᵐ ω ∂μ', Integrable φ (ν ω : Measure γ) := by
    filter_upwards [hae_fin] with ω hω; exact ⟨hφ.aestronglyMeasurable, hω⟩
  refine ⟨hae_int, ((measurable_probabilityMeasure_integral hφ.norm).comp_aemeasurable
    hconv.aemeasurable_limit).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq_enorm : (fun ω ↦ ‖∫ z, ‖φ z‖ ∂(ν ω : Measure γ)‖ₑ) =ᵐ[μ']
      fun ω ↦ ∫⁻ z, ‖φ z‖ₑ ∂(ν ω : Measure γ) := by
    filter_upwards [hae_int] with ω hω
    rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hω.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun z ↦ ofReal_norm (φ z)
  rwa [lintegral_congr_ae heq_enorm]

/-- **Unbounded-linear empirical pairing weak-convergence theorem**: suppose `(X_n, ν_n) →ᵈ (X, ν)`
in `α × ProbabilityMeasure γ` (`α, γ` Polish Borel spaces), `φ : γ → E` is continuous into a
finite-dimensional real normed Borel space `E`, and the empirical pairings of `φ` satisfy uniform
tail-integrability together with eventual integrability of `φ` under `ν_n ω` and of the outer norm
integral `ω ↦ ∫ ‖φ z‖ ∂(ν_n ω)`. Then `(X_n, ∫ φ dν_n)` converges in distribution to
`(X, ∫ φ dν)` in `α × E`. -/
theorem tendstoInDistribution_prodMk_integral_of_tail
    {α γ E Ω' : Type*} {Ω : ℕ → Type*}
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace γ] [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_seq : (n : ℕ) → Ω n → α} {X : Ω' → α}
    {ν_seq : (n : ℕ) → Ω n → ProbabilityMeasure γ} {ν : Ω' → ProbabilityMeasure γ}
    {φ : γ → E} (hφ : Continuous φ)
    (hconv : TendstoInDistribution (fun n ω ↦ (X_seq n ω, ν_seq n ω)) atTop
      (fun ω ↦ (X ω, ν ω)) μ μ')
    (hint : ∀ᶠ n in atTop,
      (∀ᵐ ω ∂(μ n), Integrable φ (ν_seq n ω : Measure γ)) ∧
        Integrable (fun ω ↦ ∫ z, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) (μ n))
    (htail : ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop,
      ∫ ω, (∫ z in {z | R ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) ≤ ε) :
    TendstoInDistribution
      (fun n ω ↦ (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ))) atTop
      (fun ω ↦ (X ω, ∫ z, φ z ∂(ν ω : Measure γ))) μ μ' := by
  let _ : PseudoMetricSpace α := TopologicalSpace.pseudoMetrizableSpacePseudoMetric α
  have hconv_ν : TendstoInDistribution ν_seq atTop ν μ μ' :=
    hconv.continuous_comp continuous_snd
  obtain ⟨R₀, hR₀_pos, hR₀_le⟩ := htail 1 zero_lt_one
  have ⟨hν_ae_int, hν_norm_int⟩ :=
    ae_integrable_and_integrable_integral_norm_of_tendstoInDistribution_of_tail hφ hconv_ν
      ⟨R₀, hR₀_pos, by
        filter_upwards [hint, hR₀_le] with n ⟨h1, h2⟩ h3
        exact ⟨h1, integrable_tail_integral_of_integrable_norm hφ
          (hconv_ν.forall_aemeasurable n) R₀ h1 h2, h3⟩⟩
  have hm_pair : Measurable fun p : α × ProbabilityMeasure γ ↦
      (p.1, ∫ z, φ z ∂(p.2 : Measure γ)) :=
    measurable_fst.prodMk ((measurable_probabilityMeasure_integral hφ).comp measurable_snd)
  have hY_meas : ∀ n, AEMeasurable (fun ω ↦ (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ))) (μ n) :=
    fun n ↦ hm_pair.comp_aemeasurable (hconv.forall_aemeasurable n)
  have hZ_meas : AEMeasurable (fun ω ↦ (X ω, ∫ z, φ z ∂(ν ω : Measure γ))) μ' :=
    hm_pair.comp_aemeasurable hconv.aemeasurable_limit
  refine { forall_aemeasurable := hY_meas, aemeasurable_limit := hZ_meas, tendsto := ?_ }
  refine (tendsto_iff_forall_lipschitz_integral_tendsto
    (μs := fun n : ℕ ↦ (⟨(μ n).map (fun ω ↦ (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ))),
      inferInstance⟩ : ProbabilityMeasure (α × E)))
    (μ := (⟨μ'.map (fun ω ↦ (X ω, ∫ z, φ z ∂(ν ω : Measure γ))),
      inferInstance⟩ : ProbabilityMeasure (α × E)))).mpr ?_
  rintro H ⟨C_H, hH_bd⟩ ⟨L, hH_lip⟩
  have hH_cont : Continuous H := hH_lip.continuous
  obtain rfl | hL_pos := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hH_lip
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ'
    have hconst : ∀ p : α × E, H p = H (X ω₀, 0) := fun p ↦ hH_lip p (X ω₀, 0)
    simp only [hconst, integral_const, ProbabilityMeasure.coe_mk, probReal_univ, one_smul]
    exact tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (3 * (L : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hlim_dct : Tendsto (fun k : ℕ ↦
      ∫ ω, ‖∫ z, φ z ∂(ν ω : Measure γ) -
        ∫ z, radialCutoff (k + 1 : ℝ) φ z ∂(ν ω : Measure γ)‖ ∂μ') atTop (𝓝 0) := by
    have hpt_tend : ∀ᵐ ω ∂μ', Tendsto (fun k : ℕ ↦
        ‖∫ z, φ z ∂(ν ω : Measure γ) -
          ∫ z, radialCutoff (k + 1 : ℝ) φ z ∂(ν ω : Measure γ)‖) atTop (𝓝 0) := by
      filter_upwards [hν_ae_int] with ω hω_int
      have hsub_tend : Tendsto (fun k : ℕ ↦
          ∫ z, radialCutoff (k + 1 : ℝ) φ z ∂(ν ω : Measure γ))
          atTop (𝓝 (∫ z, φ z ∂(ν ω : Measure γ))) := by
        refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖φ z‖)
          (fun k ↦ (continuous_radialCutoff (by positivity) hφ).aestronglyMeasurable) hω_int.norm
          (fun k ↦ ae_of_all _ fun z ↦
            (norm_radialCutoff_le (by positivity) φ z).trans (min_le_right _ _))
          (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_)
        obtain ⟨K, hK⟩ := exists_nat_ge ‖φ z‖
        filter_upwards [eventually_ge_atTop K] with k hk
        have hlt : ‖φ z‖ < (k + 1 : ℝ) := by
          have : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
          linarith
        have h0 := norm_sub_radialCutoff_le_indicator (by positivity : (0 : ℝ) < k + 1) φ z
        rw [Set.indicator_of_notMem (not_le.mpr hlt)] at h0
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
      have hdiff := (tendsto_const_nhds (x := ∫ z, φ z ∂(ν ω : Measure γ))).sub hsub_tend
      rw [sub_self] at hdiff
      simpa using hdiff.norm
    have hbd_each : ∀ k : ℕ, ∀ᵐ ω ∂μ',
        ‖‖∫ z, φ z ∂(ν ω : Measure γ) -
            ∫ z, radialCutoff (k + 1 : ℝ) φ z ∂(ν ω : Measure γ)‖‖ ≤
          ∫ z, ‖φ z‖ ∂(ν ω : Measure γ) := fun k ↦ by
      filter_upwards [hν_ae_int] with ω hω_int
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hcut_int : Integrable (radialCutoff (k + 1 : ℝ) φ) (ν ω : Measure γ) :=
        Integrable.of_bound (continuous_radialCutoff (by positivity) hφ).aestronglyMeasurable
          (k + 1 : ℝ) (ae_of_all _ fun z ↦
            (norm_radialCutoff_le (by positivity) φ z).trans (min_le_left _ _))
      rw [← integral_sub hω_int hcut_int]
      exact (norm_integral_le_integral_norm _).trans <|
        integral_mono (hω_int.sub hcut_int).norm hω_int.norm fun z ↦
          (norm_sub_radialCutoff_le_indicator (by positivity) φ z).trans <| by
            by_cases hmem : (k + 1 : ℝ) ≤ ‖φ z‖ <;> simp [hmem]
    have hmeas_each : ∀ k : ℕ, AEStronglyMeasurable (fun ω ↦
        ‖∫ z, φ z ∂(ν ω : Measure γ) -
          ∫ z, radialCutoff (k + 1 : ℝ) φ z ∂(ν ω : Measure γ)‖) μ' := fun k ↦
      (((measurable_probabilityMeasure_integral hφ).sub
        (measurable_probabilityMeasure_integral
          (continuous_radialCutoff (by positivity) hφ))).norm.comp_aemeasurable
        hconv_ν.aemeasurable_limit).aestronglyMeasurable
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ω ↦ ∫ z, ‖φ z‖ ∂(ν ω : Measure γ))
        hmeas_each hν_norm_int hbd_each hpt_tend
  obtain ⟨R₁, _, hR₁_ev⟩ := htail δ hδ_pos
  obtain ⟨K, hK_lt⟩ := ((Metric.tendsto_nhds.mp hlim_dct δ hδ_pos).and
    (eventually_atTop.mpr ⟨Nat.ceil R₁, fun _ hk ↦ hk⟩)).exists
  set R : ℝ := (K + 1 : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR_ge : R₁ ≤ R := by
    have hceil : (Nat.ceil R₁ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_lt.2
    linarith [Nat.le_ceil R₁]
  have hlim_err : ∫ ω, ‖∫ z, φ z ∂(ν ω : Measure γ) -
      ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ)‖ ∂μ' < δ := by
    have h1 : |∫ ω, ‖∫ z, φ z ∂(ν ω : Measure γ) -
        ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ)‖ ∂μ' - 0| < δ := by
      simpa [Real.dist_eq, R] using hK_lt.1
    rwa [sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
  have hΨ_cont : Continuous (fun p : α × ProbabilityMeasure γ ↦
      (p.1, ∫ z, radialCutoff R φ z ∂(p.2 : Measure γ))) :=
    continuous_fst.prodMk
      ((continuous_integral_bounded_continuous_vec (continuous_radialCutoff hR_pos hφ)
        fun z ↦ (norm_radialCutoff_le hR_pos φ z).trans (min_le_left _ _)).comp continuous_snd)
  let G : (α × ProbabilityMeasure γ) →ᵇ ℝ :=
    { toFun := fun p ↦ H (p.1, ∫ z, radialCutoff R φ z ∂(p.2 : Measure γ))
      continuous_toFun := hH_cont.comp hΨ_cont
      map_bounded' := ⟨C_H, fun _ _ ↦ hH_bd _ _⟩ }
  have hmid_ev := Metric.tendsto_nhds.mp
    ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv G) (ε / 3) (by positivity)
  filter_upwards [hint, hR₁_ev, hmid_ev] with n ⟨hn_ae_int, hn_norm_int⟩ hn_tail hn_mid
  simp only [ProbabilityMeasure.coe_mk]
  rw [Real.dist_eq,
    integral_map (hY_meas n) hH_cont.aestronglyMeasurable,
    integral_map hZ_meas hH_cont.aestronglyMeasurable]
  have htri : |∫ ω, H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) ∂(μ n) -
        ∫ ω, H (X ω, ∫ z, φ z ∂(ν ω : Measure γ)) ∂μ'| ≤
      |∫ ω, H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) ∂(μ n) -
          ∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n)| +
      |∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n) - ∫ ω, G (X ω, ν ω) ∂μ'| +
      |∫ ω, G (X ω, ν ω) ∂μ' - ∫ ω, H (X ω, ∫ z, φ z ∂(ν ω : Measure γ)) ∂μ'| :=
    (abs_sub_le _ (∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n)) _).trans <| by
      linarith [abs_sub_le (∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n))
        (∫ ω, G (X ω, ν ω) ∂μ') (∫ ω, H (X ω, ∫ z, φ z ∂(ν ω : Measure γ)) ∂μ')]
  have hpiece1 : |∫ ω, H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) ∂(μ n) -
      ∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n)| ≤ (L : ℝ) * δ := by
    have h1_int := integrable_comp_of_dist_le hH_cont hH_bd (hY_meas n)
    have h2_int : Integrable (fun ω ↦ G (X_seq n ω, ν_seq n ω)) (μ n) :=
      integrable_comp_of_dist_le hH_cont hH_bd
        (hΨ_cont.measurable.comp_aemeasurable (hconv.forall_aemeasurable n))
    rw [← integral_sub h1_int h2_int, ← Real.norm_eq_abs]
    calc ‖∫ ω, (H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) -
            G (X_seq n ω, ν_seq n ω)) ∂(μ n)‖
        ≤ ∫ ω, ‖H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) -
            G (X_seq n ω, ν_seq n ω)‖ ∂(μ n) := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (L : ℝ) * (∫ z in {z | R₁ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) := by
          refine integral_mono_ae (h1_int.sub h2_int).norm
            ((integrable_tail_integral_of_integrable_norm hφ (hconv_ν.forall_aemeasurable n)
              R₁ hn_ae_int hn_norm_int).const_mul (L : ℝ)) ?_
          filter_upwards [hn_ae_int] with ω hω_int
          have hlip_ω : ‖H (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ)) -
              G (X_seq n ω, ν_seq n ω)‖ ≤
              (L : ℝ) * ‖∫ z, φ z ∂(ν_seq n ω : Measure γ) -
                ∫ z, radialCutoff R φ z ∂(ν_seq n ω : Measure γ)‖ := by
            have hd := hH_lip.dist_le_mul
              (X_seq n ω, ∫ z, φ z ∂(ν_seq n ω : Measure γ))
              (X_seq n ω, ∫ z, radialCutoff R φ z ∂(ν_seq n ω : Measure γ))
            rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
              dist_eq_norm] at hd
          have hcut_int : Integrable (radialCutoff R φ) (ν_seq n ω : Measure γ) :=
            Integrable.of_bound (continuous_radialCutoff hR_pos hφ).aestronglyMeasurable R
              (ae_of_all _ fun z ↦ (norm_radialCutoff_le hR_pos φ z).trans (min_le_left _ _))
          have hA : MeasurableSet {z : γ | R ≤ ‖φ z‖} :=
            measurableSet_le measurable_const hφ.norm.measurable
          have hdiff_le : ‖∫ z, φ z ∂(ν_seq n ω : Measure γ) -
              ∫ z, radialCutoff R φ z ∂(ν_seq n ω : Measure γ)‖ ≤
              ∫ z in {z | R₁ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ) := by
            rw [← integral_sub hω_int hcut_int]
            calc ‖∫ z, (φ z - radialCutoff R φ z) ∂(ν_seq n ω : Measure γ)‖
                ≤ ∫ z, ‖φ z - radialCutoff R φ z‖ ∂(ν_seq n ω : Measure γ) :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ z, ({z' | R ≤ ‖φ z'‖}.indicator fun z' ↦ ‖φ z'‖) z
                    ∂(ν_seq n ω : Measure γ) :=
                  integral_mono (hω_int.sub hcut_int).norm (hω_int.norm.indicator hA)
                    fun z ↦ norm_sub_radialCutoff_le_indicator hR_pos φ z
              _ = ∫ z in {z | R ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ) := integral_indicator hA
              _ ≤ ∫ z in {z | R₁ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ) :=
                  setIntegral_mono_set hω_int.norm.integrableOn
                    (ae_of_all _ fun _ ↦ norm_nonneg _)
                    (Eventually.of_forall fun _ hz ↦ hR_ge.trans hz)
          exact hlip_ω.trans (mul_le_mul_of_nonneg_left hdiff_le (NNReal.coe_nonneg L))
      _ = (L : ℝ) * ∫ ω, (∫ z in {z | R₁ ≤ ‖φ z‖}, ‖φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) :=
          integral_const_mul _ _
      _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hn_tail (NNReal.coe_nonneg L)
  have hpiece3 : |∫ ω, G (X ω, ν ω) ∂μ' -
      ∫ ω, H (X ω, ∫ z, φ z ∂(ν ω : Measure γ)) ∂μ'| ≤ (L : ℝ) * δ := by
    have h1_int : Integrable (fun ω ↦ G (X ω, ν ω)) μ' :=
      integrable_comp_of_dist_le hH_cont hH_bd
        (hΨ_cont.measurable.comp_aemeasurable hconv.aemeasurable_limit)
    have h2_int := integrable_comp_of_dist_le hH_cont hH_bd hZ_meas
    rw [← integral_sub h1_int h2_int, ← Real.norm_eq_abs]
    have hdiff_int : Integrable (fun ω ↦ ‖∫ z, φ z ∂(ν ω : Measure γ) -
        ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ)‖) μ' := by
      refine hν_norm_int.mono'
        ((((measurable_probabilityMeasure_integral hφ).sub
          (measurable_probabilityMeasure_integral
            (continuous_radialCutoff hR_pos hφ))).norm.comp_aemeasurable
          hconv_ν.aemeasurable_limit).aestronglyMeasurable) ?_
      filter_upwards [hν_ae_int] with ω hω_int
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hcut_int : Integrable (radialCutoff R φ) (ν ω : Measure γ) :=
        Integrable.of_bound (continuous_radialCutoff hR_pos hφ).aestronglyMeasurable R
          (ae_of_all _ fun z ↦ (norm_radialCutoff_le hR_pos φ z).trans (min_le_left _ _))
      rw [← integral_sub hω_int hcut_int]
      exact (norm_integral_le_integral_norm _).trans <|
        integral_mono (hω_int.sub hcut_int).norm hω_int.norm fun z ↦
          (norm_sub_radialCutoff_le_indicator hR_pos φ z).trans <| by
            by_cases hmem : R ≤ ‖φ z‖ <;> simp [hmem]
    calc ‖∫ ω, (G (X ω, ν ω) - H (X ω, ∫ z, φ z ∂(ν ω : Measure γ))) ∂μ'‖
        ≤ ∫ ω, ‖G (X ω, ν ω) - H (X ω, ∫ z, φ z ∂(ν ω : Measure γ))‖ ∂μ' :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (L : ℝ) * ‖∫ z, φ z ∂(ν ω : Measure γ) -
            ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ)‖ ∂μ' := by
          refine integral_mono (h1_int.sub h2_int).norm (hdiff_int.const_mul (L : ℝ)) fun ω ↦ ?_
          have hd := hH_lip.dist_le_mul
            (X ω, ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ))
            (X ω, ∫ z, φ z ∂(ν ω : Measure γ))
          rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm,
            dist_eq_norm] at hd
      _ = (L : ℝ) * ∫ ω, ‖∫ z, φ z ∂(ν ω : Measure γ) -
            ∫ z, radialCutoff R φ z ∂(ν ω : Measure γ)‖ ∂μ' := integral_const_mul _ _
      _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hlim_err.le (NNReal.coe_nonneg L)
  have hpiece2 : |∫ ω, G (X_seq n ω, ν_seq n ω) ∂(μ n) - ∫ ω, G (X ω, ν ω) ∂μ'| < ε / 3 := by
    simpa [Real.dist_eq] using hn_mid
  have hLδ : (L : ℝ) * δ = ε / 3 := by
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
    dsimp only [δ]; field_simp [hL_ne]
  linarith

/-- Finite-family vector version of `tendstoInDistribution_prodMk_integral_of_tail`: if
`(X_n, ν_n) →ᵈ (X, ν)` in `α × ProbabilityMeasure γ` and `φ : Fin r → γ → E` is a finite family
of continuous functions each satisfying the uniform tail-integrability and integrability hypotheses,
then `(X_n, fun k ↦ ∫ z, φ k z ∂(ν_seq n ω))` converges in distribution to
`(X, fun k ↦ ∫ z, φ k z ∂(ν ω))` in `α × (Fin r → E)`. -/
theorem tendstoInDistribution_prodMk_pi_integral_of_tail
    {α γ E Ω' : Type*} {Ω : ℕ → Type*} {r : ℕ}
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace γ] [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_seq : (n : ℕ) → Ω n → α} {X : Ω' → α}
    {ν_seq : (n : ℕ) → Ω n → ProbabilityMeasure γ} {ν : Ω' → ProbabilityMeasure γ}
    {φ : Fin r → γ → E} (hφ : ∀ k, Continuous (φ k))
    (hconv : TendstoInDistribution (fun n ω ↦ (X_seq n ω, ν_seq n ω)) atTop
      (fun ω ↦ (X ω, ν ω)) μ μ')
    (hint : ∀ k, ∀ᶠ n in atTop,
      (∀ᵐ ω ∂(μ n), Integrable (φ k) (ν_seq n ω : Measure γ)) ∧
        Integrable (fun ω ↦ ∫ z, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) (μ n))
    (htail : ∀ k, ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop,
      ∫ ω, (∫ z in {z | R ≤ ‖φ k z‖}, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) ≤ ε) :
    TendstoInDistribution
      (fun n ω ↦ (X_seq n ω, fun k ↦ ∫ z, φ k z ∂(ν_seq n ω : Measure γ))) atTop
      (fun ω ↦ (X ω, fun k ↦ ∫ z, φ k z ∂(ν ω : Measure γ))) μ μ' := by
  let Φ : γ → (Fin r → E) := fun z k ↦ φ k z
  have hΦ_cont : Continuous Φ := continuous_pi hφ
  have hnorm_le_sum : ∀ z : γ, ‖Φ z‖ ≤ ∑ k : Fin r, ‖φ k z‖ := fun z ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun k ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  have hconv_ν : TendstoInDistribution ν_seq atTop ν μ μ' :=
    hconv.continuous_comp continuous_snd
  have hint_all : ∀ᶠ n in atTop, ∀ k : Fin r,
      (∀ᵐ ω ∂(μ n), Integrable (φ k) (ν_seq n ω : Measure γ)) ∧
        Integrable (fun ω ↦ ∫ z, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) (μ n) :=
    eventually_all.mpr hint
  have hint_Φ : ∀ᶠ n in atTop,
      (∀ᵐ ω ∂(μ n), Integrable Φ (ν_seq n ω : Measure γ)) ∧
        Integrable (fun ω ↦ ∫ z, ‖Φ z‖ ∂(ν_seq n ω : Measure γ)) (μ n) := by
    filter_upwards [hint_all] with n hn
    have hae_Φ : ∀ᵐ ω ∂(μ n), Integrable Φ (ν_seq n ω : Measure γ) := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hn k).1] with ω hω
      exact integrable_pi_iff.mpr hω
    refine ⟨hae_Φ, ?_⟩
    refine (integrable_finsetSum Finset.univ fun k _ ↦ (hn k).2).mono'
      (((measurable_probabilityMeasure_integral hΦ_cont.norm).comp_aemeasurable
        (hconv_ν.forall_aemeasurable n)).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr fun k ↦ (hn k).1, hae_Φ] with ω hωk hωΦ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ z, ‖Φ z‖ ∂(ν_seq n ω : Measure γ)
        ≤ ∫ z, ∑ k : Fin r, ‖φ k z‖ ∂(ν_seq n ω : Measure γ) :=
          integral_mono hωΦ.norm (integrable_finsetSum Finset.univ fun k _ ↦ (hωk k).norm)
            hnorm_le_sum
      _ = ∑ k : Fin r, ∫ z, ‖φ k z‖ ∂(ν_seq n ω : Measure γ) :=
          integral_finsetSum Finset.univ fun k _ ↦ (hωk k).norm
  have htail_Φ : ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop,
      ∫ ω, (∫ z in {z | R ≤ ‖Φ z‖}, ‖Φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) ≤ ε := by
    intro ε hε
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
      have hzero : ∀ z : γ, ‖Φ z‖ = 0 := fun z ↦ by rw [Subsingleton.elim (Φ z) 0, norm_zero]
      simp [hzero, hε.le]
    · have hδ : 0 < ε / (r : ℝ) := by positivity
      choose Rk hRk_pos hRk_ev using fun k ↦ htail k (ε / (r : ℝ)) hδ
      let R : ℝ := ∑ k : Fin r, Rk k
      have hR_pos : 0 < R := Finset.sum_pos (fun k _ ↦ hRk_pos k)
        ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      have hRk_le : ∀ k : Fin r, Rk k ≤ R := fun k ↦
        Finset.single_le_sum (fun j _ ↦ (hRk_pos j).le) (Finset.mem_univ k)
      refine ⟨R, hR_pos, ?_⟩
      filter_upwards [hint_all, hint_Φ, eventually_all.mpr hRk_ev] with n hn ⟨hn_Φ, hn_Φ_norm⟩
        hn_tail
      have hA_meas : MeasurableSet {z : γ | R ≤ ‖Φ z‖} :=
        measurableSet_le measurable_const hΦ_cont.norm.measurable
      have htail_int : ∀ k : Fin r, Integrable
          (fun ω ↦ ∫ z in {z | Rk k ≤ ‖φ k z‖}, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) (μ n) :=
        fun k ↦ integrable_tail_integral_of_integrable_norm (hφ k)
          (hconv_ν.forall_aemeasurable n) (Rk k) (hn k).1 (hn k).2
      have htail_Φ_int := integrable_tail_integral_of_integrable_norm hΦ_cont
        (hconv_ν.forall_aemeasurable n) R hn_Φ hn_Φ_norm
      have hpt_z : ∀ z : γ, ({z' | R ≤ ‖Φ z'‖}.indicator fun z' ↦ ‖Φ z'‖) z ≤
          ∑ k : Fin r, ({z' | Rk k ≤ ‖φ k z'‖}.indicator fun z' ↦ ‖φ k z'‖) z := fun z ↦ by
        by_cases hz : R ≤ ‖Φ z‖
        · rw [Set.indicator_of_mem hz]
          obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup'
            ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ (fun k : Fin r ↦ ‖φ k z‖₊)
          have heq_nn : ‖Φ z‖₊ = ‖φ k₀ z‖₊ :=
            ((Pi.nnNorm_def (Φ z)).trans (Finset.sup'_eq_sup _ _).symm).trans hk₀
          have heq_norm : ‖Φ z‖ = ‖φ k₀ z‖ := congrArg NNReal.toReal heq_nn
          have hk₀_ge : Rk k₀ ≤ ‖φ k₀ z‖ := (hRk_le k₀).trans (hz.trans_eq heq_norm)
          calc ‖Φ z‖ = ({z' | Rk k₀ ≤ ‖φ k₀ z'‖}.indicator fun z' ↦ ‖φ k₀ z'‖) z := by
                rw [Set.indicator_of_mem hk₀_ge, heq_norm]
            _ ≤ ∑ k : Fin r, ({z' | Rk k ≤ ‖φ k z'‖}.indicator fun z' ↦ ‖φ k z'‖) z :=
                Finset.single_le_sum (f := fun k ↦ ({z' | Rk k ≤ ‖φ k z'‖}.indicator
                  fun z' ↦ ‖φ k z'‖) z)
                  (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z) (Finset.mem_univ k₀)
        · rw [Set.indicator_of_notMem hz]
          exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
      calc ∫ ω, (∫ z in {z | R ≤ ‖Φ z‖}, ‖Φ z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n)
          ≤ ∫ ω, (∑ k : Fin r,
              ∫ z in {z | Rk k ≤ ‖φ k z‖}, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) := by
            refine integral_mono_ae htail_Φ_int
              (integrable_finsetSum Finset.univ fun k _ ↦ htail_int k) ?_
            filter_upwards [ae_all_iff.mpr fun k ↦ (hn k).1, hn_Φ] with ω hωk hωΦ
            rw [← integral_indicator hA_meas]
            calc ∫ z, ({z' | R ≤ ‖Φ z'‖}.indicator fun z' ↦ ‖Φ z'‖) z ∂(ν_seq n ω : Measure γ)
                ≤ ∫ z, (∑ k : Fin r,
                    ({z' | Rk k ≤ ‖φ k z'‖}.indicator fun z' ↦ ‖φ k z'‖) z)
                    ∂(ν_seq n ω : Measure γ) :=
                  integral_mono (hωΦ.norm.indicator hA_meas)
                    (integrable_finsetSum Finset.univ fun k _ ↦
                      (hωk k).norm.indicator
                        (measurableSet_le measurable_const (hφ k).norm.measurable)) hpt_z
              _ = ∑ k : Fin r,
                    ∫ z in {z | Rk k ≤ ‖φ k z‖}, ‖φ k z‖ ∂(ν_seq n ω : Measure γ) := by
                  rw [integral_finsetSum Finset.univ fun k _ ↦
                    (hωk k).norm.indicator
                      (measurableSet_le measurable_const (hφ k).norm.measurable)]
                  exact Finset.sum_congr rfl fun k _ ↦
                    integral_indicator (measurableSet_le measurable_const (hφ k).norm.measurable)
        _ = ∑ k : Fin r,
              ∫ ω, (∫ z in {z | Rk k ≤ ‖φ k z‖}, ‖φ k z‖ ∂(ν_seq n ω : Measure γ)) ∂(μ n) :=
            integral_finsetSum Finset.univ fun k _ ↦ htail_int k
        _ ≤ ∑ _k : Fin r, (ε / (r : ℝ)) := Finset.sum_le_sum fun k _ ↦ hn_tail k
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hr_pos.ne')
  have hmain := tendstoInDistribution_prodMk_integral_of_tail hΦ_cont hconv hint_Φ htail_Φ
  have hconv_ν_lim := ae_integrable_and_integrable_integral_norm_of_tendstoInDistribution_of_tail
    hΦ_cont hconv_ν (by
      obtain ⟨R₀, hR₀_pos, hR₀_le⟩ := htail_Φ 1 zero_lt_one
      refine ⟨R₀, hR₀_pos, ?_⟩
      filter_upwards [hint_Φ, hR₀_le] with n ⟨h1, h2⟩ h3
      exact ⟨h1, integrable_tail_integral_of_integrable_norm hΦ_cont
        (hconv_ν.forall_aemeasurable n) R₀ h1 h2, h3⟩)
  have hpi_eq : ∀ (ρ : ProbabilityMeasure γ), Integrable Φ (ρ : Measure γ) →
      (∫ z, Φ z ∂(ρ : Measure γ)) = fun k ↦ ∫ z, φ k z ∂(ρ : Measure γ) := fun ρ hρ ↦ by
    ext k; exact eval_integral (integrable_pi_iff.mp hρ) k
  refine hmain.congr' (fun n ↦ ?_) ?_ ?_
  · exact (continuous_fst.measurable.comp_aemeasurable (hconv.forall_aemeasurable n)).prodMk
      (aemeasurable_pi_iff.mpr fun k ↦
        (measurable_probabilityMeasure_integral (hφ k)).comp_aemeasurable
          (hconv_ν.forall_aemeasurable n))
  · filter_upwards [hint_Φ] with n ⟨hn_Φ, _⟩
    filter_upwards [hn_Φ] with ω hω
    exact Prod.ext rfl (hpi_eq (ν_seq n ω) hω)
  · filter_upwards [hconv_ν_lim.1] with ω hω
    exact Prod.ext rfl (hpi_eq (ν ω) hω)

end EmpiricalPairingConvergence

section NonVacuityWitnesses

/-- Positive non-vacuity witness for `uniformIntegrable_one_of_exp_norm_le`: the standard real
Gaussian `gaussianReal 0 1` satisfies the exponential moment hypothesis with `c = 1`, hence the
identity family on `(ℝ, gaussianReal 0 1)` is uniformly integrable in `L¹`. -/
theorem uniformIntegrable_id_gaussianReal :
    UniformIntegrable (fun _ : ℕ ↦ (id : ℝ → ℝ)) 1 (gaussianReal 0 1) := by
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (1 * ‖x‖)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * x)]
    · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos (1 * x)]
  exact uniformIntegrable_one_of_exp_norm_le zero_lt_one
    (fun _ ↦ continuous_id.aestronglyMeasurable) (fun _ ↦ hexp_int) (fun _ ↦ le_rfl)

/-- Sharpness / negative witness for uniform integrability in weak-convergence moment transfer: on
the unit interval `([0, 1], volume.restrict (Icc 0 1))`, the escaping-spike sequence
`Z_n(x) := (n + 1) * 1_{(0, 1 / (n + 1)]}(x)` converges to `0` in distribution while
`∫ Z_n ∂μ = 1 ≠ 0 = ∫ 0 ∂μ` for every `n`, and `Z` is NOT uniformly integrable in `L¹`. -/
theorem escapingSpike_tendstoInDistribution_zero_and_not_uniformIntegrable :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Z : ℕ → ℝ → ℝ := fun n ↦
      (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)).indicator (fun _ ↦ (n + 1 : ℝ))
    have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
    TendstoInDistribution Z atTop (fun _ ↦ (0 : ℝ)) (fun _ ↦ μ) μ ∧
      (∀ n, ∫ x, Z n x ∂μ = 1) ∧
      ¬ UniformIntegrable Z 1 μ := by
  intro μ Z
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ measurable_const.indicator measurableSet_Ioc
  have hZ_int_eq : ∀ n, ∫ x, Z n x ∂μ = 1 := fun n ↦ by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hsub : Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹) ⊆ Set.Icc 0 1 := fun x hx ↦
      ⟨hx.1.le, hx.2.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    exact inv_mul_cancel₀ hn_pos.ne'
  have hZ_inMeasure : TendstoInMeasure μ Z atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hle : ∀ n : ℕ, μ {x | ε ≤ ‖Z n x - 0‖} ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := fun n ↦ by
      have hsub : {x | ε ≤ ‖Z n x - 0‖} ⊆ Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹) := fun x hx ↦ by
        by_contra hnot
        simp only [Set.mem_ofPred_eq, sub_zero, Z, Set.indicator_of_notMem hnot, norm_zero] at hx
        linarith
      calc μ {x | ε ≤ ‖Z n x - 0‖}
          ≤ μ (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)) := measure_mono hsub
        _ ≤ volume (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by rw [Real.volume_Ioc, sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) hle
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  refine ⟨hZ_inMeasure.tendstoInDistribution fun n ↦ (hZ_meas n).aemeasurable, hZ_int_eq,
    fun hUI ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := (unifIntegrable_iff.mp hUI.1) (ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.mpr (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ.toReal)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hsub : Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹) ⊆ Set.Icc 0 1 := fun x hx ↦
    ⟨hx.1.le, hx.2.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
  have hmeas_lt : μ (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)) ≤ δ := by
    rw [show μ (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)) = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) by
      rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        Real.volume_Ioc, sub_zero]]
    by_cases hδ_top : δ = ∞
    · simp [hδ_top]
    · have hδ_real_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_top
      rw [← ENNReal.ofReal_toReal hδ_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_iff_one_le_mul₀ hn_pos]
      have h1 : 1 < (n : ℝ) * δ.toReal := (div_lt_iff₀ hδ_real_pos).mp hn
      nlinarith
  have hnorm_le := hδ n (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹)) hmeas_lt
  have heLp_eq : eLpNorm (Z n) 1 (μ.restrict (Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹))) = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hZ_meas n).aestronglyMeasurable,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    have heq : ∀ x ∈ Set.Ioc (0 : ℝ) ((n + 1 : ℝ)⁻¹),
        ‖Z n x‖ₑ = ENNReal.ofReal (n + 1 : ℝ) := fun x hx ↦ by
      rw [show Z n x = n + 1 from Set.indicator_of_mem hx _, ← ofReal_norm,
        Real.norm_of_nonneg hn_pos.le]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul hn_pos.le, mul_inv_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  rw [heLp_eq] at hnorm_le
  have h12 : (1 : ℝ) ≤ 1 / 2 := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
    simpa using hreal
  norm_num at h12

end NonVacuityWitnesses

end PaperLib.ProbabilityTheory
