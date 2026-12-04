module

public import PaperLib.Probability.CompoundPoisson.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exponential Product Moments and Small-Interval Bounds for Compound Poisson Families

This module proves pathwise integrability and exact exponential product moment formulas for
compound Poisson jump products and finite independent compound Poisson families:

1. **Product expectations of jump factors (`ProbabilityTheory.integral_prod_range_eq_exp`)**:
   if $N$ is a rate-$r$ Poisson counting process independent of an i.i.d. jump sequence
   $(Y_k)_{k \in \mathbb{N}}$ with common law $\mu$ and $f : E \to \mathbb{R}$ is
   measurable and $\mu$-integrable, then
   $\prod_{k < N_t} f(Y_k)$ is integrable and
   $$\mathbb{E}\Bigl[\prod_{k < N_t} f(Y_k)\Bigr] = \exp\bigl(r t (\mathbb{E}[f(Y_0)] - 1)\bigr).$$
   Also proves integrability and exponential bounds for nonnegative observables $0 \le f$.
2. **Small-interval increment-indicator × horizon-weight bounds
   (`ProbabilityTheory.integral_prod_indicator_increments_mul_prod_range_le`,
    `ProbabilityTheory.integral_indicator_one_le_sub_mul_prod_range_le`,
    `ProbabilityTheory.integral_indicator_two_intervals_mul_prod_range_le`)**:
   splitting $N_T$ across any monotone partition $0 = a_0 \le a_1 \le \dots \le a_m = T$ and
   selecting a subset $S$ of disjoint subintervals, proves that when $f \ge 1$ is $\mu$-integrable
   with $c := \int f\,d\mu$,
   $$\mathbb{E}\Bigl[\prod_{i \in S} \mathbf{1}_{\{1 \le N_{a_{i+1}} - N_{a_i}\}}
     \prod_{k < N_T} f(Y_k)\Bigr]
     \le \Bigl(\prod_{i \in S} r (a_{i+1} - a_i) c\Bigr) \exp\bigl(r T (c - 1)\bigr).$$
3. **Multidimensional coordinatewise product bounds
   (`ProbabilityTheory.IsIndepCompoundPoissonFamily.iIndepFun_pair`,
    `ProbabilityTheory.IsIndepCompoundPoissonFamily.integrable_prod_prod_range`,
    `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_prod_range_eq_exp`,
    `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_prod_range_le_exp`,
    `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_indicator_sub_le`,
    `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_two_intervals_prod_le`)**:
   lifts the univariate identities and one- and two-interval bounds to products over
   $j \in \iota$ for any `IsIndepCompoundPoissonFamily N Y r μ P`, plus positive and sharpness
   witnesses (`ProbabilityTheory.integral_prod_range_dirac_two_witness`,
    `ProbabilityTheory.not_integrable_prod_range_of_not_integrable`).

## Main declarations

* `ProbabilityTheory.integrable_prod_range`,
  `ProbabilityTheory.integral_prod_range_eq_exp`,
  `ProbabilityTheory.integral_prod_range_le_exp`.
* `ProbabilityTheory.IsPoissonCountingProcess.iIndepFun_three_increments`,
  `ProbabilityTheory.IsPoissonCountingProcess.iIndepFun_five_increments`,
  `ProbabilityTheory.integral_prod_indicator_increments_mul_prod_range_le`,
  `ProbabilityTheory.integral_indicator_one_le_sub_mul_prod_range_le`,
  `ProbabilityTheory.integral_indicator_two_intervals_mul_prod_range_le`.
* `ProbabilityTheory.IsIndepCompoundPoissonFamily.iIndepFun_pair`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.integrable_prod_prod_range`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_prod_range_eq_exp`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_prod_range_le_exp`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_prod_indicator_sub_le`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.integral_two_intervals_prod_le`.
* `ProbabilityTheory.integral_prod_range_dirac_two_witness`,
  `ProbabilityTheory.not_integrable_prod_range_of_not_integrable`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal MeasureTheory Topology

namespace ProbabilityTheory

section UnivariateProductMoments

private lemma measurable_prod_range_fn {E : Type*} [MeasurableSpace E]
    {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℕ × (ℕ → E) ↦ ∏ k ∈ Finset.range p.1, f (p.2 k)) :=
  measurable_from_prod_countable_right fun n ↦
    Finset.measurable_prod (Finset.range n) fun k _ ↦ hf.comp (measurable_pi_apply k)

private lemma integral_prod_range_pi {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (n : ℕ) :
    (∫ y : ℕ → E, ∏ k ∈ Finset.range n, f (y k) ∂Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      (∫ x, f x ∂μ) ^ n := by
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have _ : IsProbabilityMeasure ρ := inferInstance
  have hi : iIndepFun (fun k (y : ℕ → E) ↦ y k) ρ := iIndepFun_eval_infinitePi (fun _ ↦ μ)
  have hcomp_i : iIndepFun (fun (k : Fin n) (y : ℕ → E) ↦ f (y k.1)) ρ :=
    (hi.precomp Fin.val_injective).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hrew : (fun y : ℕ → E ↦ ∏ k ∈ Finset.range n, f (y k)) =
      fun y ↦ ∏ k : Fin n, f (y k.1) := by
    ext y; exact Finset.prod_range (fun k ↦ f (y k))
  rw [hrew, hcomp_i.integral_fun_prod_eq_prod_integral (fun k ↦
    (hf.comp (measurable_pi_apply k.1)).aestronglyMeasurable)]
  calc ∏ k : Fin n, ∫ y : ℕ → E, f (y k.1) ∂ρ
      = ∏ _k : Fin n, ∫ x, f x ∂μ := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k.1).hasLaw).integral_comp
          hf_int.aestronglyMeasurable
    _ = (∫ x, f x ∂μ) ^ n := by simp

private lemma integrable_prod_range_pi {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (n : ℕ) :
    Integrable (fun y : ℕ → E ↦ ∏ k ∈ Finset.range n, f (y k))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have _ : IsProbabilityMeasure ρ := inferInstance
  have hi : iIndepFun (fun k (y : ℕ → E) ↦ y k) ρ := iIndepFun_eval_infinitePi (fun _ ↦ μ)
  have hcomp_i : iIndepFun (fun (k : Fin n) (y : ℕ → E) ↦ f (y k.1)) ρ :=
    (hi.precomp Fin.val_injective).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hrew : (fun y : ℕ → E ↦ ∏ k ∈ Finset.range n, f (y k)) =
      fun y ↦ ∏ k : Fin n, f (y k.1) := by
    ext y; exact Finset.prod_range (fun k ↦ f (y k))
  rw [hrew]
  clear hrew hi
  have hfin (s : Finset (Fin n)) :
      Integrable (fun y : ℕ → E ↦ ∏ k ∈ s, f (y k.1)) ρ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hk_int : Integrable (fun y : ℕ → E ↦ f (y k.1)) ρ :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k.1).integrable_comp_of_integrable hf_int
      have hind : IndepFun (fun y : ℕ → E ↦ f (y k.1))
          (fun y : ℕ → E ↦ ∏ j ∈ s, f (y j.1)) ρ := by
        simpa only [Finset.prod_fn] using
          (hcomp_i.indepFun_finsetProd_of_notMem
            (fun i ↦ hf.comp (measurable_pi_apply i.1)) hk).symm
      have hmul : Integrable (fun y : ℕ → E ↦ f (y k.1) * ∏ j ∈ s, f (y j.1)) ρ :=
        (hind.integrable_mul hk_int ih).congr (ae_of_all _ fun y ↦ Pi.mul_apply _ _ y)
      simpa only [Finset.prod_insert hk] using hmul
  exact hfin Finset.univ

private lemma integrable_poissonMeasure_mul_pow {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (∫ x, |f x| ∂μ) ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hI : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hnorm (n : ℕ) : ‖(∫ x, |f x| ∂μ) ^ n‖ = (∫ x, |f x| ∂μ) ^ n :=
    Real.norm_of_nonneg (pow_nonneg hI n)
  simp_rw [hnorm]
  have hsum := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ∫ x, |f x| ∂μ)).mul_left
    (Real.exp (-(r : ℝ)))
  have hsum' : HasSum (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) *
      (∫ x, |f x| ∂μ) ^ n) (Real.exp (-(r : ℝ)) * NormedSpace.exp ((r : ℝ) * ∫ x, |f x| ∂μ)) := by
    refine hsum.congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  exact hsum'.summable

private lemma map_prod_counting_jump_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E} (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    (t : ℝ≥0) :
    P.map (fun ω ↦ (N t ω, fun k ↦ Y k ω)) =
      (poissonMeasure (r * t)).prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hY_law k).aemeasurable
  have hY_seq_aemeas : AEMeasurable (fun ω k ↦ Y k ω) P := aemeasurable_pi_iff.mpr hY_meas
  have hY_law_pi := hY_ind.hasLaw_infinitePi hY_law hY_seq_aemeas
  rw [(hNY t).map_prod_eq_prod_map_map (hN.measurable_eval t).aemeasurable hY_seq_aemeas,
    (hN.hasLaw_eval t).map_eq, hY_law_pi.map_eq]

/-- Integrability of the random product $\prod_{k < N_t} f(Y_k)$ when $N_t \sim \mathrm{Po}(rt)$
is independent of the i.i.d. jump sequence $(Y_k)$ with common law $\mu$ and
$f \in L^1(\mu)$. -/
theorem integrable_prod_range {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E} {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∏ k ∈ Finset.range (N t ω), f (Y k ω)) P := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hY_law 0).isProbabilityMeasure_iff.mp inferInstance
  let ρ : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let F : ℕ × (ℕ → E) → ℝ := fun p ↦ ∏ k ∈ Finset.range p.1, f (p.2 k)
  have hF_meas : Measurable F := measurable_prod_range_fn hf
  have hpair_aemeas : AEMeasurable (fun ω ↦ (N t ω, fun k ↦ Y k ω)) P :=
    (hN.measurable_eval t).aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun k ↦ (hY_law k).aemeasurable)
  rw [show (fun ω ↦ ∏ k ∈ Finset.range (N t ω), f (Y k ω)) =
    F ∘ (fun ω ↦ (N t ω, fun k ↦ Y k ω)) from rfl]
  refine (integrable_map_measure hF_meas.aestronglyMeasurable hpair_aemeas).mp ?_
  rw [map_prod_counting_jump_eq hN hY_ind hY_law hNY t,
    integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun n ↦ ?_, ?_⟩
  · simpa only [F] using integrable_prod_range_pi μ hf hf_int n
  · have heq : (fun n : ℕ ↦ ∫ y : ℕ → E, ‖F (n, y)‖ ∂ρ) =
        fun n : ℕ ↦ (∫ x, |f x| ∂μ) ^ n := by
      ext n
      have habs : (fun y : ℕ → E ↦ ‖F (n, y)‖) = fun y ↦ ∏ k ∈ Finset.range n, |f (y k)| := by
        ext y; simp only [F, Real.norm_eq_abs, Finset.abs_prod]
      rw [habs]
      exact integral_prod_range_pi μ (continuous_abs.measurable.comp hf) hf_int.abs n
    rw [heq]
    exact integrable_poissonMeasure_mul_pow μ f (r * t)

/-- Exact exponential expectation formula for compound Poisson jump products:
$$\mathbb{E}\Bigl[\prod_{k < N_t} f(Y_k)\Bigr] = \exp\bigl(r t (\mathbb{E}[f(Y_0)] - 1)\bigr).$$ -/
theorem integral_prod_range_eq_exp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E} {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (t : ℝ≥0) :
    (∫ ω, ∏ k ∈ Finset.range (N t ω), f (Y k ω) ∂P) =
      Real.exp ((r : ℝ) * (t : ℝ) * ((∫ x, f x ∂μ) - 1)) := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hY_law 0).isProbabilityMeasure_iff.mp inferInstance
  let ρ : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let F : ℕ × (ℕ → E) → ℝ := fun p ↦ ∏ k ∈ Finset.range p.1, f (p.2 k)
  have hF_meas : Measurable F := measurable_prod_range_fn hf
  have hpair_aemeas : AEMeasurable (fun ω ↦ (N t ω, fun k ↦ Y k ω)) P :=
    (hN.measurable_eval t).aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun k ↦ (hY_law k).aemeasurable)
  have hint_P : Integrable (F ∘ fun ω ↦ (N t ω, fun k ↦ Y k ω)) P :=
    integrable_prod_range hN hY_ind hY_law hNY hf hf_int t
  have hint_prod : Integrable F ((poissonMeasure (r * t)).prod ρ) := by
    rw [← map_prod_counting_jump_eq hN hY_ind hY_law hNY t]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hpair_aemeas).mpr hint_P
  change (∫ ω, F (N t ω, fun k ↦ Y k ω) ∂P) = _
  rw [← integral_map hpair_aemeas hF_meas.aestronglyMeasurable,
    map_prod_counting_jump_eq hN hY_ind hY_law hNY t, integral_prod _ hint_prod]
  have hinner : (fun n : ℕ ↦ ∫ y : ℕ → E, F (n, y) ∂ρ) = fun n ↦ (∫ x, f x ∂μ) ^ n := by
    ext n; exact integral_prod_range_pi μ hf hf_int n
  rw [hinner, integral_poissonMeasure (r * t)]
  simp only [smul_eq_mul]
  have hpow_eq : (∑' n : ℕ, Real.exp (-(r * t : ℝ≥0)) * ((r * t : ℝ≥0) : ℝ) ^ n / (n ! : ℝ) *
      (∫ x, f x ∂μ) ^ n) = Real.exp (((∫ x, f x ∂μ) - 1) * ((r * t : ℝ≥0) : ℝ)) :=
    (hasSum_pow_poissonMeasure (r * t) (∫ x, f x ∂μ)).tsum_eq
  simp only [NNReal.coe_mul] at hpow_eq ⊢
  rw [hpow_eq]
  congr 1
  ring

/-- Nonnegative exponential expectation bound when `f x ≤ g x` pointwise for `0 ≤ f`:
`∫ ω, ∏_{k < N_t} f(Y_k ω) ∂P ≤ exp (r * t * (∫ g ∂μ - 1))`. -/
theorem integral_prod_range_le_exp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E} {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    {f g : E → ℝ} (hf : Measurable f) (hg_int : Integrable g μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ g x) (t : ℝ≥0) :
    (∫ ω, ∏ k ∈ Finset.range (N t ω), f (Y k ω) ∂P) ≤
      Real.exp ((r : ℝ) * (t : ℝ) * ((∫ x, g x ∂μ) - 1)) := by
  have hf_int : Integrable f μ :=
    hg_int.mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le x)
  rw [integral_prod_range_eq_exp hN hY_ind hY_law hNY hf hf_int t]
  refine Real.exp_le_exp.mpr ?_
  have hint_le := integral_mono hf_int hg_int hf_le
  gcongr

end UnivariateProductMoments

section SmallIntervalBound

private lemma fin_sum_sub_eq_last_of_monotone {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hg0 : g 0 = 0) (hg : Monotone g) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) := by
  induction m with
  | zero => simp [hg0]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    have hg' : Monotone (fun j : Fin (m + 1) ↦ g j.castSucc) :=
      fun _ _ h ↦ hg (Fin.castSucc_le_castSucc_iff.mpr h)
    have h0' : (fun j : Fin (m + 1) ↦ g j.castSucc) 0 = 0 := hg0
    have hsub : g (Fin.last m).castSucc ≤ g (Fin.last (m + 1)) := hg (Fin.le_last _)
    rw [ih h0' hg']
    change g (Fin.last m).castSucc + (g (Fin.last (m + 1)) - g (Fin.last m).castSucc) = _
    omega

private lemma fin_sum_coe_sub_eq_last {m : ℕ} {a : Fin (m + 1) → ℝ≥0} (ha0 : a 0 = 0) :
    ∑ i : Fin m, ((a i.succ : ℝ) - (a i.castSucc : ℝ)) = (a (Fin.last m) : ℝ) := by
  induction m with
  | zero => simp [ha0]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (a := fun j : Fin (m + 1) ↦ a j.castSucc) ha0]
    change (a (Fin.last m).castSucc : ℝ) +
      ((a (Fin.last (m + 1)) : ℝ) - (a (Fin.last m).castSucc : ℝ)) = _
    ring

/-- **Three-interval increment independence** for a Poisson counting process: for `u ≤ v ≤ T`,
`(N u, N v - N u, N T - N v)` are mutually independent. -/
theorem IsPoissonCountingProcess.iIndepFun_three_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    {u v T : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    iIndepFun (![(fun ω ↦ N u ω), (fun ω ↦ N v ω - N u ω), (fun ω ↦ N T ω - N v ω)]) P := by
  let a : Fin 4 → ℝ≥0 := ![0, u, v, T]
  have huT : u ≤ T := huv.trans hvT
  have ha : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hind := hN.iIndepFun_increments ha
  have hrew : (![(fun ω ↦ N u ω), (fun ω ↦ N v ω - N u ω), (fun ω ↦ N T ω - N v ω)] :
      Fin 3 → Ω → ℕ) = fun k ω ↦ N (a k.succ) ω - N (a k.castSucc) ω := by
    ext k ω
    fin_cases k <;> simp [a, hN.zero_apply]
  rwa [hrew]

/-- **Five-interval increment independence** for a Poisson counting process: for
`0 ≤ u₁ ≤ v₁ ≤ u₂ ≤ v₂ ≤ T`, the five increments
`N u₁, N v₁ - N u₁, N u₂ - N v₁, N v₂ - N u₂, N T - N v₂` are mutually independent. -/
theorem IsPoissonCountingProcess.iIndepFun_five_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    {u₁ v₁ u₂ v₂ T : ℝ≥0} (hu₁v₁ : u₁ ≤ v₁) (hv₁u₂ : v₁ ≤ u₂) (hu₂v₂ : u₂ ≤ v₂)
    (hv₂T : v₂ ≤ T) :
    iIndepFun (![(fun ω ↦ N u₁ ω), (fun ω ↦ N v₁ ω - N u₁ ω),
      (fun ω ↦ N u₂ ω - N v₁ ω), (fun ω ↦ N v₂ ω - N u₂ ω), (fun ω ↦ N T ω - N v₂ ω)]) P := by
  let a : Fin 6 → ℝ≥0 := ![0, u₁, v₁, u₂, v₂, T]
  have ha : Monotone a := by
    have hu₁u₂ : u₁ ≤ u₂ := hu₁v₁.trans hv₁u₂
    have hu₁v₂ : u₁ ≤ v₂ := hu₁u₂.trans hu₂v₂
    have hu₁T : u₁ ≤ T := hu₁v₂.trans hv₂T
    have hv₁v₂ : v₁ ≤ v₂ := hv₁u₂.trans hu₂v₂
    have hv₁T : v₁ ≤ T := hv₁v₂.trans hv₂T
    have hu₂T : u₂ ≤ T := hu₂v₂.trans hv₂T
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hind := hN.iIndepFun_increments ha
  have hrew : (![(fun ω ↦ N u₁ ω), (fun ω ↦ N v₁ ω - N u₁ ω),
      (fun ω ↦ N u₂ ω - N v₁ ω), (fun ω ↦ N v₂ ω - N u₂ ω), (fun ω ↦ N T ω - N v₂ ω)] :
      Fin 5 → Ω → ℕ) = fun k ω ↦ N (a k.succ) ω - N (a k.castSucc) ω := by
    ext k ω
    fin_cases k <;> simp [a, hN.zero_apply]
  rwa [hrew]

/-- Integrability of $\mathbf{1}_{\{1 \le N_v - N_u\}} \prod_{k < N_T} f(Y_k)$ for
$u, v, T \in \mathbb{R}_{\ge 0}$ and $f \in L^1(\mu)$ with $0 \le f$. -/
theorem integrable_indicator_one_le_sub_mul_prod_range {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (u v T : ℝ≥0) :
    Integrable (fun ω ↦ (if 1 ≤ N v ω - N u ω then (1 : ℝ) else 0) *
      ∏ k ∈ Finset.range (N T ω), f (Y k ω)) P := by
  have hint := integrable_prod_range hN hY_ind hY_law hNY hf hf_int T
  have hm_set : MeasurableSet {ω | 1 ≤ N v ω - N u ω} := by
    rw [show {ω | 1 ≤ N v ω - N u ω} = (fun ω ↦ N v ω - N u ω) ⁻¹' {n : ℕ | 1 ≤ n} from rfl]
    exact ((hN.measurable_eval v).sub (hN.measurable_eval u)) MeasurableSet.of_discrete
  have hm_ind : Measurable (fun ω ↦ if 1 ≤ N v ω - N u ω then (1 : ℝ) else 0) :=
    Measurable.ite hm_set measurable_const measurable_const
  refine hint.mono' (hm_ind.aestronglyMeasurable.mul hint.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range (N T ω), f (Y k ω) :=
    Finset.prod_nonneg fun k _ ↦ hf_nn (Y k ω)
  rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) hprod_nn)]
  by_cases h1 : 1 ≤ N v ω - N u ω
  · simp [h1]
  · simp [h1, hprod_nn]

private lemma integral_pow_counting_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonCountingProcess N r P) {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    (∫ ω, c ^ (N t ω - N s ω) ∂P) =
      Real.exp ((r : ℝ) * ((t : ℝ) - (s : ℝ)) * (c - 1)) := by
  have hm : Measurable (fun ω ↦ N t ω - N s ω) :=
    (hN.measurable_eval t).sub (hN.measurable_eval s)
  change (∫ ω, (fun n : ℕ ↦ c ^ n) (N t ω - N s ω) ∂P) = _
  rw [← integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    (hN.hasLaw_sub hst).map_eq, integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [show (∑' n : ℕ, Real.exp (-((r * (t - s) : ℝ≥0) : ℝ)) *
      ((r * (t - s) : ℝ≥0) : ℝ) ^ n / (n ! : ℝ) * c ^ n) =
      Real.exp ((c - 1) * ((r * (t - s) : ℝ≥0) : ℝ)) from
    (hasSum_pow_poissonMeasure (r * (t - s)) c).tsum_eq]
  simp only [NNReal.coe_mul, NNReal.coe_sub hst]
  congr 1; ring

private lemma integral_indicator_one_le_pow_counting_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonCountingProcess N r P) {s t : ℝ≥0} (hst : s ≤ t) {c : ℝ} (hc_nn : 0 ≤ c) :
    (∫ ω, (if 1 ≤ N t ω - N s ω then (1 : ℝ) else 0) * c ^ (N t ω - N s ω) ∂P) ≤
      (r : ℝ) * ((t : ℝ) - (s : ℝ)) * c *
        Real.exp ((r : ℝ) * ((t : ℝ) - (s : ℝ)) * (c - 1)) := by
  have hm : Measurable (fun ω ↦ N t ω - N s ω) :=
    (hN.measurable_eval t).sub (hN.measurable_eval s)
  change (∫ ω, (fun n : ℕ ↦ (if 1 ≤ n then (1 : ℝ) else 0) * c ^ n) (N t ω - N s ω) ∂P) ≤ _
  rw [← integral_map (f := fun n : ℕ ↦ (if 1 ≤ n then (1 : ℝ) else 0) * c ^ n) hm.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    (hN.hasLaw_sub hst).map_eq, integral_poissonMeasure]
  simp only [smul_eq_mul]
  let a : ℝ≥0 := r * (t - s)
  have ha_coe : (a : ℝ) = (r : ℝ) * ((t : ℝ) - (s : ℝ)) := by
    simp only [a, NNReal.coe_mul, NNReal.coe_sub hst]
  let term : ℕ → ℝ := fun n ↦
    Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / (n ! : ℝ) * ((if 1 ≤ n then (1 : ℝ) else 0) * c ^ n)
  have hsum_full : Summable term := by
    refine (hasSum_pow_poissonMeasure a c).summable.of_nonneg_of_le (fun n ↦ by
      dsimp only [term]; positivity) (fun n ↦ ?_)
    dsimp only [term]
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn, one_mul]
    · rw [ite_eq_right hn, zero_mul, mul_zero]; positivity
  have hts_shift : ∑' n : ℕ, term n = ∑' k : ℕ, term (k + 1) := by
    have hs1 := (hasSum_nat_add_iff' 1).mpr hsum_full.hasSum
    have h0 : Finset.sum (Finset.range 1) term = 0 := by simp [term]
    rw [h0, sub_zero] at hs1
    exact hs1.tsum_eq.symm
  have hbound : Summable (fun k : ℕ ↦
      (a : ℝ) * c * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) * c ^ k)) :=
    ((hasSum_pow_poissonMeasure a c).mul_left ((a : ℝ) * c)).summable
  have hle_term (k : ℕ) : term (k + 1) ≤
      (a : ℝ) * c * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) * c ^ k) := by
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hrewrite : term (k + 1) =
        (a : ℝ) * c * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) * c ^ k) / (k + 1 : ℝ) := by
      dsimp only [term]
      have hk_if : 1 ≤ k + 1 := Nat.succ_pos k
      rw [ite_eq_left hk_if, one_mul, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hrewrite]
    exact div_le_self (by positivity) hk1
  calc ∑' n : ℕ, term n
      = ∑' k : ℕ, term (k + 1) := hts_shift
    _ ≤ ∑' k : ℕ, (a : ℝ) * c * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) * c ^ k) :=
        Summable.tsum_le_tsum hle_term ((hasSum_nat_add_iff' 1).mpr hsum_full.hasSum).summable
          hbound
    _ = (a : ℝ) * c * Real.exp ((c - 1) * (a : ℝ)) :=
        ((hasSum_pow_poissonMeasure a c).mul_left ((a : ℝ) * c)).tsum_eq
    _ = (r : ℝ) * ((t : ℝ) - (s : ℝ)) * c *
        Real.exp ((r : ℝ) * ((t : ℝ) - (s : ℝ)) * (c - 1)) := by
        rw [ha_coe]
        congr 2
        ring

/-- **Multi-interval compound Poisson product bound**: along any monotone partition
$0 = a_0 \le a_1 \le \dots \le a_m = T$ and subset $S$ of subintervals, for measurable
$\mu$-integrable $f : E \to \mathbb{R}$ with $1 \le f$,
$$\mathbb{E}\Bigl[\Bigl(\prod_{i \in S} \mathbf{1}_{\{1 \le N_{a_{i+1}} - N_{a_i}\}}\Bigr)
  \prod_{k < N_T} f(Y_k)\Bigr]
  \le \Bigl(\prod_{i \in S} r (a_{i+1} - a_i) \int f\,d\mu\Bigr)
    \exp\Bigl(r T \Bigl(\int f\,d\mu - 1\Bigr)\Bigr).$$ -/
theorem integral_prod_indicator_increments_mul_prod_range_le {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P)
    (hNY_all : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (hf_ge1 : ∀ x, 1 ≤ f x)
    {m : ℕ} {a : Fin (m + 1) → ℝ≥0} (ha0 : a 0 = 0) (ha_mono : Monotone a)
    (S : Finset (Fin m)) :
    (∫ ω, (∏ i ∈ S, if 1 ≤ N (a i.succ) ω - N (a i.castSucc) ω then (1 : ℝ) else 0) *
        ∏ k ∈ Finset.range (N (a (Fin.last m)) ω), f (Y k ω) ∂P) ≤
      (∏ i ∈ S, (r : ℝ) * ((a i.succ : ℝ) - (a i.castSucc : ℝ)) * (∫ x, f x ∂μ)) *
        Real.exp ((r : ℝ) * (a (Fin.last m) : ℝ) * ((∫ x, f x ∂μ) - 1)) := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hY_law 0).isProbabilityMeasure_iff.mp inferInstance
  let ρ : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let c : ℝ := ∫ x, f x ∂μ
  let T : ℝ≥0 := a (Fin.last m)
  have hc_ge1 : 1 ≤ c := by
    have := integral_mono (integrable_const (1 : ℝ)) hf_int hf_ge1
    simpa only [integral_const, probReal_univ, one_smul] using this
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  let X : Ω → Fin m → ℕ := fun ω i ↦ N (a i.succ) ω - N (a i.castSucc) ω
  have hX_coord_m : ∀ i : Fin m, Measurable (fun ω ↦ X ω i) := fun i ↦
    (hN.measurable_eval (a i.succ)).sub (hN.measurable_eval (a i.castSucc))
  have hX_m : Measurable X := measurable_pi_iff.mpr hX_coord_m
  have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hY_law k).aemeasurable
  have hY_seq_aemeas : AEMeasurable (fun ω k ↦ Y k ω) P := aemeasurable_pi_iff.mpr hY_meas
  have hX_indep_Y : IndepFun X (fun ω k ↦ Y k ω) P := by
    have hproj : Measurable (fun g : ℝ≥0 → ℕ ↦ fun i : Fin m ↦ g (a i.succ) - g (a i.castSucc)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (a i.succ)).sub
        (measurable_pi_apply (a i.castSucc))
    exact hNY_all.comp hproj measurable_id
  have hY_map : P.map (fun ω k ↦ Y k ω) = ρ :=
    (hY_ind.hasLaw_infinitePi hY_law hY_seq_aemeas).map_eq
  have h_prod_law : P.map (fun ω ↦ (X ω, fun k ↦ Y k ω)) = (P.map X).prod ρ := by
    rw [hX_indep_Y.map_prod_eq_prod_map_map hX_m.aemeasurable hY_seq_aemeas, hY_map]
  have hNT_eq : ∀ ω, N T ω = ∑ i : Fin m, X ω i := fun ω ↦ by
    have hg0 : N (a 0) ω = 0 := by rw [ha0, hN.zero_apply]
    have hg_mono : Monotone (fun j : Fin (m + 1) ↦ N (a j) ω) :=
      (hN.monotone_path ω).comp ha_mono
    exact (fin_sum_sub_eq_last_of_monotone hg0 hg_mono).symm
  let indFn : (Fin m → ℕ) → ℝ := fun v ↦ ∏ i ∈ S, if 1 ≤ v i then (1 : ℝ) else 0
  have hindFn_m : Measurable indFn :=
    Finset.measurable_prod S fun i _ ↦
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const
        measurable_const
  let G : (Fin m → ℕ) × (ℕ → E) → ℝ := fun p ↦
    indFn p.1 * ∏ k ∈ Finset.range (∑ i : Fin m, p.1 i), f (p.2 k)
  have hsum_m : Measurable (fun v : Fin m → ℕ ↦ ∑ i : Fin m, v i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hG_meas : Measurable G :=
    (hindFn_m.comp measurable_fst).mul
      ((measurable_prod_range_fn hf).comp ((hsum_m.comp measurable_fst).prodMk measurable_snd))
  have hpair_aemeas : AEMeasurable (fun ω ↦ (X ω, fun k ↦ Y k ω)) P :=
    hX_m.aemeasurable.prodMk hY_seq_aemeas
  have hpow_m : Measurable (fun v : Fin m → ℕ ↦ c ^ (∑ i : Fin m, v i)) :=
    measurable_const.pow hsum_m
  have hind_prod_m : Measurable (fun v : Fin m → ℕ ↦ indFn v * c ^ (∑ i : Fin m, v i)) :=
    hindFn_m.mul hpow_m
  have hint_prod : Integrable G ((P.map X).prod ρ) := by
    refine (integrable_prod_iff hG_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun v ↦ ?_, ?_⟩
    · have := (integrable_prod_range_pi μ hf hf_int (∑ i : Fin m, v i)).const_mul (indFn v)
      simpa only [G] using this
    · have hinner_norm : (fun v : Fin m → ℕ ↦ ∫ y : ℕ → E, ‖G (v, y)‖ ∂ρ) =
          fun v ↦ indFn v * c ^ (∑ i : Fin m, v i) := by
        ext v
        have hnn : ∀ y, 0 ≤ G (v, y) := fun y ↦ mul_nonneg
          (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num)
          (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hf_ge1 (y k)))
        simp_rw [Real.norm_of_nonneg (hnn _)]
        change (∫ y : ℕ → E, indFn v * ∏ k ∈ Finset.range (∑ i : Fin m, v i), f (y k) ∂ρ) = _
        rw [integral_const_mul, integral_prod_range_pi μ hf hf_int (∑ i : Fin m, v i)]
      rw [hinner_norm]
      have h_le : Integrable (fun v : Fin m → ℕ ↦ c ^ (∑ i : Fin m, v i)) (P.map X) := by
        have hsum_law : (P.map X).map (fun v : Fin m → ℕ ↦ ∑ i : Fin m, v i) =
            poissonMeasure (r * T) := by
          rw [Measure.map_map hsum_m hX_m]
          have heq : (fun v : Fin m → ℕ ↦ ∑ i : Fin m, v i) ∘ X = N T := by
            ext ω; exact (hNT_eq ω).symm
          rw [heq, (hN.hasLaw_eval T).map_eq]
        have hint_T := integrable_poissonMeasure_mul_pow μ f (r * T)
        have hceq : c = ∫ x, |f x| ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          exact (abs_of_nonneg (zero_le_one.trans (hf_ge1 x))).symm
        rw [← hceq, ← hsum_law] at hint_T
        exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
          hsum_m.aemeasurable).mp hint_T
      refine h_le.mono' hind_prod_m.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      have hind_nn : 0 ≤ indFn v := Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num
      have hind_le1 : indFn v ≤ 1 := by
        dsimp only [indFn]
        exact Finset.prod_le_one₀ (fun i _ ↦ by split_ifs <;> norm_num)
          (fun i _ ↦ by split_ifs <;> norm_num)
      rw [Real.norm_of_nonneg (mul_nonneg hind_nn (pow_nonneg hc_pos.le _))]
      exact mul_le_of_le_one_left (pow_nonneg hc_pos.le _) hind_le1
  have h_lhs_eq : (∫ ω, (∏ i ∈ S, if 1 ≤ N (a i.succ) ω - N (a i.castSucc) ω then (1 : ℝ) else 0) *
        ∏ k ∈ Finset.range (N T ω), f (Y k ω) ∂P) =
      ∫ v : Fin m → ℕ, indFn v * c ^ (∑ i : Fin m, v i) ∂P.map X := by
    have hfun_eq : (fun ω ↦
        (∏ i ∈ S, if 1 ≤ N (a i.succ) ω - N (a i.castSucc) ω then (1 : ℝ) else 0) *
          ∏ k ∈ Finset.range (N T ω), f (Y k ω)) = fun ω ↦ G (X ω, fun k ↦ Y k ω) := by
      ext ω; simp only [G, indFn, X, hNT_eq ω]
    rw [hfun_eq, ← integral_map hpair_aemeas hG_meas.aestronglyMeasurable, h_prod_law,
      integral_prod _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change (∫ y : ℕ → E, indFn v * ∏ k ∈ Finset.range (∑ i : Fin m, v i), f (y k) ∂ρ) = _
    rw [integral_const_mul, integral_prod_range_pi μ hf hf_int (∑ i : Fin m, v i)]
  rw [h_lhs_eq, integral_map hX_m.aemeasurable hind_prod_m.aestronglyMeasurable]
  let g_fac : Fin m → ℕ → ℝ := fun i n ↦
    (if i ∈ S then (if 1 ≤ n then (1 : ℝ) else 0) else 1) * c ^ n
  have hprod_eq : (fun ω ↦ indFn (X ω) * c ^ (∑ i : Fin m, X ω i)) =
      fun ω ↦ ∏ i : Fin m, g_fac i (X ω i) := by
    ext ω
    have h_ind : indFn (X ω) =
        ∏ i : Fin m, if i ∈ S then (if 1 ≤ X ω i then (1 : ℝ) else 0) else 1 := by
      dsimp only [indFn]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have h_pow : c ^ (∑ i : Fin m, X ω i) = ∏ i : Fin m, c ^ (X ω i) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [h_ind, h_pow, ← Finset.prod_mul_distrib]
  change (∫ ω, indFn (X ω) * c ^ (∑ i : Fin m, X ω i) ∂P) ≤ _
  rw [hprod_eq, (hN.iIndepFun_increments ha_mono).integral_fun_prod_comp
    (fun i ↦ (hX_coord_m i).aemeasurable) fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
  let termBound (i : Fin m) : ℝ :=
    (if i ∈ S then (r : ℝ) * ((a i.succ : ℝ) - (a i.castSucc : ℝ)) * c else 1) *
      Real.exp ((r : ℝ) * ((a i.succ : ℝ) - (a i.castSucc : ℝ)) * (c - 1))
  have hfac_nn (i : Fin m) : 0 ≤ ∫ ω, g_fac i (X ω i) ∂P :=
    integral_nonneg fun ω ↦ by
      dsimp only [g_fac]
      exact mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg hc_pos.le _)
  have hfac_le (i : Fin m) : (∫ ω, g_fac i (X ω i) ∂P) ≤ termBound i := by
    have hai : a i.castSucc ≤ a i.succ := ha_mono (Fin.castSucc_le_succ i)
    by_cases hi : i ∈ S
    · simp only [g_fac, termBound, ite_eq_left hi]
      exact integral_indicator_one_le_pow_counting_sub_le hN hai hc_pos.le
    · simp only [g_fac, termBound, ite_eq_right hi, one_mul]
      exact (integral_pow_counting_sub hN hai c).le
  calc ∏ i : Fin m, ∫ ω, g_fac i (X ω i) ∂P
      ≤ ∏ i : Fin m, termBound i := Finset.prod_le_prod₀ (fun i _ ↦ hfac_nn i) fun i _ ↦ hfac_le i
    _ = (∏ i ∈ S, (r : ℝ) * ((a i.succ : ℝ) - (a i.castSucc : ℝ)) * c) *
          Real.exp ((r : ℝ) * (T : ℝ) * (c - 1)) := by
        simp only [termBound, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
        congr 1
        rw [← Real.exp_sum]
        congr 1
        calc ∑ i : Fin m, (r : ℝ) * ((a i.succ : ℝ) - (a i.castSucc : ℝ)) * (c - 1)
            = (r : ℝ) * (∑ i : Fin m, ((a i.succ : ℝ) - (a i.castSucc : ℝ))) * (c - 1) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = (r : ℝ) * (T : ℝ) * (c - 1) := by rw [fin_sum_coe_sub_eq_last ha0]

/-- **Small-interval compound Poisson product bound**: for `0 ≤ u ≤ v ≤ T` and measurable
`μ`-integrable `f : E → ℝ` with `1 ≤ f x`,
$$\mathbb{E}\Bigl[\mathbf{1}_{\{1 \le N_v - N_u\}} \prod_{k < N_T} f(Y_k)\Bigr]
  \le r (v - u)\,\Bigl(\int f\,d\mu\Bigr)\,\exp\Bigl(r T \Bigl(\int f\,d\mu - 1\Bigr)\Bigr).$$ -/
theorem integral_indicator_one_le_sub_mul_prod_range_le {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P)
    (hNY_all : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (hf_ge1 : ∀ x, 1 ≤ f x)
    {u v T : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    (∫ ω, (if 1 ≤ N v ω - N u ω then (1 : ℝ) else 0) *
        ∏ k ∈ Finset.range (N T ω), f (Y k ω) ∂P) ≤
      (r : ℝ) * ((v : ℝ) - (u : ℝ)) * (∫ x, f x ∂μ) *
        Real.exp ((r : ℝ) * (T : ℝ) * ((∫ x, f x ∂μ) - 1)) := by
  let a : Fin 4 → ℝ≥0 := ![0, u, v, T]
  have huT : u ≤ T := huv.trans hvT
  have ha : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hle := integral_prod_indicator_increments_mul_prod_range_le hN hY_ind hY_law hNY_all hf
    hf_int hf_ge1 (a := a) rfl ha ({1} : Finset (Fin 3))
  simp only [Finset.prod_singleton] at hle
  have ha1 : a (Fin.succ 1) = v := rfl
  have ha2 : a (Fin.castSucc 1) = u := rfl
  have ha3 : a (Fin.last 3) = T := rfl
  rwa [ha1, ha2, ha3] at hle

/-- **Disjoint two-interval compound Poisson product bound**: for `0 ≤ u₁ ≤ v₁ ≤ u₂ ≤ v₂ ≤ T`
and measurable `μ`-integrable `f : E → ℝ` with `1 ≤ f x`,
$$\mathbb{E}\Bigl[\mathbf{1}_{\{1 \le N_{v_1} - N_{u_1}\}} \mathbf{1}_{\{1 \le N_{v_2} - N_{u_2}\}}
  \prod_{k < N_T} f(Y_k)\Bigr]
  \le r^2 (v_1 - u_1)(v_2 - u_2)\Bigl(\int f\,d\mu\Bigr)^2
    \exp\Bigl(r T \Bigl(\int f\,d\mu - 1\Bigr)\Bigr).$$ -/
theorem integral_indicator_two_intervals_mul_prod_range_le {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P)
    (hNY_all : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable f μ) (hf_ge1 : ∀ x, 1 ≤ f x)
    {u₁ v₁ u₂ v₂ T : ℝ≥0} (hu₁v₁ : u₁ ≤ v₁) (hv₁u₂ : v₁ ≤ u₂) (hu₂v₂ : u₂ ≤ v₂)
    (hv₂T : v₂ ≤ T) :
    (∫ ω, (if 1 ≤ N v₁ ω - N u₁ ω then (1 : ℝ) else 0) *
          (if 1 ≤ N v₂ ω - N u₂ ω then (1 : ℝ) else 0) *
        ∏ k ∈ Finset.range (N T ω), f (Y k ω) ∂P) ≤
      ((r : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f x ∂μ)) *
        ((r : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f x ∂μ)) *
        Real.exp ((r : ℝ) * (T : ℝ) * ((∫ x, f x ∂μ) - 1)) := by
  let a : Fin 6 → ℝ≥0 := ![0, u₁, v₁, u₂, v₂, T]
  have ha : Monotone a := by
    have hu₁u₂ : u₁ ≤ u₂ := hu₁v₁.trans hv₁u₂
    have hu₁v₂ : u₁ ≤ v₂ := hu₁u₂.trans hu₂v₂
    have hu₁T : u₁ ≤ T := hu₁v₂.trans hv₂T
    have hv₁v₂ : v₁ ≤ v₂ := hv₁u₂.trans hu₂v₂
    have hv₁T : v₁ ≤ T := hv₁v₂.trans hv₂T
    have hu₂T : u₂ ≤ T := hu₂v₂.trans hv₂T
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hle := integral_prod_indicator_increments_mul_prod_range_le hN hY_ind hY_law hNY_all hf
    hf_int hf_ge1 (a := a) rfl ha ({1, 3} : Finset (Fin 5))
  have h13 : (1 : Fin 5) ≠ 3 := by decide
  simp_rw [Finset.prod_pair h13] at hle
  have ha1 : a (Fin.succ 1) = v₁ := rfl
  have ha2 : a (Fin.castSucc 1) = u₁ := rfl
  have ha3 : a (Fin.succ 3) = v₂ := rfl
  have ha4 : a (Fin.castSucc 3) = u₂ := rfl
  have ha5 : a (Fin.last 5) = T := rfl
  rw [ha1, ha2, ha3, ha4, ha5] at hle
  simpa only [mul_assoc] using hle

end SmallIntervalBound

section FamilyProductMoments

private lemma pi_prod_map_swap {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSpace (β j)]
    (μ₁ : ∀ j, Measure (α j)) (μ₂ : ∀ j, Measure (β j))
    [∀ j, IsProbabilityMeasure (μ₁ j)] [∀ j, IsProbabilityMeasure (μ₂ j)] :
    ((Measure.pi μ₁).prod (Measure.pi μ₂)).map
        (fun p : (∀ j, α j) × (∀ j, β j) ↦ fun j : ι ↦ (p.1 j, p.2 j)) =
      Measure.pi (fun j ↦ (μ₁ j).prod (μ₂ j)) := by
  classical
  let Φ : (∀ j, α j) × (∀ j, β j) → (∀ j, α j × β j) := fun p j ↦ (p.1 j, p.2 j)
  have hΦ_m : Measurable Φ := measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre_m : MeasurableSet (Φ ⁻¹' Set.univ.pi s) := hΦ_m (MeasurableSet.univ_pi hs)
  rw [Measure.map_apply hΦ_m (MeasurableSet.univ_pi hs), Measure.prod_apply hpre_m]
  have hslice (x : ∀ j, α j) :
      Measure.pi μ₂ (Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi s)) =
        ∏ j : ι, μ₂ j (Prod.mk (x j) ⁻¹' s j) := by
    have hset : Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun j ↦ Prod.mk (x j) ⁻¹' s j) := by
      ext y; simp [Φ]
    rw [hset, Measure.pi_pi]
  simp_rw [hslice]
  let g : (j : ι) → (∀ k, α k) → ℝ≥0∞ := fun j x ↦ μ₂ j (Prod.mk (x j) ⁻¹' s j)
  have hg_coord (j : ι) : Measurable (fun a : α j ↦ μ₂ j (Prod.mk a ⁻¹' s j)) :=
    measurable_measure_prodMk_left (hs j)
  have hg_m : ∀ j, Measurable (g j) := fun j ↦ (hg_coord j).comp (measurable_pi_apply j)
  have hind : iIndepFun g (Measure.pi μ₁) :=
    iIndepFun_pi (fun j ↦ (hg_coord j).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ g hind hg_m]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (∫⁻ x : ∀ k, α k, (fun a ↦ μ₂ j (Prod.mk a ⁻¹' s j)) (x j) ∂Measure.pi μ₁) = _
  rw [← lintegral_map (hg_coord j) (measurable_pi_apply j),
    (measurePreserving_eval μ₁ j).map_eq, ← Measure.prod_apply (hs j)]

/-- In an independent compound Poisson family `(N, Y)`, the full coordinate pairs
`j ↦ (N j · ω, Y j · ω)` are mutually independent across `j : ι`. -/
theorem IsIndepCompoundPoissonFamily.iIndepFun_pair {ι Ω E : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E}
    {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) :
    iIndepFun (fun (j : ι) ω ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦
    (h.hasLaw_jump j 0).isProbabilityMeasure_iff.mp inferInstance
  let P_N : ι → Measure (ℝ≥0 → ℕ) := fun j ↦ P.map (fun ω t ↦ N j t ω)
  let P_Y : ι → Measure (ℕ → E) := fun j ↦ Measure.infinitePi (fun _ : ℕ ↦ μ j)
  have hN_j_m (j : ι) : Measurable (fun ω t ↦ N j t ω) :=
    measurable_pi_iff.mpr fun t ↦ (h.countingProcess j).measurable_eval t
  have _ (j : ι) : IsProbabilityMeasure (P_N j) :=
    (Measure.isProbabilityMeasure_map_iff (hN_j_m j).aemeasurable).mpr inferInstance
  have hY_j_am (j : ι) : AEMeasurable (fun ω k ↦ Y j k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (h.hasLaw_jump j k).aemeasurable
  have hN_all_m : Measurable (fun ω j t ↦ N j t ω) := measurable_pi_iff.mpr hN_j_m
  have hY_all_am : AEMeasurable (fun ω j k ↦ Y j k ω) P := aemeasurable_pi_iff.mpr hY_j_am
  have hN_law : P.map (fun ω j t ↦ N j t ω) = Measure.pi P_N :=
    h.iIndepFun_counting.map_fun_eq_pi_map fun j ↦ (hN_j_m j).aemeasurable
  have hY_law : P.map (fun ω j k ↦ Y j k ω) = Measure.pi P_Y := by
    let Ypair : Ω → (ι × ℕ → E) := fun ω p ↦ Y p.1 p.2 ω
    have hYpair_am : AEMeasurable Ypair P :=
      aemeasurable_pi_iff.mpr fun p ↦ (h.hasLaw_jump p.1 p.2).aemeasurable
    have hYpair_law := h.iIndepFun_jump.hasLaw_infinitePi (fun p : ι × ℕ ↦ h.hasLaw_jump p.1 p.2)
      hYpair_am
    have hrew : (fun ω j k ↦ Y j k ω) = ⇑(MeasurableEquiv.curry ι ℕ E) ∘ Ypair := by
      ext ω j k; rfl
    rw [hrew, ← AEMeasurable.map_map_of_aemeasurable
        (MeasurableEquiv.curry ι ℕ E).measurable.aemeasurable hYpair_am,
      hYpair_law.map_eq,
      show (fun p : ι × ℕ ↦ μ p.1) = (fun p : ι × ℕ ↦ (fun i (_ : ℕ) ↦ μ i) p.1 p.2) from rfl,
      Measure.infinitePi_map_curry (μ := fun (i : ι) (_ : ℕ) ↦ μ i), Measure.infinitePi_eq_pi]
  have hY_j_law (j : ι) : P.map (fun ω k ↦ Y j k ω) = P_Y j :=
    ((h.iIndepFun_jump_coord j).hasLaw_infinitePi (h.hasLaw_jump j) (hY_j_am j)).map_eq
  have hcoord_law (j : ι) :
      P.map (fun ω ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) = (P_N j).prod (P_Y j) := by
    have hNY_j : IndepFun (fun ω t ↦ N j t ω) (fun ω k ↦ Y j k ω) P :=
      h.indep_counting_jump.comp (measurable_pi_apply j) (measurable_pi_apply j)
    rw [hNY_j.map_prod_eq_prod_map_map (hN_j_m j).aemeasurable (hY_j_am j), hY_j_law j]
  let Φ : (ι → ℝ≥0 → ℕ) × (ι → ℕ → E) → (ι → (ℝ≥0 → ℕ) × (ℕ → E)) :=
    fun p j ↦ (p.1 j, p.2 j)
  have hΦ_m : Measurable Φ := measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hpair_am : ∀ j : ι, AEMeasurable (fun ω ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) P :=
    fun j ↦ (hN_j_m j).aemeasurable.prodMk (hY_j_am j)
  refine (iIndepFun_iff_map_fun_eq_pi_map hpair_am).mpr ?_
  have hrew_all : (fun ω j ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) =
      Φ ∘ (fun ω ↦ (fun j t ↦ N j t ω, fun j k ↦ Y j k ω)) := rfl
  have hpi_eq : (fun j ↦ (P_N j).prod (P_Y j)) =
      fun j ↦ P.map (fun ω ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) :=
    funext fun j ↦ (hcoord_law j).symm
  rw [hrew_all, ← AEMeasurable.map_map_of_aemeasurable hΦ_m.aemeasurable
      (hN_all_m.aemeasurable.prodMk hY_all_am),
    h.indep_counting_jump.map_prod_eq_prod_map_map hN_all_m.aemeasurable hY_all_am,
    hN_law, hY_law, pi_prod_map_swap P_N P_Y, hpi_eq]

private lemma integrable_univ_prod_of_iIndepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {α : ι → Type*} [∀ j, MeasurableSpace (α j)] {P : Measure Ω}
    {X : (j : ι) → Ω → α j} (hX : iIndepFun X P) (hXm : ∀ j, AEMeasurable (X j) P)
    {ψ : (j : ι) → α j → ℝ} (hψ : ∀ j, Measurable (ψ j))
    (hint : ∀ j, Integrable (fun ω ↦ ψ j (X j ω)) P) :
    Integrable (fun ω ↦ ∏ j : ι, ψ j (X j ω)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcomp : iIndepFun (fun j ω ↦ ψ j (X j ω)) P := hX.comp ψ hψ
  have hcomp_am (j : ι) : AEMeasurable (fun ω ↦ ψ j (X j ω)) P :=
    (hψ j).aemeasurable.comp_aemeasurable (hXm j)
  have hfin (s : Finset ι) : Integrable (fun ω ↦ ∏ j ∈ s, ψ j (X j ω)) P := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hind : IndepFun (fun ω ↦ ψ k (X k ω)) (fun ω ↦ ∏ j ∈ s, ψ j (X j ω)) P := by
        simpa only [Finset.prod_fn] using (hcomp.indepFun_finsetProd_of_notMem₀ hcomp_am hk).symm
      have hmul : Integrable (fun ω ↦ ψ k (X k ω) * ∏ j ∈ s, ψ j (X j ω)) P :=
        (hind.integrable_mul (hint k) ih).congr (ae_of_all _ fun ω ↦ Pi.mul_apply _ _ ω)
      simpa only [Finset.prod_insert hk] using hmul
  exact hfin Finset.univ

private lemma measurable_prod_range_pair {E : Type*} [MeasurableSpace E]
    {f : E → ℝ} (hf : Measurable f) (T : ℝ≥0) :
    Measurable (fun p : (ℝ≥0 → ℕ) × (ℕ → E) ↦ ∏ k ∈ Finset.range (p.1 T), f (p.2 k)) := by
  change Measurable ((fun q : ℕ × (ℕ → E) ↦ ∏ k ∈ Finset.range q.1, f (q.2 k)) ∘
    fun p : (ℝ≥0 → ℕ) × (ℕ → E) ↦ (p.1 T, p.2))
  exact (measurable_prod_range_fn hf).comp
    (((measurable_pi_apply T).comp measurable_fst).prodMk measurable_snd)

private lemma aemeasurable_pair_coord {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace E] {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E}
    {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) (j : ι) :
    AEMeasurable (fun ω ↦ (fun t ↦ N j t ω, fun k ↦ Y j k ω)) P :=
  (measurable_pi_iff.mpr fun t ↦ (h.countingProcess j).measurable_eval t).aemeasurable.prodMk
    (aemeasurable_pi_iff.mpr fun k ↦ (h.hasLaw_jump j k).aemeasurable)

private lemma integral_prod_with_coord_weights_eq
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (T : ι → ℝ≥0)
    {ψ : (j : ι) → (ℝ≥0 → ℕ) → ℝ} (hψ : ∀ j, Measurable (ψ j)) :
    (∫ ω, (∏ j : ι, ψ j (fun t ↦ N j t ω)) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) =
      ∏ j : ι, ∫ ω, ψ j (fun t ↦ N j t ω) *
        ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P := by
  let F : (j : ι) → ((ℝ≥0 → ℕ) × (ℕ → E)) → ℝ := fun j p ↦
    ψ j p.1 * ∏ k ∈ Finset.range (p.1 (T j)), f j (p.2 k)
  have hF_m : ∀ j, Measurable (F j) := fun j ↦
    ((hψ j).comp measurable_fst).mul (measurable_prod_range_pair (hf j) (T j))
  have hrew : (fun ω ↦ (∏ j : ι, ψ j (fun t ↦ N j t ω)) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω)) =
      fun ω ↦ ∏ j : ι, F j (fun t ↦ N j t ω, fun k ↦ Y j k ω) := by
    ext ω; exact (Finset.prod_mul_distrib).symm
  rw [hrew, h.iIndepFun_pair.integral_fun_prod_comp (aemeasurable_pair_coord h)
    fun j ↦ (hF_m j).aestronglyMeasurable]

/-- Integrability of multidimensional compound Poisson jump products
$\prod_{j \in \iota} \prod_{k < N_j(T_j)} f_j(Y_{j,k})$ for measurable $f_j \in L^1(\mu_j)$. -/
theorem IsIndepCompoundPoissonFamily.integrable_prod_prod_range
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j)) (T : ι → ℝ≥0) :
    Integrable (fun ω ↦ ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω)) P := by
  refine integrable_univ_prod_of_iIndepFun h.iIndepFun_pair (aemeasurable_pair_coord h)
    (fun j ↦ measurable_prod_range_pair (hf j) (T j)) fun j ↦ ?_
  exact integrable_prod_range (h.countingProcess j) (h.iIndepFun_jump_coord j)
    (h.hasLaw_jump j) (h.indepFun_eval_jump j) (hf j) (hf_int j) (T j)

/-- Exact multidimensional exponential product expectation:
$$\mathbb{E}\Bigl[\prod_{j \in \iota} \prod_{k < N_j(T_j)} f_j(Y_{j,k})\Bigr]
  = \prod_{j \in \iota} \exp\Bigl(r_j T_j \Bigl(\int f_j\,d\mu_j - 1\Bigr)\Bigr).$$ -/
theorem IsIndepCompoundPoissonFamily.integral_prod_prod_range_eq_exp
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j)) (T : ι → ℝ≥0) :
    (∫ ω, (∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω)) ∂P) =
      ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
  have heq := integral_prod_with_coord_weights_eq h hf T (ψ := fun _ _ ↦ (1 : ℝ))
    fun _ ↦ measurable_const
  simp only [Finset.prod_const_one, one_mul] at heq
  rw [heq]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_prod_range_eq_exp (h.countingProcess j) (h.iIndepFun_jump_coord j)
    (h.hasLaw_jump j) (h.indepFun_eval_jump j) (hf j) (hf_int j) (T j)

/-- Nonnegative multidimensional exponential product expectation bound: if
`0 ≤ f j x ≤ g j x` with `g j ∈ L¹(μ j)`, then
$$\mathbb{E}\Bigl[\prod_{j \in \iota} \prod_{k < N_j(T_j)} f_j(Y_{j,k})\Bigr]
  \le \prod_{j \in \iota} \exp\Bigl(r_j T_j \Bigl(\int g_j\,d\mu_j - 1\Bigr)\Bigr).$$ -/
theorem IsIndepCompoundPoissonFamily.integral_prod_prod_range_le_exp
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f g : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hg_int : ∀ j, Integrable (g j) (μ j))
    (hf_nn : ∀ j x, 0 ≤ f j x) (hf_le : ∀ j x, f j x ≤ g j x) (T : ι → ℝ≥0) :
    (∫ ω, (∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω)) ∂P) ≤
      ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, g j x ∂μ j) - 1)) := by
  have hf_int (j : ι) : Integrable (f j) (μ j) :=
    (hg_int j).mono' (hf j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_nn j x)]; exact hf_le j x)
  rw [h.integral_prod_prod_range_eq_exp hf hf_int T]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun j _ ↦ Real.exp_le_exp.mpr ?_
  have hint_le := integral_mono (hf_int j) (hg_int j) (hf_le j)
  gcongr

private lemma measurable_ind_sub (u v : ℝ≥0) :
    Measurable (fun g : ℝ≥0 → ℕ ↦ if 1 ≤ g v - g u then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const
    ((measurable_pi_apply v).sub (measurable_pi_apply u))) measurable_const measurable_const

/-- **Multidimensional small-interval compound Poisson product bound**: for `0 ≤ u ≤ v ≤ T j₀`
and `1 ≤ f j` integrable under `μ j`,
$$\mathbb{E}\Bigl[\mathbf{1}_{\{1 \le N_{j_0}(v) - N_{j_0}(u)\}}
  \prod_{j \in \iota} \prod_{k < N_j(T_j)} f_j(Y_{j,k})\Bigr]
  \le r_{j_0}(v - u)\Bigl(\int f_{j_0}\,d\mu_{j_0}\Bigr)
    \prod_{j \in \iota} \exp\Bigl(r_j T_j \Bigl(\int f_j\,d\mu_j - 1\Bigr)\Bigr).$$ -/
theorem IsIndepCompoundPoissonFamily.integral_prod_indicator_sub_le
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j))
    (hf_ge1 : ∀ j x, 1 ≤ f j x) (T : ι → ℝ≥0)
    (j₀ : ι) {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T j₀) :
    (∫ ω, (if 1 ≤ N j₀ v ω - N j₀ u ω then (1 : ℝ) else 0) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) ≤
      (r j₀ : ℝ) * ((v : ℝ) - (u : ℝ)) * (∫ x, f j₀ x ∂μ j₀) *
        ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
  classical
  let ψ : (j : ι) → (ℝ≥0 → ℕ) → ℝ := fun j g ↦
    if j = j₀ then (if 1 ≤ g v - g u then (1 : ℝ) else 0) else 1
  have hψ_m : ∀ j, Measurable (ψ j) := fun j ↦ by
    by_cases hj : j = j₀
    · simp only [ψ, hj, ↓reduceIte]; exact measurable_ind_sub u v
    · simp only [ψ, hj, ↓reduceIte]; exact measurable_const
  have hprod_id : ∀ ω, (if 1 ≤ N j₀ v ω - N j₀ u ω then (1 : ℝ) else 0) =
      ∏ j : ι, ψ j (fun t ↦ N j t ω) := fun ω ↦ by
    simp only [ψ, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfac := integral_prod_with_coord_weights_eq h hf T hψ_m
  simp_rw [hprod_id]
  rw [hfac, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P)
    (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1))) (Finset.mem_univ j₀),
    ← mul_assoc]
  have hNY₀ : IndepFun (fun ω t ↦ N j₀ t ω) (fun ω k ↦ Y j₀ k ω) P :=
    h.indep_counting_jump.comp (measurable_pi_apply j₀) (measurable_pi_apply j₀)
  have hj₀_le : (∫ ω, ψ j₀ (fun t ↦ N j₀ t ω) *
        ∏ k ∈ Finset.range (N j₀ (T j₀) ω), f j₀ (Y j₀ k ω) ∂P) ≤
      (r j₀ : ℝ) * ((v : ℝ) - (u : ℝ)) * (∫ x, f j₀ x ∂μ j₀) *
        Real.exp ((r j₀ : ℝ) * (T j₀ : ℝ) * ((∫ x, f j₀ x ∂μ j₀) - 1)) := by
    simpa only [ψ, ↓reduceIte] using
      integral_indicator_one_le_sub_mul_prod_range_le (h.countingProcess j₀)
        (h.iIndepFun_jump_coord j₀) (h.hasLaw_jump j₀) hNY₀ (hf j₀) (hf_int j₀)
        (hf_ge1 j₀) huv hvT
  have hj_eq : (∏ j ∈ Finset.univ.erase j₀,
        ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) =
      ∏ j ∈ Finset.univ.erase j₀,
        Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [ψ, ite_eq_right (Finset.ne_of_mem_erase hj), one_mul]
    exact integral_prod_range_eq_exp (h.countingProcess j) (h.iIndepFun_jump_coord j)
      (h.hasLaw_jump j) (h.indepFun_eval_jump j) (hf j) (hf_int j) (T j)
  rw [hj_eq]
  exact mul_le_mul_of_nonneg_right hj₀_le
    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- **Multidimensional same-coordinate disjoint two-interval product bound**: for
`0 ≤ u₁ ≤ v₁ ≤ u₂ ≤ v₂ ≤ T j₀` and `1 ≤ f j` integrable under `μ j`. -/
theorem IsIndepCompoundPoissonFamily.integral_two_intervals_same_coord_prod_le
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j))
    (hf_ge1 : ∀ j x, 1 ≤ f j x) (T : ι → ℝ≥0)
    (j₀ : ι) {u₁ v₁ u₂ v₂ : ℝ≥0} (hu₁v₁ : u₁ ≤ v₁) (hv₁u₂ : v₁ ≤ u₂)
    (hu₂v₂ : u₂ ≤ v₂) (hv₂T : v₂ ≤ T j₀) :
    (∫ ω, (if 1 ≤ N j₀ v₁ ω - N j₀ u₁ ω then (1 : ℝ) else 0) *
          (if 1 ≤ N j₀ v₂ ω - N j₀ u₂ ω then (1 : ℝ) else 0) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) ≤
      ((r j₀ : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f j₀ x ∂μ j₀)) *
        ((r j₀ : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f j₀ x ∂μ j₀)) *
        ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
  classical
  let ψ : (j : ι) → (ℝ≥0 → ℕ) → ℝ := fun j g ↦
    if j = j₀ then (if 1 ≤ g v₁ - g u₁ then (1 : ℝ) else 0) *
      (if 1 ≤ g v₂ - g u₂ then (1 : ℝ) else 0) else 1
  have hψ_m : ∀ j, Measurable (ψ j) := fun j ↦ by
    by_cases hj : j = j₀
    · simp only [ψ, hj, ↓reduceIte]
      exact (measurable_ind_sub u₁ v₁).mul (measurable_ind_sub u₂ v₂)
    · simp only [ψ, hj, ↓reduceIte]; exact measurable_const
  have hprod_id : ∀ ω, (if 1 ≤ N j₀ v₁ ω - N j₀ u₁ ω then (1 : ℝ) else 0) *
        (if 1 ≤ N j₀ v₂ ω - N j₀ u₂ ω then (1 : ℝ) else 0) =
      ∏ j : ι, ψ j (fun t ↦ N j t ω) := fun ω ↦ by
    simp only [ψ, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfac := integral_prod_with_coord_weights_eq h hf T hψ_m
  simp_rw [hprod_id]
  rw [hfac, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P)
    (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1))) (Finset.mem_univ j₀),
    ← mul_assoc]
  have hNY₀ : IndepFun (fun ω t ↦ N j₀ t ω) (fun ω k ↦ Y j₀ k ω) P :=
    h.indep_counting_jump.comp (measurable_pi_apply j₀) (measurable_pi_apply j₀)
  have hj₀_le : (∫ ω, ψ j₀ (fun t ↦ N j₀ t ω) *
        ∏ k ∈ Finset.range (N j₀ (T j₀) ω), f j₀ (Y j₀ k ω) ∂P) ≤
      ((r j₀ : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f j₀ x ∂μ j₀)) *
        ((r j₀ : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f j₀ x ∂μ j₀)) *
        Real.exp ((r j₀ : ℝ) * (T j₀ : ℝ) * ((∫ x, f j₀ x ∂μ j₀) - 1)) := by
    simpa only [ψ, ↓reduceIte] using
      integral_indicator_two_intervals_mul_prod_range_le (h.countingProcess j₀)
        (h.iIndepFun_jump_coord j₀) (h.hasLaw_jump j₀) hNY₀ (hf j₀) (hf_int j₀)
        (hf_ge1 j₀) hu₁v₁ hv₁u₂ hu₂v₂ hv₂T
  have hj_eq : (∏ j ∈ Finset.univ.erase j₀,
        ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) =
      ∏ j ∈ Finset.univ.erase j₀,
        Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [ψ, ite_eq_right (Finset.ne_of_mem_erase hj), one_mul]
    exact integral_prod_range_eq_exp (h.countingProcess j) (h.iIndepFun_jump_coord j)
      (h.hasLaw_jump j) (h.indepFun_eval_jump j) (hf j) (hf_int j) (T j)
  rw [hj_eq]
  exact mul_le_mul_of_nonneg_right hj₀_le
    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- **Multidimensional distinct-coordinate two-interval product bound**: for `j₁ ≠ j₂`,
`u₁ ≤ v₁ ≤ T j₁`, `u₂ ≤ v₂ ≤ T j₂`, and `1 ≤ f j` integrable under `μ j`. -/
theorem IsIndepCompoundPoissonFamily.integral_two_intervals_diff_coord_prod_le
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j))
    (hf_ge1 : ∀ j x, 1 ≤ f j x) (T : ι → ℝ≥0)
    {j₁ j₂ : ι} (hj₁₂ : j₁ ≠ j₂) {u₁ v₁ u₂ v₂ : ℝ≥0}
    (hu₁v₁ : u₁ ≤ v₁) (hv₁T : v₁ ≤ T j₁) (hu₂v₂ : u₂ ≤ v₂) (hv₂T : v₂ ≤ T j₂) :
    (∫ ω, (if 1 ≤ N j₁ v₁ ω - N j₁ u₁ ω then (1 : ℝ) else 0) *
          (if 1 ≤ N j₂ v₂ ω - N j₂ u₂ ω then (1 : ℝ) else 0) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) ≤
      ((r j₁ : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f j₁ x ∂μ j₁)) *
        ((r j₂ : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f j₂ x ∂μ j₂)) *
        ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
  classical
  let ψ : (j : ι) → (ℝ≥0 → ℕ) → ℝ := fun j g ↦
    if j = j₁ then (if 1 ≤ g v₁ - g u₁ then (1 : ℝ) else 0)
    else if j = j₂ then (if 1 ≤ g v₂ - g u₂ then (1 : ℝ) else 0) else 1
  have hψ_m : ∀ j, Measurable (ψ j) := fun j ↦ by
    by_cases h1 : j = j₁
    · simp only [ψ, ite_eq_left h1]; exact measurable_ind_sub u₁ v₁
    · by_cases h2 : j = j₂
      · simp only [ψ, ite_eq_right h1, ite_eq_left h2]; exact measurable_ind_sub u₂ v₂
      · simp only [ψ, ite_eq_right h1, ite_eq_right h2]; exact measurable_const
  have hprod_id : ∀ ω, (if 1 ≤ N j₁ v₁ ω - N j₁ u₁ ω then (1 : ℝ) else 0) *
        (if 1 ≤ N j₂ v₂ ω - N j₂ u₂ ω then (1 : ℝ) else 0) =
      ∏ j : ι, ψ j (fun t ↦ N j t ω) := fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj₂_mem]
    have hrest : (∏ x ∈ (Finset.univ.erase j₁).erase j₂, ψ x (fun t ↦ N x t ω)) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        have hx2 : x ≠ j₂ := (Finset.mem_erase.mp hx).1
        have hx1 : x ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [ψ, hx1, hx2]
    simp only [ψ, ↓reduceIte, ite_eq_right hj₁₂.symm, hrest, mul_one]
  have hfac := integral_prod_with_coord_weights_eq h hf T hψ_m
  simp_rw [hprod_id]
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ _⟩
  rw [hfac, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P)
    (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase (Finset.univ.erase j₁)
    (fun j ↦ ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P)
    hj₂_mem,
    ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1))) (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase (Finset.univ.erase j₁)
    (fun j ↦ Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1))) hj₂_mem]
  have hNY₁ : IndepFun (fun ω t ↦ N j₁ t ω) (fun ω k ↦ Y j₁ k ω) P :=
    h.indep_counting_jump.comp (measurable_pi_apply j₁) (measurable_pi_apply j₁)
  have hNY₂ : IndepFun (fun ω t ↦ N j₂ t ω) (fun ω k ↦ Y j₂ k ω) P :=
    h.indep_counting_jump.comp (measurable_pi_apply j₂) (measurable_pi_apply j₂)
  have hj₁_le : (∫ ω, ψ j₁ (fun t ↦ N j₁ t ω) *
        ∏ k ∈ Finset.range (N j₁ (T j₁) ω), f j₁ (Y j₁ k ω) ∂P) ≤
      (r j₁ : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f j₁ x ∂μ j₁) *
        Real.exp ((r j₁ : ℝ) * (T j₁ : ℝ) * ((∫ x, f j₁ x ∂μ j₁) - 1)) := by
    simpa only [ψ, ↓reduceIte] using
      integral_indicator_one_le_sub_mul_prod_range_le (h.countingProcess j₁)
        (h.iIndepFun_jump_coord j₁) (h.hasLaw_jump j₁) hNY₁ (hf j₁) (hf_int j₁)
        (hf_ge1 j₁) hu₁v₁ hv₁T
  have hj₂_le : (∫ ω, ψ j₂ (fun t ↦ N j₂ t ω) *
        ∏ k ∈ Finset.range (N j₂ (T j₂) ω), f j₂ (Y j₂ k ω) ∂P) ≤
      (r j₂ : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f j₂ x ∂μ j₂) *
        Real.exp ((r j₂ : ℝ) * (T j₂ : ℝ) * ((∫ x, f j₂ x ∂μ j₂) - 1)) := by
    simpa only [ψ, ite_eq_right hj₁₂.symm, ↓reduceIte] using
      integral_indicator_one_le_sub_mul_prod_range_le (h.countingProcess j₂)
        (h.iIndepFun_jump_coord j₂) (h.hasLaw_jump j₂) hNY₂ (hf j₂) (hf_int j₂)
        (hf_ge1 j₂) hu₂v₂ hv₂T
  have hj_eq : (∏ j ∈ (Finset.univ.erase j₁).erase j₂,
        ∫ ω, ψ j (fun t ↦ N j t ω) * ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) =
      ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
        Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hx2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
    have hx1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [ψ, ite_eq_right hx1, ite_eq_right hx2, one_mul]
    exact integral_prod_range_eq_exp (h.countingProcess j) (h.iIndepFun_jump_coord j)
      (h.hasLaw_jump j) (h.indepFun_eval_jump j) (hf j) (hf_int j) (T j)
  rw [hj_eq]
  have h1_nn : 0 ≤ ∫ ω, ψ j₁ (fun t ↦ N j₁ t ω) *
      ∏ k ∈ Finset.range (N j₁ (T j₁) ω), f j₁ (Y j₁ k ω) ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (by dsimp [ψ]; split_ifs <;> norm_num)
      (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hf_ge1 j₁ _))
  have h2_nn : 0 ≤ ∫ ω, ψ j₂ (fun t ↦ N j₂ t ω) *
      ∏ k ∈ Finset.range (N j₂ (T j₂) ω), f j₂ (Y j₂ k ω) ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (by dsimp [ψ]; split_ifs <;> norm_num)
      (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hf_ge1 j₂ _))
  have hI12_le := mul_le_mul hj₁_le hj₂_le h2_nn (by
    have hnn1 : 0 ≤ ∫ x, f j₁ x ∂μ j₁ := integral_nonneg fun x ↦ zero_le_one.trans (hf_ge1 j₁ x)
    have hsub1 : 0 ≤ (v₁ : ℝ) - (u₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu₁v₁)
    positivity)
  have h_prod_nn : 0 ≤ ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
      Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
  have h_all := mul_le_mul_of_nonneg_right hI12_le h_prod_nn
  refine le_trans (le_of_eq (by ring)) (h_all.trans (le_of_eq (by ring)))

/-- **Unified two-interval product bound** across arbitrary coordinates `j₁, j₂ : ι`, requiring
disjointness `v₁ ≤ u₂` only when `j₁ = j₂`. -/
theorem IsIndepCompoundPoissonFamily.integral_two_intervals_prod_le
    {ι Ω E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) {f : ι → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf_int : ∀ j, Integrable (f j) (μ j))
    (hf_ge1 : ∀ j x, 1 ≤ f j x) (T : ι → ℝ≥0)
    (j₁ j₂ : ι) {u₁ v₁ u₂ v₂ : ℝ≥0}
    (hu₁v₁ : u₁ ≤ v₁) (hv₁T : v₁ ≤ T j₁) (hu₂v₂ : u₂ ≤ v₂) (hv₂T : v₂ ≤ T j₂)
    (hdisj : j₁ = j₂ → v₁ ≤ u₂) :
    (∫ ω, (if 1 ≤ N j₁ v₁ ω - N j₁ u₁ ω then (1 : ℝ) else 0) *
          (if 1 ≤ N j₂ v₂ ω - N j₂ u₂ ω then (1 : ℝ) else 0) *
        ∏ j : ι, ∏ k ∈ Finset.range (N j (T j) ω), f j (Y j k ω) ∂P) ≤
      ((r j₁ : ℝ) * ((v₁ : ℝ) - (u₁ : ℝ)) * (∫ x, f j₁ x ∂μ j₁)) *
        ((r j₂ : ℝ) * ((v₂ : ℝ) - (u₂ : ℝ)) * (∫ x, f j₂ x ∂μ j₂)) *
        ∏ j : ι, Real.exp ((r j : ℝ) * (T j : ℝ) * ((∫ x, f j x ∂μ j) - 1)) := by
  by_cases hj : j₁ = j₂
  · subst hj
    exact h.integral_two_intervals_same_coord_prod_le hf hf_int hf_ge1 T j₁
      hu₁v₁ (hdisj rfl) hu₂v₂ hv₂T
  · exact h.integral_two_intervals_diff_coord_prod_le hf hf_int hf_ge1 T hj
      hu₁v₁ hv₁T hu₂v₂ hv₂T

end FamilyProductMoments

section Witnesses

/-- Positive witness: on the canonical unit-rate compound Poisson family with deterministic
jump size `2`, $\mathbb{E}[\prod_{k < N_1} Y_k] = \exp(1)$. -/
theorem integral_prod_range_dirac_two_witness :
    let r : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let μ : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 2
    let P := canonicalCompoundPoissonMeasure μ
    (∫ ω, ∏ k ∈ Finset.range (canonicalCounting (E := ℝ) r 0 1 ω),
        canonicalJumps (ι := Fin 1) (E := ℝ) 0 k ω ∂P) = Real.exp 1 := by
  intro r μ P
  have hf := isIndepCompoundPoissonFamily_canonical r μ
  have hNY : ∀ t, IndepFun (canonicalCounting (E := ℝ) r 0 t)
      (fun ω k ↦ canonicalJumps (ι := Fin 1) (E := ℝ) 0 k ω) P :=
    hf.indepFun_eval_jump 0
  have heq := integral_prod_range_eq_exp (hf.countingProcess 0) (hf.iIndepFun_jump_coord 0)
    (hf.hasLaw_jump 0) hNY measurable_id (integrable_dirac (by simp)) 1
  rw [show (fun ω ↦ ∏ k ∈ Finset.range (canonicalCounting (E := ℝ) r 0 1 ω),
      canonicalJumps (ι := Fin 1) (E := ℝ) 0 k ω) =
    fun ω ↦ ∏ k ∈ Finset.range (canonicalCounting (E := ℝ) r 0 1 ω),
      id (canonicalJumps (ι := Fin 1) (E := ℝ) 0 k ω) from rfl, heq]
  dsimp only [r, μ]
  rw [integral_dirac]
  norm_num

/-- Sharpness witness: if `0 < r`, `0 < t`, and `f` is not `μ`-integrable, then
$\prod_{k < N_t} f(Y_k)$ fails to be `P`-integrable, showing `Integrable f μ` cannot be dropped
from `integrable_prod_range`. -/
theorem not_integrable_prod_range_of_not_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_law : ∀ k, HasLaw (Y k) μ P)
    (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    {f : E → ℝ} (hf : Measurable f) (hf_not_int : ¬ Integrable f μ)
    {t : ℝ≥0} (hr : 0 < r) (ht : 0 < t) :
    ¬ Integrable (fun ω ↦ ∏ k ∈ Finset.range (N t ω), f (Y k ω)) P := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  intro hint
  let A : Set Ω := {ω | N t ω = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun (hN.measurable_eval t) measurable_const
  have hint_ind : Integrable (A.indicator fun ω ↦ ∏ k ∈ Finset.range (N t ω), f (Y k ω)) P :=
    hint.indicator hA
  let indA : Ω → ℝ := fun ω ↦ if N t ω = 1 then (1 : ℝ) else 0
  have hindA_m : Measurable indA :=
    Measurable.ite (measurableSet_eq_fun (hN.measurable_eval t) measurable_const)
      measurable_const measurable_const
  have hindA_mul : (A.indicator fun ω ↦ ∏ k ∈ Finset.range (N t ω), f (Y k ω)) =
      fun ω ↦ indA ω * f (Y 0 ω) := by
    ext ω
    by_cases hω : ω ∈ A
    · have hNt : N t ω = 1 := hω
      simp [A, indA, hNt]
    · have hNt : N t ω ≠ 1 := hω
      simp [A, indA, hNt]
  rw [hindA_mul] at hint_ind
  have h_indep : IndepFun indA (fun ω ↦ f (Y 0 ω)) P :=
    (hNY t).comp
      (Measurable.ite (MeasurableSet.singleton 1) measurable_const measurable_const)
      (hf.comp (measurable_pi_apply 0))
  have h_ne0 : ¬ indA =ᵐ[P] 0 := by
    intro hae
    have hP0 : P A = 0 := by
      have hsub : A ⊆ {ω | indA ω ≠ 0} := fun ω hω ↦ by simp [A, indA, hω]
      exact measure_mono_null hsub (ae_iff.mp hae)
    have hpre : A = (N t) ⁻¹' {1} := rfl
    have hP1 : P A = poissonMeasure (r * t) {1} := by
      rw [hpre, ← Measure.map_apply (hN.measurable_eval t) (MeasurableSet.singleton 1),
        (hN.hasLaw_eval t).map_eq]
    have hpos : 0 < (poissonMeasure (r * t)).real {1} := by
      rw [poissonMeasure_real_singleton]
      have hrt : (0 : ℝ) < ((r * t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (mul_pos hr ht)
      positivity
    rw [measureReal_def, ← hP1, hP0, ENNReal.toReal_zero] at hpos
    linarith
  have hfY0_am : AEStronglyMeasurable (fun ω ↦ f (Y 0 ω)) P :=
    hf.aestronglyMeasurable.comp_aemeasurable (hY_law 0).aemeasurable
  have hfY0_int : Integrable (fun ω ↦ f (Y 0 ω)) P :=
    h_indep.integrable_right_of_integrable_op (fun a b ↦ a * b) 1 one_ne_zero
      (fun a b ↦ by simp) hint_ind hindA_m.aestronglyMeasurable hfY0_am h_ne0
  have hf_int : Integrable f μ := by
    rw [← (hY_law 0).map_eq]
    exact (integrable_map_measure hf.aestronglyMeasurable (hY_law 0).aemeasurable).mpr hfY0_int
  exact hf_not_int hf_int

end Witnesses

end ProbabilityTheory
