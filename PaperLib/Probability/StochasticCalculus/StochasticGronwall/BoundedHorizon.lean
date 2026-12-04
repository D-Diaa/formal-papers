module

public import PaperLib.Probability.StochasticCalculus.StochasticGronwall.RandomHorizon

import PaperLib.Probability.StochasticProcess.Optional.Hierarchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Progressive

/-!
# Deterministic and Bounded-Horizon Stochastic Gronwall Inequalities

Sharp bounded-$A(\tau)$ weighted-space embedding, deterministic backward Gronwall inequalities,
Wang–Fan's $L^1$ bounded-horizon stochastic Gronwall inequality on arbitrary filtrations, and
attainment / necessity / stochastic Wiener-space witnesses:

1. **Sharp bounded-$A(\tau)$ weighted-space embedding**:
   `PaperLib.ProbabilityTheory.lintegral_weighted_rpow_le_rpow_mul_sup` establishes the
   quantitative bound
   $\mathbb{E}[(\int_0^\tau a_t e^{\frac{\theta}{2}A_t} |Y_t|\,\mathrm{d}t)^p] \le M^p
   \,\mathbb{E}[\sup_{0 \le t \le \tau} e^{\frac{p}{2}\theta A_t} |Y_t|^p]$
   whenever $A(\tau) \le M$ almost surely (`0 ≤ M`, `0 < p`, `θ ∈ ℝ`).
2. **Bounded-horizon $L^1$ stochastic Gronwall inequality**:
   `PaperLib.ProbabilityTheory.stochastic_gronwall_bounded_horizon` proves that on any probability
   space with arbitrary filtration `ℱ`, if $0 \le \int_0^T a_s\,\mathrm{d}s \le M$ a.s.,
   $\mathbb{E}[\int_0^T a_s x_s\,\mathrm{d}s] < \infty$, and
   $x_t \le c + l\,\mathbb{E}[\int_t^T a_s x_s\,\mathrm{d}s \mid \mathcal{F}_t]$ a.s. for all
   $t \le T$, then $x_t \le c\,\mathbb{E}[\exp(l \int_t^T a_s\,\mathrm{d}s) \mid \mathcal{F}_t]$
   a.s. for all $t \le T$, with supremum-integrability corollary
   `PaperLib.ProbabilityTheory.stochastic_gronwall_bounded_horizon_of_sup`.
3. **Deterministic backward Gronwall inequalities**:
   `PaperLib.ProbabilityTheory.backward_gronwall_le_mul_exp` and
   `PaperLib.ProbabilityTheory.backward_gronwall_intervalIntegral_le_mul_exp` recover the
   deterministic backward Gronwall inequality on `[0, T]` as a one-point specialization.
4. **Necessity counterexample**:
   `PaperLib.ProbabilityTheory.exists_counterexample_boundedHorizon_no_integrability` demonstrates
   necessity of the $L^1$ integrability condition.

## Main results

* `PaperLib.ProbabilityTheory.lintegral_weighted_rpow_le_rpow_mul_sup`
* `PaperLib.ProbabilityTheory.stochastic_gronwall_bounded_horizon`
* `PaperLib.ProbabilityTheory.stochastic_gronwall_bounded_horizon_of_sup`
* `PaperLib.ProbabilityTheory.backward_gronwall_le_mul_exp`
* `PaperLib.ProbabilityTheory.backward_gronwall_intervalIntegral_le_mul_exp`
* `PaperLib.ProbabilityTheory.exists_counterexample_boundedHorizon_no_integrability`

## References

* M. Scheutzow, *A Stochastic Gronwall Lemma*, Infin. Dimens. Anal. Quantum Probab. Relat. Top.
  16 (2013), no. 2, 1350019.
* Ph. Briand, B. Delyon, Y. Hu, E. Pardoux, and L. Stoica, *Lp solutions of backward stochastic
  differential equations*, Stochastic Processes Appl. 108 (2003), no. 1, 109–129.
* J. Zhang, *Backward Stochastic Differential Equations*, Springer, 2017.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Sharp bounded-$A(\tau)$ weighted-space embedding -/

section WeightedEmbedding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Quantitative $H_{\tau,\theta}^p(\mathbb{R}) \subseteq H_{\tau,\theta}^{p,a}(\mathbb{R})$ bound:
whenever `cumulativeIntegralAt a τ ≤ ENNReal.ofReal M` `P`-almost surely with `0 ≤ M` and
`0 < p`, we have
`∫⁻ ω, (∫⁻ t in {t | t ≤ τ ω}, a t ω * exp(θ/2 * A t ω) * |Y t ω|)^p ∂P ≤`
`M^p * ∫⁻ ω, sup_{t ≤ τ ω} exp(p*θ/2 * A t ω) * |Y t ω|^p ∂P`. -/
theorem lintegral_weighted_rpow_le_rpow_mul_sup {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} {a : ℝ≥0 → Ω → ℝ} {p θ M : ℝ} (Y : ℝ≥0 → Ω → ℝ)
    (hp : 0 < p) (hM : 0 ≤ M) (ha_prog : IsProgressive ℱ a)
    (ha_bound : ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω ≤ ENNReal.ofReal M) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
        EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ∂P ≤
      ENNReal.ofReal (M ^ p) *
        ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
          EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
            ENNReal.ofReal (|Y t ω| ^ p)) ∂P := by
  let Sup (ω : Ω) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
    EReal.exp (((p / 2 * θ : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal (|Y t ω| ^ p)
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [Real.zero_rpow hp.ne', ENNReal.ofReal_zero, zero_mul]
    have hae_zero : ∀ᵐ ω ∂P, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
        ENNReal.ofReal (a t ω) * EReal.exp (((θ / 2 : ℝ) : EReal) *
          (cumulativeIntegral a t ω : EReal)) * ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p = 0 := by
      filter_upwards [ha_bound] with ω hω
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, cumulativeIntegralAt_eq_lintegral_le] at hω
      have hm : Measurable (fun t : ℝ≥0 ↦ ENNReal.ofReal (a t ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (ha_prog.measurable.comp (measurable_id.prodMk measurable_const))
      have hsub_zero : ∀ᵐ t ∂(nnvolume.restrict {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}),
          ENNReal.ofReal (a t ω) = 0 :=
        (lintegral_eq_zero_iff hm).1 hω
      have hint_zero : ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
          EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
          ENNReal.ofReal |Y t ω| ∂nnvolume = 0 := by
        calc _ = ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, (0 : ℝ≥0∞) ∂nnvolume :=
              lintegral_congr_ae (hsub_zero.mono fun t ht ↦ by simp [ht])
          _ = 0 := lintegral_zero
      rw [hint_zero, ENNReal.zero_rpow_of_pos hp]
    exact (lintegral_mono_ae (hae_zero.mono fun _ h ↦ h.le)).trans_eq lintegral_zero
  · have hc_pos : 0 < ENNReal.ofReal (M ^ p) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM_pos p)
    have hpt : ∀ᵐ ω ∂P, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
        EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
        ENNReal.ofReal |Y t ω| ∂nnvolume) ^ p ≤ ENNReal.ofReal (M ^ p) * Sup ω := by
      filter_upwards [ha_bound] with ω hω
      rcases eq_or_lt_of_le (le_top : Sup ω ≤ ⊤) with hsup | hsup
      · rw [hsup, ENNReal.mul_top hc_pos.ne']; exact le_top
      · have hinv_top : (Sup ω) ^ p⁻¹ ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hsup.ne
        have hterm (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
            EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
              ENNReal.ofReal |Y t ω| ≤ (Sup ω) ^ p⁻¹ := by
          rw [← ENNReal.rpow_rpow_inv hp.ne' (EReal.exp _ * _)]
          refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hp.le)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← EReal.exp_mul, mul_comm _ (p : EReal),
            ← mul_assoc, ← EReal.coe_mul, show p * (θ / 2) = p / 2 * θ by ring,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
          exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
        have hint_le : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
            EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
            ENNReal.ofReal |Y t ω| ∂nnvolume) ≤ ENNReal.ofReal M * (Sup ω) ^ p⁻¹ := by
          calc _ ≤ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω},
                  ENNReal.ofReal (a t ω) * (Sup ω) ^ p⁻¹ ∂nnvolume := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem
                  (measurableSet_le WithTop.continuous_coe.measurable measurable_const)]
                  with t ht
                rw [mul_assoc]; gcongr; exact hterm t ht
            _ = cumulativeIntegralAt a τ ω * (Sup ω) ^ p⁻¹ := by
                rw [lintegral_mul_const' _ _ hinv_top, cumulativeIntegralAt_eq_lintegral_le]
            _ ≤ ENNReal.ofReal M * (Sup ω) ^ p⁻¹ := by gcongr
        calc _ ≤ (ENNReal.ofReal M * (Sup ω) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hint_le hp.le
          _ = ENNReal.ofReal (M ^ p) * Sup ω := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne',
                ENNReal.ofReal_rpow_of_nonneg hM hp.le]
    exact (lintegral_mono_ae hpt).trans_eq
      (lintegral_const_mul' (ENNReal.ofReal (M ^ p)) Sup ENNReal.ofReal_ne_top)

end WeightedEmbedding

/-! ### Section 2: Bounded-horizon $L^1$ stochastic Gronwall inequality -/

section BoundedHorizonStochastic

private lemma nnvolume_restrict_Ioo_eq_Ioc' (t r : ℝ≥0) :
    nnvolume.restrict (Set.Ioo t r) = nnvolume.restrict (Set.Ioc t r) := by
  have hdiff : Set.Ioo t r = Set.Ioc t r \ {r} := by
    ext s; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
  rw [hdiff, Measure.restrict_congr_set]
  exact sdiff_ae_eq_self.mpr (measure_mono_null (Set.inter_subset_right : Set.Ioc t r ∩ {r} ⊆ {r})
    (measure_singleton (μ := nnvolume) r))

private lemma measurable_setLIntegral_Ioc' (t : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : ℝ≥0 ↦ ∫⁻ r in Set.Ioc t s, f r ∂nnvolume) := by
  have hEq (s : ℝ≥0) : (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) =
      ∫⁻ r : ℝ≥0, (if t < r ∧ r ≤ s then f r else 0) ∂nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun r ↦ ?_
    by_cases hr : t < r ∧ r ≤ s
    · rw [Set.indicator_of_mem hr, ite_eq_left hr]
    · rw [Set.indicator_of_notMem hr, ite_eq_right hr]
  simp_rw [hEq]
  have hm : Measurable (fun q : ℝ≥0 × ℝ≥0 ↦ if t < q.2 ∧ q.2 ≤ q.1 then f q.2 else 0) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) (hf.comp measurable_snd) measurable_const
  exact hm.lintegral_prod_right'

private lemma lintegral_iterated_Ioc (k : ℕ) (t u : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s in Set.Ioc t u,
        (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume =
      (∫⁻ s in Set.Ioc t u, f s ∂nnvolume) ^ (k + 1) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let F : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ r in Set.Ioc t s, f r ∂nnvolume
    have hg_meas : Measurable (fun r ↦ F r ^ k * f r) :=
      ((measurable_setLIntegral_Ioc' t hf).pow_const _).mul hf
    have hF_pow (s : ℝ≥0) : F s ^ (k + 1) =
        ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ r in Set.Ioc t s, F r ^ k * f r ∂nnvolume := (ih s).symm
    let μ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc t u)
    have : IsFiniteMeasure μ := ⟨by
      dsimp only [μ]; rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hprod_eq : (∫⁻ s in Set.Ioc t u, f s ∂nnvolume) ^ (k + 2) =
        ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ p : ℝ≥0 × ℝ≥0, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) := by
      rw [pow_succ', ← ih u, ← mul_assoc, mul_comm (∫⁻ s, f s ∂μ), mul_assoc,
        lintegral_prod_mul hf.aemeasurable hg_meas.aemeasurable]
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}; let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
    have hdiag : (nnvolume.prod nnvolume) {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have hsec (a : ℝ≥0) : nnvolume (Prod.mk a ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}) = 0 := by
        have hpre : Prod.mk a ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = {a} := by
          ext b; simp [eq_comm]
        rw [hpre, measure_singleton]
      simp_rw [hsec]; simp
    have hcover : (S₁ ∪ S₂ : Set (ℝ≥0 × ℝ≥0)) =ᵐ[μ.prod μ] Set.univ := by
      rw [ae_eq_univ]; refine measure_mono_null (fun p hp ↦ ?_) (le_antisymm (by
        refine (show (μ.prod μ) {p | p.1 = p.2} ≤ (nnvolume.prod nnvolume) {p | p.1 = p.2} by
          rw [Measure.prod_restrict]; exact Measure.restrict_apply_le _ _).trans_eq hdiag)
        zero_le)
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hp
      exact le_antisymm (not_lt.mp hp.1) (not_lt.mp hp.2)
    have hsplit : ∫⁻ p : ℝ≥0 × ℝ≥0, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        (∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ)) +
          ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) := by
      rw [← setLIntegral_univ, ← setLIntegral_congr hcover,
        lintegral_union hS₂ (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)]
    have hsub_Ioo (s : ℝ≥0) (hs : s ∈ Set.Ioc t u) : Set.Iio s ∩ Set.Ioc t u = Set.Ioo t s := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    have hterm₁ : ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        ∫⁻ s in Set.Ioc t u, F s ^ (k + 1) * f s ∂nnvolume := by
      have h1 : ∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
          ∫⁻ s, ∫⁻ r, S₁.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r) ∂μ ∂μ := by
        rw [← lintegral_indicator (measurableSet_lt measurable_snd measurable_fst)]
        exact lintegral_prod (μ := μ) (ν := μ) _ (((hf.comp measurable_fst).mul
          (hg_meas.comp measurable_snd)).indicator
            (measurableSet_lt measurable_snd measurable_fst)).aemeasurable
      rw [h1, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (k + 1))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hind_r : (fun r : ℝ≥0 ↦ S₁.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r)) =
          (Set.Iio s).indicator (fun r ↦ f s * (F r ^ k * f r)) := by
        ext r; by_cases hr : r < s <;> simp [S₁, hr]
      rw [hind_r, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hsub_Ioo s hs, nnvolume_restrict_Ioo_eq_Ioc',
        lintegral_const_mul _ hg_meas, ← mul_assoc, mul_comm _ (f s), mul_assoc, ← hF_pow s,
        mul_comm (f s)]
    have hterm₂ : ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        ∫⁻ r in Set.Ioc t u, F r ^ (k + 1) * f r ∂nnvolume := by
      have h2 : ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
          ∫⁻ r, ∫⁻ s, S₂.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r) ∂μ ∂μ := by
        rw [← lintegral_indicator hS₂]
        exact lintegral_prod_symm (μ := μ) (ν := μ) _ (((hf.comp measurable_fst).mul
          (hg_meas.comp measurable_snd)).indicator hS₂).aemeasurable
      rw [h2]; refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hind_s : (fun s : ℝ≥0 ↦ S₂.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r)) =
          (Set.Iio r).indicator (fun s ↦ f s * (F r ^ k * f r)) := by
        ext s; by_cases hs : s < r <;> simp [S₂, hs]
      rw [hind_s, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hsub_Ioo r hr, nnvolume_restrict_Ioo_eq_Ioc',
        lintegral_mul_const _ hf]
      change F r * (F r ^ k * f r) = F r ^ (k + 1) * f r; rw [← mul_assoc, ← pow_succ']
    have hfin : (∫⁻ s in Set.Ioc t u, f s ∂nnvolume) ^ (k + 2) =
        ((k + 2 : ℕ) : ℝ≥0∞) * ∫⁻ s in Set.Ioc t u, F s ^ (k + 1) * f s ∂nnvolume := by
      rw [hprod_eq, hsplit, mul_add, hterm₁, hterm₂, ← one_add_mul]
      congr 1; norm_cast; omega
    simpa [F, add_assoc] using hfin.symm

private lemma lintegral_iterated_Ioc_div (k : ℕ) (t u : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s in Set.Ioc t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k / (k.factorial : ℝ≥0∞) *
        f s ∂nnvolume =
      (∫⁻ s in Set.Ioc t u, f s ∂nnvolume) ^ (k + 1) / ((k + 1).factorial : ℝ≥0∞) := by
  have hk0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k.factorial
  have hk1_0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk1_top : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (k + 1)
  have hfac : ((k + 1).factorial : ℝ≥0∞) = (k.factorial : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.factorial_succ, mul_comm]; norm_cast
  have hpull : ∫⁻ s in Set.Ioc t u,
        (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k / (k.factorial : ℝ≥0∞) * f s ∂nnvolume =
      (k.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ s in Set.Ioc t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hk0)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm ((_ : ℝ≥0∞) ^ k) (k.factorial : ℝ≥0∞)⁻¹, mul_assoc]
  have hdiv : ∫⁻ s in Set.Ioc t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume =
      (∫⁻ s in Set.Ioc t u, f s ∂nnvolume) ^ (k + 1) / ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [← lintegral_iterated_Ioc k t u hf, mul_comm ((k + 1 : ℕ) : ℝ≥0∞), div_eq_mul_inv,
      mul_assoc, ENNReal.mul_inv_cancel hk1_0 hk1_top, mul_one]
  rw [hpull, hdiv, div_eq_mul_inv, div_eq_mul_inv, hfac,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hk_top)]; ring

private lemma lintegral_Ioc_mul_Ioc_swap (t T : ℝ≥0) {g h : ℝ≥0 → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ s in Set.Ioc t T, g s * ∫⁻ r in Set.Ioc s T, h r ∂nnvolume ∂nnvolume) =
      ∫⁻ r in Set.Ioc t T, (∫⁻ s in Set.Ioc t r, g s ∂nnvolume) * h r ∂nnvolume := by
  let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun s r ↦ if s < r then g s * h r else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hg.comp measurable_fst).mul (hh.comp measurable_snd)) measurable_const
  have hLHS : (∫⁻ s in Set.Ioc t T, g s * ∫⁻ r in Set.Ioc s T, h r ∂nnvolume ∂nnvolume) =
      ∫⁻ s in Set.Ioc t T, ∫⁻ r in Set.Ioc t T, K s r ∂nnvolume ∂nnvolume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hind : (fun r : ℝ≥0 ↦ K s r) = (Set.Ioi s).indicator (fun r ↦ g s * h r) := by
      ext r; by_cases hr : s < r <;> simp [K, hr]
    have hset1 : Set.Ioi s ∩ Set.Ioc t T = Set.Ioc s T := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans h1, h2⟩⟩
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset1, lintegral_const_mul _ hh]
  rw [hLHS, lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioc t T))
    (ν := nnvolume.restrict (Set.Ioc t T)) hK_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hind : (fun s : ℝ≥0 ↦ K s r) = (Set.Iio r).indicator (fun s ↦ g s * h r) := by
    ext s; by_cases hs : s < r <;> simp [K, hs]
  have hset2 : Set.Iio r ∩ Set.Ioc t T = Set.Ioo t r := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr.2⟩⟩
  rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    hset2, nnvolume_restrict_Ioo_eq_Ioc', lintegral_mul_const _ hg]

section InductionHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_setIntegral_Ioc_left {f : ℝ≥0 → Ω → ℝ}
    (hf : Measurable (Function.uncurry f)) (t T : ℝ≥0) :
    Measurable (fun ω ↦ ∫ s in Set.Ioc t T, f s ω ∂nnvolume) := by
  have hEq (ω : Ω) : (∫ s in Set.Ioc t T, f s ω ∂nnvolume) =
      ∫ s : ℝ≥0, (if t < s ∧ s ≤ T then f s ω else 0) ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : t < s ∧ s ≤ T <;> simp [Set.mem_Ioc, hs]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)) hf
    measurable_const).stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_deltaA_Ioc_joint {a : ℝ≥0 → Ω → ℝ}
    (ha : Measurable (Function.uncurry a)) (t : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × Ω ↦ ∫⁻ u in Set.Ioc t p.1, ENNReal.ofReal (a u p.2) ∂nnvolume) := by
  have hEq (p : ℝ≥0 × Ω) : (∫⁻ u in Set.Ioc t p.1, ENNReal.ofReal (a u p.2) ∂nnvolume) =
      ∫⁻ u : ℝ≥0, (if t < u ∧ u ≤ p.1 then ENNReal.ofReal (a u p.2) else 0) ∂nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun u ↦ ?_
    by_cases hu : t < u ∧ u ≤ p.1
    · rw [Set.indicator_of_mem hu, ite_eq_left hu]
    · rw [Set.indicator_of_notMem hu, ite_eq_right hu]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
    (ENNReal.continuous_ofReal.measurable.comp
      (ha.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    measurable_const).lintegral_prod_right'

private lemma measurable_deltaA_Ioc_adapted {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) (t s : ℝ≥0) :
    Measurable[ℱ s] (fun ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) := by
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun u ω ↦ if t < u then ENNReal.ofReal (a u ω) else 0
  have hF_prog : IsProgressive ℱ F := fun U ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))
      (ENNReal.continuous_ofReal.measurable.comp (ha_prog U)) measurable_const
  have hEq (ω : Ω) : (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) =
      ∫⁻ u in Set.Iic s, F u ω ∂nnvolume := by
    have hind : (fun u : ℝ≥0 ↦ F u ω) =
        (Set.Ioi t).indicator (fun u ↦ ENNReal.ofReal (a u ω)) := by
      ext u; by_cases hu : t < u <;> simp [F, hu]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Iic]
  simp_rw [hEq]; exact (hF_prog.adapted_setLIntegral_Iic nnvolume) s

private lemma lintegral_mul_le_of_le_condExp_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    {x f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hle : x ≤ᵐ[P] P[f | m]) :
    ∫⁻ ω, w ω * ENNReal.ofReal (x ω) ∂P ≤ ∫⁻ ω, w ω * ENNReal.ofReal (f ω) ∂P := by
  classical
  have hcond_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (.of_forall hf_nn)
  refine (lintegral_mono_ae (hle.mono fun ω hω ↦
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hω) zero_le)).trans ?_
  have hce_aem : AEMeasurable (fun a ↦ ENNReal.ofReal (P[f | m] a)) P :=
    ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
      (stronglyMeasurable_condExp.measurable.mono hm le_rfl).aemeasurable
  have hf_aem : AEMeasurable (fun a ↦ ENNReal.ofReal (f a)) P :=
    ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable hf_int.aemeasurable
  have hsf (g : @SimpleFunc Ω m ℝ≥0∞) :
      ∫⁻ ω, g ω * ENNReal.ofReal (P[f | m] ω) ∂P = ∫⁻ ω, g ω * ENNReal.ofReal (f ω) ∂P := by
    let : MeasurableSpace Ω := m
    refine SimpleFunc.induction (motive := fun g : SimpleFunc Ω ℝ≥0∞ ↦
        ∫⁻ ω, g ω * ENNReal.ofReal (P[f | m] ω) ∂P = ∫⁻ ω, g ω * ENNReal.ofReal (f ω) ∂P)
      (fun c A hA ↦ ?_) (fun g₁ g₂ _ h₁ h₂ ↦ ?_) g
    · have hind (h : Ω → ℝ≥0∞) : (fun ω ↦ (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c)
          (SimpleFunc.const Ω 0)) ω * h ω) = A.indicator (fun ω ↦ c * h ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      rw [hind, hind, lintegral_indicator (hm _ hA), lintegral_indicator (hm _ hA),
        lintegral_const_mul'' _ (f := fun a ↦ ENNReal.ofReal (P[f | m] a)) hce_aem.restrict,
        lintegral_const_mul'' _ (f := fun a ↦ ENNReal.ofReal (f a)) hf_aem.restrict,
        ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae hcond_nn),
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (.of_forall hf_nn),
        setIntegral_condExp hm hf_int hA]
    · simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      rw [lintegral_add_left' (f := fun ω ↦ g₁ ω * ENNReal.ofReal (P[f | m] ω))
          ((g₁.measurable.mono hm le_rfl).aemeasurable.mul hce_aem),
        lintegral_add_left' (f := fun ω ↦ g₁ ω * ENNReal.ofReal (f ω))
          ((g₁.measurable.mono hm le_rfl).aemeasurable.mul hf_aem), h₁, h₂]
  have heapprox_mono : Monotone (@SimpleFunc.eapprox Ω m w) := by
    let : MeasurableSpace Ω := m; exact SimpleFunc.monotone_eapprox w
  have hsup_eq (h : Ω → ℝ) : (fun ω ↦ w ω * ENNReal.ofReal (h ω)) =
      fun ω ↦ ⨆ n : ℕ, (@SimpleFunc.eapprox Ω m w n) ω * ENNReal.ofReal (h ω) := by
    ext ω; conv_lhs => rw [← @SimpleFunc.iSup_eapprox_apply Ω m w hw ω]
    rw [ENNReal.iSup_mul]
  have heq_sup (h : Ω → ℝ) (hh : AEMeasurable (fun a ↦ ENNReal.ofReal (h a)) P) :
      ∫⁻ ω, w ω * ENNReal.ofReal (h ω) ∂P =
        ⨆ n : ℕ, ∫⁻ ω, (@SimpleFunc.eapprox Ω m w n) ω * ENNReal.ofReal (h ω) ∂P := by
    rw [hsup_eq h]
    exact lintegral_iSup'
      (f := fun n ω ↦ (@SimpleFunc.eapprox Ω m w n) ω * ENNReal.ofReal (h ω))
      (fun n ↦ ((@SimpleFunc.eapprox Ω m w n).measurable.mono hm le_rfl).aemeasurable.mul hh)
      (.of_forall fun ω n k hnk ↦ mul_le_mul_of_nonneg_right (heapprox_mono hnk ω) zero_le)
  rw [heq_sup _ hce_aem, heq_sup _ hf_aem]
  exact le_of_eq (iSup_congr fun n ↦ hsf (@SimpleFunc.eapprox Ω m w n))

private lemma ofReal_tail_bdd_ae {P : Measure Ω} {T c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    {a x : ℝ≥0 → Ω → ℝ} (ha_nn : ∀ t ω, 0 ≤ a t ω) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    (ha_meas : Measurable (Function.uncurry a)) (hx_meas : Measurable (Function.uncurry x))
    (hx_ae : ∀ᵐ ω ∂P,
      ∫⁻ s in Set.Ioc 0 T.toNNReal, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume < ⊤)
    (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (c + l * ∫ u in Set.Ioc s T.toNNReal, a u ω * x u ω ∂nnvolume) =
      ENNReal.ofReal c +
        ENNReal.ofReal l *
          ∫⁻ u in Set.Ioc s T.toNNReal, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume := by
  filter_upwards [hx_ae] with ω hω
  have hion : IntegrableOn (fun u ↦ a u ω * x u ω) (Set.Ioc s T.toNNReal) nnvolume := by
    refine ⟨((ha_meas.mul hx_meas).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict, ?_⟩
    refine (lintegral_mono fun u ↦ ?_).trans_lt (lt_of_le_of_lt
      (lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)) hω)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (ha_nn u ω) (hx_nn u ω))]
  rw [ENNReal.ofReal_add hc (mul_nonneg hl (setIntegral_nonneg measurableSet_Ioc
      fun u _ ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))),
    ENNReal.ofReal_mul hl, ofReal_integral_eq_lintegral_ofReal hion
      (.of_forall fun u ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))]

private lemma inductive_bdd_step_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    (hY_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ c + l *
      ∫ u in Set.Ioc s T, a u ω * x u ω ∂nnvolume) P)
    (hx_ae : ∀ᵐ ω ∂P, ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume < ⊤)
    (hle : ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, a s ω' * x s ω' ∂nnvolume | ℱ t] ω)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
    ∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in Set.Ioc t T,
      (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) ^ (n - 1) /
        ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal c * ((ENNReal.ofReal l * ∫⁻ u in Set.Ioc t T,
        ENNReal.ofReal (a u ω) ∂nnvolume) ^ n / (n.factorial : ℝ≥0∞)) ∂P +
      ∫⁻ ω in E, (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ u in Set.Ioc t T,
        (∫⁻ r in Set.Ioc t u, ENNReal.ofReal (a r ω) ∂nnvolume) ^ n /
          (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a u ω * x u ω) ∂nnvolume ∂P := by
  classical
  let ΔA : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume
  let ΔAT : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ u in Set.Ioc t T, ENNReal.ofReal (a u ω) ∂nnvolume
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ if ω ∈ E ∧ s ≤ T then
    (ENNReal.ofReal l) ^ n * ((ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞)) *
      ENNReal.ofReal (a s ω) else 0
  have hΔA_joint := measurable_deltaA_Ioc_joint ha_prog.measurable t
  have hW_joint : Measurable (Function.uncurry W) := by
    change Measurable fun p : ℝ≥0 × Ω ↦ if p.2 ∈ E ∧ p.1 ≤ T then
      (ENNReal.ofReal l) ^ n * ((Function.uncurry ΔA p) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞)) *
        ENNReal.ofReal (Function.uncurry a p) else 0
    exact Measurable.ite (((ℱ.le t _ hE).preimage measurable_snd).inter
      (measurableSet_le measurable_fst measurable_const))
      ((measurable_const.mul ((hΔA_joint.pow_const _).div_const _)).mul
        (ENNReal.continuous_ofReal.measurable.comp ha_prog.measurable)) measurable_const
  let Y (s : ℝ≥0) (ω : Ω) : ℝ := c + l * ∫ u in Set.Ioc s T, a u ω * x u ω ∂nnvolume
  have hY_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ Y s ω := add_nonneg hc (mul_nonneg hl
    (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω)))
  have hR_rew : (∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in Set.Ioc t T,
        (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω)
          ∂nnvolume ∂P) =
      ∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal (x s ω) ∂P ∂nnvolume := by
    rw [← lintegral_indicator (ℱ.le t _ hE)]
    have h_ind : E.indicator (fun ω ↦ (ENNReal.ofReal l) ^ n * ∫⁻ s in Set.Ioc t T,
        (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω)
          ∂nnvolume) = fun ω ↦ ∫⁻ s in Set.Ioc t T, W s ω * ENNReal.ofReal (x s ω) ∂nnvolume := by
      ext ω; by_cases hω : ω ∈ E
      · have h_meas : Measurable (fun s ↦ (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
            ENNReal.ofReal (a s ω * x s ω)) :=
          (((hΔA_joint.comp (measurable_id.prodMk measurable_const)).pow_const _).div_const _).mul
            (ENNReal.continuous_ofReal.measurable.comp
              ((ha_prog.measurable.mul hx_prog.measurable).comp
                (measurable_id.prodMk measurable_const)))
        rw [Set.indicator_of_mem hω, ← lintegral_const_mul _ h_meas]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        dsimp only [W]; rw [ite_eq_left ⟨hω, hs.2⟩, ENNReal.ofReal_mul (ha_nn s ω)]; ring
      · simp [W, hω]
    rw [h_ind]; exact lintegral_lintegral_swap (μ := P) (ν := nnvolume.restrict (Set.Ioc t T))
      ((hW_joint.mul (ENNReal.continuous_ofReal.measurable.comp hx_prog.measurable)).comp
        measurable_swap).aemeasurable
  have hR_pull : (∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal (x s ω) ∂P ∂nnvolume) ≤
      ∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P ∂nnvolume := by
    refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)
    have hWs : Measurable[ℱ s] (W s) := Measurable.ite
      ((ℱ.mono hs.1.le _ hE).inter (MeasurableSet.const (s ≤ T)))
      ((measurable_const.mul (((measurable_deltaA_Ioc_adapted ha_prog t s).pow_const _).div_const
        _)).mul (ENNReal.continuous_ofReal.measurable.comp (ha_prog.adapted s))) measurable_const
    exact lintegral_mul_le_of_le_condExp_bdd (ℱ.le s) hWs (hY_nn s) (hY_int s) (hle s hs.2)
  have hsplit : (∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P ∂nnvolume) =
      (∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal c ∂P ∂nnvolume) +
        ∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P ∂nnvolume := by
    have hae_base := ofReal_tail_bdd_ae (T := (T : ℝ)) hc hl ha_nn hx_nn ha_prog.measurable
      hx_prog.measurable (by simpa only [Real.toNNReal_coe] using hx_ae)
    have hinner (s : ℝ≥0) : ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P =
        (∫⁻ ω, W s ω * ENNReal.ofReal c ∂P) + ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P := by
      have hae_mul : (fun ω ↦ W s ω * ENNReal.ofReal (Y s ω)) =ᵐ[P] fun ω ↦
          W s ω * ENNReal.ofReal c + W s ω * (ENNReal.ofReal l *
            ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) :=
        (hae_base s).mono fun ω hω ↦ by
          dsimp only [Y]; rw [Real.toNNReal_coe] at hω; rw [hω, mul_add]
      rw [lintegral_congr_ae hae_mul]
      exact lintegral_add_left ((hW_joint.comp (measurable_const.prodMk measurable_id)).mul
        measurable_const) _
    simp_rw [hinner]
    exact lintegral_add_left ((hW_joint.mul measurable_const).lintegral_prod_right') _
  have hterm1 : (∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * ENNReal.ofReal c ∂P ∂nnvolume) =
      ∫⁻ ω in E, ENNReal.ofReal c * ((ENNReal.ofReal l * ΔAT ω) ^ n / (n.factorial : ℝ≥0∞)) ∂P := by
    have hWc_meas : Measurable (Function.uncurry fun s ω ↦ W s ω * ENNReal.ofReal c) :=
      hW_joint.mul measurable_const
    rw [lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioc t T)) (ν := P)
      hWc_meas.aemeasurable, ← lintegral_indicator (ℱ.le t _ hE)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have ha_ω : Measurable (fun s ↦ ENNReal.ofReal (a s ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (ha_prog.measurable.comp (measurable_id.prodMk measurable_const))
      have h_meas : Measurable (fun s ↦ (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
          ENNReal.ofReal (a s ω)) :=
        (((hΔA_joint.comp (measurable_id.prodMk measurable_const)).pow_const _).div_const _).mul
          ha_ω
      have hid := lintegral_iterated_Ioc_div (n - 1) t T ha_ω
      rw [Nat.sub_add_cancel hn] at hid
      rw [Set.indicator_of_mem hω, show (∫⁻ s in Set.Ioc t T, W s ω * ENNReal.ofReal c ∂nnvolume) =
          (ENNReal.ofReal c * (ENNReal.ofReal l) ^ n) * ∫⁻ s in Set.Ioc t T,
            (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω) ∂nnvolume by
          rw [← lintegral_const_mul _ h_meas]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          dsimp only [W]; rw [ite_eq_left ⟨hω, hs.2⟩]; ring]
      change (ENNReal.ofReal c * ENNReal.ofReal l ^ n) * _ = _
      rw [hid]; dsimp only [ΔAT]; rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
    · simp [W, hω]
  have hterm2 : (∫⁻ s in Set.Ioc t T, ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P ∂nnvolume) =
      ∫⁻ ω in E, (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ u in Set.Ioc t T,
        (ΔA u ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a u ω * x u ω) ∂nnvolume ∂P := by
    have h_tail_joint : Measurable (fun p : ℝ≥0 × Ω ↦
        ∫⁻ u in Set.Ioc p.1 T, ENNReal.ofReal (a u p.2 * x u p.2) ∂nnvolume) := by
      have hEq (p : ℝ≥0 × Ω) : (∫⁻ u in Set.Ioc p.1 T, ENNReal.ofReal (a u p.2 * x u p.2)
          ∂nnvolume) = ∫⁻ u : ℝ≥0, (if p.1 < u ∧ u ≤ T then
            ENNReal.ofReal (a u p.2 * x u p.2) else 0) ∂nnvolume := by
        rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun u ↦ ?_
        by_cases hu : p.1 < u ∧ u ≤ T
        · rw [Set.indicator_of_mem hu, ite_eq_left hu]
        · rw [Set.indicator_of_notMem hu, ite_eq_right hu]
      simp_rw [hEq]
      exact (Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst)
        measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
        (ENNReal.continuous_ofReal.measurable.comp ((ha_prog.measurable.mul hx_prog.measurable).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
        measurable_const).lintegral_prod_right'
    have hWtail_meas : Measurable (Function.uncurry fun s ω ↦ W s ω * (ENNReal.ofReal l *
        ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume)) :=
      hW_joint.mul (measurable_const.mul h_tail_joint)
    rw [lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioc t T)) (ν := P)
      hWtail_meas.aemeasurable, ← lintegral_indicator (ℱ.le t _ hE)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      let g : ℝ≥0 → ℝ≥0∞ := fun s ↦ (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
        ENNReal.ofReal (a s ω)
      let h : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (a u ω * x u ω)
      have ha_ω : Measurable (fun s ↦ ENNReal.ofReal (a s ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (ha_prog.measurable.comp (measurable_id.prodMk measurable_const))
      have hg_meas : Measurable g :=
        (((hΔA_joint.comp (measurable_id.prodMk measurable_const)).pow_const _).div_const _).mul
          ha_ω
      have hh_meas : Measurable h := ENNReal.continuous_ofReal.measurable.comp
        ((ha_prog.measurable.mul hx_prog.measurable).comp (measurable_id.prodMk measurable_const))
      have h_eq_Ioc : (∫⁻ s in Set.Ioc t T, W s ω * (ENNReal.ofReal l *
            ∫⁻ u in Set.Ioc s T, h u ∂nnvolume) ∂nnvolume) =
          (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in Set.Ioc t T, g s *
            ∫⁻ u in Set.Ioc s T, h u ∂nnvolume ∂nnvolume := by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        dsimp only [W, g]; rw [ite_eq_left ⟨hω, hs.2⟩, pow_succ]; ring
      rw [h_eq_Ioc, lintegral_Ioc_mul_Ioc_swap t T hg_meas hh_meas]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hid := lintegral_iterated_Ioc_div (n - 1) t u ha_ω
      rw [Nat.sub_add_cancel hn] at hid
      dsimp only [g, ΔA]; rw [hid]
    · simp [W, hω]
  exact hR_rew.trans_le (hR_pull.trans_eq (by rw [hsplit, hterm1, hterm2]))

private lemma inductive_bdd_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    (hY_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ c + l *
      ∫ u in Set.Ioc s T, a u ω * x u ω ∂nnvolume) P)
    (hx_ae : ∀ᵐ ω ∂P, ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal (a u ω * x u ω) ∂nnvolume < ⊤)
    (hle : ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, a s ω' * x s ω' ∂nnvolume | ℱ t] ω)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0) (ht : t ≤ T) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
    ∫⁻ ω in E, ENNReal.ofReal (x t ω) ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal c * ∑ k ∈ Finset.range n,
          (ENNReal.ofReal l * ∫⁻ u in Set.Ioc t T, ENNReal.ofReal (a u ω) ∂nnvolume) ^ k /
            (k.factorial : ℝ≥0∞) ∂P +
        ∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in Set.Ioc t T,
          (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) ^ (n - 1) /
            ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, pow_one, tsub_self, one_mul]
    let Yt : Ω → ℝ := fun ω ↦ c + l * ∫ s in Set.Ioc t T, a s ω * x s ω ∂nnvolume
    have hYt_nn : ∀ ω, 0 ≤ Yt ω := fun ω ↦ add_nonneg hc (mul_nonneg hl
      (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ mul_nonneg (ha_nn s ω) (hx_nn s ω)))
    have hind_meas : Measurable[ℱ t] (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      let : MeasurableSpace Ω := ℱ t; exact measurable_const.indicator hE
    have h1 := lintegral_mul_le_of_le_condExp_bdd (ℱ.le t) hind_meas hYt_nn (hY_int t) (hle t ht)
    have hind_eq (f : Ω → ℝ) : ∫⁻ ω, E.indicator (fun _ ↦ 1) ω * ENNReal.ofReal (f ω) ∂P =
        ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂P := by
      rw [← lintegral_indicator (ℱ.le t _ hE)]
      refine lintegral_congr fun ω ↦ ?_; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hind_eq, hind_eq] at h1
    have hae_base := ofReal_tail_bdd_ae (T := (T : ℝ)) hc hl ha_nn hx_nn ha_prog.measurable
      hx_prog.measurable (by simpa only [Real.toNNReal_coe] using hx_ae) t
    simp only [Real.toNNReal_coe] at hae_base
    exact h1.trans_eq ((lintegral_congr_ae (ae_restrict_of_ae hae_base)).trans
      (lintegral_add_left measurable_const _))
  | succ n hn ih =>
    have hstep := inductive_bdd_step_succ hc hl ha_prog ha_nn hx_prog hx_nn hY_int hx_ae hle
      n hn t hE
    refine ih.trans (le_trans (add_le_add_right hstep _) ?_)
    rw [← add_assoc]; refine add_le_add (le_of_eq ?_) le_rfl
    have hf1 : Measurable (fun ω ↦ ENNReal.ofReal c * ∑ k ∈ Finset.range n,
        (ENNReal.ofReal l * ∫⁻ u in Set.Ioc t T, ENNReal.ofReal (a u ω) ∂nnvolume) ^ k /
          (k.factorial : ℝ≥0∞)) :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ((measurable_const.mul
        ((measurable_deltaA_Ioc_joint ha_prog.measurable t).comp
          (measurable_const.prodMk measurable_id))).pow_const _).div_const _)
    rw [← lintegral_add_left hf1]
    exact setLIntegral_congr_fun (ℱ.le t _ hE) fun ω _ ↦ by rw [Finset.sum_range_succ, mul_add]

private lemma tsum_pow_div_factorial_eq_erealExp' (y : ℝ≥0∞) :
    (∑' k : ℕ, y ^ k / (k.factorial : ℝ≥0∞)) = EReal.exp (y : EReal) := by
  cases y using ENNReal.recTopCoe with
  | top =>
    rw [EReal.coe_ennreal_top, EReal.exp_top, eq_top_iff]
    exact le_trans (by simp) (le_tsum (f := fun k : ℕ ↦ (⊤ : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)) 1)
  | coe r =>
    rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left r.coe_nonneg,
      EReal.exp_coe]
    have hhs : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp r) :=
      Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    refine (tsum_congr fun k ↦ ?_).trans
      (hhs.tsum_eq ▸ (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable).symm)
    rw [← ENNReal.ofReal_pow r.coe_nonneg, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]

private lemma isProgressive_restrict_Iic {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {f : ℝ≥0 → Ω → ℝ}
    (hf : IsProgressive ℱ f) :
    IsProgressive ℱ (fun t ω ↦ if t ≤ T then max (f t ω) 0 else 0) := fun U ↦ by
  let : MeasurableSpace Ω := ℱ U
  have hmeas_le : MeasurableSet {p : Set.Iic U × Ω | (p.1 : ℝ≥0) ≤ T} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  exact Measurable.ite hmeas_le ((hf U).max measurable_const) measurable_const

private lemma lintegral_Ioc_pos_nonneg {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ t ≤ T, ∀ ω, 0 ≤ f t ω) {s : ℝ≥0} (_hs : s ≤ T) (ω : Ω) :
    ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (if u ≤ T then max (f u ω) 0 else 0) ∂nnvolume =
      ∫⁻ u in Set.Ioc s T, ENNReal.ofReal (f u ω) ∂nnvolume :=
  setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [ite_eq_left hu.2, max_eq_left (hf u hu.2 ω)]

end InductionHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Bounded-Horizon $L^1$ Stochastic Gronwall Inequality**: on any probability space
`(Ω, mΩ, P)` with arbitrary filtration `ℱ`, fix `T : ℝ≥0` and constants `0 ≤ c`, `0 ≤ l`,
`0 ≤ M`. If `a, x` are `ℱ`-progressively measurable and nonnegative on `[0, T]` with
`∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal M` `P`-a.s.,
`∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P < ⊤`, and
`x t ≤ᵐ[P] P[c + l * ∫ s in Set.Ioc t T, a s · * x s · ∂nnvolume | ℱ t]` for every `t ≤ T`,
then `x t ≤ᵐ[P] fun ω ↦ c * P[fun ω' ↦ Real.exp (l * ∫ s in Set.Ioc t T, a s ω' ∂nnvolume) | ℱ t] ω`
for every `t ≤ T`. -/
theorem stochastic_gronwall_bounded_horizon {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {c l M : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hM : 0 ≤ M)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ≤ T, ∀ ω, 0 ≤ a t ω)
    (ha_bdd : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal M)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ≤ T, ∀ ω, 0 ≤ x t ω)
    (hx_int : ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P < ⊤)
    (hle : ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, a s ω' * x s ω' ∂nnvolume | ℱ t] ω) :
    ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ c * P[fun ω' ↦ Real.exp (l *
      ∫ s in Set.Ioc t T, a s ω' ∂nnvolume) | ℱ t] ω := by
  let a' : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then max (a s ω) 0 else 0
  let x' : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then max (x s ω) 0 else 0
  have ha'_prog : IsProgressive ℱ a' := isProgressive_restrict_Iic T ha_prog
  have hx'_prog : IsProgressive ℱ x' := isProgressive_restrict_Iic T hx_prog
  have ha'_nn : ∀ s ω, 0 ≤ a' s ω := fun s ω ↦ by
    dsimp only [a']; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hx'_nn : ∀ s ω, 0 ≤ x' s ω := fun s ω ↦ by
    dsimp only [x']; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have ha'_eq (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : a' s ω = a s ω := by
    dsimp only [a']; rw [ite_eq_left hs, max_eq_left (ha_nn s hs ω)]
  have hx'_eq (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : x' s ω = x s ω := by
    dsimp only [x']; rw [ite_eq_left hs, max_eq_left (hx_nn s hs ω)]
  have hax_eq (t : ℝ≥0) (ω : Ω) :
      ∫ s in Set.Ioc t T, a' s ω * x' s ω ∂nnvolume =
        ∫ s in Set.Ioc t T, a s ω * x s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ha'_eq s hs.2, hx'_eq s hs.2]
  have ha_int_eq (t : ℝ≥0) (ω : Ω) :
      ∫ s in Set.Ioc t T, a' s ω ∂nnvolume = ∫ s in Set.Ioc t T, a s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ha'_eq s hs.2 ω
  have hle' : ∀ t ≤ T, x' t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, a' s ω' * x' s ω' ∂nnvolume | ℱ t] ω := fun t ht ↦ by
    filter_upwards [hle t ht] with ω hω
    simpa only [hx'_eq t ht ω, hax_eq t] using hω
  have ha_bdd' : ∀ᵐ ω ∂P,
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω) ∂nnvolume ≤ ENNReal.ofReal M :=
    ha_bdd.mono fun ω hω ↦ by
      simpa only [a', lintegral_Ioc_pos_nonneg ha_nn zero_le ω] using hω
  have hx_int' : ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume ∂P < ⊤ := by
    refine (lintegral_mono fun ω ↦ ?_).trans_lt hx_int
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    rw [ha'_eq s hs.2, hx'_eq s hs.2]
  have hI_meas : Measurable (fun ω ↦
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume) :=
    (measurable_deltaA_Ioc_joint (a := fun s ω ↦ a' s ω * x' s ω)
      (ha'_prog.measurable.mul hx'_prog.measurable) 0).comp (measurable_const.prodMk measurable_id)
  have hx_ae' : ∀ᵐ ω ∂P,
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume < ⊤ :=
    ae_lt_top hI_meas hx_int'.ne
  have hY_int (s : ℝ≥0) : Integrable (fun ω ↦ c + l *
      ∫ u in Set.Ioc s T, a' u ω * x' u ω ∂nnvolume) P := by
    refine (integrable_const c).add (Integrable.const_mul ⟨?_, ?_⟩ l)
    · exact (measurable_setIntegral_Ioc_left
        (ha'_prog.measurable.mul hx'_prog.measurable) s T).aestronglyMeasurable
    · refine (lintegral_mono fun ω ↦ ?_).trans_lt hx_int'
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
        fun u _ ↦ mul_nonneg (ha'_nn u ω) (hx'_nn u ω))]
      by_cases hi : IntegrableOn (fun u ↦ a' u ω * x' u ω) (Set.Ioc s T) nnvolume
      · rw [ofReal_integral_eq_lintegral_ofReal hi
          (.of_forall fun u ↦ mul_nonneg (ha'_nn u ω) (hx'_nn u ω))]
        exact lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)
      · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
  intro t ht
  let g : Ω → ℝ := fun ω ↦ c * Real.exp (l * ∫ s in Set.Ioc t T, a' s ω ∂nnvolume)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ mul_nonneg hc (Real.exp_nonneg _)
  have hg_int : Integrable g P := by
    refine Integrable.of_bound ?_ (c * Real.exp (l * M)) ?_
    · exact (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_setIntegral_Ioc_left ha'_prog.measurable t T)))).aestronglyMeasurable
    · filter_upwards [ha_bdd'] with ω hω
      rw [Real.norm_of_nonneg (hg_nn ω)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ hl)) hc
      have ha_ion : IntegrableOn (fun s ↦ a' s ω) (Set.Ioc t T) nnvolume := by
        refine ⟨(ha'_prog.measurable.comp (measurable_id.prodMk
            measurable_const)).aestronglyMeasurable.restrict, ?_⟩
        refine (lintegral_mono fun s ↦ ?_).trans_lt
          ((lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)).trans_lt
            (hω.trans_lt ENNReal.ofReal_lt_top))
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ha'_nn s ω)]
      rw [← ENNReal.ofReal_le_ofReal_iff hM, ofReal_integral_eq_lintegral_ofReal ha_ion
        (.of_forall fun s ↦ ha'_nn s ω)]
      exact (lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)).trans hω
  have hxt_int : Integrable (x' t) P := integrable_condExp.mono'
    ((hx'_prog.adapted t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    ((hle' t ht).mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hx'_nn t ω)]; exact hω)
  let E : Set Ω := {ω | P[g | ℱ t] ω < x' t ω}
  have hE : MeasurableSet[ℱ t] E :=
    measurableSet_lt stronglyMeasurable_condExp.measurable (hx'_prog.adapted t)
  have hlint : ∫⁻ ω in E, ENNReal.ofReal (x' t ω) ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal (g ω) ∂P := by
    let ΔA : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a' u ω) ∂nnvolume
    let ΔAT : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ u in Set.Ioc t T, ENNReal.ofReal (a' u ω) ∂nnvolume
    let S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal c * ∑ k ∈ Finset.range (n + 1),
      (ENNReal.ofReal l * ΔAT ω) ^ k / (k.factorial : ℝ≥0∞)
    let R : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in Set.Ioc t T,
      (ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume
    have hS_lim : Tendsto (fun n ↦ ∫⁻ ω in E, S n ω ∂P) atTop
        (𝓝 (∫⁻ ω in E, ENNReal.ofReal (g ω) ∂P)) := by
      have hS_mono : Monotone S := fun n m hnm ω ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hnm 1))) zero_le
      have hS_meas (n : ℕ) : Measurable (S n) := measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦ ((measurable_const.mul
          ((measurable_deltaA_Ioc_joint ha'_prog.measurable t).comp
            (measurable_const.prodMk measurable_id))).pow_const _).div_const _)
      have h_tends : Tendsto (fun n ↦ ∫⁻ ω in E, S n ω ∂P) atTop
          (𝓝 (⨆ n : ℕ, ∫⁻ ω in E, S n ω ∂P)) :=
        tendsto_atTop_iSup fun n m hnm ↦ lintegral_mono (hS_mono hnm)
      rw [← lintegral_iSup hS_meas hS_mono] at h_tends
      have heq_ae : ∀ᵐ ω ∂(P.restrict E), (⨆ n : ℕ, S n ω) = ENNReal.ofReal (g ω) := by
        filter_upwards [ae_restrict_of_ae ha_bdd'] with ω hω
        dsimp only [S]
        rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1),
          tsum_pow_div_factorial_eq_erealExp']
        have hΔ_fin : ΔAT ω < ⊤ :=
          (lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)).trans_lt
            (hω.trans_lt ENNReal.ofReal_lt_top)
        have ha_ion : IntegrableOn (fun s ↦ a' s ω) (Set.Ioc t T) nnvolume := by
          refine ⟨(ha'_prog.measurable.comp (measurable_id.prodMk
              measurable_const)).aestronglyMeasurable.restrict, ?_⟩
          refine (lintegral_mono fun s ↦ ?_).trans_lt hΔ_fin
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ha'_nn s ω)]
        rw [show ΔAT ω = ENNReal.ofReal (∫ s in Set.Ioc t T, a' s ω ∂nnvolume) from
            (ofReal_integral_eq_lintegral_ofReal ha_ion
              (.of_forall fun s ↦ ha'_nn s ω)).symm,
          ← ENNReal.ofReal_mul hl, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg hl (setIntegral_nonneg measurableSet_Ioc
            fun s _ ↦ ha'_nn s ω)), EReal.exp_coe, ← ENNReal.ofReal_mul hc]
      rwa [lintegral_congr_ae heq_ae] at h_tends
    have hR_lim : Tendsto (fun n ↦ ∫⁻ ω in E, R n ω ∂P) atTop (𝓝 0) := by
      have hR_bound (n : ℕ) : ∫⁻ ω in E, R n ω ∂P ≤
          (ENNReal.ofReal l * (ENNReal.ofReal (l * M)) ^ n / (n.factorial : ℝ≥0∞)) *
            ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume ∂P := by
        have hpt : ∀ᵐ ω ∂(P.restrict E), R n ω ≤
            (ENNReal.ofReal l * (ENNReal.ofReal (l * M)) ^ n / (n.factorial : ℝ≥0∞)) *
              ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume := by
          filter_upwards [ae_restrict_of_ae ha_bdd'] with ω hω
          have h_in (s : ℝ≥0) (hs : s ∈ Set.Ioc t T) :
              (ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a' s ω * x' s ω) ≤
                (ENNReal.ofReal M) ^ n / (n.factorial : ℝ≥0∞) *
                  ENNReal.ofReal (a' s ω * x' s ω) := by
            gcongr
            exact (lintegral_mono_set (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ t) hs.2)).trans hω
          calc R n ω ≤ (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in Set.Ioc t T,
                  (ENNReal.ofReal M) ^ n / (n.factorial : ℝ≥0∞) *
                    ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume := by
                dsimp only [R]
                exact mul_le_mul_of_nonneg_left
                  (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall h_in)) zero_le
            _ = (ENNReal.ofReal l * (ENNReal.ofReal (l * M)) ^ n / (n.factorial : ℝ≥0∞)) *
                  ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume := by
                rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top
                    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
                    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))),
                  ← mul_assoc, pow_succ', ENNReal.ofReal_mul hl, mul_pow, div_eq_mul_inv,
                  div_eq_mul_inv]; ring
            _ ≤ (ENNReal.ofReal l * (ENNReal.ofReal (l * M)) ^ n / (n.factorial : ℝ≥0∞)) *
                  ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a' s ω * x' s ω) ∂nnvolume := by
                gcongr; exact zero_le
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))]
        gcongr; exact Measure.restrict_le_self
      have hfac_lim : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal l * (ENNReal.ofReal (l * M)) ^ n / (n.factorial : ℝ≥0∞)) atTop (𝓝 0) := by
        have h_of : Tendsto (fun n : ℕ ↦
            ENNReal.ofReal (l * ((l * M) ^ n / (n.factorial : ℝ)))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
            simpa only [mul_zero] using
              (Real.summable_pow_div_factorial (l * M)).tendsto_atTop_zero.const_mul l)
        refine h_of.congr fun n ↦ ?_
        rw [ENNReal.ofReal_mul hl,
          ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
          ENNReal.ofReal_pow (mul_nonneg hl hM), ENNReal.ofReal_natCast, mul_div_assoc']
      have hmul_lim := ENNReal.Tendsto.mul_const hfac_lim (Or.inr hx_int'.ne)
      rw [zero_mul] at hmul_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
        (fun _ ↦ zero_le) hR_bound
    have hsum_lim := hS_lim.add hR_lim
    rw [add_zero] at hsum_lim
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim fun n ↦
      inductive_bdd_bound hc hl ha'_prog ha'_nn hx'_prog hx'_nn hY_int hx_ae' hle'
        (n + 1) (Nat.succ_pos n) t ht hE
  rw [← ofReal_integral_eq_lintegral_ofReal hxt_int.integrableOn (.of_forall fun ω ↦ hx'_nn t ω),
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (.of_forall hg_nn),
    ← setIntegral_condExp (ℱ.le t) hg_int hE] at hlint
  have h_le_int := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae_restrict
    (ae_restrict_of_ae (condExp_nonneg (.of_forall hg_nn))))).mp hlint
  have h_sub_nonpos : ∫ ω in E, (x' t ω - P[g | ℱ t] ω) ∂P ≤ 0 := by
    rw [integral_sub hxt_int.integrableOn integrable_condExp.integrableOn]; linarith
  have hE_null : P E = 0 := by
    by_contra hne
    have hpos : 0 < ∫ ω in E, (x' t - P[g | ℱ t]) ω ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ (hxt_int.sub integrable_condExp).integrableOn]
      · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono fun ω hω ↦
          ⟨Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hω)), hω⟩)
      · change ∀ᵐ ω ∂(P.restrict E), 0 ≤ (x' t - P[g | ℱ t]) ω
        exact (ae_restrict_iff' (ℱ.le t _ hE)).mpr (.of_forall fun ω hω ↦ sub_nonneg.mpr hω.le)
    exact absurd hpos (not_lt_of_ge h_sub_nonpos)
  have hmain : x' t ≤ᵐ[P] P[g | ℱ t] := by
    rw [EventuallyLE, ae_iff, show {ω | ¬ x' t ω ≤ P[g | ℱ t] ω} = E by ext; simp [E]]
    exact hE_null
  have hsm : P[fun ω' ↦ c * Real.exp (l * ∫ s in Set.Ioc t T, a' s ω' ∂nnvolume) | ℱ t] =ᵐ[P]
      fun ω ↦ c * P[fun ω' ↦ Real.exp (l * ∫ s in Set.Ioc t T, a' s ω' ∂nnvolume) | ℱ t] ω :=
    condExp_smul c _ (ℱ t)
  have ha_ce :
      P[fun ω' ↦ Real.exp (l * ∫ s in Set.Ioc t T, a' s ω' ∂nnvolume) | ℱ t] =ᵐ[P]
        P[fun ω' ↦ Real.exp (l * ∫ s in Set.Ioc t T, a s ω' ∂nnvolume) | ℱ t] :=
    condExp_congr_ae (.of_forall fun ω' ↦ by dsimp only; rw [ha_int_eq t ω'])
  filter_upwards [hmain, hsm, ha_ce] with ω hω₁ hω₂ hω₃
  rw [hx'_eq t ht ω] at hω₁
  exact hω₁.trans (by rw [hω₂, hω₃])

/-- Sup-norm variant of `PaperLib.ProbabilityTheory.stochastic_gronwall_bounded_horizon`: if
`∫⁻ ω, (⨆ t ≤ T, ENNReal.ofReal (x t ω)) ∂P < ⊤` and
`∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal M` a.s., then
`∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P < ⊤` holds automatically
and the Wang–Fan bounded-horizon inequality follows. -/
theorem stochastic_gronwall_bounded_horizon_of_sup {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {c l M : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hM : 0 ≤ M)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ≤ T, ∀ ω, 0 ≤ a t ω)
    (ha_bdd : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal M)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ≤ T, ∀ ω, 0 ≤ x t ω)
    (hx_sup : ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (x t ω)) ∂P < ⊤)
    (hle : ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, a s ω' * x s ω' ∂nnvolume | ℱ t] ω) :
    ∀ t ≤ T, x t ≤ᵐ[P] fun ω ↦ c * P[fun ω' ↦ Real.exp (l *
      ∫ s in Set.Ioc t T, a s ω' ∂nnvolume) | ℱ t] ω := by
  let Sup (ω : Ω) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (x t ω)
  let M' : ℝ := M + 1
  have hM'_pos : 0 < ENNReal.ofReal M' := ENNReal.ofReal_pos.mpr (by linarith)
  have hx_int : ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P < ⊤ := by
    have hpt : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ≤
        ENNReal.ofReal M' * Sup ω := by
      filter_upwards [ha_bdd] with ω hω
      rcases eq_or_lt_of_le (le_top : Sup ω ≤ ⊤) with hsup | hsup
      · rw [hsup, ENNReal.mul_top hM'_pos.ne']; exact le_top
      · calc ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω * x s ω) ∂nnvolume
              ≤ ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) * Sup ω ∂nnvolume := by
                refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)
                rw [ENNReal.ofReal_mul (ha_nn s hs.2 ω)]
                exact mul_le_mul_of_nonneg_left
                  (le_iSup_of_le s (le_iSup_of_le hs.2 le_rfl)) zero_le
            _ = (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s ω) ∂nnvolume) * Sup ω :=
                lintegral_mul_const' _ _ hsup.ne
            _ ≤ ENNReal.ofReal M' * Sup ω :=
                mul_le_mul_of_nonneg_right (hω.trans (ENNReal.ofReal_le_ofReal (by linarith)))
                  zero_le
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const_mul' (ENNReal.ofReal M') Sup ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx_sup
  exact stochastic_gronwall_bounded_horizon hc hl hM ha_prog ha_nn ha_bdd hx_prog hx_nn
    hx_int hle

end BoundedHorizonStochastic

/-! ### Section 3: Deterministic backward Gronwall inequalities -/

section DeterministicBackward

/-- **Deterministic Backward Gronwall Inequality (`ℝ≥0`, `Set.Ioc`)**: if `a, x : ℝ≥0 → ℝ` are
measurable and nonnegative on `[0, T]` with `a` and `a * x` integrable on `Set.Ioc 0 T` and
`x t ≤ c + l * ∫ s in Set.Ioc t T, a s * x s ∂nnvolume` for all `t ≤ T` (`0 ≤ c`, `0 ≤ l`), then
`x t ≤ c * Real.exp (l * ∫ s in Set.Ioc t T, a s ∂nnvolume)` for all `t ≤ T`. -/
theorem backward_gronwall_le_mul_exp {T : ℝ≥0} {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    {a x : ℝ≥0 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ t ≤ T, 0 ≤ a t)
    (ha_int : IntegrableOn a (Set.Ioc 0 T) nnvolume)
    (hx_meas : Measurable x) (hx_nn : ∀ t ≤ T, 0 ≤ x t)
    (hax_int : IntegrableOn (fun s ↦ a s * x s) (Set.Ioc 0 T) nnvolume)
    (hle : ∀ t ≤ T, x t ≤ c + l * ∫ s in Set.Ioc t T, a s * x s ∂nnvolume) :
    ∀ t ≤ T, x t ≤ c * Real.exp (l * ∫ s in Set.Ioc t T, a s ∂nnvolume) := by
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
  let P : Measure Unit := Measure.dirac ()
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let aU : ℝ≥0 → Unit → ℝ := fun s _ ↦ a s
  let xU : ℝ≥0 → Unit → ℝ := fun s _ ↦ x s
  have ha_prog : IsProgressive ℱ aU :=
    fun _ ↦ ha_meas.comp (measurable_subtype_coe.comp measurable_fst)
  have hx_prog : IsProgressive ℱ xU :=
    fun _ ↦ hx_meas.comp (measurable_subtype_coe.comp measurable_fst)
  let M : ℝ := ∫ s in Set.Ioc 0 T, a s ∂nnvolume
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ha_nn s hs.2
  have ha_lint_eq : ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s) ∂nnvolume = ENNReal.ofReal M :=
    (ofReal_integral_eq_lintegral_ofReal ha_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ ha_nn s hs.2))).symm
  have hax_lint_eq : ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (a s * x s) ∂nnvolume =
      ENNReal.ofReal (∫ s in Set.Ioc 0 T, a s * x s ∂nnvolume) :=
    (ofReal_integral_eq_lintegral_ofReal hax_int ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun s hs ↦ mul_nonneg (ha_nn s hs.2) (hx_nn s hs.2)))).symm
  have ha_bdd : ∀ᵐ ω ∂P,
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (aU s ω) ∂nnvolume ≤ ENNReal.ofReal M :=
    .of_forall fun _ ↦ ha_lint_eq.le
  have hx_int : ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (aU s ω * xU s ω) ∂nnvolume ∂P < ⊤ := by
    rw [show (fun ω : Unit ↦ ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (aU s ω * xU s ω) ∂nnvolume) =
        fun _ ↦ ENNReal.ofReal (∫ s in Set.Ioc 0 T, a s * x s ∂nnvolume) from
        funext fun _ ↦ hax_lint_eq,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hle' : ∀ t ≤ T, xU t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ c + l *
      ∫ s in Set.Ioc t T, aU s ω' * xU s ω' ∂nnvolume | ℱ t] ω := fun t ht ↦ .of_forall fun () ↦ by
    have hconst : (fun ω' : Unit ↦ c + l * ∫ s in Set.Ioc t T, aU s ω' * xU s ω' ∂nnvolume) =
        fun _ ↦ c + l * ∫ s in Set.Ioc t T, a s * x s ∂nnvolume := rfl
    rw [hconst, condExp_const (ℱ.le t)]
    exact hle t ht
  have hconc := stochastic_gronwall_bounded_horizon hc hl hM_nn ha_prog (fun t ht _ ↦ ha_nn t ht)
    ha_bdd hx_prog (fun t ht _ ↦ hx_nn t ht) hx_int hle'
  intro t ht
  have hpt : xU t () ≤ c * P[fun ω' ↦ Real.exp (l *
      ∫ s in Set.Ioc t T, aU s ω' ∂nnvolume) | ℱ t] () := by
    by_contra! hgt
    have hz : P {ω : Unit | ¬ xU t ω ≤ c * P[fun ω' ↦ Real.exp (l *
        ∫ s in Set.Ioc t T, aU s ω' ∂nnvolume) | ℱ t] ω} = 0 := ae_iff.mp (hconc t ht)
    have hmem : () ∈ {ω : Unit | ¬ xU t ω ≤ c * P[fun ω' ↦ Real.exp (l *
        ∫ s in Set.Ioc t T, aU s ω' ∂nnvolume) | ℱ t] ω} := hgt.not_ge
    have h1 : P {ω : Unit | ¬ xU t ω ≤ c * P[fun ω' ↦ Real.exp (l *
        ∫ s in Set.Ioc t T, aU s ω' ∂nnvolume) | ℱ t] ω} = 1 :=
      Measure.dirac_apply_of_mem hmem
    rw [hz] at h1
    exact zero_ne_one h1
  have hconst2 : (fun ω' : Unit ↦ Real.exp (l * ∫ s in Set.Ioc t T, aU s ω' ∂nnvolume)) =
      fun _ ↦ Real.exp (l * ∫ s in Set.Ioc t T, a s ∂nnvolume) := rfl
  rw [hconst2, condExp_const (ℱ.le t)] at hpt
  exact hpt

private lemma integral_Ioc_nnreal_eq_intervalIntegral {f : ℝ → ℝ} (hf : Measurable f)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in Set.Ioc t.toNNReal T.toNNReal, f s ∂nnvolume = ∫ s in t..T, f s := by
  have hmap : (nnvolume : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici 0) :=
    map_coe_nnvolume
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc t T = Set.Ioc t.toNNReal T.toNNReal := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioc, Real.toNNReal_lt_iff_lt_coe ht0]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (NNReal.coe_le_coe).mp (h2.trans_eq (Real.coe_toNNReal T
        (ht0.trans htT)).symm)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (NNReal.coe_le_coe.mpr h2).trans (Real.coe_toNNReal T
        (ht0.trans htT)).le⟩⟩
  have hinter : Set.Ioc t T ∩ Set.Ici 0 = Set.Ioc t T := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht0.trans h.1.le⟩⟩
  rw [intervalIntegral.integral_of_le htT, ← hpre, ← setIntegral_map measurableSet_Ioc
      hf.aestronglyMeasurable NNReal.continuous_coe.measurable.aemeasurable,
    hmap, Measure.restrict_restrict measurableSet_Ioc, hinter]

/-- **Deterministic Backward Gronwall Inequality (interval-integral form on `[0, T]`)**: if
`a, x : ℝ → ℝ` are Borel measurable and nonnegative on `[0, T]` (`0 ≤ T`) with `a` and `a * x`
integrable on `[0, T]` and `x t ≤ c + l * ∫ s in t..T, a s * x s` for all `t ∈ [0, T]`
(`0 ≤ c`, `0 ≤ l`), then `x t ≤ c * Real.exp (l * ∫ s in t..T, a s)` for all `t ∈ [0, T]`. -/
theorem backward_gronwall_intervalIntegral_le_mul_exp {T c l : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hl : 0 ≤ l) {a x : ℝ → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t)
    (ha_int : IntegrableOn a (Set.Icc 0 T) volume)
    (hx_meas : Measurable x) (hx_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ x t)
    (hax_int : IntegrableOn (fun s ↦ a s * x s) (Set.Icc 0 T) volume)
    (hle : ∀ t ∈ Set.Icc 0 T, x t ≤ c + l * ∫ s in t..T, a s * x s) :
    ∀ t ∈ Set.Icc 0 T, x t ≤ c * Real.exp (l * ∫ s in t..T, a s) := by
  let aN : ℝ≥0 → ℝ := fun s ↦ a s
  let xN : ℝ≥0 → ℝ := fun s ↦ x s
  have haN_meas : Measurable aN := ha_meas.comp NNReal.continuous_coe.measurable
  have hxN_meas : Measurable xN := hx_meas.comp NNReal.continuous_coe.measurable
  have hIoc_map {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T) volume) :
      IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 T.toNNReal) nnvolume := by
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Ioc 0 T.toNNReal)) =
        volume.restrict (Set.Ioc 0 T) := by
      have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc, Real.coe_toNNReal T hT,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
        Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
        Set.inter_eq_right.mpr hsub]
    have h1 : IntegrableOn f (Set.Ioc 0 T) volume := hf_int.mono_set Set.Ioc_subset_Icc_self
    rwa [IntegrableOn, ← hmap,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at h1
  have haN_nn : ∀ t ≤ T.toNNReal, 0 ≤ aN t := fun t ht ↦
    ha_nn t ⟨t.coe_nonneg, (NNReal.coe_le_coe.mpr ht).trans (Real.coe_toNNReal T hT).le⟩
  have hxN_nn : ∀ t ≤ T.toNNReal, 0 ≤ xN t := fun t ht ↦
    hx_nn t ⟨t.coe_nonneg, (NNReal.coe_le_coe.mpr ht).trans (Real.coe_toNNReal T hT).le⟩
  have hleN : ∀ t ≤ T.toNNReal,
      xN t ≤ c + l * ∫ s in Set.Ioc t T.toNNReal, aN s * xN s ∂nnvolume := by
    intro t ht
    have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (Real.coe_toNNReal T hT).le
    have hconv := integral_Ioc_nnreal_eq_intervalIntegral (ha_meas.mul hx_meas) t.coe_nonneg htT
    rw [Real.toNNReal_coe] at hconv
    change x t ≤ c + l * ∫ s in Set.Ioc t T.toNNReal, a s * x s ∂nnvolume
    dsimp only [Pi.mul_apply] at hconv
    rw [hconv]
    exact hle t ⟨t.coe_nonneg, htT⟩
  have hgr := backward_gronwall_le_mul_exp hc hl haN_meas haN_nn (hIoc_map ha_int)
    hxN_meas hxN_nn (hIoc_map hax_int) hleN
  intro t ht
  have hconv := integral_Ioc_nnreal_eq_intervalIntegral ha_meas ht.1 ht.2
  have ht_le : t.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal ht.2
  have hres := hgr t.toNNReal ht_le
  dsimp only [xN, aN] at hres
  rwa [Real.coe_toNNReal t ht.1, hconv] at hres

end DeterministicBackward

/-! ### Section 4: Attainment, necessity, and Brownian witnesses -/

section Witnesses

/-- **Attainment witness**: `a ≡ 1`, `c = 1`, `l = 1`, `T = 1`, and `x t = Real.exp (1 - t)`
satisfy every hypothesis of `backward_gronwall_intervalIntegral_le_mul_exp` and achieve exact
equality `x t = c * Real.exp (l * ∫ s in t..1, a s)` for every `t ∈ [0, 1]`. -/
private theorem exists_boundedHorizon_attainment_witness :
    let a : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ Real.exp (1 - t)
    Measurable a ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) ∧
    IntegrableOn a (Set.Icc (0 : ℝ) 1) volume ∧
    Measurable x ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
    IntegrableOn (fun s ↦ a s * x s) (Set.Icc (0 : ℝ) 1) volume ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, x t = 1 + 1 * ∫ s in t..1, a s * x s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, x t = 1 * Real.exp (1 * ∫ s in t..1, a s)) := by
  let a : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → ℝ := fun t ↦ Real.exp (1 - t)
  have hx_cont : Continuous x := by fun_prop
  have hx_int : IntegrableOn (fun s ↦ a s * x s) (Set.Icc (0 : ℝ) 1) volume := by
    simpa only [a, one_mul] using hx_cont.continuousOn.integrableOn_Icc
  have hftc (t : ℝ) : ∫ s in t..1, x s = Real.exp (1 - t) - 1 := by
    have hd : ∀ s ∈ Set.uIcc t 1, HasDerivAt (fun u ↦ -Real.exp (1 - u)) (x s) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
      simpa [x] using ((Real.hasDerivAt_exp (1 - s)).comp s h1).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hx_cont.intervalIntegrable (μ := volume) t 1)]
    simp only [sub_self, Real.exp_zero]; ring
  refine ⟨measurable_const, fun _ _ ↦ zero_le_one,
    integrableOn_const (hs := measure_Icc_lt_top.ne), hx_cont.measurable,
    fun _ _ ↦ (Real.exp_pos _).le, hx_int, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · dsimp only [a, x]; simp_rw [one_mul]; rw [hftc t]; ring
  · dsimp only [a, x]; simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul]

/-- **Necessity of `ax ∈ L¹` witness**: on `[0, 1]` with `a ≡ 1`, `c = 1`, `l = 1`, the Borel
function `x t = if t < 1 then (1 - t)⁻¹ else 0` is nonnegative and satisfies the extended-real
backward inequality
`ENNReal.ofReal (x t) ≤ ENNReal.ofReal 1 + ∫⁻ s in Ioc t 1, ENNReal.ofReal (a s * x s)`
for every `t ∈ [0, 1]`, yet fails `IntegrableOn (a * x) (Icc 0 1)` and exceeds the Gronwall bound
`Real.exp (∫_{3/4}^1 a)` at `t = 3 / 4`. -/
theorem exists_counterexample_boundedHorizon_no_integrability :
    let a : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ if t < 1 then (1 - t)⁻¹ else 0
    Measurable a ∧ Measurable x ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
    IntegrableOn a (Set.Icc (0 : ℝ) 1) volume ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (x t) ≤
      ENNReal.ofReal 1 + ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (a s * x s) ∂volume) ∧
    ¬ IntegrableOn (fun s ↦ a s * x s) (Set.Icc (0 : ℝ) 1) volume ∧
    1 * Real.exp (1 * ∫ s in (3 / 4 : ℝ)..1, a s) < x (3 / 4) := by
  let a : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → ℝ := fun t ↦ if t < 1 then (1 - t)⁻¹ else 0
  have hx_meas : Measurable x :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((measurable_const.sub measurable_id).inv) measurable_const
  have hlog_div (t : ℝ) (ht : t < 1) :
      ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (1 - s)⁻¹ ∂volume = ⊤ := by
    refine eq_top_iff.mpr (le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
      tendsto_const_nhds fun N ↦ ?_)
    let u : ℝ := 1 - (1 - t) * Real.exp (-(N : ℝ))
    have h1t : 0 < 1 - t := sub_pos.mpr ht
    have hexp_le : Real.exp (-(N : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have htu : t ≤ u := by dsimp only [u]; nlinarith [Real.exp_pos (-(N : ℝ))]
    have hu1 : u < 1 := by dsimp only [u]; linarith [mul_pos h1t (Real.exp_pos (-(N : ℝ)))]
    have hsub : Set.Ioc t u ⊆ Set.Ioc t 1 := Set.Ioc_subset_Ioc_right hu1.le
    have hcont : ContinuousOn (fun s ↦ (1 - s)⁻¹) (Set.uIcc t u) := fun s hs ↦ by
      rw [Set.uIcc_of_le htu] at hs
      exact (continuous_const.sub continuous_id).continuousAt.inv₀
        (sub_ne_zero.mpr (hs.2.trans_lt hu1).ne') |>.continuousWithinAt
    have hd : ∀ s ∈ Set.uIcc t u,
        HasDerivAt (fun y ↦ -Real.log (1 - y)) (1 - s)⁻¹ s := fun s hs ↦ by
      rw [Set.uIcc_of_le htu] at hs
      have hpos : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hu1)
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s := (hasDerivAt_id s).const_sub 1
      have h2 := (Real.hasDerivAt_log hpos.ne').comp s h1
      simpa [div_eq_mul_inv] using h2.fun_neg
    have hint_val : ∫ s in t..u, (1 - s)⁻¹ = (N : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
      dsimp only [u]
      rw [sub_sub_cancel, Real.log_mul h1t.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hint_on : IntegrableOn (fun s ↦ (1 - s)⁻¹) (Set.Ioc t u) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htu).mp hcont.intervalIntegrable
    calc (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_natCast N |>.symm
      _ = ENNReal.ofReal (∫ s in Set.Ioc t u, (1 - s)⁻¹ ∂volume) := by
          rw [← intervalIntegral.integral_of_le htu, hint_val]
      _ = ∫⁻ s in Set.Ioc t u, ENNReal.ofReal (1 - s)⁻¹ ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hint_on ((ae_restrict_iff' measurableSet_Ioc).mpr
            (.of_forall fun s hs ↦ inv_nonneg.mpr (sub_nonneg.mpr (hs.2.trans hu1.le))))
      _ ≤ ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (1 - s)⁻¹ ∂volume := lintegral_mono_set hsub
  have htop_ax (t : ℝ) (ht : t < 1) :
      ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (a s * x s) ∂volume = ⊤ := by
    have heq : ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (a s * x s) ∂volume =
        ∫⁻ s in Set.Ioc t 1, ENNReal.ofReal (1 - s)⁻¹ ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hs1 : s < 1
      · simp [a, x, hs1]
      · have : s = 1 := le_antisymm hs.2 (not_lt.mp hs1)
        subst this; simp [a, x]
    rw [heq]; exact hlog_div t ht
  refine ⟨measurable_const, hx_meas, fun _ _ ↦ zero_le_one, fun t _ ↦ by
      dsimp only [x]; split_ifs with h
      · exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
      · exact le_rfl, integrableOn_const (hs := measure_Icc_lt_top.ne), fun t ht ↦ ?_,
    fun hint ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [htop_ax t hlt, add_top]; exact le_top
    · dsimp only [x]; simp
  · have hsub : IntegrableOn (fun s ↦ a s * x s) (Set.Ioc (0 : ℝ) 1) volume :=
      hint.mono_set Set.Ioc_subset_Icc_self
    have hlt := (ofReal_integral_eq_lintegral_ofReal hsub ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun s _ ↦ mul_nonneg zero_le_one (by
        dsimp only [x]; split_ifs with h
        · exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
        · exact le_rfl)))).symm
    have hntop : ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a s * x s) ∂volume < ⊤ := by
      rw [hlt]; exact ENNReal.ofReal_lt_top
    rw [htop_ax 0 zero_lt_one] at hntop
    exact lt_irrefl ⊤ hntop
  · have hval : ∫ s in (3 / 4 : ℝ)..1, a s = 1 / 4 := by
      simp [a]; norm_num
    have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := Real.add_one_le_exp (-1 / 4 : ℝ)
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg] at h
      have h1 : Real.exp (1 / 4 : ℝ) ≤ (3 / 4 : ℝ)⁻¹ :=
        (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
      linarith
    have hx34 : x (3 / 4 : ℝ) = 4 := by norm_num [x]
    rw [hval]; change 1 * Real.exp (1 * (1 / 4)) < x (3 / 4); rw [hx34]; linarith

private lemma stronglyMeasurable_piGluedWiener2' (t : ℝ≥0) :
    StronglyMeasurable (fun (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) (i : Fin 2) ↦
      piGluedWienerProcess (Fin 2) i t ω) :=
  (Measurable.of_eval fun i ↦
    (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable

private lemma boundedHorizon_witness_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a)
    (ha_nn : ∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ a t ω) (ha_le2 : ∀ t ω, a t ω ≤ 2)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ x t ω)
    (hx_le1 : ∀ t ≤ (1 : ℝ≥0), ∀ ω, x t ω ≤ 1)
    (hx_zero : ∀ s > (1 : ℝ≥0), ∀ ω, x s ω = 0) :
    ∀ t ≤ (1 : ℝ≥0), x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ (1 : ℝ) + 1 *
      ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω' * x s ω' ∂nnvolume | ℱ t] ω := by
  have hax_meas (t : ℝ≥0) : Measurable (fun ω ↦
      ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω * x s ω ∂nnvolume) :=
    measurable_setIntegral_Ioc_left (ha_prog.measurable.mul hx_prog.measurable) t 1
  have hax_int (t : ℝ≥0) : Integrable (fun ω ↦ (1 : ℝ) + 1 *
      ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω * x s ω ∂nnvolume) P := by
    refine Integrable.of_bound ((measurable_const.add (measurable_const.mul
      (hax_meas t))).aestronglyMeasurable) 3 (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω * x s ω ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (ha_nn s hs.2 ω) (hx_nn s hs.2 ω)
    have hax_s_nn (s : ℝ≥0) : 0 ≤ a s ω * x s ω := by
      by_cases hs : s ≤ 1
      · exact mul_nonneg (ha_nn s hs ω) (hx_nn s hs ω)
      · rw [hx_zero s (not_le.mp hs) ω, mul_zero]
    have hfin_Ioc (u : ℝ≥0) : nnvolume (Set.Ioc u (1 : ℝ≥0)) ≠ ⊤ := by
      rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top.ne
    have hle2 : ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω * x s ω ∂nnvolume ≤ 2 := by
      have hion : IntegrableOn (fun s ↦ a s ω * x s ω) (Set.Ioc t (1 : ℝ≥0)) nnvolume := by
        refine ⟨((ha_prog.measurable.mul hx_prog.measurable).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall hax_s_nn)]
        refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal 2) fun s ↦ ?_).trans_lt (by
          rw [setLIntegral_const (Set.Ioc t (1 : ℝ≥0)) (ENNReal.ofReal 2), nnvolume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
        have hax_abs : a s ω * x s ω ≤ 2 := by
          by_cases hs : s ≤ 1
          · nlinarith [ha_le2 s ω, hx_le1 s hs ω, ha_nn s hs ω, hx_nn s hs ω]
          · rw [hx_zero s (not_le.mp hs) ω, mul_zero]; norm_num
        exact ENNReal.ofReal_le_ofReal hax_abs
      have hsub : Set.Ioc t (1 : ℝ≥0) ⊆ Set.Ioc 0 (1 : ℝ≥0) := Set.Ioc_subset_Ioc_left zero_le
      calc ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω * x s ω ∂nnvolume
          ≤ ∫ _ in Set.Ioc t (1 : ℝ≥0), (2 : ℝ) ∂nnvolume :=
            setIntegral_mono_on hion (integrableOn_const (hs := hfin_Ioc t)) measurableSet_Ioc
              fun s hs ↦ by
                nlinarith [ha_le2 s ω, hx_le1 s hs.2 ω, ha_nn s hs.2 ω, hx_nn s hs.2 ω]
        _ ≤ ∫ _ in Set.Ioc 0 (1 : ℝ≥0), (2 : ℝ) ∂nnvolume :=
            setIntegral_mono_set (integrableOn_const (hs := hfin_Ioc 0))
              (.of_forall fun _ ↦ by norm_num) (Eventually.of_forall fun _ hs ↦ hsub hs)
        _ = 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_one, ENNReal.toReal_one]; norm_num
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  intro t ht
  have hcm := condExp_mono (m := ℱ t) (integrable_const (1 : ℝ)) (hax_int t)
    (.of_forall fun ω' ↦ by
      have hnn : 0 ≤ ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω' * x s ω' ∂nnvolume :=
        setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg (ha_nn s hs.2 ω') (hx_nn s hs.2 ω')
      dsimp only; linarith)
  rw [condExp_const (ℱ.le t)] at hcm
  filter_upwards [hcm] with ω hω
  exact (hx_le1 t ht ω).trans hω

/-- **Joint bounded-horizon stochastic Wiener-space witness**: on canonical $2$-dimensional Wiener
space (`piGluedWienerMeasure (Fin 2)`) with its usual right-continuous null-augmented natural
filtration, there exist genuinely stochastic (non-constant) progressively measurable processes `a`
and `x` satisfying every hypothesis of `stochastic_gronwall_bounded_horizon_of_sup` (`T = 1`,
`c = 1`, `l = 1`, `M = 2`) as well as its conclusion. -/
private theorem exists_nontrivial_boundedHorizon_brownian_witness :
    ∃ (hmeas : ∀ t, StronglyMeasurable
        (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i t ω)),
      let P := piGluedWienerMeasure (Fin 2)
      let ℱ := ((Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω)
        hmeas).nullAugment P).rightCont
      ∃ (a x : ℝ≥0 → NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P → ℝ),
        Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
        (∃ ω₁ ω₂, a 1 ω₁ ≠ a 1 ω₂) ∧ (∃ ω₁ ω₂, x (3 / 4) ω₁ ≠ x (3 / 4) ω₂) ∧
        IsProgressive ℱ a ∧ (∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ a t ω) ∧
        (∀ᵐ ω ∂P.completion,
          ∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal 2) ∧
        IsProgressive ℱ x ∧ (∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ x t ω) ∧
        (∫⁻ ω, (⨆ (t : ℝ≥0) (_ : t ≤ (1 : ℝ≥0)), ENNReal.ofReal (x t ω)) ∂P.completion < ⊤) ∧
        (∀ t ≤ (1 : ℝ≥0), x t ≤ᵐ[P.completion] fun ω ↦ P.completion[fun ω' ↦ (1 : ℝ) + 1 *
          ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω' * x s ω' ∂nnvolume | ℱ t] ω) ∧
        (∀ t ≤ (1 : ℝ≥0), x t ≤ᵐ[P.completion] fun ω ↦ (1 : ℝ) * P.completion[fun ω' ↦
          Real.exp (1 * ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω' ∂nnvolume) | ℱ t] ω) := by
  let P := piGluedWienerMeasure (Fin 2)
  let hmeas := stronglyMeasurable_piGluedWiener2'
  let ℱ := ((Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω)
    hmeas).nullAugment P).rightCont
  have : @IsProbabilityMeasure
      (NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P) inferInstance P.completion :=
    (IsIndepBrownian.isFilteredIndepPreBrownian_rightCont_nullAugment_natural
      (isIndepBrownian_piGluedWienerProcess (Fin 2)) hmeas).isProbabilityMeasure
  let B0 : NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P → ℝ :=
    fun ω ↦ piGluedWienerProcess (Fin 2) 0 (1 / 2) ω
  have hB0_meas : Measurable[ℱ (1 / 2)] B0 := by
    let m1 := Filtration.natural (fun u (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) (i : Fin 2) ↦
      piGluedWienerProcess (Fin 2) i u ω) hmeas (1 / 2)
    have hbm : @Measurable (Fin 2 → ℕ → C(unitInterval, ℝ)) ℝ m1 _
        (fun ω ↦ piGluedWienerProcess (Fin 2) 0 (1 / 2) ω) :=
      (measurable_pi_apply (0 : Fin 2)).comp
        (Filtration.stronglyAdapted_natural hmeas (1 / 2)).measurable
    exact hbm.mono (((Filtration.natural _ hmeas).le_nullAugment P (1 / 2)).trans
      (((Filtration.natural _ hmeas).nullAugment P).le_rightCont (1 / 2))) le_rfl
  let φ : NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P → ℝ :=
    fun ω ↦ max (min (B0 ω) 1) 0
  have hφ_meas : Measurable[ℱ (1 / 2)] φ :=
    (hB0_meas.min measurable_const).max measurable_const
  let a : ℝ≥0 → NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P → ℝ :=
    fun t ω ↦ if t < (1 / 2 : ℝ≥0) then 1 else 1 + φ ω
  let x : ℝ≥0 → NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P → ℝ :=
    fun t ω ↦ if t < (1 / 2 : ℝ≥0) then (1 - (t : ℝ)) else
      max (1 - (t : ℝ)) 0 * (1 + φ ω)
  have ha_ad : Adapted ℱ a := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · simp only [a, ht, ↓reduceIte]; exact measurable_const
    · simp only [a, ht, ↓reduceIte]
      exact (measurable_const.add hφ_meas).mono (ℱ.mono (not_lt.mp ht)) le_rfl
  have hx_ad : Adapted ℱ x := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · simp only [x, ht, ↓reduceIte]; exact measurable_const
    · simp only [x, ht, ↓reduceIte]
      exact (measurable_const.mul (measurable_const.add hφ_meas)).mono
        (ℱ.mono (not_lt.mp ht)) le_rfl
  have ha_rc (ω) : IsRightContinuous (fun t ↦ a t ω) := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hev : (fun s : ℝ≥0 ↦ a s ω) =ᶠ[𝓝[>] t] fun _ ↦ 1 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < 1 / 2)
        dsimp only [a]; exact ite_eq_left hs
      exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq hev
        (by dsimp only [a]; exact ite_eq_left ht)
    · have hev : (fun s : ℝ≥0 ↦ a s ω) =ᶠ[𝓝[>] t] fun _ ↦ 1 + φ ω := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        dsimp only [a]; exact ite_eq_right (not_lt.mpr ((not_lt.mp ht).trans hs.le))
      exact (continuousWithinAt_const (b := 1 + φ ω)).congr_of_eventuallyEq hev
        (by dsimp only [a]; exact ite_eq_right ht)
  have hx_rc (ω) : IsRightContinuous (fun t ↦ x t ω) := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hcont : Continuous (fun s : ℝ≥0 ↦ 1 - (s : ℝ)) :=
        continuous_const.sub NNReal.continuous_coe
      have hev : (fun s : ℝ≥0 ↦ x s ω) =ᶠ[𝓝[>] t] fun s ↦ 1 - (s : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < 1 / 2)
        dsimp only [x]; exact ite_eq_left hs
      exact hcont.continuousWithinAt.congr_of_eventuallyEq hev
        (by dsimp only [x]; exact ite_eq_left ht)
    · have hcont : Continuous (fun s : ℝ≥0 ↦ max (1 - (s : ℝ)) 0 * (1 + φ ω)) :=
        ((continuous_const.sub NNReal.continuous_coe).max continuous_const).mul continuous_const
      have hev : (fun s : ℝ≥0 ↦ x s ω) =ᶠ[𝓝[>] t]
          fun s ↦ max (1 - (s : ℝ)) 0 * (1 + φ ω) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        dsimp only [x]; exact ite_eq_right (not_lt.mpr ((not_lt.mp ht).trans hs.le))
      exact hcont.continuousWithinAt.congr_of_eventuallyEq hev
        (by dsimp only [x]; exact ite_eq_right ht)
  have ha_prog : IsProgressive ℱ a :=
    MeasureTheory.Adapted.isProgressive_of_isRightContinuous ha_ad ha_rc
  have hx_prog : IsProgressive ℱ x :=
    MeasureTheory.Adapted.isProgressive_of_isRightContinuous hx_ad hx_rc
  have hφ_range (ω) : 0 ≤ φ ω ∧ φ ω ≤ 1 := ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have ha_nn : ∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ a t ω := fun t _ ω ↦ by
    dsimp only [a]; split_ifs <;> linarith [(hφ_range ω).1]
  have ha_le2 (t : ℝ≥0) (ω) : a t ω ≤ 2 := by
    dsimp only [a]; split_ifs <;> linarith [(hφ_range ω).2]
  have hx_nn : ∀ t ≤ (1 : ℝ≥0), ∀ ω, 0 ≤ x t ω := fun t ht ω ↦ by
    dsimp only [x]; split_ifs
    · exact sub_nonneg.mpr (by exact_mod_cast ht)
    · exact mul_nonneg (le_max_right _ _) (by linarith [(hφ_range ω).1])
  have hx_le1 : ∀ t ≤ (1 : ℝ≥0), ∀ ω, x t ω ≤ 1 := fun t ht ω ↦ by
    dsimp only [x]; split_ifs with hlt
    · linarith [t.coe_nonneg]
    · have h12 : (1 / 2 : ℝ) ≤ t := by exact_mod_cast not_lt.mp hlt
      have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
      rw [max_eq_left (sub_nonneg.mpr ht1)]
      nlinarith [(hφ_range ω).2]
  have hx_zero : ∀ s > (1 : ℝ≥0), ∀ ω, x s ω = 0 := fun s hs ω ↦ by
    dsimp only [x]
    rw [ite_eq_right (not_lt.mpr ((by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans hs.le))]
    rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast hs.le)), zero_mul]
  have ha_bdd : ∀ᵐ ω ∂P.completion,
      ∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ENNReal.ofReal (a s ω) ∂nnvolume ≤ ENNReal.ofReal 2 :=
    .of_forall fun ω ↦ calc
      ∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ENNReal.ofReal (a s ω) ∂nnvolume
        ≤ ∫⁻ _ in Set.Ioc 0 (1 : ℝ≥0), ENNReal.ofReal 2 ∂nnvolume :=
            lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (ha_le2 s ω)
      _ = ENNReal.ofReal 2 := by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]; simp
  have hx_sup : ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : t ≤ (1 : ℝ≥0)), ENNReal.ofReal (x t ω))
      ∂P.completion < ⊤ := by
    calc ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : t ≤ (1 : ℝ≥0)), ENNReal.ofReal (x t ω)) ∂P.completion
        ≤ ∫⁻ _ : NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P, 1 ∂P.completion :=
          lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ by
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hx_le1 t ht ω)
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.one_lt_top
  have hle : ∀ t ≤ (1 : ℝ≥0), x t ≤ᵐ[P.completion] fun ω ↦ P.completion[fun ω' ↦ (1 : ℝ) + 1 *
      ∫ s in Set.Ioc t (1 : ℝ≥0), a s ω' * x s ω' ∂nnvolume | ℱ t] ω :=
    boundedHorizon_witness_condExp_le ha_prog ha_nn ha_le2 hx_prog hx_nn hx_le1 hx_zero
  let ω₀ : NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P :=
    (0 : Fin 2 → ℕ → C(unitInterval, ℝ))
  let ω₁ : NullMeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ)) P :=
    (fun (_ : Fin 2) (_ : ℕ) ↦ ⟨fun u : unitInterval ↦ (u : ℝ), continuous_subtype_val⟩ :
      Fin 2 → ℕ → C(unitInterval, ℝ))
  have hB0_0 : B0 ω₀ = 0 := by simp [B0, ω₀, gluedWienerProcess_def]
  have hB0_1 : B0 ω₁ = 1 / 2 := by
    change piGluedWienerProcess (Fin 2) 0 (1 / 2)
      (fun _ _ ↦ ⟨fun u : unitInterval ↦ (u : ℝ), continuous_subtype_val⟩) = 1 / 2
    rw [piGluedWienerProcess_apply, gluedWienerProcess_const_coe]
    norm_num
  have hφ0 : φ ω₀ = 0 := by simp [φ, hB0_0]
  have hφ1 : φ ω₁ = 1 / 2 := by simp [φ, hB0_1]; norm_num
  have ha_ne : ∃ ωₐ ωᵦ, a 1 ωₐ ≠ a 1 ωᵦ := ⟨ω₀, ω₁, by
    simp only [a, show ¬ (1 : ℝ≥0) < 1 / 2 by norm_num, ↓reduceIte, hφ0, hφ1]; norm_num⟩
  have hx_ne : ∃ ωₐ ωᵦ, x (3 / 4) ωₐ ≠ x (3 / 4) ωᵦ := ⟨ω₀, ω₁, by
    simp only [x, show ¬ (3 / 4 : ℝ≥0) < 1 / 2 by norm_num, ↓reduceIte, hφ0, hφ1]; norm_num⟩
  exact ⟨hmeas, a, x, inferInstance, ha_ne, hx_ne, ha_prog, ha_nn, ha_bdd, hx_prog, hx_nn,
    hx_sup, hle, stochastic_gronwall_bounded_horizon_of_sup zero_le_one zero_le_one
      (by norm_num) ha_prog ha_nn ha_bdd hx_prog hx_nn hx_sup hle⟩

end Witnesses

end PaperLib.ProbabilityTheory
