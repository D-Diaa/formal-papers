module

public import PaperLib.Probability.StochasticCalculus.StochasticGronwall.Defs
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Probability.StochasticProcess.Optional.Hierarchy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Random-Horizon Stochastic Gronwall Inequality

Random-horizon backward stochastic Gronwall inequality on an arbitrary filtration `ℱ`, without
right-continuity, completeness, Brownian martingale representation, or uniform lower bounds on `a`.

## Main results

* `PaperLib.ProbabilityTheory.setOf_lt_le_eq_Ioc_untopD`,
  `PaperLib.ProbabilityTheory.integral_setOf_lt_le_eq_Ioc_untopD`,
  `PaperLib.ProbabilityTheory.setOf_lt_le_top_eq_Ioi`: interval-endpoint identifications for
  `{s : ℝ≥0 | (t : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}`.
* `PaperLib.ProbabilityTheory.integrable_weighted_tail_of_random_horizon`,
  `PaperLib.ProbabilityTheory.integrable_xi_mul_exp`: Hölder integrability of the weighted tail and
  terminal exponential factor.
* `PaperLib.ProbabilityTheory.setLIntegral_le_setLIntegral_mul_exp_of_random_horizon`,
  `PaperLib.ProbabilityTheory.ae_le_condExp_mul_exp_of_random_horizon`: main random-horizon
  stochastic Gronwall inequality (extended-nonnegative set-integral and conditional-expectation
  forms).
* `PaperLib.ProbabilityTheory.ae_le_condExp_mul_exp_of_memWeightedIntProcess`,
  `PaperLib.ProbabilityTheory.ae_le_condExp_mul_exp_of_memWeightedSupProcess`,
  `PaperLib.ProbabilityTheory.ae_lt_top_stoppingTime_of_pos_of_exp_lt_top`: corollaries for
  `MemWeightedIntProcess` and `MemWeightedSupProcess` under bounded `cumulativeIntegralAt`, and
  almost-sure finiteness of `τ` under `ε ≤ a`.

## References

* Ph. Briand, B. Delyon, Y. Hu, E. Pardoux, and L. Stoica, *Lp solutions of backward stochastic
  differential equations*, Stochastic Processes Appl. 108 (2003), no. 1, 109–129.
* M. Scheutzow, *A Stochastic Gronwall Lemma*, Infin. Dimens. Anal. Quantum Probab. Relat. Top.
  16 (2013), no. 2, 1350019.
* J. Zhang, *Backward Stochastic Differential Equations*, Springer, 2017.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Interval bridges and `ENNReal` / `EReal` helpers -/

section IntervalBridges

/-- On the event `τ ω < ⊤`, `{s : ℝ≥0 | t < s ∧ s ≤ τ ω}` coincides with
`Set.Ioc ((min (t : WithTop ℝ≥0) (τ ω)).untopD 0) ((τ ω).untopD 0)`. -/
theorem setOf_lt_le_eq_Ioc_untopD {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) {ω : Ω}
    (hτ : τ ω < ⊤) :
    {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω} =
      Set.Ioc ((min (t : WithTop ℝ≥0) (τ ω)).untopD 0) ((τ ω).untopD 0) := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  ext s; rcases le_total t u with htu | hut
  · rw [show min (t : WithTop ℝ≥0) (τ ω) = t from hu ▸ min_eq_left (WithTop.coe_le_coe.mpr htu),
      ← hu]; simp only [WithTop.untopD_coe, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_lt_coe,
      WithTop.coe_le_coe]
  · rw [show min (t : WithTop ℝ≥0) (τ ω) = u from hu ▸ min_eq_right (WithTop.coe_le_coe.mpr hut),
      ← hu]; simp only [WithTop.untopD_coe, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_lt_coe,
      WithTop.coe_le_coe]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h1.trans_le (h2.trans hut)) (lt_irrefl _),
      fun ⟨h1, h2⟩ ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩

/-- Equivalence between `∫ s in {s | t < s ∧ s ≤ τ ω}, f s ∂nnvolume` and the `Ioc` set integral
when `τ ω < ⊤`. -/
theorem integral_setOf_lt_le_eq_Ioc_untopD {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (f : ℝ≥0 → ℝ) {ω : Ω} (hτ : τ ω < ⊤) :
    ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω},
        f s ∂nnvolume =
      ∫ s in Set.Ioc ((min (t : WithTop ℝ≥0) (τ ω)).untopD 0) ((τ ω).untopD 0), f s ∂nnvolume := by
  rw [setOf_lt_le_eq_Ioc_untopD τ t hτ]

/-- On the event `τ ω = ⊤`, `{s : ℝ≥0 | t < s ∧ s ≤ τ ω}` equals `Set.Ioi t`. -/
theorem setOf_lt_le_top_eq_Ioi {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) {ω : Ω}
    (hτ : τ ω = ⊤) :
    {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω} = Set.Ioi t := by
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hτ, le_top, and_true, WithTop.coe_lt_coe]

end IntervalBridges

section PrivateHelpers

private abbrev tailSet (t : ℝ≥0) (u : WithTop ℝ≥0) : Set ℝ≥0 :=
  {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ u}

private lemma measurableSet_lt_le_set (t : ℝ≥0) (u : WithTop ℝ≥0) :
    MeasurableSet (tailSet t u) :=
  (measurableSet_lt measurable_const WithTop.continuous_coe.measurable).inter
    (measurableSet_le WithTop.continuous_coe.measurable measurable_const)

private lemma nnvolume_restrict_lt_le_eq_lt (t : ℝ≥0) (u : WithTop ℝ≥0) :
    nnvolume.restrict (tailSet t u) = nnvolume.restrict
      {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) < u} := by
  cases u with
  | top => congr 1; ext s; simp only [tailSet, Set.mem_ofPred_eq, le_top, and_true,
      WithTop.coe_lt_top]
  | coe r =>
    have hdiff : {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < (r : WithTop ℝ≥0)} = tailSet t r \ {r} := by
      ext s; simp only [tailSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        WithTop.coe_lt_coe, WithTop.coe_le_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
    rw [hdiff, Measure.restrict_congr_set]
    exact (sdiff_ae_eq_self.mpr
      (measure_mono_null Set.inter_subset_right (measure_singleton r))).symm

private lemma nnvolume_restrict_Ioo_eq_Ioc (t r : ℝ≥0) :
    nnvolume.restrict (Set.Ioo t r) = nnvolume.restrict (Set.Ioc t r) := by
  simpa only [tailSet, Set.Ioo, Set.Ioc, WithTop.coe_lt_coe, WithTop.coe_le_coe] using
    (nnvolume_restrict_lt_le_eq_lt t (r : WithTop ℝ≥0)).symm

private lemma setLIntegral_Ioi_ite_lt (t : ℝ≥0) (u : WithTop ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Set.Ioi t, (if (s : WithTop ℝ≥0) < u then f s else 0) ∂nnvolume) =
      ∫⁻ s in tailSet t u, f s ∂nnvolume := by
  have hind : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < u then f s else 0) =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < u}.indicator f := by
    ext s; by_cases hs : (s : WithTop ℝ≥0) < u
    · rw [ite_eq_left hs, Set.indicator_of_mem hs]
    · rw [ite_eq_right hs, Set.indicator_of_notMem hs]
  have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) < u} ∩ Set.Ioi t =
      {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) < u} := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, WithTop.coe_lt_coe,
      and_comm]
  have hm := measurableSet_lt WithTop.continuous_coe.measurable (measurable_const (a := u))
  rw [hind, lintegral_indicator hm, Measure.restrict_restrict hm, hset,
    ← nnvolume_restrict_lt_le_eq_lt]

private lemma ereal_mul_ennreal_eq {c : ℝ} (hc : 0 ≤ c) (u : ℝ≥0∞) :
    ((c : ℝ) : EReal) * (u : EReal) = ((ENNReal.ofReal c * u : ℝ≥0∞) : EReal) := by
  cases u using ENNReal.recTopCoe with
  | top =>
    rcases eq_or_lt_of_le hc with rfl | hcp
    · simp
    · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hcp,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcp).ne', EReal.coe_ennreal_top]
  | coe r =>
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc, EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_ofReal, max_eq_left r.coe_nonneg, max_eq_left (mul_nonneg hc r.coe_nonneg),
      ← EReal.coe_mul]

private lemma pow_div_factorial_le_erealExp (y : ℝ≥0∞) (k : ℕ) :
    y ^ k / (k.factorial : ℝ≥0∞) ≤ EReal.exp (y : EReal) := by
  cases y using ENNReal.recTopCoe with
  | top => rw [EReal.coe_ennreal_top, EReal.exp_top]; exact le_top
  | coe r =>
    rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left r.coe_nonneg,
      EReal.exp_coe, ← ENNReal.ofReal_pow r.coe_nonneg, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    exact ENNReal.ofReal_le_ofReal (Real.pow_div_factorial_le_exp (r : ℝ) r.coe_nonneg k)

private lemma tsum_pow_div_factorial_eq_erealExp (y : ℝ≥0∞) :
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

private lemma measurable_setLIntegral_Ioc (t : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : ℝ≥0 ↦ ∫⁻ r in Set.Ioc t s, f r ∂nnvolume) := by
  have hEq (s : ℝ≥0) : (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) =
      ∫⁻ r : ℝ≥0, (if t < r ∧ r ≤ s then f r else 0) ∂nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun r ↦ ?_
    by_cases hr : t < r ∧ r ≤ s
    · rw [Set.indicator_of_mem hr, ite_eq_left hr]
    · rw [Set.indicator_of_notMem hr, ite_eq_right hr]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)) (hf.comp measurable_snd)
    measurable_const).lintegral_prod_right'

private lemma lintegral_iterated_cumulative (k : ℕ) (t : ℝ≥0) (u : WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s in tailSet t u,
        (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume =
      (∫⁻ s in tailSet t u, f s ∂nnvolume) ^ (k + 1) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let F : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ r in Set.Ioc t s, f r ∂nnvolume
    have hg_meas : Measurable (fun r ↦ F r ^ k * f r) :=
      ((measurable_setLIntegral_Ioc t hf).pow_const _).mul hf
    have hF_pow (s : ℝ≥0) : F s ^ (k + 1) =
        ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ r in Set.Ioc t s, F r ^ k * f r ∂nnvolume := by
      have hJ : tailSet t (s : WithTop ℝ≥0) = Set.Ioc t s := by
        ext r; simp only [tailSet, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_lt_coe,
          WithTop.coe_le_coe]
      simpa only [hJ, F] using (ih (s : WithTop ℝ≥0)).symm
    let μ := nnvolume.restrict (tailSet t u)
    have hprod_eq : (∫⁻ s in tailSet t u, f s ∂nnvolume) ^ (k + 2) =
        ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ p : ℝ≥0 × ℝ≥0, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) := by
      rw [pow_succ', ← ih u, ← mul_assoc, mul_comm (∫⁻ s, f s ∂μ), mul_assoc,
        lintegral_prod_mul hf.aemeasurable hg_meas.aemeasurable]
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}; let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
    have hcover : (S₁ ∪ S₂ : Set (ℝ≥0 × ℝ≥0)) =ᵐ[μ.prod μ] Set.univ := by
      rw [ae_eq_univ]; refine measure_mono_null (fun p hp ↦ ?_) (le_antisymm (by
        refine (show (μ.prod μ) {p | p.1 = p.2} ≤ (nnvolume.prod nnvolume) {p | p.1 = p.2} by
          rw [Measure.prod_restrict]; exact Measure.restrict_apply_le _ _).trans_eq ?_
        rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
        simp [show ∀ a : ℝ≥0, {b : ℝ≥0 | a = b} = {a} from fun a ↦ by ext b; simp [eq_comm]])
        zero_le)
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hp
      exact le_antisymm (not_lt.mp hp.1) (not_lt.mp hp.2)
    have hsplit : ∫⁻ p : ℝ≥0 × ℝ≥0, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        (∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ)) +
          ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) := by
      rw [← setLIntegral_univ, ← setLIntegral_congr hcover,
        lintegral_union hS₂ (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)]
    have hsub_Ioo (s : ℝ≥0) (hs : s ∈ tailSet t u) : Set.Iio s ∩ tailSet t u = Set.Ioo t s := by
      ext r; simp only [tailSet, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_ofPred_eq,
        WithTop.coe_lt_coe]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, h1, (WithTop.coe_le_coe.mpr h2.le).trans hs.2⟩⟩
    have hterm₁ : ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        ∫⁻ s in tailSet t u, F s ^ (k + 1) * f s ∂nnvolume := by
      have h1 : ∫⁻ p in S₁, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
          ∫⁻ s, ∫⁻ r, S₁.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r) ∂μ ∂μ := by
        rw [← lintegral_indicator (measurableSet_lt measurable_snd measurable_fst)]
        exact lintegral_prod _ (((hf.comp measurable_fst).mul
          (hg_meas.comp measurable_snd)).indicator
            (measurableSet_lt measurable_snd measurable_fst)).aemeasurable
      rw [h1, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (k + 1))]
      refine setLIntegral_congr_fun (measurableSet_lt_le_set t u) fun s hs ↦ ?_
      have hind_r : (fun r : ℝ≥0 ↦ S₁.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r)) =
          (Set.Iio s).indicator (fun r ↦ f s * (F r ^ k * f r)) := by
        ext r; by_cases hr : r < s <;> simp [S₁, hr]
      rw [hind_r, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hsub_Ioo s hs, nnvolume_restrict_Ioo_eq_Ioc,
        lintegral_const_mul _ hg_meas, ← mul_assoc, mul_comm _ (f s), mul_assoc, ← hF_pow s,
        mul_comm (f s)]
    have hterm₂ : ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
        ∫⁻ r in tailSet t u, F r ^ (k + 1) * f r ∂nnvolume := by
      have h2 : ∫⁻ p in S₂, f p.1 * (F p.2 ^ k * f p.2) ∂(μ.prod μ) =
          ∫⁻ r, ∫⁻ s, S₂.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r) ∂μ ∂μ := by
        rw [← lintegral_indicator hS₂]
        exact lintegral_prod_symm _ (((hf.comp measurable_fst).mul
          (hg_meas.comp measurable_snd)).indicator hS₂).aemeasurable
      rw [h2]; refine setLIntegral_congr_fun (measurableSet_lt_le_set t u) fun r hr ↦ ?_
      have hind_s : (fun s : ℝ≥0 ↦ S₂.indicator (fun p ↦ f p.1 * (F p.2 ^ k * f p.2)) (s, r)) =
          (Set.Iio r).indicator (fun s ↦ f s * (F r ^ k * f r)) := by
        ext s; by_cases hs : s < r <;> simp [S₂, hs]
      rw [hind_s, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hsub_Ioo r hr, nnvolume_restrict_Ioo_eq_Ioc,
        lintegral_mul_const _ hf]
      change F r * (F r ^ k * f r) = F r ^ (k + 1) * f r; rw [← mul_assoc, ← pow_succ']
    have hfin : (∫⁻ s in tailSet t u, f s ∂nnvolume) ^ (k + 2) =
        ((k + 2 : ℕ) : ℝ≥0∞) * ∫⁻ s in tailSet t u, F s ^ (k + 1) * f s ∂nnvolume := by
      rw [hprod_eq, hsplit, mul_add, hterm₁, hterm₂, ← one_add_mul]
      congr 1; norm_cast; omega
    simpa [F, add_assoc] using hfin.symm

private lemma lintegral_iterated_cumulative_div (k : ℕ) (t : ℝ≥0) (u : WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s in tailSet t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k / (k.factorial : ℝ≥0∞) *
        f s ∂nnvolume =
      (∫⁻ s in tailSet t u, f s ∂nnvolume) ^ (k + 1) / ((k + 1).factorial : ℝ≥0∞) := by
  have hk0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k.factorial
  have hk1_0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk1_top : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (k + 1)
  have hfac : ((k + 1).factorial : ℝ≥0∞) = (k.factorial : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.factorial_succ, mul_comm]; norm_cast
  have hpull : ∫⁻ s in tailSet t u,
        (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k / (k.factorial : ℝ≥0∞) * f s ∂nnvolume =
      (k.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ s in tailSet t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hk0)]
    refine setLIntegral_congr_fun (measurableSet_lt_le_set t u) fun s _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm ((_ : ℝ≥0∞) ^ k) (k.factorial : ℝ≥0∞)⁻¹, mul_assoc]
  have hdiv : ∫⁻ s in tailSet t u, (∫⁻ r in Set.Ioc t s, f r ∂nnvolume) ^ k * f s ∂nnvolume =
      (∫⁻ s in tailSet t u, f s ∂nnvolume) ^ (k + 1) / ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [← lintegral_iterated_cumulative k t u hf, mul_comm ((k + 1 : ℕ) : ℝ≥0∞), div_eq_mul_inv,
      mul_assoc, ENNReal.mul_inv_cancel hk1_0 hk1_top, mul_one]
  rw [hpull, hdiv, div_eq_mul_inv, div_eq_mul_inv, hfac,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hk_top)]; ring

private lemma lintegral_Ioi_mul_tail_swap (t : ℝ≥0) (u : WithTop ℝ≥0) {g h : ℝ≥0 → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ s in Set.Ioi t, (if (s : WithTop ℝ≥0) < u then g s else 0) *
        ∫⁻ r in tailSet s u, h r ∂nnvolume ∂nnvolume) =
      ∫⁻ r in tailSet t u, (∫⁻ s in Set.Ioc t r, g s ∂nnvolume) * h r ∂nnvolume := by
  let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun s r ↦
    if (s : WithTop ℝ≥0) < u ∧ (s < r ∧ (r : WithTop ℝ≥0) ≤ u) then g s * h r else 0
  have hK_meas : Measurable (Function.uncurry K) := Measurable.ite
    ((measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst)
      measurable_const).inter ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le (WithTop.continuous_coe.measurable.comp measurable_snd)
          measurable_const)))
    ((hg.comp measurable_fst).mul (hh.comp measurable_snd)) measurable_const
  have hLHS : (∫⁻ s in Set.Ioi t, (if (s : WithTop ℝ≥0) < u then g s else 0) *
        ∫⁻ r in tailSet s u, h r ∂nnvolume ∂nnvolume) =
      ∫⁻ s in Set.Ioi t, ∫⁻ r : ℝ≥0, K s r ∂nnvolume ∂nnvolume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    by_cases hs : (s : WithTop ℝ≥0) < u
    · have hind : (fun r : ℝ≥0 ↦ K s r) = (tailSet s u).indicator (fun r ↦ g s * h r) := by
        ext r; by_cases hr : r ∈ tailSet s u
        · dsimp only [K]; rw [ite_eq_left ⟨hs, WithTop.coe_lt_coe.mp hr.1, hr.2⟩,
            Set.indicator_of_mem hr]
        · dsimp only [K]; rw [ite_eq_right fun h' ↦ hr ⟨WithTop.coe_lt_coe.mpr h'.2.1, h'.2.2⟩,
            Set.indicator_of_notMem hr]
      rw [ite_eq_left hs, ← lintegral_const_mul _ hh, ← lintegral_indicator
        (measurableSet_lt_le_set s u), hind]
    · have hK0 (r : ℝ≥0) : K s r = 0 := by dsimp only [K]; exact ite_eq_right (fun h' ↦ hs h'.1)
      rw [ite_eq_right hs, zero_mul]; simp [hK0]
  rw [hLHS, lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioi t)) (ν := nnvolume)
    hK_meas.aemeasurable, ← lintegral_indicator (measurableSet_lt_le_set t u)]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ tailSet t u
  · rw [Set.indicator_of_mem hr]
    have hind_s : (fun s : ℝ≥0 ↦ K s r) = (Set.Iio r).indicator (fun s ↦ g s * h r) := by
      ext s; by_cases hs : s < r
      · dsimp only [K]; rw [ite_eq_left ⟨(WithTop.coe_lt_coe.mpr hs).trans_le hr.2, hs, hr.2⟩,
          Set.indicator_of_mem hs]
      · dsimp only [K]; rw [ite_eq_right (fun h' ↦ hs h'.2.1), Set.indicator_of_notMem hs]
    rw [hind_s, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi, nnvolume_restrict_Ioo_eq_Ioc, lintegral_mul_const _ hg]
  · rw [Set.indicator_of_notMem hr]
    by_cases hru : (r : WithTop ℝ≥0) ≤ u
    · have hrt : r ≤ t := not_lt.mp fun htr ↦ hr ⟨WithTop.coe_lt_coe.mpr htr, hru⟩
      have heq0 : ∀ s ∈ Set.Ioi t, K s r = 0 := fun s hs ↦ by
        dsimp only [K]; exact ite_eq_right fun h' ↦ not_lt_of_ge (hrt.trans (le_of_lt hs)) h'.2.1
      rw [setLIntegral_congr_fun measurableSet_Ioi heq0, lintegral_zero]
    · simp [show ∀ _s, K _s r = 0 from fun _s ↦ ite_eq_right fun h' ↦ hru h'.2.2]

end PrivateHelpers

/-! ### Integrability helpers and nonnegative conditional expectation pull-out -/

section IntegrabilityHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_setLIntegral_of_set {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet S)
    {f : ℝ≥0 → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω ↦ ∫⁻ s in {s : ℝ≥0 | (s, ω) ∈ S}, f s ω ∂nnvolume) := by
  classical
  have hEq (ω : Ω) : (∫⁻ s in {s : ℝ≥0 | (s, ω) ∈ S}, f s ω ∂nnvolume) =
      ∫⁻ s : ℝ≥0, (if (s, ω) ∈ S then f s ω else 0) ∂nnvolume := by
    have hpre : {s : ℝ≥0 | (s, ω) ∈ S} = (fun s : ℝ≥0 ↦ (id s, ω)) ⁻¹' S := rfl
    rw [hpre, ← lintegral_indicator (hS.preimage (measurable_id.prodMk measurable_const))]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : (s, ω) ∈ S
    · rw [Set.indicator_of_mem (show s ∈ (fun a ↦ (id a, ω)) ⁻¹' S from hs), ite_eq_left hs]
    · rw [Set.indicator_of_notMem (show s ∉ (fun a ↦ (id a, ω)) ⁻¹' S from hs), ite_eq_right hs]
  simp_rw [hEq]; exact (Measurable.ite hS hf measurable_const).lintegral_prod_left'

private lemma measurable_setIntegral_lt_le {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0)
    {f : ℝ≥0 → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω ↦ ∫ s in tailSet t (τ ω), f s ω ∂nnvolume) := by
  have hEq (ω : Ω) : (∫ s in tailSet t (τ ω), f s ω ∂nnvolume) =
      ∫ s : ℝ≥0, (if s ∈ tailSet t (τ ω) then f s ω else 0) ∂nnvolume := by
    rw [← integral_indicator (measurableSet_lt_le_set t (τ ω))]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ tailSet t (τ ω)
    · dsimp only; rw [Set.indicator_of_mem hs, ite_eq_left hs]
    · dsimp only; rw [Set.indicator_of_notMem hs, ite_eq_right hs]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt measurable_const (WithTop.continuous_coe.measurable.comp
    measurable_fst)).inter (measurableSet_le (WithTop.continuous_coe.measurable.comp
    measurable_fst) (hτ.comp measurable_snd))) hf
    measurable_const).stronglyMeasurable.integral_prod_left'.measurable

private lemma ae_lt_top_cumulativeIntegralAt_of_exp {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {a : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) {c : ℝ} (hc : 0 < c)
    (hexp : ∫⁻ ω, EReal.exp ((c : EReal) * (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤) :
    ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω < ⊤ := by
  filter_upwards [ae_lt_top (EReal.measurable_exp.comp (measurable_const.mul
    (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegralAt_ambient ha_prog hτ))))
    hexp.ne] with ω hω
  dsimp only [Function.comp_apply, Pi.mul_apply, Function.const_apply] at hω
  by_contra! htop
  rw [top_le_iff.mp htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc, EReal.exp_top] at hω
  exact lt_irrefl ⊤ hω

private lemma ae_eq_zero_of_memWeightedStoppingLp {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {a : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) {ξ : Ω → ℝ}
    (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ) :
    ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω = ⊤ → ξ ω = 0 := by
  have hξ_meas := hξ.stronglyMeasurable.measurable.mono hτ.measurableSpace_le le_rfl
  have hpθ : 0 < p / 2 * θ := mul_pos (div_pos hp zero_lt_two) hθ
  filter_upwards [ae_lt_top ((EReal.measurable_exp.comp (measurable_const.mul
    (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegralAt_ambient ha_prog hτ)))).mul
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_abs.measurable.comp hξ_meas).pow_const p))) hξ.lintegral_lt_top.ne] with ω hω ht
  dsimp only [Function.comp_apply, Pi.mul_apply, Function.const_apply] at hω
  rw [ht, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hpθ, EReal.exp_top] at hω
  have hzero : ENNReal.ofReal (|ξ ω| ^ p) = 0 := by
    by_contra! hne; rw [ENNReal.top_mul hne] at hω; exact lt_irrefl ⊤ hω
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hzero) (by positivity)))

/-- Hölder-weighted integrability of the tail integrand `a s ω * x s ω * exp(l * A(s, ω))` over
`{s ≤ τ ω}`. -/
theorem integrable_weighted_tail_of_random_horizon {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {p q l θ : ℝ} (hpq : p.HolderConjugate q)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx_prog : IsProgressive ℱ x)
    (hx_int : ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal (x t ω) ∂nnvolume) ^ p ∂P < ⊤)
    (hexp : ∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤) :
    ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a s ω * x s ω) *
        EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) ∂nnvolume ∂P < ⊤ := by
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (a s ω) * EReal.exp (((θ / 2 : ℝ) : EReal) *
      (cumulativeIntegral a s ω : EReal)) * ENNReal.ofReal (x s ω) ∂nnvolume
  let E : Ω → ℝ≥0∞ := fun ω ↦
    EReal.exp (((max (2 * l - θ) 0 / 2 : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal))
  have hI_meas : Measurable I := measurable_setLIntegral_of_set (measurableSet_le
    (WithTop.continuous_coe.measurable.comp measurable_fst) (hτ.measurable'.comp measurable_snd))
    (((ENNReal.continuous_ofReal.measurable.comp ha_prog.measurable).mul
      (EReal.measurable_exp.comp (measurable_const.mul
        (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegral ha_prog))))).mul
      (ENNReal.continuous_ofReal.measurable.comp hx_prog.measurable))
  have hE_meas : Measurable E := EReal.measurable_exp.comp (measurable_const.mul
    (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegralAt_ambient ha_prog hτ)))
  have hE_lt : ∫⁻ ω, E ω ^ q ∂P < ⊤ := by
    refine (lintegral_congr fun ω ↦ ?_).trans_lt hexp
    dsimp only [E]; rw [← EReal.exp_mul, mul_comm _ (q : EReal), ← mul_assoc, ← EReal.coe_mul,
      show q * (max (2 * l - θ) 0 / 2) = q / 2 * max (2 * l - θ) 0 by ring]
  have hholder : ∫⁻ ω, I ω * E ω ∂P < ⊤ :=
    (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hI_meas.aemeasurable hE_meas.aemeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpq.one_div_nonneg hx_int.ne)
        (ENNReal.rpow_lt_top_of_nonneg hpq.symm.one_div_nonneg hE_lt.ne))
  have hbound : ∀ᵐ ω ∂P, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a s ω * x s ω) *
        EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) ∂nnvolume ≤ I ω * E ω := by
    by_cases hθ : 2 * l ≤ θ
    · refine Eventually.of_forall fun ω ↦ ?_
      rw [show E ω = 1 by simp [E, max_eq_right (sub_nonpos.mpr hθ)], mul_one]
      refine lintegral_mono fun s ↦ ?_
      rw [ENNReal.ofReal_mul (ha_nn s ω), mul_right_comm]
      have hlθ : (l : EReal) ≤ ((θ / 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      gcongr
    · push Not at hθ
      have hpos : 0 < q / 2 * max (2 * l - θ) 0 :=
        mul_pos (div_pos hpq.symm.pos zero_lt_two) (lt_max_of_lt_left (sub_pos.mpr hθ))
      filter_upwards [ae_lt_top_cumulativeIntegralAt_of_exp hτ ha_prog hpos hexp] with ω hω_fin
      have hE_ne_top : E ω ≠ ⊤ := by
        dsimp only [E]; rw [← EReal.coe_ennreal_toReal hω_fin.ne, ← EReal.coe_mul, EReal.exp_coe]
        exact ENNReal.ofReal_ne_top
      rw [mul_comm (I ω) (E ω), ← lintegral_const_mul' _ _ hE_ne_top]
      refine setLIntegral_mono'
        (measurableSet_le WithTop.continuous_coe.measurable measurable_const) fun s hs ↦ ?_
      have hs_fin := (cumulativeIntegral_le_cumulativeIntegralAt a hs).trans_lt hω_fin
      have hle_exp : EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) ≤
          E ω * EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a s ω : EReal)) := by
        dsimp only [E]
        rw [← EReal.coe_ennreal_toReal hs_fin.ne, ← EReal.coe_ennreal_toReal hω_fin.ne,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
          EReal.exp_coe, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have := ENNReal.toReal_mono hω_fin.ne (cumulativeIntegral_le_cumulativeIntegralAt a hs)
        rw [show max (2 * l - θ) 0 / 2 = l - θ / 2 by rw [max_eq_left (sub_pos.mpr hθ).le]; ring]
        nlinarith
      rw [ENNReal.ofReal_mul (ha_nn s ω)]
      exact (mul_le_mul_of_nonneg_left hle_exp zero_le).trans_eq (by ring)
  exact (lintegral_mono_ae hbound).trans_lt hholder

/-- Hölder integrability of `ξ * exp(l * ∫_{t < s ≤ τ} a(s) ds)` under `MemWeightedStoppingLp`
and the exponential moment condition on `cumulativeIntegralAt a τ`. -/
theorem integrable_xi_mul_exp {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {p q l θ : ℝ} (hpq : p.HolderConjugate q)
    (hl : 0 ≤ l) {a : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    {ξ : Ω → ℝ} (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ)
    (hexp : ∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤) (t : ℝ≥0) :
    Integrable (fun ω ↦ ξ ω * Real.exp (l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω},
        a s ω ∂nnvolume)) P := by
  let It : Ω → ℝ := fun ω ↦ ∫ s in tailSet t (τ ω), a s ω ∂nnvolume
  have hξ_meas := hξ.stronglyMeasurable.measurable.mono hτ.measurableSpace_le le_rfl
  refine ⟨(hξ_meas.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
    (measurable_setIntegral_lt_le hτ.measurable' t ha_prog.measurable)))).aestronglyMeasurable, ?_⟩
  have hIt_le (ω : Ω) : ENNReal.ofReal (It ω) ≤ cumulativeIntegralAt a τ ω := by
    by_cases hi : IntegrableOn (fun s ↦ a s ω) (tailSet t (τ ω)) nnvolume
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s ↦ ha_nn s ω),
        cumulativeIntegralAt_eq_lintegral_le]
      exact lintegral_mono_set fun _ hs ↦ hs.2
    · simp only [It, integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
  have hpoint (ω : Ω) : ‖ξ ω * Real.exp (l * It ω)‖ₑ ≤
      ENNReal.ofReal (ξ ω) * EReal.exp ((l : EReal) * (cumulativeIntegralAt a τ ω : EReal)) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hξ_nn ω) (Real.exp_nonneg _)),
      ENNReal.ofReal_mul (hξ_nn ω), ← EReal.exp_coe]
    have hIt_nn : 0 ≤ It ω :=
      setIntegral_nonneg (measurableSet_lt_le_set t (τ ω)) fun s _ ↦ ha_nn s ω
    gcongr; rw [EReal.coe_mul, ← max_eq_left hIt_nn, ← EReal.coe_ennreal_ofReal]
    exact mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hIt_le ω))
      (EReal.coe_nonneg.mpr hl)
  refine (lintegral_mono hpoint).trans_lt ?_
  let F : Ω → ℝ≥0∞ := fun ω ↦ EReal.exp (((θ / 2 : ℝ) : EReal) *
    (cumulativeIntegralAt a τ ω : EReal)) * ENNReal.ofReal (ξ ω)
  let G : Ω → ℝ≥0∞ := fun ω ↦ EReal.exp (((max (2 * l - θ) 0 / 2 : ℝ) : EReal) *
    (cumulativeIntegralAt a τ ω : EReal))
  have hAτ_meas := measurable_cumulativeIntegralAt_ambient ha_prog hτ
  have hF_meas : Measurable F := (EReal.measurable_exp.comp (measurable_const.mul
    (measurable_coe_ennreal_ereal.comp hAτ_meas))).mul
      (ENNReal.continuous_ofReal.measurable.comp hξ_meas)
  have hG_meas : Measurable G := EReal.measurable_exp.comp
    (measurable_const.mul (measurable_coe_ennreal_ereal.comp hAτ_meas))
  have hF_lt : ∫⁻ ω, F ω ^ p ∂P < ⊤ := by
    refine (lintegral_congr fun ω ↦ ?_).trans_lt hξ.lintegral_lt_top
    dsimp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← EReal.exp_mul, mul_comm _ (p : EReal),
      ← mul_assoc, ← EReal.coe_mul, show p * (θ / 2) = p / 2 * θ by ring,
      ENNReal.ofReal_rpow_of_nonneg (hξ_nn ω) hpq.nonneg, abs_of_nonneg (hξ_nn ω)]
  have hG_lt : ∫⁻ ω, G ω ^ q ∂P < ⊤ := by
    refine (lintegral_congr fun ω ↦ ?_).trans_lt hexp
    dsimp only [G]; rw [← EReal.exp_mul, mul_comm _ (q : EReal), ← mul_assoc, ← EReal.coe_mul,
      show q * (max (2 * l - θ) 0 / 2) = q / 2 * max (2 * l - θ) 0 by ring]
  by_cases hθ : 2 * l ≤ θ
  · have hF1 : ∫⁻ ω, F ω ∂P < ⊤ := by
      have h := (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hF_meas.aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) P)).trans_lt (by
          simp only [ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
          exact ENNReal.rpow_lt_top_of_nonneg hpq.one_div_nonneg hF_lt.ne)
      simpa only [Pi.mul_apply, mul_one] using h
    rcases eq_or_lt_of_le (by linarith : 0 ≤ θ) with rfl | hθ_pos
    · obtain rfl : l = 0 := by linarith
      simpa [F] using hF1
    · refine (lintegral_mono_ae ?_).trans_lt hF1
      filter_upwards [ae_eq_zero_of_memWeightedStoppingLp hτ ha_prog hpq.pos hθ_pos hξ] with ω hω
      by_cases htop : cumulativeIntegralAt a τ ω = ⊤
      · simp [hω htop]
      · dsimp only [F]; rw [mul_comm (ENNReal.ofReal (ξ ω))]
        have hlθ : (l : EReal) ≤ ((θ / 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
        gcongr
  · push Not at hθ
    have hpos : 0 < q / 2 * max (2 * l - θ) 0 :=
      mul_pos (div_pos hpq.symm.pos zero_lt_two) (lt_max_of_lt_left (sub_pos.mpr hθ))
    have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (ξ ω) *
        EReal.exp ((l : EReal) * (cumulativeIntegralAt a τ ω : EReal)) ≤ F ω * G ω := by
      filter_upwards [ae_lt_top_cumulativeIntegralAt_of_exp hτ ha_prog hpos hexp] with ω hω_fin
      dsimp only [F, G]
      rw [← EReal.coe_ennreal_toReal hω_fin.ne, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        EReal.exp_coe, EReal.exp_coe, EReal.exp_coe,
        show max (2 * l - θ) 0 / 2 = l - θ / 2 by rw [max_eq_left (sub_pos.mpr hθ).le]; ring,
        show l * (cumulativeIntegralAt a τ ω).toReal =
          θ / 2 * (cumulativeIntegralAt a τ ω).toReal +
          (l - θ / 2) * (cumulativeIntegralAt a τ ω).toReal by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact le_of_eq (by ring)
    exact (lintegral_mono_ae hae).trans_lt ((ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
      hF_meas.aemeasurable hG_meas.aemeasurable).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hpq.one_div_nonneg hF_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg hpq.symm.one_div_nonneg hG_lt.ne)))

private lemma lintegral_mul_le_of_le_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    {x f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hle : x ≤ᵐ[P] P[f | m]) :
    ∫⁻ ω, w ω * ENNReal.ofReal (x ω) ∂P ≤ ∫⁻ ω, w ω * ENNReal.ofReal (f ω) ∂P := by
  classical
  have hcond_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (Eventually.of_forall hf_nn)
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
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nn),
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
      (Eventually.of_forall fun ω n k hnk ↦
        mul_le_mul_of_nonneg_right (heapprox_mono hnk ω) zero_le)
  rw [heq_sup _ hce_aem, heq_sup _ hf_aem]
  exact le_of_eq (iSup_congr fun n ↦ hsf (@SimpleFunc.eapprox Ω m w n))

end IntegrabilityHelpers

/-! ### Main random-horizon stochastic Gronwall inequality and corollaries -/

section RandomHorizonMain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_deltaA {ℱ : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) (t s : ℝ≥0) :
    Measurable[ℱ s] (fun ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) := by
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun u ω ↦ if t < u then ENNReal.ofReal (a u ω) else 0
  have hF_prog : IsProgressive ℱ F := fun T ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))
      (ENNReal.continuous_ofReal.measurable.comp (ha_prog T)) measurable_const
  have hEq (ω : Ω) : (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) =
      ∫⁻ u in Set.Iic s, F u ω ∂nnvolume := by
    have hind : (fun u : ℝ≥0 ↦ F u ω) = (Set.Ioi t).indicator (fun u ↦ ENNReal.ofReal (a u ω)) := by
      ext u; by_cases hu : t < u <;> simp [F, hu]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Iic]
  simp_rw [hEq]; exact (hF_prog.adapted_setLIntegral_Iic nnvolume) s

private lemma measurable_deltaA_joint {a : ℝ≥0 → Ω → ℝ}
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

private lemma measurable_tailLIntegral_joint {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ)
    {f : ℝ≥0 → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ≥0 × Ω ↦ ∫⁻ u in tailSet p.1 (τ p.2), f u p.2 ∂nnvolume) := by
  have hEq (p : ℝ≥0 × Ω) : (∫⁻ u in tailSet p.1 (τ p.2), f u p.2 ∂nnvolume) =
      ∫⁻ u : ℝ≥0, (if u ∈ tailSet p.1 (τ p.2) then f u p.2 else 0) ∂nnvolume := by
    rw [← lintegral_indicator (measurableSet_lt_le_set p.1 (τ p.2))]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ tailSet p.1 (τ p.2)
    · rw [Set.indicator_of_mem hu, ite_eq_left hu]
    · rw [Set.indicator_of_notMem hu, ite_eq_right hu]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt (WithTop.continuous_coe.measurable.comp
    (measurable_fst.comp measurable_fst)) (WithTop.continuous_coe.measurable.comp
    measurable_snd)).inter (measurableSet_le (WithTop.continuous_coe.measurable.comp
    measurable_snd) (hτ.comp (measurable_snd.comp measurable_fst))))
    (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    measurable_const).lintegral_prod_right'

private lemma ofReal_tail_ae {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    {l : ℝ} (hl : 0 ≤ l) {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a)
    (ha_nn : ∀ t ω, 0 ≤ a t ω) (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    {ξ : Ω → ℝ} (hξ_nn : ∀ ω, 0 ≤ ξ ω)
    (htail_ae : ∀ᵐ ω ∂P, ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a u ω * x u ω) ∂nnvolume < ⊤) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (ξ ω + l * ∫ u in tailSet s (τ ω), a u ω * x u ω ∂nnvolume) =
      ENNReal.ofReal (ξ ω) +
        ENNReal.ofReal l * ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume := by
  filter_upwards [htail_ae] with ω hω
  have hion : IntegrableOn (fun u ↦ a u ω * x u ω) (tailSet s (τ ω)) nnvolume := by
    refine ⟨((ha_prog.measurable.mul hx_prog.measurable).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict, ?_⟩
    refine (lintegral_mono fun u ↦ ?_).trans_lt (lt_of_le_of_lt
      (lintegral_mono_set (t := {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω})
        fun _ hu ↦ by rw [tailSet, Set.mem_ofPred_eq] at hu; exact hu.2) hω)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (ha_nn u ω) (hx_nn u ω))]
  rw [ENNReal.ofReal_add (hξ_nn ω) (mul_nonneg hl (setIntegral_nonneg
      (measurableSet_lt_le_set s (τ ω)) fun u _ ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))),
    ENNReal.ofReal_mul hl, ofReal_integral_eq_lintegral_ofReal hion
      (Eventually.of_forall fun u ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))]

private lemma inductive_step_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {l : ℝ} (hl : 0 ≤ l) {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a)
    (ha_nn : ∀ t ω, 0 ≤ a t ω) (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    {ξ : Ω → ℝ} (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ_meas : Measurable ξ)
    (hY_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ ξ ω + l *
      ∫ u in tailSet s (τ ω), a u ω * x u ω ∂nnvolume) P)
    (htail_ae : ∀ᵐ ω ∂P, ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a u ω * x u ω) ∂nnvolume < ⊤)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in tailSet t (τ ω'), a s ω' * x s ω' ∂nnvolume | ℱ t] ω)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
    ∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in tailSet t (τ ω),
      (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) ^ (n - 1) /
        ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal (ξ ω) * ((ENNReal.ofReal l * ∫⁻ u in tailSet t (τ ω),
        ENNReal.ofReal (a u ω) ∂nnvolume) ^ n / (n.factorial : ℝ≥0∞)) ∂P +
      ∫⁻ ω in E, (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ u in tailSet t (τ ω),
        (∫⁻ r in Set.Ioc t u, ENNReal.ofReal (a r ω) ∂nnvolume) ^ n /
          (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a u ω * x u ω) ∂nnvolume ∂P := by
  classical
  let ΔA : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume
  let ΔAτ : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ u in tailSet t (τ ω), ENNReal.ofReal (a u ω) ∂nnvolume
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ if ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω then
    (ENNReal.ofReal l) ^ n * ((ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞)) *
      ENNReal.ofReal (a s ω) else 0
  have hΔA_joint := measurable_deltaA_joint ha_prog.measurable t
  have hW_joint : Measurable (Function.uncurry W) := by
    change Measurable fun p : ℝ≥0 × Ω ↦ if p.2 ∈ E ∧ (p.1 : WithTop ℝ≥0) < τ p.2 then
      (ENNReal.ofReal l) ^ n * ((Function.uncurry ΔA p) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞)) *
        ENNReal.ofReal (Function.uncurry a p) else 0
    exact Measurable.ite (((ℱ.le t _ hE).preimage measurable_snd).inter (measurableSet_lt
      (WithTop.continuous_coe.measurable.comp measurable_fst) (hτ.measurable'.comp measurable_snd)))
      ((measurable_const.mul ((hΔA_joint.pow_const _).div_const _)).mul
        (ENNReal.continuous_ofReal.measurable.comp ha_prog.measurable)) measurable_const
  let Y (s : ℝ≥0) (ω : Ω) : ℝ := ξ ω + l * ∫ u in tailSet s (τ ω), a u ω * x u ω ∂nnvolume
  have hY_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ Y s ω := add_nonneg (hξ_nn ω) (mul_nonneg hl
    (setIntegral_nonneg (measurableSet_lt_le_set s (τ ω))
      fun u _ ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω)))
  have hR_rew : (∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in tailSet t (τ ω),
        (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω)
          ∂nnvolume ∂P) =
      ∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (x s ω) ∂P ∂nnvolume := by
    rw [← lintegral_indicator (ℱ.le t _ hE)]
    have h_ind : E.indicator (fun ω ↦ (ENNReal.ofReal l) ^ n * ∫⁻ s in tailSet t (τ ω),
        (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω)
          ∂nnvolume) = fun ω ↦ ∫⁻ s in Set.Ioi t, W s ω * ENNReal.ofReal (x s ω) ∂nnvolume := by
      ext ω; by_cases hω : ω ∈ E
      · have h_meas : Measurable (fun s ↦ (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
            ENNReal.ofReal (a s ω * x s ω)) :=
          (((hΔA_joint.comp (measurable_id.prodMk measurable_const)).pow_const _).div_const _).mul
            (ENNReal.continuous_ofReal.measurable.comp
              ((ha_prog.measurable.mul hx_prog.measurable).comp
                (measurable_id.prodMk measurable_const)))
        rw [Set.indicator_of_mem hω, ← setLIntegral_Ioi_ite_lt t (τ ω),
          ← lintegral_const_mul _ (h_meas.ite (measurableSet_lt WithTop.continuous_coe.measurable
            measurable_const) measurable_const)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        by_cases hs : (s : WithTop ℝ≥0) < τ ω
        · dsimp only [W]; rw [ite_eq_left (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) ⟨hω, hs⟩,
            ite_eq_left hs, ENNReal.ofReal_mul (ha_nn s ω)]; ring
        · dsimp only [W]; rw [ite_eq_right (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) (fun h ↦ hs h.2),
            zero_mul, ite_eq_right hs, mul_zero]
      · simp [W, hω]
    rw [h_ind]; exact lintegral_lintegral_swap (μ := P) (ν := nnvolume.restrict (Set.Ioi t))
      ((hW_joint.mul (ENNReal.continuous_ofReal.measurable.comp hx_prog.measurable)).comp
        measurable_swap).aemeasurable
  have hR_pull : (∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (x s ω) ∂P ∂nnvolume) ≤
      ∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P ∂nnvolume := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs ↦ ?_)
    have hWs : Measurable[ℱ s] (W s) := Measurable.ite
      ((ℱ.mono (le_of_lt hs) _ hE).inter (hτ.measurableSet_gt s))
      ((measurable_const.mul (((measurable_deltaA ha_prog t s).pow_const _).div_const _)).mul
        (ENNReal.continuous_ofReal.measurable.comp (ha_prog.adapted s))) measurable_const
    exact lintegral_mul_le_of_le_condExp (ℱ.le s) hWs (hY_nn s) (hY_int s) (hle s)
  have hsplit : (∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P ∂nnvolume) =
      (∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (ξ ω) ∂P ∂nnvolume) +
        ∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P ∂nnvolume := by
    have hinner (s : ℝ≥0) : ∫⁻ ω, W s ω * ENNReal.ofReal (Y s ω) ∂P =
        (∫⁻ ω, W s ω * ENNReal.ofReal (ξ ω) ∂P) + ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P := by
      have hae_mul : (fun ω ↦ W s ω * ENNReal.ofReal (Y s ω)) =ᵐ[P] fun ω ↦
          W s ω * ENNReal.ofReal (ξ ω) + W s ω * (ENNReal.ofReal l *
            ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) :=
        (ofReal_tail_ae hl ha_prog ha_nn hx_prog hx_nn hξ_nn htail_ae s).mono fun ω hω ↦ by
          dsimp only [Y]; rw [hω, mul_add]
      rw [lintegral_congr_ae hae_mul]
      exact lintegral_add_left ((hW_joint.comp (measurable_const.prodMk measurable_id)).mul
        (ENNReal.continuous_ofReal.measurable.comp hξ_meas)) _
    simp_rw [hinner]
    exact lintegral_add_left ((hW_joint.mul (ENNReal.continuous_ofReal.measurable.comp
      (hξ_meas.comp measurable_snd))).lintegral_prod_right') _
  have hterm1 : (∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * ENNReal.ofReal (ξ ω) ∂P ∂nnvolume) =
      ∫⁻ ω in E, ENNReal.ofReal (ξ ω) *
        ((ENNReal.ofReal l * ΔAτ ω) ^ n / (n.factorial : ℝ≥0∞)) ∂P := by
    have hWξ_meas : Measurable (Function.uncurry fun s ω ↦ W s ω * ENNReal.ofReal (ξ ω)) :=
      hW_joint.mul (ENNReal.continuous_ofReal.measurable.comp (hξ_meas.comp measurable_snd))
    rw [lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioi t)) (ν := P)
      hWξ_meas.aemeasurable, ← lintegral_indicator (ℱ.le t _ hE)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have ha_ω : Measurable (fun s ↦ ENNReal.ofReal (a s ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (ha_prog.measurable.comp (measurable_id.prodMk measurable_const))
      have h_meas : Measurable (fun s ↦ (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
          ENNReal.ofReal (a s ω)) :=
        (((hΔA_joint.comp (measurable_id.prodMk measurable_const)).pow_const _).div_const _).mul
          ha_ω
      have hid := lintegral_iterated_cumulative_div (n - 1) t (τ ω) ha_ω
      rw [Nat.sub_add_cancel hn] at hid
      rw [Set.indicator_of_mem hω, show (∫⁻ s in Set.Ioi t, W s ω * ENNReal.ofReal (ξ ω)
            ∂nnvolume) = (ENNReal.ofReal (ξ ω) * (ENNReal.ofReal l) ^ n) * ∫⁻ s in Set.Ioi t,
            (if (s : WithTop ℝ≥0) < τ ω then (ΔA s ω) ^ (n - 1) / ((n - 1).factorial : ℝ≥0∞) *
              ENNReal.ofReal (a s ω) else 0) ∂nnvolume by
          rw [← lintegral_const_mul _ (h_meas.ite (measurableSet_lt
            WithTop.continuous_coe.measurable measurable_const) measurable_const)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          dsimp only [W]; by_cases hs : (s : WithTop ℝ≥0) < τ ω
          · rw [ite_eq_left (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) ⟨hω, hs⟩, ite_eq_left hs]; ring
          · rw [ite_eq_right (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) (fun h ↦ hs h.2), zero_mul,
              ite_eq_right hs, mul_zero], setLIntegral_Ioi_ite_lt t (τ ω)]
      change (ENNReal.ofReal (ξ ω) * ENNReal.ofReal l ^ n) * _ = _
      rw [hid]; dsimp only [ΔAτ]; rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
    · simp [W, hω]
  have hterm2 : (∫⁻ s in Set.Ioi t, ∫⁻ ω, W s ω * (ENNReal.ofReal l *
          ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume) ∂P ∂nnvolume) =
      ∫⁻ ω in E, (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ u in tailSet t (τ ω),
        (ΔA u ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a u ω * x u ω) ∂nnvolume ∂P := by
    have h_tail_joint := measurable_tailLIntegral_joint hτ.measurable' (show Measurable
      (Function.uncurry fun u ω ↦ ENNReal.ofReal (a u ω * x u ω)) from
      ENNReal.continuous_ofReal.measurable.comp (ha_prog.measurable.mul hx_prog.measurable))
    have hWtail_meas : Measurable (Function.uncurry fun s ω ↦ W s ω * (ENNReal.ofReal l *
        ∫⁻ u in tailSet s (τ ω), ENNReal.ofReal (a u ω * x u ω) ∂nnvolume)) :=
      hW_joint.mul (measurable_const.mul h_tail_joint)
    rw [lintegral_lintegral_swap (μ := nnvolume.restrict (Set.Ioi t)) (ν := P)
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
      have h_eq_Ioi : (∫⁻ s in Set.Ioi t, W s ω * (ENNReal.ofReal l *
            ∫⁻ u in tailSet s (τ ω), h u ∂nnvolume) ∂nnvolume) =
          (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in Set.Ioi t, (if (s : WithTop ℝ≥0) < τ ω then g s
            else 0) * ∫⁻ u in tailSet s (τ ω), h u ∂nnvolume ∂nnvolume := by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp only [W, g]; by_cases hs : (s : WithTop ℝ≥0) < τ ω
        · rw [ite_eq_left (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) ⟨hω, hs⟩, ite_eq_left hs,
            pow_succ]; ring
        · rw [ite_eq_right (c := ω ∈ E ∧ (s : WithTop ℝ≥0) < τ ω) (fun h' ↦ hs h'.2),
            ite_eq_right hs, zero_mul, zero_mul, mul_zero]
      rw [h_eq_Ioi, lintegral_Ioi_mul_tail_swap t (τ ω) hg_meas hh_meas]
      congr 1; refine setLIntegral_congr_fun (measurableSet_lt_le_set t (τ ω)) fun u _ ↦ ?_
      have hid := lintegral_iterated_cumulative_div (n - 1) t (u : WithTop ℝ≥0) ha_ω
      rw [Nat.sub_add_cancel hn] at hid
      have hIoc_eq : tailSet t (u : WithTop ℝ≥0) = Set.Ioc t u := by
        ext s; simp only [tailSet, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_lt_coe,
          WithTop.coe_le_coe]
      rw [← hIoc_eq]; dsimp only [g, ΔA]; rw [hid, hIoc_eq]
    · simp [W, hω]
  exact hR_rew.trans_le (hR_pull.trans_eq (by rw [hsplit, hterm1, hterm2]))

private lemma inductive_setLIntegral_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {l : ℝ} (hl : 0 ≤ l) {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a)
    (ha_nn : ∀ t ω, 0 ≤ a t ω) (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω)
    {ξ : Ω → ℝ} (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ_meas : Measurable ξ)
    (hY_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ ξ ω + l *
      ∫ u in tailSet s (τ ω), a u ω * x u ω ∂nnvolume) P)
    (htail_ae : ∀ᵐ ω ∂P, ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal (a u ω * x u ω) ∂nnvolume < ⊤)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in tailSet t (τ ω'), a s ω' * x s ω' ∂nnvolume | ℱ t] ω)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
    ∫⁻ ω in E, ENNReal.ofReal (x t ω) ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal (ξ ω) * ∑ k ∈ Finset.range n,
          (ENNReal.ofReal l * ∫⁻ u in tailSet t (τ ω), ENNReal.ofReal (a u ω) ∂nnvolume) ^ k /
            (k.factorial : ℝ≥0∞) ∂P +
        ∫⁻ ω in E, (ENNReal.ofReal l) ^ n * ∫⁻ s in tailSet t (τ ω),
          (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) ^ (n - 1) /
            ((n - 1).factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, pow_one, tsub_self, one_mul]
    let Yt : Ω → ℝ := fun ω ↦ ξ ω + l * ∫ s in tailSet t (τ ω), a s ω * x s ω ∂nnvolume
    have hYt_nn : ∀ ω, 0 ≤ Yt ω := fun ω ↦ add_nonneg (hξ_nn ω) (mul_nonneg hl
      (setIntegral_nonneg (measurableSet_lt_le_set t (τ ω))
        fun s _ ↦ mul_nonneg (ha_nn s ω) (hx_nn s ω)))
    have hind_meas : Measurable[ℱ t] (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      let : MeasurableSpace Ω := ℱ t; exact measurable_const.indicator hE
    have h1 := lintegral_mul_le_of_le_condExp (ℱ.le t) hind_meas hYt_nn (hY_int t) (hle t)
    have hind_eq (f : Ω → ℝ) : ∫⁻ ω, E.indicator (fun _ ↦ 1) ω * ENNReal.ofReal (f ω) ∂P =
        ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂P := by
      rw [← lintegral_indicator (ℱ.le t _ hE)]
      refine lintegral_congr fun ω ↦ ?_; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hind_eq, hind_eq] at h1
    exact h1.trans_eq ((lintegral_congr_ae (ae_restrict_of_ae
      (ofReal_tail_ae hl ha_prog ha_nn hx_prog hx_nn hξ_nn htail_ae t))).trans
      (lintegral_add_left (ENNReal.continuous_ofReal.measurable.comp hξ_meas) _))
  | succ n hn ih =>
    have hstep := inductive_step_succ hτ hl ha_prog ha_nn hx_prog hx_nn hξ_nn hξ_meas
      hY_int htail_ae hle n hn t hE
    refine ih.trans (le_trans (add_le_add_right hstep _) ?_)
    rw [← add_assoc]; refine add_le_add (le_of_eq ?_) (by simp)
    have hf1 : Measurable (fun ω ↦ ENNReal.ofReal (ξ ω) * ∑ k ∈ Finset.range n,
        (ENNReal.ofReal l * ∫⁻ u in tailSet t (τ ω), ENNReal.ofReal (a u ω) ∂nnvolume) ^ k /
          (k.factorial : ℝ≥0∞)) :=
      (ENNReal.continuous_ofReal.measurable.comp hξ_meas).mul
        (Finset.measurable_sum _ fun k _ ↦ ((measurable_const.mul
          ((measurable_tailLIntegral_joint hτ.measurable'
            (show Measurable (Function.uncurry fun u ω ↦ ENNReal.ofReal (a u ω)) from
              ENNReal.continuous_ofReal.measurable.comp ha_prog.measurable)).comp
            (measurable_const.prodMk measurable_id))).pow_const _).div_const _)
    rw [← lintegral_add_left hf1]
    exact setLIntegral_congr_fun (ℱ.le t _ hE) fun ω _ ↦ by rw [Finset.sum_range_succ, mul_add]

private lemma tendsto_rem_lintegral_zero {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {l : ℝ} (hl_pos : 0 < l)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (hx_prog : IsProgressive ℱ x)
    (hD_lt : ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a s ω * x s ω) *
      EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) ∂nnvolume ∂P < ⊤)
    (t : ℝ≥0) (E : Set Ω) :
    Tendsto (fun n : ℕ ↦ ∫⁻ ω in E, (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in tailSet t (τ ω),
      (∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume) ^ n / (n.factorial : ℝ≥0∞) *
        ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P) atTop (𝓝 0) := by
  let ΔA : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ∫⁻ u in Set.Ioc t s, ENNReal.ofReal (a u ω) ∂nnvolume
  let D : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (a s ω * x s ω) * EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal))
      ∂nnvolume
  let R : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (ENNReal.ofReal l) ^ (n + 1) * ∫⁻ s in tailSet t (τ ω),
    (ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) ∂nnvolume
  have hS_le : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) ≤ τ q.2} :=
    measurableSet_le (WithTop.continuous_coe.measurable.comp measurable_fst)
      (hτ.measurable'.comp measurable_snd)
  have hD_meas : Measurable D := measurable_setLIntegral_of_set hS_le
    ((ENNReal.continuous_ofReal.measurable.comp (ha_prog.measurable.mul hx_prog.measurable)).mul
      (EReal.measurable_exp.comp (measurable_const.mul
        (measurable_coe_ennreal_ereal.comp (measurable_cumulativeIntegral ha_prog)))))
  have hR_meas (n : ℕ) : Measurable (R n) := measurable_const.mul (measurable_setLIntegral_of_set
    ((measurableSet_lt measurable_const (WithTop.continuous_coe.measurable.comp
      measurable_fst)).inter hS_le)
    (((measurable_deltaA_joint ha_prog.measurable t |>.pow_const _).div_const _).mul
      (ENNReal.continuous_ofReal.measurable.comp (ha_prog.measurable.mul hx_prog.measurable))))
  have hpt_le (n : ℕ) (s : ℝ≥0) (ω : Ω) :
      (ENNReal.ofReal l * ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) ≤
        EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) :=
    calc (ENNReal.ofReal l * ΔA s ω) ^ n / (n.factorial : ℝ≥0∞)
        ≤ (ENNReal.ofReal l * cumulativeIntegral a s ω) ^ n / (n.factorial : ℝ≥0∞) := by
          gcongr; exact lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)
      _ ≤ EReal.exp ((ENNReal.ofReal l * cumulativeIntegral a s ω : ℝ≥0∞) : EReal) :=
          pow_div_factorial_le_erealExp _ n
      _ = EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal)) := by
          rw [← ereal_mul_ennreal_eq hl_pos.le]
  have hterm_eq (n : ℕ) (s : ℝ≥0) (ω : Ω) :
      (ENNReal.ofReal l) ^ n * ((ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) *
        ENNReal.ofReal (a s ω * x s ω)) =
      (ENNReal.ofReal l * ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω) := by
    rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hR_bound (n : ℕ) (ω : Ω) : R n ω ≤ ENNReal.ofReal l * D ω := by
    have hsub : tailSet t (τ ω) ⊆ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := fun _ hs ↦ hs.2
    dsimp only [R]; rw [pow_succ', mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine mul_le_mul_of_nonneg_left ((lintegral_mono fun s ↦ ?_).trans
      (lintegral_mono_set hsub)) zero_le
    rw [hterm_eq, mul_comm _ (ENNReal.ofReal (a s ω * x s ω))]
    exact mul_le_mul_of_nonneg_left (hpt_le n s ω) zero_le
  rw [← lintegral_zero (μ := P.restrict E)]
  refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal l * D ω)
    hR_meas (fun n ↦ Eventually.of_forall (hR_bound n)) ?_ ?_
  · refine ne_top_of_le_ne_top
      (ENNReal.mul_lt_top (a := ENNReal.ofReal l) ENNReal.ofReal_lt_top hD_lt).ne ?_
    rw [lintegral_const_mul _ hD_meas]
    exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral E D) zero_le
  · filter_upwards [ae_restrict_of_ae (ae_lt_top hD_meas hD_lt.ne)] with ω hDω
    let bω : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (a s ω * x s ω) *
      EReal.exp ((l : EReal) * (cumulativeIntegral a s ω : EReal))
    have hbω_meas : Measurable bω :=
      (ENNReal.continuous_ofReal.measurable.comp ((ha_prog.measurable.mul hx_prog.measurable).comp
        (measurable_id.prodMk measurable_const))).mul (EReal.measurable_exp.comp
          (measurable_const.mul (measurable_coe_ennreal_ereal.comp
            ((measurable_cumulativeIntegral ha_prog).comp
              (measurable_id.prodMk measurable_const)))))
    have hbω_lt : ∫⁻ s in tailSet t (τ ω), bω s ∂nnvolume < ⊤ :=
      (lintegral_mono_set (fun _ hs ↦ hs.2 : tailSet t (τ ω) ⊆ _)).trans_lt hDω
    let Fω : ℕ → ℝ≥0 → ℝ≥0∞ := fun n s ↦
      (ENNReal.ofReal l * ΔA s ω) ^ n / (n.factorial : ℝ≥0∞) * ENNReal.ofReal (a s ω * x s ω)
    have hFω_meas (n : ℕ) : Measurable (Fω n) := (((measurable_const.mul
      ((measurable_deltaA_joint ha_prog.measurable t).comp (measurable_id.prodMk
        measurable_const))).pow_const _).div_const _).mul (ENNReal.continuous_ofReal.measurable.comp
      ((ha_prog.measurable.mul hx_prog.measurable).comp (measurable_id.prodMk measurable_const)))
    have hFω_lim : ∀ᵐ s ∂(nnvolume.restrict (tailSet t (τ ω))),
        Tendsto (fun n ↦ Fω n s) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top hbω_meas hbω_lt.ne] with s hs_lt
      by_cases hAs : cumulativeIntegral a s ω = ⊤
      · have hax0 : ENNReal.ofReal (a s ω * x s ω) = 0 := by
          by_contra! hne; dsimp only [bω] at hs_lt
          rw [hAs, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hl_pos, EReal.exp_top,
            ENNReal.mul_top hne] at hs_lt
          exact lt_irrefl ⊤ hs_lt
        simp [Fω, hax0]
      · have hΔ_fin : ΔA s ω < ⊤ := (lintegral_mono_set (Set.Ioc_subset_Ioc_left
          zero_le)).trans_lt (lt_top_iff_ne_top.mpr hAs)
        let r : ℝ := (ENNReal.ofReal l * ΔA s ω).toReal
        have hr_eq : ENNReal.ofReal l * ΔA s ω = ENNReal.ofReal r :=
          (ENNReal.ofReal_toReal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΔ_fin).ne).symm
        have h_enn_lim : Tendsto (fun n ↦ (ENNReal.ofReal l * ΔA s ω) ^ n / (n.factorial : ℝ≥0∞))
            atTop (𝓝 0) := by
          have h_of : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r ^ n / (n.factorial : ℝ)))
              atTop (𝓝 0) := by
            rw [← ENNReal.ofReal_zero]
            exact (ENNReal.continuous_ofReal.tendsto 0).comp
              (Real.summable_pow_div_factorial r).tendsto_atTop_zero
          refine h_of.congr fun n ↦ ?_
          rw [hr_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        simpa [Fω] using ENNReal.Tendsto.mul_const h_enn_lim (Or.inr ENNReal.ofReal_ne_top)
          (b := ENNReal.ofReal (a s ω * x s ω))
    have h_inner_lim : Tendsto (fun n ↦ ∫⁻ s in tailSet t (τ ω), Fω n s ∂nnvolume) atTop (𝓝 0) := by
      rw [← lintegral_zero (μ := nnvolume.restrict (tailSet t (τ ω)))]
      exact tendsto_lintegral_of_dominated_convergence bω hFω_meas (fun n ↦ Eventually.of_forall
        fun s ↦ by dsimp only [Fω, bω]; rw [mul_comm (ENNReal.ofReal (a s ω * x s ω))]
                   gcongr; exact hpt_le n s ω) hbω_lt.ne hFω_lim
    have h_outer := ENNReal.Tendsto.const_mul h_inner_lim (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal l)
    rw [mul_zero] at h_outer
    refine h_outer.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [R]; rw [pow_succ', mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    congr 1; exact setLIntegral_congr_fun (measurableSet_lt_le_set t (τ ω)) fun s _ ↦
      (hterm_eq n s ω).symm

/-- Extended-nonnegative set-integral form of the random-horizon stochastic Gronwall inequality:
for every `t : ℝ≥0` and `E` measurable in `ℱ t`,
`∫⁻ ω in E, ENNReal.ofReal (x t ω) ∂P ≤ ∫⁻ ω in E, ENNReal.ofReal (ξ ω * Real.exp (...)) ∂P`. -/
theorem setLIntegral_le_setLIntegral_mul_exp_of_random_horizon {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {p q l θ : ℝ} (hpq : p.HolderConjugate q) (hl : 0 ≤ l)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω) {ξ : Ω → ℝ}
    (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ)
    (hx_int : ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal (x t ω) ∂nnvolume) ^ p ∂P < ⊤)
    (hexp : ∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' * x s ω' ∂nnvolume | ℱ t] ω)
    (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
    ∫⁻ ω in E, ENNReal.ofReal (x t ω) ∂P ≤
      ∫⁻ ω in E, ENNReal.ofReal (ξ ω * Real.exp (l *
        ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω},
          a s ω ∂nnvolume)) ∂P := by
  have hξ_meas := hξ.stronglyMeasurable.measurable.mono hτ.measurableSpace_le le_rfl
  have hxi_exp := integrable_xi_mul_exp hτ hpq hl ha_prog ha_nn hξ_nn hξ hexp
  rcases eq_or_lt_of_le hl with rfl | hl_pos
  · have hind_meas : Measurable[ℱ t] (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      let : MeasurableSpace Ω := ℱ t; exact measurable_const.indicator hE
    have hstep := lintegral_mul_le_of_le_condExp (ℱ.le t) hind_meas hξ_nn
      (by simpa using hxi_exp t) (by simpa using hle t)
    have hind_eq (f : Ω → ℝ) : ∫⁻ ω, E.indicator (fun _ ↦ 1) ω * ENNReal.ofReal (f ω) ∂P =
        ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂P := by
      rw [← lintegral_indicator (ℱ.le t _ hE)]
      refine lintegral_congr fun ω ↦ ?_; by_cases hω : ω ∈ E <;> simp [hω]
    simpa [hind_eq] using hstep
  · have hξ_int : Integrable ξ P :=
      (hxi_exp 0).mono' hξ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hξ_nn ω)]
        exact le_mul_of_one_le_right (hξ_nn ω) (Real.one_le_exp (mul_nonneg hl_pos.le
          (setIntegral_nonneg (measurableSet_lt_le_set 0 (τ ω)) fun s _ ↦ ha_nn s ω))))
    have hD_lt :=
      integrable_weighted_tail_of_random_horizon hτ hpq ha_prog ha_nn hx_prog hx_int hexp
    have htail_plain_lt : ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω},
        ENNReal.ofReal (a s ω * x s ω) ∂nnvolume ∂P < ⊤ := by
      refine (lintegral_mono fun ω ↦ lintegral_mono fun s ↦ ?_).trans_lt hD_lt
      exact le_mul_of_one_le_right zero_le (EReal.one_le_exp_iff.mpr
        (mul_nonneg (EReal.coe_nonneg.mpr hl_pos.le) (EReal.coe_ennreal_nonneg _)))
    have htail_ae := ae_lt_top (measurable_setLIntegral_of_set (measurableSet_le
      (WithTop.continuous_coe.measurable.comp measurable_fst) (hτ.measurable'.comp measurable_snd))
      (show Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (a s ω * x s ω)) from
        ENNReal.continuous_ofReal.measurable.comp (ha_prog.measurable.mul hx_prog.measurable)))
      htail_plain_lt.ne
    have hY_int (s : ℝ≥0) : Integrable (fun ω ↦ ξ ω + l *
        ∫ u in tailSet s (τ ω), a u ω * x u ω ∂nnvolume) P := by
      refine hξ_int.add ((Integrable.const_mul ⟨(measurable_setIntegral_lt_le hτ.measurable' s
          (show Measurable (Function.uncurry fun u ω ↦ a u ω * x u ω) from
            ha_prog.measurable.mul hx_prog.measurable)).aestronglyMeasurable, ?_⟩) l)
      refine (lintegral_mono fun ω ↦ ?_).trans_lt htail_plain_lt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (setIntegral_nonneg
        (measurableSet_lt_le_set s (τ ω)) fun u _ ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))]
      by_cases hi : IntegrableOn (fun u ↦ a u ω * x u ω) (tailSet s (τ ω)) nnvolume
      · rw [ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun u ↦ mul_nonneg (ha_nn u ω) (hx_nn u ω))]
        exact lintegral_mono_set fun _ hu ↦ hu.2
      · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
    have hξ_zero : ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω = ⊤ → ξ ω = 0 := by
      by_cases hθ : 2 * l ≤ θ
      · exact ae_eq_zero_of_memWeightedStoppingLp hτ ha_prog hpq.pos (by linarith) hξ
      · push Not at hθ
        exact (ae_lt_top_cumulativeIntegralAt_of_exp hτ ha_prog
          (mul_pos (div_pos hpq.symm.pos zero_lt_two) (lt_max_of_lt_left (sub_pos.mpr hθ)))
          hexp).mono fun _ hlt htop ↦ absurd htop hlt.ne
    let ΔAτ : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ u in tailSet t (τ ω), ENNReal.ofReal (a u ω) ∂nnvolume
    let S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (ξ ω) * ∑ k ∈ Finset.range (n + 1),
      (ENNReal.ofReal l * ΔAτ ω) ^ k / (k.factorial : ℝ≥0∞)
    have hS_lim : Tendsto (fun n ↦ ∫⁻ ω in E, S n ω ∂P) atTop
        (𝓝 (∫⁻ ω in E, ENNReal.ofReal (ξ ω * Real.exp (l *
          ∫ s in tailSet t (τ ω), a s ω ∂nnvolume)) ∂P)) := by
      have hS_mono : Monotone S := fun n m hnm ω ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hnm 1))) zero_le
      have hS_meas (n : ℕ) : Measurable (S n) := (ENNReal.continuous_ofReal.measurable.comp
        hξ_meas).mul (Finset.measurable_sum _ fun k _ ↦ ((measurable_const.mul
        ((measurable_tailLIntegral_joint hτ.measurable'
          (show Measurable (Function.uncurry fun u ω ↦ ENNReal.ofReal (a u ω)) from
            ENNReal.continuous_ofReal.measurable.comp ha_prog.measurable)).comp
          (measurable_const.prodMk measurable_id))).pow_const _).div_const _)
      have h_tends : Tendsto (fun n ↦ ∫⁻ ω in E, S n ω ∂P) atTop
          (𝓝 (⨆ n : ℕ, ∫⁻ ω in E, S n ω ∂P)) :=
        tendsto_atTop_iSup fun n m hnm ↦ lintegral_mono (hS_mono hnm)
      rw [← lintegral_iSup hS_meas hS_mono] at h_tends
      have heq_ae : ∀ᵐ ω ∂(P.restrict E), (⨆ n : ℕ, S n ω) =
          ENNReal.ofReal (ξ ω * Real.exp (l * ∫ s in tailSet t (τ ω), a s ω ∂nnvolume)) := by
        filter_upwards [ae_restrict_of_ae hξ_zero] with ω hω
        dsimp only [S]
        rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1),
          tsum_pow_div_factorial_eq_erealExp]
        by_cases hAτ : cumulativeIntegralAt a τ ω = ⊤
        · simp [hω hAτ]
        · have hΔ_fin : ΔAτ ω < ⊤ := (show ΔAτ ω ≤ cumulativeIntegralAt a τ ω by
            dsimp only [ΔAτ]; rw [cumulativeIntegralAt_eq_lintegral_le]
            exact lintegral_mono_set fun _ hs ↦ hs.2).trans_lt (lt_top_iff_ne_top.mpr hAτ)
          have ha_ion : IntegrableOn (fun s ↦ a s ω) (tailSet t (τ ω)) nnvolume := by
            refine ⟨(ha_prog.measurable.comp (measurable_id.prodMk
                measurable_const)).aestronglyMeasurable.restrict, ?_⟩
            refine (lintegral_mono fun s ↦ ?_).trans_lt hΔ_fin
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ha_nn s ω)]
          rw [show ΔAτ ω = ENNReal.ofReal (∫ s in tailSet t (τ ω), a s ω ∂nnvolume) from
              (ofReal_integral_eq_lintegral_ofReal ha_ion
                (Eventually.of_forall fun s ↦ ha_nn s ω)).symm,
            ← ENNReal.ofReal_mul hl_pos.le, EReal.coe_ennreal_ofReal,
            max_eq_left (mul_nonneg hl_pos.le (setIntegral_nonneg (measurableSet_lt_le_set t (τ ω))
              fun s _ ↦ ha_nn s ω)), EReal.exp_coe, ← ENNReal.ofReal_mul (hξ_nn ω)]
      rwa [lintegral_congr_ae heq_ae] at h_tends
    have hsum_lim := hS_lim.add (tendsto_rem_lintegral_zero hτ hl_pos ha_prog hx_prog hD_lt t E)
    rw [add_zero] at hsum_lim
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim fun n ↦
      inductive_setLIntegral_bound hτ hl_pos.le ha_prog ha_nn hx_prog hx_nn hξ_nn hξ_meas
        hY_int htail_ae hle (n + 1) (Nat.succ_pos n) t hE

/-- **Main Random-Horizon Stochastic Gronwall Inequality**: for any probability space
`(Ω, mΩ, P)` with arbitrary filtration `ℱ`, any stopping time `τ`, conjugate exponents `p, q`,
constants `l ≥ 0` and `θ ∈ ℝ`, nonnegative `ξ ∈ MemWeightedStoppingLp ℱ P hτ a p θ`,
nonnegative progressive `a` and `x` satisfying the weighted integral bound `hx_int`, exponential
moment bound `hexp`, and backward conditional inequality `hle`, we have
`x t ≤ᵐ[P] P[fun ω' ↦ ξ ω' * exp(l * ∫_{t < s ≤ τ} a s ds) | ℱ t]` for every `t : ℝ≥0`. -/
theorem ae_le_condExp_mul_exp_of_random_horizon {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {p q l θ : ℝ} (hpq : p.HolderConjugate q) (hl : 0 ≤ l) {a x : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx_prog : IsProgressive ℱ x) (hx_nn : ∀ t ω, 0 ≤ x t ω) {ξ : Ω → ℝ}
    (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ)
    (hx_int : ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal (a t ω) *
      EReal.exp (((θ / 2 : ℝ) : EReal) * (cumulativeIntegral a t ω : EReal)) *
      ENNReal.ofReal (x t ω) ∂nnvolume) ^ p ∂P < ⊤)
    (hexp : ∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' * x s ω' ∂nnvolume | ℱ t] ω) :
    ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp (l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' ∂nnvolume) | ℱ t] ω := fun t ↦ by
  let g : Ω → ℝ := fun ω ↦ ξ ω * Real.exp (l * ∫ s in tailSet t (τ ω), a s ω ∂nnvolume)
  have hg_int := integrable_xi_mul_exp hτ hpq hl ha_prog ha_nn hξ_nn hξ hexp t
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ mul_nonneg (hξ_nn ω) (Real.exp_nonneg _)
  have hxt_int : Integrable (x t) P := integrable_condExp.mono'
    (g := P[fun ω' ↦ ξ ω' + l * ∫ s in tailSet t (τ ω'), a s ω' * x s ω' ∂nnvolume | ℱ t])
    ((hx_prog.adapted t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    ((hle t).mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hx_nn t ω)]; exact hω)
  let E : Set Ω := {ω | P[g | ℱ t] ω < x t ω}
  have hE : MeasurableSet[ℱ t] E :=
    measurableSet_lt stronglyMeasurable_condExp.measurable (hx_prog.adapted t)
  have hlint := setLIntegral_le_setLIntegral_mul_exp_of_random_horizon hτ hpq hl ha_prog ha_nn
    hx_prog hx_nn hξ_nn hξ hx_int hexp hle t hE
  rw [← ofReal_integral_eq_lintegral_ofReal hxt_int.integrableOn
      (Eventually.of_forall fun ω ↦ hx_nn t ω),
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (Eventually.of_forall hg_nn),
    ← setIntegral_condExp (ℱ.le t) hg_int hE] at hlint
  have h_le_int := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae_restrict
    (ae_restrict_of_ae (condExp_nonneg (Eventually.of_forall hg_nn))))).mp hlint
  have h_sub_nonpos : ∫ ω in E, (x t ω - P[g | ℱ t] ω) ∂P ≤ 0 := by
    rw [integral_sub hxt_int.integrableOn integrable_condExp.integrableOn]; linarith
  have hE_null : P E = 0 := by
    by_contra hne
    have hpos : 0 < ∫ ω in E, (x t - P[g | ℱ t]) ω ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ (hxt_int.sub integrable_condExp).integrableOn]
      · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono fun ω hω ↦
          ⟨Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hω)), hω⟩)
      · change ∀ᵐ ω ∂(P.restrict E), 0 ≤ (x t - P[g | ℱ t]) ω
        exact (ae_restrict_iff' (ℱ.le t _ hE)).mpr
          (Eventually.of_forall fun ω hω ↦ sub_nonneg.mpr (le_of_lt hω))
    exact absurd hpos (not_lt_of_ge h_sub_nonpos)
  rw [EventuallyLE, ae_iff, show {ω | ¬ x t ω ≤ P[g | ℱ t] ω} = E by ext; simp [E]]; exact hE_null

/-- Random-horizon stochastic Gronwall inequality specialized to `x ∈ MemWeightedIntProcess`. -/
theorem ae_le_condExp_mul_exp_of_memWeightedIntProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {p q l θ : ℝ} (hpq : p.HolderConjugate q) (hl : 0 ≤ l) {a x : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (hx : MemWeightedIntProcess ℱ P τ a p θ x) (hx_nn : ∀ t ω, 0 ≤ x t ω) {ξ : Ω → ℝ}
    (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ)
    (hexp : ∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' * x s ω' ∂nnvolume | ℱ t] ω) :
    ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp (l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' ∂nnvolume) | ℱ t] ω :=
  ae_le_condExp_mul_exp_of_random_horizon hτ hpq hl ha_prog ha_nn
    (hx.adapted.isOptional_real_of_isCadlag hx.isCadlag).isProgressive_nnreal hx_nn hξ_nn hξ
    (by simpa only [fun t ω ↦ abs_of_nonneg (hx_nn t ω)] using hx.lintegral_lt_top) hexp hle

/-- Random-horizon stochastic Gronwall inequality for `x ∈ MemWeightedSupProcess` when
`cumulativeIntegralAt a τ ≤ ENNReal.ofReal M` `P`-almost surely. -/
theorem ae_le_condExp_mul_exp_of_memWeightedSupProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {p q l θ M : ℝ} (hpq : p.HolderConjugate q) (hl : 0 ≤ l) (hM : 0 ≤ M)
    {a x : ℝ≥0 → Ω → ℝ} (ha_prog : IsProgressive ℱ a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (ha_bound : ∀ᵐ ω ∂P, cumulativeIntegralAt a τ ω ≤ ENNReal.ofReal M)
    (hx : MemWeightedSupProcess ℱ P τ a p θ x) (hx_nn : ∀ t ω, 0 ≤ x t ω) {ξ : Ω → ℝ}
    (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hξ : MemWeightedStoppingLp ℱ P hτ a p θ ξ)
    (hle : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' * x s ω' ∂nnvolume | ℱ t] ω) :
    ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp (l *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' ∂nnvolume) | ℱ t] ω := by
  let c : ℝ := q / 2 * max (2 * l - θ) 0
  have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg hpq.symm.nonneg zero_le_two) (le_max_right _ _)
  refine ae_le_condExp_mul_exp_of_memWeightedIntProcess hτ hpq hl ha_prog ha_nn
    (MemWeightedIntProcess.of_memWeightedSupProcess hx hpq.pos hM ha_bound) hx_nn hξ_nn hξ ?_ hle
  refine (lintegral_mono_ae (ha_bound.mono fun _ hω ↦ EReal.exp_monotone
    (b := ((c * M : ℝ) : EReal)) ?_)).trans_lt (by
      rw [lintegral_const, measure_univ, mul_one, EReal.exp_coe]; exact ENNReal.ofReal_lt_top)
  rw [EReal.coe_mul, ← max_eq_left hM, ← EReal.coe_ennreal_ofReal]
  exact mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω)
    (EReal.coe_nonneg.mpr hc_nn)

/-- If `a` is uniformly bounded below by `ε > 0` and `cumulativeIntegralAt a τ` has a finite
positive exponential moment `∫⁻ ω, EReal.exp (c * cumulativeIntegralAt a τ ω) ∂P < ⊤` (`0 < c`),
then `τ < ⊤` `P`-almost surely. -/
theorem ae_lt_top_stoppingTime_of_pos_of_exp_lt_top {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {a : ℝ≥0 → Ω → ℝ}
    (ha_prog : IsProgressive ℱ a) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (ha_pos : ∀ t ω, ε ≤ a t ω)
    (hexp : ∫⁻ ω, EReal.exp ((c : EReal) * (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤) :
    ∀ᵐ ω ∂P, τ ω < ⊤ := by
  filter_upwards [ae_lt_top_cumulativeIntegralAt_of_exp hτ ha_prog hc hexp] with ω hω
  by_contra! htop
  exact hω.ne (cumulativeIntegralAt_eq_top_of_pos_of_eq_top hε (fun t ↦ ha_pos t ω)
    (top_le_iff.mp htop))

end RandomHorizonMain

end PaperLib.ProbabilityTheory
