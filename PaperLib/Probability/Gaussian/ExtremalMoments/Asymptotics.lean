module

public import PaperLib.Probability.Gaussian.ExtremalMoments.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.HasLaw

/-!
# Gaussian Extremal Moments: Monotonicity, Tail Bounds, and Asymptotics

Positivity and layer-cake strict monotonicity of `PaperLib.ProbabilityTheory.gaussianExtremeMean`
and `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment`, non-asymptotic `2 log n + 2` and
sub-Gaussian tail bounds for the extremal and non-extremal coordinates, sharp logarithmic
asymptotics `μ_n / √(2 log n) → 1` and `s_n / (2 log n) → 1`, and concrete small-dimension
separation results for `n = 2, 3`.

## Main results

- `PaperLib.ProbabilityTheory.gaussianExtremeMean_mono`,
  `PaperLib.ProbabilityTheory.gaussianExtremeMean_pos`,
  `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment_le_succ`,
  `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment_lt_succ`,
  `PaperLib.ProbabilityTheory.one_le_gaussianExtremeSqMoment`,
  `PaperLib.ProbabilityTheory.one_lt_gaussianExtremeSqMoment`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment_pos`.
- `PaperLib.ProbabilityTheory.gaussianExtremeSqMoment_le_two_log_add`,
  `PaperLib.ProbabilityTheory.measureReal_abs_apply_extremeIndex_gt_le`,
  `PaperLib.ProbabilityTheory.cond_measureReal_abs_ne_extremeIndex_gt_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.cond_measureReal_abs_ne_extremeIndex_gt_le`.
- `PaperLib.ProbabilityTheory.tendsto_gaussianExtremeMean_div_sqrt_two_log`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianExtremeSqMoment_div_two_log`.
- `PaperLib.ProbabilityTheory.gaussianExtremeCrossMoment_three_neg`,
  `PaperLib.ProbabilityTheory.gaussianNonExtremeSqMoment_three_lt_one`.

## References

- Svante Janson, *Gaussian Hilbert Spaces*, Cambridge University Press, 1997
  (DOI: 10.1017/cbo9780511526169).
- M. R. Leadbetter, Georg Lindgren, and Holger Rootzén, *Extremes and Related Properties of
  Random Sequences and Processes*, Springer, 1983 (DOI: 10.1007/978-1-4612-5449-2).
- Uffe Haagerup, *The best constants in the Khintchine inequality*, Studia Mathematica 70 (1981),
  231–283 (DOI: 10.4064/sm-70-3-231-283).
- Rafał Latała, *Estimates of moments and tails of Gaussian chaoses*, The Annals of Probability 34
  (2006), 2315–2331 (DOI: 10.1214/009117906000000421).
- Enkelejd Hashorva, Dmitry Korshunov, and Vladimir I. Piterbarg, *Asymptotic expansion of
  Gaussian chaos via probabilistic approach*, Extremes 18 (2015), 315–347
  (DOI: 10.1007/s10687-015-0215-3).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 4. Positivity and Strict Layer-Cake Monotonicity -/

section PositivityMonotonicity

/-- Monotonicity of `PaperLib.ProbabilityTheory.gaussianExtremeMean` for `1 ≤ m ≤ n`. -/
theorem gaussianExtremeMean_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    gaussianExtremeMean m ≤ gaussianExtremeMean n := by
  have hm_ne : NeZero m := ⟨by omega⟩
  have hn_ne : NeZero n := ⟨by omega⟩
  rw [gaussianExtremeMean_eq_integral_sup' m, gaussianExtremeMean_eq_integral_sup' n]
  have hind : iIndepFun (fun i : Fin m ↦ fun x : Fin n → ℝ ↦ x (Fin.castLE hmn i))
      (iidStdGaussian n) :=
    (iIndepFun_eval_iidStdGaussian n).precomp (Fin.castLE_injective hmn)
  have hpi : HasLaw (fun x : Fin n → ℝ ↦ fun i : Fin m ↦ x (Fin.castLE hmn i))
      (iidStdGaussian m) (iidStdGaussian n) := by
    rw [iidStdGaussian_def]
    exact hind.hasLaw_pi fun i ↦ hasLaw_eval_iidStdGaussian n (Fin.castLE hmn i)
  have hcont : Continuous (fun y : Fin m → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty y) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  rw [← hpi.integral_comp hcont.aestronglyMeasurable]
  refine integral_mono (hpi.integrable_comp (integrable_sup'_iidStdGaussian m))
    (integrable_sup'_iidStdGaussian n) fun x ↦ ?_
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    Finset.le_sup' x (Finset.mem_univ (Fin.castLE hmn i))

/-- Strict positivity of `PaperLib.ProbabilityTheory.gaussianExtremeMean n` for every `n ≥ 2`. -/
theorem gaussianExtremeMean_pos {n : ℕ} (hn : 2 ≤ n) : 0 < gaussianExtremeMean n := by
  have h2 : 0 < gaussianExtremeMean 2 := by
    rw [gaussianExtremeMean_two]; exact div_pos one_pos (Real.sqrt_pos.mpr Real.pi_pos)
  exact h2.trans_le (gaussianExtremeMean_mono (by norm_num) hn)

private lemma measureReal_sup'_sq_gt_eq {n : ℕ} [NeZero n] {y : ℝ} (hy : 0 < y) :
    (iidStdGaussian n).real {x : Fin n → ℝ | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2} =
      1 - (cdf (gaussianReal 0 1) (Real.sqrt y)) ^ n +
        (1 - cdf (gaussianReal 0 1) (Real.sqrt y)) ^ n := by
  let t : ℝ := Real.sqrt y
  have ht : 0 < t := Real.sqrt_pos.mpr hy
  let M : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty x
  have hset : {x : Fin n → ℝ | y < (M x) ^ 2} =
      {x : Fin n → ℝ | t < M x} ∪ {x : Fin n → ℝ | M x < -t} := by
    ext x; simp only [mem_ofPred_eq, mem_union]
    rw [← Real.sq_sqrt hy.le, sq_lt_sq, abs_of_pos ht]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (abs_pos.mp (ht.trans h)) with hneg | hpos
      · rw [abs_of_neg hneg] at h; exact Or.inr (by linarith)
      · rw [abs_of_pos hpos] at h; exact Or.inl h
    · rintro (h | h)
      · exact h.trans_le (le_abs_self _)
      · exact (by linarith : t < -M x).trans_le (neg_le_abs _)
  have hdisj : Disjoint {x : Fin n → ℝ | t < M x} {x : Fin n → ℝ | M x < -t} := by
    rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩; simp only [mem_ofPred_eq] at h1 h2; linarith
  have hM_cont : Continuous M :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  rw [hset, measureReal_union hdisj (measurableSet_lt hM_cont.measurable measurable_const)]
  have hcompl : {x : Fin n → ℝ | t < M x} = {x : Fin n → ℝ | M x ≤ t}ᶜ := by ext x; simp [not_le]
  have hpart1 : (iidStdGaussian n).real {x : Fin n → ℝ | t < M x} =
      1 - (cdf (gaussianReal 0 1) t) ^ n := by
    rw [hcompl, measureReal_compl (measurableSet_le hM_cont.measurable measurable_const),
      probReal_univ, TauCeti.Probability.measureReal_setOf_max_le_iid
        (iIndepFun_eval_iidStdGaussian n) (hasLaw_eval_iidStdGaussian n) t, Fintype.card_fin]
  have hpart2 : (iidStdGaussian n).real {x : Fin n → ℝ | M x < -t} =
      (1 - cdf (gaussianReal 0 1) t) ^ n := by
    have hcongr : {x : Fin n → ℝ | M x < -t} =ᵐ[iidStdGaussian n] {x : Fin n → ℝ | M x ≤ -t} := by
      have hnull : ∀ᵐ x ∂iidStdGaussian n, ∀ i : Fin n, x i ≠ -t := by
        rw [ae_all_iff]; intro i
        have hns : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        have h0 : (gaussianReal 0 1) {-t} = 0 := measure_singleton (-t)
        rw [← (hasLaw_eval_iidStdGaussian n i).map_eq,
          Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (-t))] at h0
        have h0' : (iidStdGaussian n) {a : Fin n → ℝ | a i = -t} = 0 := by
          simpa [Set.preimage] using h0
        simpa only [ae_iff, not_not] using h0'
      filter_upwards [hnull] with x hx
      simp only [M, Finset.sup'_lt_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ (h i).le, fun h i ↦ lt_of_le_of_ne (h i) (hx i)⟩
    rw [measureReal_congr hcongr, TauCeti.Probability.measureReal_setOf_max_le_iid
      (iIndepFun_eval_iidStdGaussian n) (hasLaw_eval_iidStdGaussian n) (-t),
      Fintype.card_fin, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [hpart1, hpart2]

private lemma integrableOn_Ioi_measureReal_sup'_sq (n : ℕ) [NeZero n] :
    IntegrableOn (fun y : ℝ ↦
      (iidStdGaussian n).real {x : Fin n → ℝ | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2})
      (Ioi (0 : ℝ)) := by
  let f : (Fin n → ℝ) → ℝ := fun x ↦ (Finset.univ.sup' Finset.univ_nonempty x) ^ 2
  have hf_int : Integrable f (iidStdGaussian n) := by
    have heq : f = fun x ↦ (x (extremeIndex x)) ^ 2 := by
      ext x; simp only [f, apply_extremeIndex_eq_sup' x]
    rw [heq]; exact integrable_sq_apply_extremeIndex_iidStdGaussian n
  have hmeas : Measurable (fun y : ℝ ↦ (iidStdGaussian n).real {x | y < f x}) :=
    Measurable.ennreal_toReal
      (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hst h)
  have hlt := lintegral_eq_lintegral_meas_lt (iidStdGaussian n) (ae_of_all _ fun _ ↦ sq_nonneg _)
    hf_int.aemeasurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ y in Ioi (0 : ℝ), ‖(iidStdGaussian n).real {x | y < f x}‖ₑ) =
      ∫⁻ y in Ioi (0 : ℝ), (iidStdGaussian n) {x | y < f x} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.eNorm_of_nonneg measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]; exact hlt ▸ hf_int.lintegral_lt_top

private lemma gaussianExtremeSqMoment_eq_integral_Ioi (n : ℕ) [NeZero n] :
    gaussianExtremeSqMoment n =
      ∫ y in Ioi (0 : ℝ),
        (iidStdGaussian n).real {x : Fin n → ℝ |
          y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2} := by
  rw [gaussianExtremeSqMoment_eq n]
  have heq : (fun x : Fin n → ℝ ↦ (x (extremeIndex x)) ^ 2) =
      fun x ↦ (Finset.univ.sup' Finset.univ_nonempty x) ^ 2 := by
    ext x; rw [apply_extremeIndex_eq_sup' x]
  rw [heq]
  exact Integrable.integral_eq_integral_meas_lt (by
    simpa only [← heq] using integrable_sq_apply_extremeIndex_iidStdGaussian n)
    (ae_of_all _ fun _ ↦ sq_nonneg _)

private lemma layercake_diff_nonneg_and_pos (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    let u := cdf (gaussianReal 0 1) (Real.sqrt y)
    0 ≤ (1 - u ^ (n + 1) + (1 - u) ^ (n + 1)) - (1 - u ^ n + (1 - u) ^ n) ∧
      (2 ≤ n →
        0 < (1 - u ^ (n + 1) + (1 - u) ^ (n + 1)) - (1 - u ^ n + (1 - u) ^ n)) := by
  intro u
  have hu_gt : 1 / 2 < u := by
    dsimp only [u]; rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (Real.sqrt_pos.mpr hy)
  have hu_lt : u < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1u_lt : 1 - u < u := by linarith
  have hdiff : (1 - u ^ (n + 1) + (1 - u) ^ (n + 1)) - (1 - u ^ n + (1 - u) ^ n) =
      u * (1 - u) * (u ^ (n - 1) - (1 - u) ^ (n - 1)) := by
    cases n with | zero => omega | succ k => simp [pow_succ]; ring
  rw [hdiff]
  refine ⟨mul_nonneg (mul_nonneg (by linarith) h1u_pos.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ h1u_pos.le h1u_lt.le _)), fun hn2 ↦ ?_⟩
  exact mul_pos (mul_pos (by linarith) h1u_pos)
    (sub_pos.mpr (pow_lt_pow_left₀ h1u_lt h1u_pos.le (by omega)))

/-- Monotonicity of the extremal second moment: `s_n ≤ s_{n+1}` for all `n ≥ 1`. -/
theorem gaussianExtremeSqMoment_le_succ {n : ℕ} (hn : 1 ≤ n) :
    gaussianExtremeSqMoment n ≤ gaussianExtremeSqMoment (n + 1) := by
  have hne : NeZero n := ⟨by omega⟩
  rw [gaussianExtremeSqMoment_eq_integral_Ioi n, gaussianExtremeSqMoment_eq_integral_Ioi (n + 1)]
  refine setIntegral_mono_on (integrableOn_Ioi_measureReal_sup'_sq n)
    (integrableOn_Ioi_measureReal_sup'_sq (n + 1)) measurableSet_Ioi fun y hy ↦ ?_
  rw [measureReal_sup'_sq_gt_eq (n := n) hy, measureReal_sup'_sq_gt_eq (n := n + 1) hy]
  linarith [(layercake_diff_nonneg_and_pos n hn hy).1]

/-- Strict monotonicity of the extremal second moment: `s_n < s_{n+1}` for all `n ≥ 2`. -/
theorem gaussianExtremeSqMoment_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    gaussianExtremeSqMoment n < gaussianExtremeSqMoment (n + 1) := by
  have hne : NeZero n := ⟨by omega⟩
  rw [gaussianExtremeSqMoment_eq_integral_Ioi n, gaussianExtremeSqMoment_eq_integral_Ioi (n + 1)]
  have hpos :
      0 < ∫ y in Ioi (0 : ℝ),
        ((iidStdGaussian (n + 1)).real {x | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2} -
          (iidStdGaussian n).real {x | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2}) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆
          Function.support (fun y : ℝ ↦
            (iidStdGaussian (n + 1)).real
              {x | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2} -
            (iidStdGaussian n).real {x | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2}) ∩
          Ioi (0 : ℝ) := fun y hy ↦ ⟨Function.mem_support.mpr (by
        rw [measureReal_sup'_sq_gt_eq (n := n) hy, measureReal_sup'_sq_gt_eq (n := n + 1) hy]
        exact ((layercake_diff_nonneg_and_pos n (by omega) hy).2 hn).ne'), hy⟩
      exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [measureReal_sup'_sq_gt_eq (n := n) hy, measureReal_sup'_sq_gt_eq (n := n + 1) hy]
      exact (layercake_diff_nonneg_and_pos n (by omega) hy).1
    · exact (integrableOn_Ioi_measureReal_sup'_sq (n + 1)).sub
        (integrableOn_Ioi_measureReal_sup'_sq n)
  rw [integral_sub (integrableOn_Ioi_measureReal_sup'_sq (n + 1))
    (integrableOn_Ioi_measureReal_sup'_sq n)] at hpos
  linarith

/-- Lower bound `1 ≤ s_n` for all `n ≥ 1`. -/
theorem one_le_gaussianExtremeSqMoment {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ gaussianExtremeSqMoment n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih => exact ih.trans (gaussianExtremeSqMoment_le_succ hk)

/-- Strict lower bound `1 < s_n` for all `n ≥ 3`. -/
theorem one_lt_gaussianExtremeSqMoment {n : ℕ} (hn : 3 ≤ n) :
    1 < gaussianExtremeSqMoment n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using gaussianExtremeSqMoment_lt_succ (n := 2) le_rfl
  | succ k hk ih => exact ih.trans_le (gaussianExtremeSqMoment_le_succ (by omega))

/-- Strict positivity `0 < w_n` of the non-extremal second moment for all `n ≥ 2`. -/
theorem gaussianNonExtremeSqMoment_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < gaussianNonExtremeSqMoment n := by
  have hne : NeZero n := ⟨by omega⟩
  rw [gaussianNonExtremeSqMoment_eq_integral hn]
  refine mul_pos (inv_pos.mpr (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n)))) ?_
  have hint :
      Integrable (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2)
        (iidStdGaussian n) := by
    have hsum : (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) =
        fun x ↦ (∑ j : Fin n, x j ^ 2) - (x (extremeIndex x)) ^ 2 := by
      ext x
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2)
        (Finset.mem_univ (extremeIndex x))]
    rw [hsum]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_eval_iidStdGaussian n j 2 ENNReal.ofNat_ne_top).integrable_sq).sub
      (integrable_sq_apply_extremeIndex_iidStdGaussian n)
  have hae_pos :
      ∀ᵐ x ∂iidStdGaussian n, 0 < ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2 := by
    have hae_nz : ∀ᵐ x ∂iidStdGaussian n, ∀ i : Fin n, x i ≠ 0 := by
      rw [ae_all_iff]; intro i
      have hns : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      have h0 : (gaussianReal 0 1) {0} = 0 := measure_singleton 0
      rw [← (hasLaw_eval_iidStdGaussian n i).map_eq,
        Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0)] at h0
      have h0' : (iidStdGaussian n) {a : Fin n → ℝ | a i = 0} = 0 := by
        simpa [Set.preimage] using h0
      simpa only [ae_iff, not_not] using h0'
    filter_upwards [hae_nz] with x hx
    have herase_ne : (Finset.univ.erase (extremeIndex x)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    obtain ⟨j₀, hj₀⟩ := herase_ne
    exact lt_of_lt_of_le (sq_pos_iff.mpr (hx j₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) hj₀)
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)) hint]
  have hfull : (iidStdGaussian n)
      (Function.support fun x : Fin n → ℝ ↦
        ∑ j ∈ Finset.univ.erase (extremeIndex x), x j ^ 2) = 1 := by
    rw [← measure_univ (μ := iidStdGaussian n)]
    refine measure_congr ?_
    filter_upwards [hae_pos] with x hx
    exact ⟨fun _ ↦ trivial, fun _ ↦ Function.mem_support.mpr hx.ne'⟩
  rw [hfull]; exact zero_lt_one

end PositivityMonotonicity

/-! ### 5. Non-Asymptotic Moment and Sub-Gaussian Tail Bounds -/

section NonAsymptoticTails

private lemma measureReal_abs_gaussianReal_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {z : ℝ | t < |z|} ≤ Real.exp (-t ^ 2 / 2) := by
  have hsub : {z : ℝ | t < |z|} = Ioi t ∪ Iio (-t) := by
    ext z; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith);
      exact Or.inl h; exact Or.inr (by linarith)]
  have hQ1 : (gaussianReal 0 1).real (Ioi t) = gaussianQ t := (gaussianQ_eq_measureReal_Ioi t).symm
  have hQ2 : (gaussianReal 0 1).real (Iio (-t)) = gaussianQ t := by
    have hneg : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    calc (gaussianReal 0 1).real (Iio (-t))
        = ((gaussianReal 0 1).map (fun z : ℝ ↦ -z)).real (Iio (-t)) := by rw [hneg]
      _ = (gaussianReal 0 1).real ((fun z : ℝ ↦ -z) ⁻¹' Iio (-t)) :=
          map_measureReal_apply measurable_neg measurableSet_Iio
      _ = (gaussianReal 0 1).real (Ioi t) := by congr 1; ext z; simp
      _ = gaussianQ t := hQ1
  calc (gaussianReal 0 1).real {z : ℝ | t < |z|}
      = (gaussianReal 0 1).real (Ioi t ∪ Iio (-t)) := by rw [hsub]
    _ ≤ (gaussianReal 0 1).real (Ioi t) + (gaussianReal 0 1).real (Iio (-t)) :=
        measureReal_union_le _ _
    _ = 2 * gaussianQ t := by rw [hQ1, hQ2]; ring
    _ ≤ 2 * ((1 / 2) * Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two ht) zero_le_two
    _ = Real.exp (-t ^ 2 / 2) := by ring

private lemma integrableOn_exp_neg_half_Ioi (L : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y / 2)) (Ioi L) ∧
      ∫ y in Ioi L, Real.exp (-y / 2) = 2 * Real.exp (-L / 2) := by
  let F : ℝ → ℝ := fun y ↦ -2 * Real.exp (-y / 2)
  have hderiv : ∀ y ∈ Ici L, HasDerivAt F (Real.exp (-y / 2)) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-(1 / 2)) y := by
      simpa [neg_div] using ((hasDerivAt_id y).neg.div_const 2)
    exact (hlin.exp.const_mul (-2)).congr_deriv (by ring)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have htop : Tendsto (fun y : ℝ ↦ -y / 2) atTop atBot := by
      simpa [neg_div] using
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (two_pos : (0 : ℝ) < 2)
    simpa [F] using (tendsto_const_nhds (x := (-2 : ℝ))).mul (Real.tendsto_exp_atBot.comp htop)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim
  exact ⟨hint, by simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim⟩

/-- Non-asymptotic logarithmic upper bound on the extremal second moment: for every `n ≥ 1`,
`s_n ≤ 2 * log n + 2`. -/
theorem gaussianExtremeSqMoment_le_two_log_add {n : ℕ} (hn : 1 ≤ n) :
    gaussianExtremeSqMoment n ≤ 2 * Real.log n + 2 := by
  have hne : NeZero n := ⟨by omega⟩
  rw [gaussianExtremeSqMoment_eq_integral_Ioi n]
  let L : ℝ := 2 * Real.log n
  have hL_nn : 0 ≤ L := mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast hn))
  let h : ℝ → ℝ := fun y ↦
    (iidStdGaussian n).real {x : Fin n → ℝ | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2}
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) := integrableOn_Ioi_measureReal_sup'_sq n
  have hsplit : ∫ y in Ioi (0 : ℝ), h y = (∫ y in Ioc 0 L, h y) + ∫ y in Ioi L, h y := by
    rw [← Ioc_union_Ioi_eq_Ioi hL_nn]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hh_int.mono_set Ioc_subset_Ioi_self) (hh_int.mono_set (Ioi_subset_Ioi hL_nn))
  have hpart1 : ∫ y in Ioc 0 L, h y ≤ 2 * Real.log n := by
    have hle1 : ∫ y in Ioc 0 L, h y ≤ ∫ _y in Ioc 0 L, (1 : ℝ) :=
      setIntegral_mono_on (hh_int.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun _ _ ↦ measureReal_le_one
    simpa [L, Real.volume_real_Ioc_of_le hL_nn] using hle1
  have hpart2 : ∫ y in Ioi L, h y ≤ 2 := by
    have hmaj : ∀ y ∈ Ioi L, h y ≤ (n : ℝ) * Real.exp (-y / 2) := fun y hy ↦ by
      have hy_pos : 0 < y := hL_nn.trans_lt hy
      have hsub : {x : Fin n → ℝ | y < (Finset.univ.sup' Finset.univ_nonempty x) ^ 2} ⊆
          ⋃ i : Fin n, {x : Fin n → ℝ | Real.sqrt y < |x i|} := by
        intro x hx
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
        refine mem_iUnion.mpr ⟨i, ?_⟩
        simp only [mem_ofPred_eq] at hx ⊢
        rw [hi, ← Real.sq_sqrt hy_pos.le, sq_lt_sq, abs_of_pos (Real.sqrt_pos.mpr hy_pos)] at hx
        exact hx
      calc h y ≤ (iidStdGaussian n).real (⋃ i : Fin n, {x : Fin n → ℝ | Real.sqrt y < |x i|}) :=
            measureReal_mono hsub
        _ ≤ ∑ i : Fin n, (iidStdGaussian n).real {x : Fin n → ℝ | Real.sqrt y < |x i|} :=
            measureReal_iUnion_fintype_le _
        _ = ∑ _i : Fin n, (gaussianReal 0 1).real {z : ℝ | Real.sqrt y < |z|} :=
            Finset.sum_congr rfl fun i _ ↦ (hasLaw_eval_iidStdGaussian n i).measureReal_eq
              (measurableSet_lt measurable_const continuous_abs.measurable)
        _ ≤ ∑ _i : Fin n, Real.exp (-(Real.sqrt y) ^ 2 / 2) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_abs_gaussianReal_gt_le (Real.sqrt_nonneg y)
        _ = (n : ℝ) * Real.exp (-y / 2) := by
            simp [Real.sq_sqrt hy_pos.le, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨hint_exp, hint_eq⟩ := integrableOn_exp_neg_half_Ioi L
    calc ∫ y in Ioi L, h y
        ≤ ∫ y in Ioi L, (n : ℝ) * Real.exp (-y / 2) :=
            setIntegral_mono_on (hh_int.mono_set (Ioi_subset_Ioi hL_nn))
              (hint_exp.const_mul (n : ℝ)) measurableSet_Ioi hmaj
      _ = (n : ℝ) * (2 * Real.exp (-L / 2)) := by rw [integral_const_mul, hint_eq]
      _ = 2 := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          rw [show -L / 2 = -Real.log n by dsimp [L]; ring, Real.exp_neg, Real.exp_log hn_pos]
          field_simp [hn_pos.ne']
  rw [hsplit]; linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_two ?_
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  rwa [← Real.exp_lt_exp, Real.exp_log two_pos]

/-- Non-asymptotic sub-Gaussian tail bound for the extremal coordinate `X_{ξ*}`: for `n ≥ 2` and
`t ≥ 0`, `P.real {ω | t < |X_{ξ*(X)} ω|} ≤ 2 * exp (-((t / (3 * √(log n))) ^ 2))`. -/
theorem measureReal_abs_apply_extremeIndex_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X (extremeIndex fun i ↦ X i ω) ω|} ≤
      2 * Real.exp (-((t / (3 * Real.sqrt (Real.log n))) ^ 2)) := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log n :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_log_two.trans_le hlog2_le)
  rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num]
  by_cases hsmall : t ^ 2 ≤ 9 * Real.log n * Real.log 2
  · have hdiv : t ^ 2 / (9 * Real.log n) ≤ Real.log 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(t ^ 2 / (9 * Real.log n))) := by
      rw [hhalf]; exact Real.exp_le_exp.mpr (neg_le_neg hdiv)
    exact measureReal_le_one.trans (by linarith)
  · push Not at hsmall
    have hsub : {ω | t < |X (extremeIndex fun i ↦ X i ω) ω|} ⊆
        ⋃ i : Fin n, {ω | t < |X i ω|} := fun ω hω ↦
      mem_iUnion.mpr ⟨extremeIndex fun i ↦ X i ω, hω⟩
    have hunion : P.real {ω | t < |X (extremeIndex fun i ↦ X i ω) ω|} ≤
        (n : ℝ) * Real.exp (-t ^ 2 / 2) := by
      calc P.real {ω | t < |X (extremeIndex fun i ↦ X i ω) ω|}
          ≤ P.real (⋃ i : Fin n, {ω | t < |X i ω|}) := measureReal_mono hsub
        _ ≤ ∑ i : Fin n, P.real {ω | t < |X i ω|} := measureReal_iUnion_fintype_le _
        _ = ∑ _i : Fin n, (gaussianReal 0 1).real {z : ℝ | t < |z|} :=
            Finset.sum_congr rfl fun i _ ↦ (hlaw i).measureReal_eq
              (measurableSet_lt measurable_const continuous_abs.measurable)
        _ ≤ ∑ _i : Fin n, Real.exp (-t ^ 2 / 2) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_abs_gaussianReal_gt_le ht
        _ = (n : ℝ) * Real.exp (-t ^ 2 / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hlog_gt_half : (1 / 2 : ℝ) < Real.log n := half_lt_log_two.trans_le hlog2_le
    have hcoef_pos : 0 < 1 / 2 - (9 * Real.log n)⁻¹ := by
      have hinv : (9 * Real.log n)⁻¹ < (1 / 2 : ℝ) := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hkey : Real.log n - Real.log 2 ≤ t ^ 2 * (1 / 2 - (9 * Real.log n)⁻¹) := by
      have h1 : 9 * Real.log n * Real.log 2 * (1 / 2 - (9 * Real.log n)⁻¹) ≤
          t ^ 2 * (1 / 2 - (9 * Real.log n)⁻¹) :=
        mul_le_mul_of_nonneg_right hsmall.le hcoef_pos.le
      have h2 : 9 * Real.log n * Real.log 2 * (1 / 2 - (9 * Real.log n)⁻¹) =
          (9 * Real.log 2 / 2) * Real.log n - Real.log 2 := by
        field_simp [hlog_pos.ne']
      have h3 : 1 ≤ 9 * Real.log 2 / 2 := by linarith [half_lt_log_two]
      nlinarith [hlog_pos]
    have hexp_le :
        (n : ℝ) * Real.exp (-t ^ 2 / 2) ≤ 2 * Real.exp (-(t ^ 2 / (9 * Real.log n))) := by
      conv_lhs => lhs; rw [← Real.exp_log hn_pos]
      conv_rhs => lhs; rw [← Real.exp_log two_pos]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_eq_mul_inv (t ^ 2) (9 * Real.log n)]
      linarith
    exact hunion.trans hexp_le

/-- Sharp non-asymptotic sub-Gaussian tail bound for any non-extremal coordinate `X_j` conditioned
on `{j ≠ ξ*}`: for `n ≥ 2`, `j : Fin n`, and `t ≥ 0`,
`(P[| {ω | j ≠ ξ*(X)}]).real {ω | t < |X_j ω|} ≤ 2 * exp (-t ^ 2 / 2)`. -/
theorem cond_measureReal_abs_ne_extremeIndex_gt_le_two_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]).real {ω | t < |X j ω|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpi := hindep.hasLaw_pi hlaw; rw [← iidStdGaussian_def n] at hpi
  let s : Set (Fin n → ℝ) := {x | j ≠ extremeIndex x}
  have hs_meas := measurableSet_ne_extremeIndex j
  have hB_meas : MeasurableSet {x : Fin n → ℝ | t < |x j|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply j))
  have hbr := (hpi.cond hs_meas).measureReal_eq hB_meas
  have hbr' :
      (P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]).real {ω | t < |X j ω|} =
        ((iidStdGaussian n)[| s]).real {x : Fin n → ℝ | t < |x j|} := by
    simpa [s] using hbr
  rw [hbr']
  have hs_prob : (iidStdGaussian n).real s = ((n : ℝ) - 1) / n := by
    have hcomp : s = (extremeIndex ⁻¹' {j})ᶜ := by ext x; simp [s, ne_comm]
    rw [hcomp, measureReal_compl (measurable_extremeIndex (measurableSet_singleton j)),
      probReal_univ]
    have hpre : extremeIndex ⁻¹' ({j} : Set (Fin n)) = {x : Fin n → ℝ | extremeIndex x = j} := rfl
    rw [hpre, measureReal_extremeIndex_iidStdGaussian j]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
  have hs_half : (1 / 2 : ℝ) ≤ (iidStdGaussian n).real s := by
    rw [hs_prob, le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcond_le :
      ((iidStdGaussian n)[| s]).real {x : Fin n → ℝ | t < |x j|} ≤
        (iidStdGaussian n).real {x : Fin n → ℝ | t < |x j|} / (iidStdGaussian n).real s := by
    rw [Measure.real, cond_apply hs_meas, ENNReal.toReal_mul, Measure.real,
      ENNReal.toReal_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) measureReal_nonneg
  have hB_le : (iidStdGaussian n).real {x : Fin n → ℝ | t < |x j|} ≤ Real.exp (-t ^ 2 / 2) := by
    rw [(hasLaw_eval_iidStdGaussian n j).measureReal_eq
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    exact measureReal_abs_gaussianReal_gt_le ht
  calc ((iidStdGaussian n)[| s]).real {x : Fin n → ℝ | t < |x j|}
      ≤ (iidStdGaussian n).real {x : Fin n → ℝ | t < |x j|} / (iidStdGaussian n).real s := hcond_le
    _ ≤ (iidStdGaussian n).real {x : Fin n → ℝ | t < |x j|} / (1 / 2) :=
        div_le_div_of_nonneg_left measureReal_nonneg (by norm_num) hs_half
    _ = 2 * (iidStdGaussian n).real {x : Fin n → ℝ | t < |x j|} := by ring
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_left hB_le zero_le_two

/-- Orlicz-form sub-Gaussian tail bound for any non-extremal coordinate `X_j` conditioned on
`{j ≠ ξ*}`: for `n ≥ 2`, `j : Fin n`, and `t ≥ 0`,
`(P[| {ω | j ≠ ξ*(X)}]).real {ω | t < |X_j ω|} ≤ 2 * exp (-((t / 2) ^ 2))`,
obtained from `cond_measureReal_abs_ne_extremeIndex_gt_le_two_mul_exp`. -/
theorem cond_measureReal_abs_ne_extremeIndex_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (P[| {ω | j ≠ extremeIndex fun i ↦ X i ω}]).real {ω | t < |X j ω|} ≤
      2 * Real.exp (-((t / 2) ^ 2)) := by
  refine (cond_measureReal_abs_ne_extremeIndex_gt_le_two_mul_exp hn hindep hlaw j ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [neg_div, div_pow, neg_le_neg_iff]
  nlinarith [sq_nonneg t]

end NonAsymptoticTails

/-! ### 6. Asymptotic Limits and Small-Dimension Witnesses -/

section AsymptoticsAndWitnesses

private lemma hasSubgaussianMGF_eval_iidStdGaussian (n : ℕ) (i : Fin n) :
    HasSubgaussianMGF (fun x : Fin n → ℝ ↦ x i) 1 (iidStdGaussian n) := by
  refine ⟨fun t ↦ (hasLaw_eval_iidStdGaussian n i).integrable_comp
      (integrable_exp_mul_gaussianReal t), fun t ↦ ?_⟩
  rw [mgf]
  have h := (hasLaw_eval_iidStdGaussian n i).integral_comp (f := fun y : ℝ ↦ Real.exp (t * y))
    (continuous_const.mul continuous_id).rexp.aestronglyMeasurable
  simpa [mgf] using (h.trans_le (congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t).le)

private lemma tendsto_mul_gaussianQ_atTop {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ ((1 - δ) * Real.sqrt (2 * Real.log n)))
      atTop atTop := by
  let η : ℝ := 1 - (1 - δ) ^ 2
  have hη_pos : 0 < η := by dsimp only [η]; nlinarith
  let t : ℕ → ℝ := fun n ↦ (1 - δ) * Real.sqrt (2 * Real.log n)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_top : Tendsto t atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (hlog_top.const_mul_atTop two_pos)).const_mul_atTop
      (sub_pos.mpr hδ_lt)
  have hlog_o : Tendsto (fun n : ℕ ↦ 4 * (Real.log (n : ℝ) / (n : ℝ) ^ η)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hη_pos).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 4
  have hlog_gt : Tendsto (fun n : ℕ ↦ 4 * (Real.log (n : ℝ) / (n : ℝ) ^ η)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlog_o, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact mul_pos (by norm_num) (div_pos hlog_pos (Real.rpow_pos_of_pos hn_pos _))
  have hinv_top :
      Tendsto (fun n : ℕ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * (4 * (Real.log (n : ℝ) / (n : ℝ) ^ η))⁻¹) atTop atTop :=
    hlog_gt.inv_tendsto_nhdsGT_zero.const_mul_atTop
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  refine tendsto_atTop_mono' _ ?_ hinv_top
  filter_upwards [eventually_ge_atTop (3 : ℕ), ht_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn ht1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog1 : 1 ≤ 2 * Real.log n := by
    have hle : Real.log 2 ≤ Real.log n :=
      Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ n))
    linarith [half_lt_log_two]
  have hsqrt_le : Real.sqrt (2 * Real.log n) ≤ 2 * Real.log n := by
    calc Real.sqrt (2 * Real.log n) ≤ Real.sqrt ((2 * Real.log n) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.log n := Real.sqrt_sq (by linarith)
  have ht_le : t n ≤ 2 * Real.log n :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans
      ((one_mul _).trans_le hsqrt_le)
  have ht_pos : 0 < t n := lt_of_lt_of_le zero_lt_one ht1
  have hfrac1 : (2 * t n)⁻¹ ≤ t n / (t n ^ 2 + 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [ht1]
  have hfrac2 : (4 * Real.log n)⁻¹ ≤ (2 * t n)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
  have hfrac3 : (4 * (Real.log (n : ℝ) / (n : ℝ) ^ η))⁻¹ = (4 * Real.log n)⁻¹ * (n : ℝ) ^ η := by
    have hnη : (n : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hlog_pos.ne']
  have hmills := div_add_one_lt_millsRatio (t n)
  have hφ : gaussianPDFReal 0 1 (t n) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t n ^ 2 / 2)) :=
    TauCeti.Probability.gaussianPDFReal_zero_one (t n)
  have hexp_n : Real.exp (-(t n ^ 2 / 2)) = (n : ℝ) ^ (-((1 - δ) ^ 2)) := by
    have hsq : t n ^ 2 / 2 = (1 - δ) ^ 2 * Real.log n := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq, ← neg_mul, Real.rpow_def_of_pos hn_pos, mul_comm]
  have hrpow : (n : ℝ) * (n : ℝ) ^ (-((1 - δ) ^ 2)) = (n : ℝ) ^ η := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    dsimp only [η]; ring_nf
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (4 * (Real.log (n : ℝ) / (n : ℝ) ^ η))⁻¹
      = (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.log n)⁻¹ * (n : ℝ) ^ η := by
          rw [hfrac3, mul_assoc]
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (t n / (t n ^ 2 + 1)) * (n : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfrac2.trans hfrac1)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) * ((t n / (t n ^ 2 + 1)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t n ^ 2 / 2)))) := by
          rw [hexp_n, ← hrpow]; ring
    _ ≤ (n : ℝ) * (millsRatio (t n) * gaussianPDFReal 0 1 (t n)) := by
          rw [← hφ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmills.le (gaussianPDFReal_nonneg 0 1 _)) hn_pos.le
    _ = (n : ℝ) * gaussianQ (t n) := by rw [← gaussianQ_eq_millsRatio_mul_gaussianPDFReal]

/-- Asymptotic growth of the Gaussian extremal mean: `μ_n / √(2 log n) → 1` as `n → ∞`. -/
theorem tendsto_gaussianExtremeMean_div_sqrt_two_log :
    Tendsto (fun n : ℕ ↦ gaussianExtremeMean n / Real.sqrt (2 * Real.log n)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hlog_top.const_mul_atTop two_pos)
  have hupper : ∀ᶠ n : ℕ in atTop,
      gaussianExtremeMean n / Real.sqrt (2 * Real.log n) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hne : NeZero n := ⟨by omega⟩
    have hlog_pos : 0 < 2 * Real.log n :=
      mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hpis := integral_sup'_le_sqrt_of_hasSubgaussianMGF (μ := iidStdGaussian n)
      (Finset.univ_nonempty (α := Fin n)) fun i _ ↦ hasSubgaussianMGF_eval_iidStdGaussian n i
    rw [Finset.card_univ, Fintype.card_fin, ← gaussianExtremeMean_eq_integral_sup' n,
      NNReal.coe_one, mul_one] at hpis
    exact (div_le_one (Real.sqrt_pos.mpr hlog_pos)).mpr hpis
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min one_half_pos (half_pos hε_pos)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let t : ℕ → ℝ := fun n ↦ (1 - δ) * Real.sqrt (2 * Real.log n)
  have h_exp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * gaussianQ (t n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_mul_gaussianQ_atTop hδ_pos hδ_lt))
  have h_prob_ge : ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-((n : ℝ) * gaussianQ (t n))) ≤
        (iidStdGaussian n).real
          {x : Fin n → ℝ | t n < iSup x} := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hne : NeZero n := ⟨by omega⟩
    let M : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty x
    have hM_cont : Continuous M :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
    have hcompl : {x : Fin n → ℝ | t n < M x} = {x : Fin n → ℝ | M x ≤ t n}ᶜ := by
      ext x; simp [not_le]
    have hcdf_eq : cdf (gaussianReal 0 1) (t n) = 1 - gaussianQ (t n) := by
      linarith [gaussianQ_eq_one_sub_cdf (t n)]
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    rw [hcompl, measureReal_compl (measurableSet_le hM_cont.measurable measurable_const),
      probReal_univ, TauCeti.Probability.measureReal_setOf_max_le_iid
        (iIndepFun_eval_iidStdGaussian n) (hasLaw_eval_iidStdGaussian n) (t n),
      Fintype.card_fin, hcdf_eq]
    have hpow : (1 - gaussianQ (t n)) ^ n ≤ Real.exp (-((n : ℝ) * gaussianQ (t n))) := by
      calc (1 - gaussianQ (t n)) ^ n ≤ (Real.exp (-gaussianQ (t n))) ^ n :=
            pow_le_pow_left₀ (by linarith [gaussianQ_lt_one (t n)]) (Real.one_sub_le_exp_neg _) n
        _ = Real.exp (-((n : ℝ) * gaussianQ (t n))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have h_mean_lb : ∀ᶠ n : ℕ in atTop,
      (1 - δ) * (1 - Real.exp (-((n : ℝ) * gaussianQ (t n)))) -
          Real.sqrt (2 / Real.pi) / Real.sqrt (2 * Real.log n) ≤
        gaussianExtremeMean n / Real.sqrt (2 * Real.log n) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), h_prob_ge] with n hn hprob
    have hne : NeZero n := ⟨by omega⟩
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log n) :=
      Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    let M : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty x
    let S : Set (Fin n → ℝ) := {x | t n < M x}
    have hM_cont : Continuous M :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hM_cont.measurable
    have hpt (x : Fin n → ℝ) : S.indicator (fun _ ↦ t n) x - |x 0| ≤ M x := by
      by_cases hx : x ∈ S
      · have hx' : t n < M x := hx
        rw [Set.indicator_of_mem hx]; linarith [abs_nonneg (x 0)]
      · rw [Set.indicator_of_notMem hx]
        linarith [neg_abs_le (x 0), Finset.le_sup' x (Finset.mem_univ (0 : Fin n))]
    have hint1 : Integrable (S.indicator (fun _ ↦ t n)) (iidStdGaussian n) :=
      (integrable_const (t n)).indicator hS_meas
    have hint2 : Integrable (fun x : Fin n → ℝ ↦ |x 0|) (iidStdGaussian n) :=
      ((memLp_eval_iidStdGaussian n 0 1 ENNReal.one_ne_top).integrable le_rfl).abs
    have habs0 : ∫ x : Fin n → ℝ, |x 0| ∂iidStdGaussian n = Real.sqrt (2 / Real.pi) := by
      have h := (hasLaw_eval_iidStdGaussian n 0).integral_comp (f := fun z : ℝ ↦ |z|)
        continuous_abs.aestronglyMeasurable
      rw [TauCeti.Probability.integral_abs_gaussianReal 1] at h
      simpa using h
    have hint_lhs :
        ∫ x : Fin n → ℝ, (S.indicator (fun _ ↦ t n) x - |x 0|) ∂iidStdGaussian n =
          t n * (iidStdGaussian n).real S - Real.sqrt (2 / Real.pi) := by
      rw [integral_sub hint1 hint2, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        mul_comm ((iidStdGaussian n).real S) (t n), habs0]
    have hmono := integral_mono (hint1.sub hint2) (integrable_sup'_iidStdGaussian n) hpt
    change (∫ x : Fin n → ℝ, (S.indicator (fun _ ↦ t n) x - |x 0|) ∂iidStdGaussian n) ≤
      ∫ x : Fin n → ℝ, M x ∂iidStdGaussian n at hmono
    rw [hint_lhs, ← gaussianExtremeMean_eq_integral_sup' n] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono hsqrt_pos.le
    have hmul : t n * (iidStdGaussian n).real S / Real.sqrt (2 * Real.log n) =
        (1 - δ) * (iidStdGaussian n).real S := by dsimp only [t]; field_simp [hsqrt_pos.ne']
    rw [sub_div, hmul] at hdiv
    have hprob' : 1 - Real.exp (-((n : ℝ) * gaussianQ (t n))) ≤ (iidStdGaussian n).real S := by
      simpa only [S, M, Finset.sup'_univ_eq_ciSup] using hprob
    linarith [mul_le_mul_of_nonneg_left hprob' (sub_pos.mpr hδ_lt).le]
  have hlim_lb :
      Tendsto (fun n : ℕ ↦
        (1 - δ) * (1 - Real.exp (-((n : ℝ) * gaussianQ (t n)))) -
          Real.sqrt (2 / Real.pi) / Real.sqrt (2 * Real.log n)) atTop (𝓝 (1 - δ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp_zero).const_mul (1 - δ)).sub
      (tendsto_const_nhds.div_atTop hsqrt_top)
  have hgt_eps : ∀ᶠ n : ℕ in atTop,
      1 - ε < gaussianExtremeMean n / Real.sqrt (2 * Real.log n) := by
    have hδ_lt_ε : 1 - ε < 1 - δ := by linarith [min_le_right (1 / 2) (ε / 2)]
    filter_upwards [h_mean_lb, hlim_lb.eventually (Ioi_mem_nhds hδ_lt_ε)] with n hn hlt
    exact lt_of_lt_of_le hlt hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper.and hgt_eps)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hle, hlt⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic growth of the Gaussian extremal second moment:
`s_n / (2 log n) → 1` as `n → ∞`. -/
theorem tendsto_gaussianExtremeSqMoment_div_two_log :
    Tendsto (fun n : ℕ ↦ gaussianExtremeSqMoment n / (2 * Real.log n)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlb_lim :
      Tendsto (fun n : ℕ ↦ (gaussianExtremeMean n / Real.sqrt (2 * Real.log n)) ^ 2)
        atTop (𝓝 1) := by
    simpa using (tendsto_gaussianExtremeMean_div_sqrt_two_log.pow 2)
  have hub_lim : Tendsto (fun n : ℕ ↦ 1 + 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hne : NeZero n := ⟨by omega⟩
    have hlog_pos : 0 < 2 * Real.log n :=
      mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hvar : 0 ≤ Var[fun x : Fin n → ℝ ↦ x (extremeIndex x); iidStdGaussian n] :=
      variance_nonneg _ _
    have hmem : MemLp (fun x : Fin n → ℝ ↦ x (extremeIndex x)) 2 (iidStdGaussian n) := by
      have heq : (fun x : Fin n → ℝ ↦ x (extremeIndex x)) =
          fun x ↦ Finset.univ.sup' Finset.univ_nonempty x := by
        ext x; exact apply_extremeIndex_eq_sup' x
      rw [heq]; exact memLp_two_sup'_iidStdGaussian n
    rw [variance_eq_sub hmem] at hvar; simp only [Pi.pow_apply] at hvar
    rw [← gaussianExtremeSqMoment_eq n, ← gaussianExtremeMean_eq n] at hvar
    rw [div_pow, Real.sq_sqrt hlog_pos.le]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdiv := div_le_div_of_nonneg_right
      (gaussianExtremeSqMoment_le_two_log_add (n := n) (by omega))
      (mul_pos two_pos hlog_pos).le
    refine hdiv.trans_eq ?_; field_simp [hlog_pos.ne']

/-- Witness at `n = 3`: the extremal cross-moment is strictly negative (`v_3 < 0`). -/
theorem gaussianExtremeCrossMoment_three_neg : gaussianExtremeCrossMoment 3 < 0 := by
  rw [gaussianExtremeCrossMoment_eq (by norm_num)]
  have hs3 : 1 < gaussianExtremeSqMoment 3 := one_lt_gaussianExtremeSqMoment le_rfl
  norm_num; linarith

/-- Witness at `n = 3`: the non-extremal second moment satisfies `0 < w_3 < 1`. -/
theorem gaussianNonExtremeSqMoment_three_lt_one : gaussianNonExtremeSqMoment 3 < 1 := by
  rw [gaussianNonExtremeSqMoment_eq_add_one (by norm_num)]
  linarith [gaussianExtremeCrossMoment_three_neg]

-- Concrete strict-maximum example on `Fin 3 → ℝ`: `extremeIndex ![1, 3, 2] = 1`.
example : extremeIndex (fun i : Fin 3 ↦ (![1, 3, 2] : Fin 3 → ℝ) i) = 1 := by
  refine extremeIndex_eq_of_strict_max fun i hi ↦ ?_
  fin_cases i <;> simp_all
  norm_num

-- Concrete least-index tie-breaking example on `Fin 3 → ℝ`: `extremeIndex ![3, 3, 2] = 0`.
example : extremeIndex (fun i : Fin 3 ↦ (![3, 3, 2] : Fin 3 → ℝ) i) = 0 := by
  refine (extremeIndex_eq_iff _ 0).mpr ⟨fun i hi ↦ absurd hi (Fin.not_lt_zero i), fun i ↦ ?_⟩
  fin_cases i <;> norm_num

end AsymptoticsAndWitnesses

end PaperLib.ProbabilityTheory

end
