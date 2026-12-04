module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpResolventLimit
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Weierstrass Laplace-to-Semigroup Limit for Truncated Jump Kernels

This file proves:

1. General 1D Weierstrass Laplace-to-pointwise convergence for uniformly bounded antitone functions
   (`ProbabilityTheory.tendsto_of_antitone_of_tendsto_laplace`), reusable for killed semigroups.
2. Whole-space semigroup pairing convergence as the lower jump truncation $\varepsilon \downarrow 0$
   (`ProbabilityTheory.tendsto_integral_mul_kernelSemigroup_truncJumpKernel`).
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators Polynomial

@[expose] public section

namespace ProbabilityTheory

/-! ### 3. Weierstrass Laplace-to-Semigroup Convergence -/

section LaplaceSemigroupLimit

private noncomputable def unitTent (a h t : ℝ) : ℝ :=
  h⁻¹ * max 0 (1 - |t - (a + h)| / h)

private lemma continuous_unitTent (a h : ℝ) : Continuous (unitTent a h) :=
  continuous_const.mul (continuous_const.max (continuous_const.sub
    ((continuous_id.sub continuous_const).abs.div_const h)))

private lemma unitTent_nonneg {a h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ unitTent a h t :=
  mul_nonneg (inv_nonneg.mpr hh.le) (le_max_left _ _)

private lemma unitTent_eq_zero_of_not_mem {a h t : ℝ} (hh : 0 < h)
    (ht : t ∉ Icc a (a + 2 * h)) : unitTent a h t = 0 := by
  dsimp only [unitTent]
  have habs : h ≤ |t - (a + h)| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hle : 1 - |t - (a + h)| / h ≤ 0 := by
    have : 1 ≤ |t - (a + h)| / h := (one_le_div hh).mpr habs
    linarith
  rw [max_eq_left hle, mul_zero]

private lemma integral_Ioi_unitTent {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ∫ t in Ioi (0 : ℝ), unitTent a h t = 1 := by
  have hsub : Icc a (a + 2 * h) ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have heq_Icc : ∫ t in Ioi (0 : ℝ), unitTent a h t = ∫ t in Icc a (a + 2 * h), unitTent a h t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ Icc a (a + 2 * h)
    · rw [Set.indicator_of_mem (hsub ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, unitTent_eq_zero_of_not_mem hh ht]
      · rw [Set.indicator_of_notMem ht0]
  rw [heq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 2 * h)]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_unitTent a h).intervalIntegrable (μ := volume) a (a + h))
    ((continuous_unitTent a h).intervalIntegrable (μ := volume) (a + h) (a + 2 * h))).symm
  rw [hsplit]
  have hleft : ∫ t in a..(a + h), unitTent a h t = 1 / 2 := by
    have hcongr : ∫ t in a..(a + h), unitTent a h t = ∫ t in a..(a + h), (t - a) / h ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ a + h)] at ht
      dsimp only [unitTent]
      have h1 : |t - (a + h)| = (a + h) - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      have h2 : 0 ≤ 1 - ((a + h) - t) / h := by
        rw [sub_nonneg, div_le_one hh]; linarith [ht.1]
      rw [h1, max_eq_right h2]
      field_simp [hh.ne']; ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc a (a + h),
        HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / (2 * h ^ 2)) ((t - a) / h ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t :=
        (hasDerivAt_id t).sub_const a
      have h2 := (h1.pow 2).div_const (2 * h ^ 2)
      refine h2.congr_deriv ?_
      field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _)]
    field_simp [hh.ne']; ring
  have hright : ∫ t in (a + h)..(a + 2 * h), unitTent a h t = 1 / 2 := by
    have hcongr : ∫ t in (a + h)..(a + 2 * h), unitTent a h t =
        ∫ t in (a + h)..(a + 2 * h), (a + 2 * h - t) / h ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a + h ≤ a + 2 * h)] at ht
      dsimp only [unitTent]
      have h1 : |t - (a + h)| = t - (a + h) := abs_of_nonneg (by linarith [ht.1])
      have h2 : 0 ≤ 1 - (t - (a + h)) / h := by
        rw [sub_nonneg, div_le_one hh]; linarith [ht.2]
      rw [h1, max_eq_right h2]
      field_simp [hh.ne']; ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (a + h) (a + 2 * h),
        HasDerivAt (fun s : ℝ ↦ -((a + 2 * h - s) ^ 2) / (2 * h ^ 2))
          ((a + 2 * h - t) / h ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ a + 2 * h - s) (-1) t :=
        (hasDerivAt_id t).const_sub (a + 2 * h)
      have h2 := ((h1.pow 2).neg).div_const (2 * h ^ 2)
      refine h2.congr_deriv ?_
      field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _)]
    field_simp [hh.ne']; ring
  rw [hleft, hright]; norm_num

/-- General 1D Weierstrass Laplace-to-pointwise convergence theorem: if a family of uniformly
bounded nonnegative antitone functions on $[0, \infty)$ has Laplace transforms at $\lambda = n + 1$
($n \in \mathbb{N}$) converging to those of a bounded nonnegative continuous function $G$, then the
family converges pointwise to $G(t)$ for every $t > 0$. -/
theorem tendsto_of_antitone_of_tendsto_laplace {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_anti : ∀ i, AntitoneOn (F i) (Ici 0))
    (hF_nn : ∀ i, ∀ t ≥ 0, 0 ≤ F i t) (hF_le : ∀ i, ∀ t ≥ 0, F i t ≤ M)
    (hG_cont : ContinuousOn G (Ici 0))
    (hG_nn : ∀ t ≥ 0, 0 ≤ G t) (hG_le : ∀ t ≥ 0, G t ≤ M)
    (hlap : ∀ n : ℕ, Tendsto
      (fun i ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * F i t) l
      (nhds (∫ t in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * t)) * G t))) :
    ∀ t > 0, Tendsto (fun i ↦ F i t) l (nhds (G t)) := by
  have hF_meas : ∀ i, AEStronglyMeasurable (F i) (volume.restrict (Ioi 0)) := fun i ↦ by
    have hm : Measurable (fun t : ℝ ↦ F i (max t 0)) :=
      Antitone.measurable fun a b hab ↦ hF_anti i (le_max_right a 0) (le_max_right b 0)
        (max_le_max_right 0 hab)
    exact hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      dsimp only; rw [max_eq_left (le_of_lt ht)])
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi 0)) :=
    (hG_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hexp_int : ∀ c > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ioi 0) volume :=
    fun c hc ↦ (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
    have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = ∫ t in Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [heq, h]; norm_num
  have hF_exp_int : ∀ i (k : ℕ), IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(((k : ℝ) + 1) * t)) * F i t) (Ioi 0) volume := fun i k ↦ by
    refine ((hexp_int ((k : ℝ) + 1) (by positivity)).mul_const M).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
        (hF_meas i))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF_nn i t ht.le))]
    exact mul_le_mul_of_nonneg_left (hF_le i t ht.le) (Real.exp_pos _).le
  have hG_exp_int : ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(((k : ℝ) + 1) * t)) * G t) (Ioi 0) volume := fun k ↦ by
    refine ((hexp_int ((k : ℝ) + 1) (by positivity)).mul_const M).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
        hG_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hG_nn t ht.le))]
    exact mul_le_mul_of_nonneg_left (hG_le t ht.le) (Real.exp_pos _).le
  have hrho_lim : ∀ {a b : ℝ}, 0 < a → a < b → ∀ {ρ : ℝ → ℝ}, Continuous ρ →
      (∀ t, t ∉ Icc a b → ρ t = 0) →
      Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ρ t * F i t) l
        (nhds (∫ t in Ioi (0 : ℝ), ρ t * G t)) := fun {a b} ha hab {ρ} hρ_cont hρ_supp ↦ by
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else ρ (-Real.log u) / u
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      intro u hu
      by_cases hu_lt : u < Real.exp (-b)
      · have hzero : φ =ᶠ[nhds u] 0 := by
          filter_upwards [gt_mem_nhds hu_lt] with v hv
          dsimp only [φ, Pi.zero_apply]
          split_ifs with hv0
          · rfl
          · have hv_pos : 0 < v := not_le.mp hv0
            have hlog : b < -Real.log v := by
              have h1 : Real.log v < -b := by
                have := Real.log_lt_log hv_pos hv
                rwa [Real.log_exp] at this
              linarith
            have hnot : -Real.log v ∉ Icc a b := fun hm ↦ not_lt.mpr hm.2 hlog
            rw [hρ_supp _ hnot, zero_div]
        exact (continuousAt_const.congr hzero.symm).continuousWithinAt
      · have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos (-b)) (not_lt.mp hu_lt)
        have heq : φ =ᶠ[nhds u] fun v ↦ ρ (-Real.log v) / v := by
          filter_upwards [lt_mem_nhds hu_pos] with v hv
          dsimp only [φ]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv)
        have hc : ContinuousAt (fun v : ℝ ↦ ρ (-Real.log v) / v) u :=
          (hρ_cont.continuousAt.comp (Real.continuousAt_log hu_pos.ne').neg).div
            continuousAt_id hu_pos.ne'
        exact (hc.congr heq.symm).continuousWithinAt
    have hρ_int : IntegrableOn ρ (Ioi 0) volume := by
      have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
      have h1 : IntegrableOn ρ (Icc a b) volume :=
        hρ_cont.continuousOn.integrableOn_compact isCompact_Icc
      rw [← integrable_indicator_iff measurableSet_Ioi]
      rw [← integrable_indicator_iff measurableSet_Icc] at h1
      refine h1.congr (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Icc a b
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht)]
      · rw [Set.indicator_of_notMem ht]
        by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ht0, hρ_supp t ht]
        · rw [Set.indicator_of_notMem ht0]
    have hρF_int : ∀ i, IntegrableOn (fun t ↦ ρ t * F i t) (Ioi 0) volume := fun i ↦
      (hρ_int.norm.mul_const M).mono' (hρ_cont.aestronglyMeasurable.mul (hF_meas i))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hF_nn i t ht.le)]
          exact mul_le_mul_of_nonneg_left (hF_le i t ht.le) (norm_nonneg _))
    have hρG_int : IntegrableOn (fun t ↦ ρ t * G t) (Ioi 0) volume :=
      (hρ_int.norm.mul_const M).mono' (hρ_cont.aestronglyMeasurable.mul hG_meas)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hG_nn t ht.le)]
          exact mul_le_mul_of_nonneg_left (hG_le t ht.le) (norm_nonneg _))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (3 * (M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont δ hδ
    let q : ℝ → ℝ := fun t ↦ Real.exp (-t) * P.eval (Real.exp (-t))
    have hq_sum : ∀ t : ℝ, q t = ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * Real.exp (-(((k : ℝ) + 1) * t)) := fun t ↦ by
      dsimp only [q]
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hq_approx : ∀ t > 0, |q t - ρ t| ≤ δ * Real.exp (-t) := fun t ht ↦ by
      have hu_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      have hφ_eq : Real.exp (-t) * φ (Real.exp (-t)) = ρ t := by
        dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Real.exp_pos _)),
          Real.log_exp, neg_neg, mul_div_cancel₀ _ (Real.exp_pos _).ne']
      have hdiff : q t - ρ t = Real.exp (-t) * (P.eval (Real.exp (-t)) - φ (Real.exp (-t))) := by
        dsimp only [q]; rw [mul_sub, hφ_eq]
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hP _ hu_mem).le (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hqF_eq : ∀ i, ∫ t in Ioi (0 : ℝ), q t * F i t =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * ∫ t in Ioi (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * t)) * F i t := fun i ↦ by
      have h1 : ∀ t, q t * F i t = ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Real.exp (-(((k : ℝ) + 1) * t)) * F i t) := fun t ↦ by
        rw [hq_sum t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [h1]
      rw [integral_finsetSum _ fun k _ ↦ (hF_exp_int i k).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hqG_eq : ∫ t in Ioi (0 : ℝ), q t * G t =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * ∫ t in Ioi (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * t)) * G t := by
      have h1 : ∀ t, q t * G t = ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Real.exp (-(((k : ℝ) + 1) * t)) * G t) := fun t ↦ by
        rw [hq_sum t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [h1]
      rw [integral_finsetSum _ fun k _ ↦ (hG_exp_int k).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hqF_int : ∀ i, IntegrableOn (fun t ↦ q t * F i t) (Ioi 0) volume := fun i ↦ by
      have h1 : (fun t ↦ q t * F i t) = fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Real.exp (-(((k : ℝ) + 1) * t)) * F i t) := by
        ext t; rw [hq_sum t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; exact integrable_finsetSum _ fun k _ ↦ (hF_exp_int i k).const_mul _
    have hqG_int : IntegrableOn (fun t ↦ q t * G t) (Ioi 0) volume := by
      have h1 : (fun t ↦ q t * G t) = fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Real.exp (-(((k : ℝ) + 1) * t)) * G t) := by
        ext t; rw [hq_sum t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; exact integrable_finsetSum _ fun k _ ↦ (hG_exp_int k).const_mul _
    have hq_lim : Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), q t * F i t) l
        (nhds (∫ t in Ioi (0 : ℝ), q t * G t)) := by
      simp_rw [hqF_eq, hqG_eq]
      have htsum : ∀ (s : Finset ℕ), Tendsto
          (fun i ↦ ∑ k ∈ s, P.coeff k *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * t)) * F i t) l
          (nhds (∑ k ∈ s, P.coeff k *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * t)) * G t)) := fun s ↦ by
        refine Finset.induction_on s (by simp [tendsto_const_nhds]) fun a s ha ih ↦ ?_
        simp_rw [Finset.sum_insert ha]
        exact ((hlap a).const_mul _).add ih
      exact htsum _
    have herr_F : ∀ i, |(∫ t in Ioi (0 : ℝ), q t * F i t) -
        (∫ t in Ioi (0 : ℝ), ρ t * F i t)| ≤ δ * M := fun i ↦ by
      rw [← integral_sub (hqF_int i) (hρF_int i)]
      calc |∫ t in Ioi (0 : ℝ), (q t * F i t - ρ t * F i t)|
          ≤ ∫ t in Ioi (0 : ℝ), |q t * F i t - ρ t * F i t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioi (0 : ℝ), (δ * M) * Real.exp (-t) := by
            refine setIntegral_mono_on ((hqF_int i).sub (hρF_int i)).abs
              (((hexp_int 1 zero_lt_one).congr_fun (fun t _ ↦ by ring_nf)
                measurableSet_Ioi).const_mul _)
              measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hF_nn i t ht.le)]
            exact (mul_le_mul (hq_approx t ht) (hF_le i t ht.le)
              (hF_nn i t ht.le) (by positivity)).trans_eq (by ring)
        _ = δ * M := by rw [integral_const_mul, hexp_val, mul_one]
    have herr_G : |(∫ t in Ioi (0 : ℝ), q t * G t) -
        (∫ t in Ioi (0 : ℝ), ρ t * G t)| ≤ δ * M := by
      rw [← integral_sub hqG_int hρG_int]
      calc |∫ t in Ioi (0 : ℝ), (q t * G t - ρ t * G t)|
          ≤ ∫ t in Ioi (0 : ℝ), |q t * G t - ρ t * G t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioi (0 : ℝ), (δ * M) * Real.exp (-t) := by
            refine setIntegral_mono_on (hqG_int.sub hρG_int).abs
              (((hexp_int 1 zero_lt_one).congr_fun (fun t _ ↦ by ring_nf)
                measurableSet_Ioi).const_mul _)
              measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hG_nn t ht.le)]
            exact (mul_le_mul (hq_approx t ht) (hG_le t ht.le)
              (hG_nn t ht.le) (by positivity)).trans_eq (by ring)
        _ = δ * M := by rw [integral_const_mul, hexp_val, mul_one]
    have hδM : δ * M ≤ ε / 3 := by
      dsimp only [δ]
      have h1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hM1 : M + 1 ≠ 0 := by linarith
      have h2 : ε / (3 * (M + 1)) * M = (ε / 3) * (M / (M + 1)) := by field_simp [hM1]
      rw [h2]; nlinarith
    filter_upwards [(Metric.tendsto_nhds.mp hq_lim) (ε / 3) (by positivity)] with i hi
    rw [Real.dist_eq] at hi ⊢
    have htri : |(∫ t in Ioi (0 : ℝ), ρ t * F i t) - (∫ t in Ioi (0 : ℝ), ρ t * G t)| ≤
        |(∫ t in Ioi (0 : ℝ), q t * F i t) - (∫ t in Ioi (0 : ℝ), ρ t * F i t)| +
        |(∫ t in Ioi (0 : ℝ), q t * F i t) - (∫ t in Ioi (0 : ℝ), q t * G t)| +
        |(∫ t in Ioi (0 : ℝ), q t * G t) - (∫ t in Ioi (0 : ℝ), ρ t * G t)| := by
      have h1 := abs_sub_le (∫ t in Ioi (0 : ℝ), ρ t * F i t)
        (∫ t in Ioi (0 : ℝ), q t * F i t) (∫ t in Ioi (0 : ℝ), ρ t * G t)
      have h2 := abs_sub_le (∫ t in Ioi (0 : ℝ), q t * F i t)
        (∫ t in Ioi (0 : ℝ), q t * G t) (∫ t in Ioi (0 : ℝ), ρ t * G t)
      have hcomm : |(∫ t in Ioi (0 : ℝ), ρ t * F i t) - (∫ t in Ioi (0 : ℝ), q t * F i t)| =
          |(∫ t in Ioi (0 : ℝ), q t * F i t) - (∫ t in Ioi (0 : ℝ), ρ t * F i t)| :=
        abs_sub_comm _ _
      linarith only [h1, h2, hcomm]
    linarith only [htri, herr_F i, herr_G, hδM, hi]
  intro t₀ ht₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := (Metric.tendsto_nhds.mp (hG_cont t₀ ht₀.le)) (ε / 2) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc
  let η : ℝ := min (t₀ / 2) (δ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt_t₀ : η < t₀ := (min_le_left _ _).trans_lt (by linarith)
  have hη_lt_δ : η < δ := (min_le_right _ _).trans_lt (by linarith)
  let ρL : ℝ → ℝ := unitTent (t₀ - η) (η / 2)
  let ρR : ℝ → ℝ := unitTent t₀ (η / 2)
  have hρL_supp : ∀ s, s ∉ Icc (t₀ - η) t₀ → ρL s = 0 := fun s hs ↦ by
    refine unitTent_eq_zero_of_not_mem (by positivity) ?_
    rwa [show t₀ - η + 2 * (η / 2) = t₀ by ring]
  have hρR_supp : ∀ s, s ∉ Icc t₀ (t₀ + η) → ρR s = 0 := fun s hs ↦ by
    refine unitTent_eq_zero_of_not_mem (by positivity) ?_
    rwa [show t₀ + 2 * (η / 2) = t₀ + η by ring]
  have hρL_int1 : ∫ s in Ioi (0 : ℝ), ρL s = 1 :=
    integral_Ioi_unitTent (by linarith) (by positivity)
  have hρR_int1 : ∫ s in Ioi (0 : ℝ), ρR s = 1 :=
    integral_Ioi_unitTent ht₀ (by positivity)
  have hρL_int : IntegrableOn ρL (Ioi 0) volume := by
    have h1 : IntegrableOn ρL (Icc (t₀ - η) t₀) volume :=
      (continuous_unitTent _ _).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integrable_indicator_iff measurableSet_Ioi]
    rw [← integrable_indicator_iff measurableSet_Icc] at h1
    refine h1.congr (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Icc (t₀ - η) t₀
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (lt_of_lt_of_le (by linarith) hs.1)]
    · rw [Set.indicator_of_notMem hs]
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs0, hρL_supp s hs]
      · rw [Set.indicator_of_notMem hs0]
  have hρR_int : IntegrableOn ρR (Ioi 0) volume := by
    have h1 : IntegrableOn ρR (Icc t₀ (t₀ + η)) volume :=
      (continuous_unitTent _ _).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integrable_indicator_iff measurableSet_Ioi]
    rw [← integrable_indicator_iff measurableSet_Icc] at h1
    refine h1.congr (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Icc t₀ (t₀ + η)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (lt_of_lt_of_le ht₀ hs.1)]
    · rw [Set.indicator_of_notMem hs]
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs0, hρR_supp s hs]
      · rw [Set.indicator_of_notMem hs0]
  have hL_lim := hrho_lim (by linarith : 0 < t₀ - η) (by linarith : t₀ - η < t₀)
    (continuous_unitTent _ _) hρL_supp
  have hR_lim := hrho_lim ht₀ (by linarith : t₀ < t₀ + η) (continuous_unitTent _ _) hρR_supp
  have hG_L : ∫ s in Ioi (0 : ℝ), ρL s * G s ≤ G t₀ + ε / 2 := by
    calc ∫ s in Ioi (0 : ℝ), ρL s * G s
        ≤ ∫ s in Ioi (0 : ℝ), ρL s * (G t₀ + ε / 2) := by
          refine setIntegral_mono_on
            ((hρL_int.norm.mul_const M).mono' ((continuous_unitTent _ _).aestronglyMeasurable.mul
              hG_meas) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                rw [norm_mul, Real.norm_of_nonneg (hG_nn s hs.le)]
                exact mul_le_mul_of_nonneg_left (hG_le s hs.le) (norm_nonneg _)))
            (hρL_int.mul_const _) measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hm : s ∈ Icc (t₀ - η) t₀
          · have hdist : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hm.2])]; linarith [hm.1]
            have hGs := hball hdist hs.le
            rw [Real.dist_eq] at hGs
            exact mul_le_mul_of_nonneg_left (by linarith [(le_abs_self _).trans_lt hGs])
              (unitTent_nonneg (by positivity) s)
          · rw [hρL_supp s hm, zero_mul, zero_mul]
      _ = G t₀ + ε / 2 := by rw [integral_mul_const, hρL_int1, one_mul]
  have hG_R : G t₀ - ε / 2 ≤ ∫ s in Ioi (0 : ℝ), ρR s * G s := by
    calc G t₀ - ε / 2
        = ∫ s in Ioi (0 : ℝ), ρR s * (G t₀ - ε / 2) := by rw [integral_mul_const, hρR_int1, one_mul]
      _ ≤ ∫ s in Ioi (0 : ℝ), ρR s * G s := by
          refine setIntegral_mono_on (hρR_int.mul_const _)
            ((hρR_int.norm.mul_const M).mono' ((continuous_unitTent _ _).aestronglyMeasurable.mul
              hG_meas) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                rw [norm_mul, Real.norm_of_nonneg (hG_nn s hs.le)]
                exact mul_le_mul_of_nonneg_left (hG_le s hs.le) (norm_nonneg _)))
            measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hm : s ∈ Icc t₀ (t₀ + η)
          · have hdist : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hm.1])]; linarith [hm.2]
            have hGs := hball hdist hs.le
            rw [Real.dist_eq] at hGs
            exact mul_le_mul_of_nonneg_left (by linarith [(neg_le_abs _).trans_lt hGs])
              (unitTent_nonneg (by positivity) s)
          · rw [hρR_supp s hm, zero_mul, zero_mul]
  filter_upwards [(Metric.tendsto_nhds.mp hL_lim) (ε / 2) (by positivity),
    (Metric.tendsto_nhds.mp hR_lim) (ε / 2) (by positivity)] with i hLi hRi
  rw [Real.dist_eq] at hLi hRi ⊢
  have hF_ub : F i t₀ ≤ ∫ s in Ioi (0 : ℝ), ρL s * F i s := by
    calc F i t₀ = ∫ s in Ioi (0 : ℝ), ρL s * F i t₀ := by rw [integral_mul_const, hρL_int1, one_mul]
      _ ≤ ∫ s in Ioi (0 : ℝ), ρL s * F i s := by
          refine setIntegral_mono_on (hρL_int.mul_const _)
            ((hρL_int.norm.mul_const M).mono' ((continuous_unitTent _ _).aestronglyMeasurable.mul
              (hF_meas i)) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                rw [norm_mul, Real.norm_of_nonneg (hF_nn i s hs.le)]
                exact mul_le_mul_of_nonneg_left (hF_le i s hs.le) (norm_nonneg _)))
            measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hm : s ∈ Icc (t₀ - η) t₀
          · exact mul_le_mul_of_nonneg_left (hF_anti i hs.le ht₀.le hm.2)
              (unitTent_nonneg (by positivity) s)
          · rw [hρL_supp s hm, zero_mul, zero_mul]
  have hF_lb : ∫ s in Ioi (0 : ℝ), ρR s * F i s ≤ F i t₀ := by
    calc ∫ s in Ioi (0 : ℝ), ρR s * F i s
        ≤ ∫ s in Ioi (0 : ℝ), ρR s * F i t₀ := by
          refine setIntegral_mono_on
            ((hρR_int.norm.mul_const M).mono' ((continuous_unitTent _ _).aestronglyMeasurable.mul
              (hF_meas i)) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                rw [norm_mul, Real.norm_of_nonneg (hF_nn i s hs.le)]
                exact mul_le_mul_of_nonneg_left (hF_le i s hs.le) (norm_nonneg _)))
            (hρR_int.mul_const _) measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          by_cases hm : s ∈ Icc t₀ (t₀ + η)
          · exact mul_le_mul_of_nonneg_left (hF_anti i ht₀.le hs.le hm.1)
              (unitTent_nonneg (by positivity) s)
          · rw [hρR_supp s hm, zero_mul, zero_mul]
      _ = F i t₀ := by rw [integral_mul_const, hρR_int1, one_mul]
  rw [abs_lt]
  have hL_bd := abs_lt.mp hLi
  have hR_bd := abs_lt.mp hRi
  constructor <;> linarith

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma kernelSemigroup_const_one {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t (fun _ ↦ (1 : ℝ)) x = 1 := by
  have hstep1 : ∀ y, kernelStepOp K Λ (fun _ ↦ (1 : ℝ)) y = 1 := fun y ↦ by
    have hdef : kernelStepOp K Λ (fun _ ↦ (1 : ℝ)) y =
        Λ⁻¹ * (∫ z, K y z * 1) + (1 - Λ⁻¹ * kernelRate K y) * 1 := rfl
    rw [hdef]
    simp only [mul_one, ← kernelRate_def]
    ring
  have hiter1 : ∀ n y, (kernelStepOp K Λ)^[n] (fun _ ↦ (1 : ℝ)) y = 1 := fun n ↦ by
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply']
      have hfun : (kernelStepOp K Λ)^[n] (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := funext ih
      rw [hfun, hstep1]
  rw [kernelSemigroup_def]
  simp_rw [hiter1, mul_one]
  have hsum : ∑' n : ℕ, (Λ * t) ^ n / (Nat.factorial n : ℝ) = Real.exp (Λ * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma sq_kernelSemigroup_le {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hK : IsBoundedSymmetricKernel K Λ)
    {t M : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    kernelSemigroup K Λ t f x ^ 2 ≤ kernelSemigroup K Λ t (fun y ↦ f y ^ 2) x := by
  let c : ℝ := kernelSemigroup K Λ t f x
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hnn : 0 ≤ kernelSemigroup K Λ t (fun y ↦ (f y - c) ^ 2) x :=
    kernelSemigroup_nonneg hK (fun _ ↦ sq_nonneg _) ht x
  have hf2_meas : Measurable (fun y ↦ f y ^ 2) := hf_meas.pow_const 2
  have hf2_bdd : ∀ y, |f y ^ 2| ≤ M ^ 2 := fun y ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f y), abs_nonneg (f y), hf_bdd y]
  have hlin_meas : Measurable (fun y ↦ (-2 * c) * f y) := measurable_const.mul hf_meas
  have hlin_bdd : ∀ y, |(-2 * c) * f y| ≤ (2 * |c|) * M := fun y ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hf_bdd y) (by positivity)
  have hc2_meas : Measurable (fun _ : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 * (1 : ℝ)) :=
    measurable_const
  have hc2_bdd : ∀ _ : EuclideanSpace ℝ (Fin d), |c ^ 2 * (1 : ℝ)| ≤ c ^ 2 := fun _ ↦ by
    rw [mul_one, abs_of_nonneg (sq_nonneg _)]
  have hflin_meas : Measurable (fun y ↦ f y ^ 2 + (-2 * c) * f y) := hf2_meas.add hlin_meas
  have hdecomp : (fun y ↦ (f y - c) ^ 2) =
      fun y ↦ (f y ^ 2 + (-2 * c) * f y) + c ^ 2 * (1 : ℝ) := by ext y; ring
  rw [hdecomp,
    kernelSemigroup_add hK hflin_meas (fun y ↦
      (abs_add_le _ _).trans (add_le_add (hf2_bdd y) (hlin_bdd y))) hc2_meas hc2_bdd t x,
    kernelSemigroup_add hK hf2_meas hf2_bdd hlin_meas hlin_bdd t x,
    kernelSemigroup_const_mul (-2 * c) f t x,
    kernelSemigroup_const_mul (c ^ 2) (fun _ ↦ (1 : ℝ)) t x,
    kernelSemigroup_const_one t x] at hnn
  dsimp only [c] at hnn ⊢
  linarith

private lemma antitoneOn_integral_mul_kernelSemigroup {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ} (hK : IsBoundedSymmetricKernel K Λ)
    {M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) (hf_int : Integrable f volume) :
    AntitoneOn (fun t : ℝ ↦ ∫ x, f x * kernelSemigroup K Λ t f x) (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ ∫ x, f x * kernelSemigroup K Λ t f x) ∧
      (∀ t ≥ 0, ∫ x, f x * kernelSemigroup K Λ t f x ≤ ∫ x, f x ^ 2) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hsq_eq : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x, f x * kernelSemigroup K Λ t f x = ∫ x, kernelSemigroup K Λ (t / 2) f x ^ 2 :=
    fun {t} ht ↦ by
      have ht2 : 0 ≤ t / 2 := by linarith
      have hsemi : ∀ x, kernelSemigroup K Λ t f x =
          kernelSemigroup K Λ (t / 2) (kernelSemigroup K Λ (t / 2) f) x := fun x ↦ by
        have h := kernelSemigroup_add_time hK hf_meas hf_bdd (t / 2) (t / 2) x
        rwa [add_halves] at h
      simp_rw [hsemi]
      have hm2 := measurable_kernelSemigroup hK hf_meas (t / 2)
      have hb2 := abs_kernelSemigroup_le hK hf_meas hf_bdd ht2
      rw [integral_mul_kernelSemigroup_eq hK hf_meas hf_bdd hf_int hm2 hb2 ht2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcontr : ∀ {s : ℝ}, 0 ≤ s → ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable g → (∀ x, |g x| ≤ M) → Integrable g volume →
      ∫ x, kernelSemigroup K Λ s g x ^ 2 ≤ ∫ x, g x ^ 2 := fun {s} hs {g} hgm hgb hgi ↦ by
    have hgm2 : Measurable (fun x ↦ g x ^ 2) := hgm.pow_const 2
    have hgb2 : ∀ x, |g x ^ 2| ≤ M ^ 2 := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (g x), abs_nonneg (g x), hgb x]
    have hgi2 : Integrable (fun x ↦ g x ^ 2) volume :=
      (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp
        (memLp_two_of_bdd_integrable hgm hgb hgi)
    have hPs_l2 : Integrable (fun x ↦ kernelSemigroup K Λ s g x ^ 2) volume :=
      (memLp_two_iff_integrable_sq
        (measurable_kernelSemigroup hK hgm s).aestronglyMeasurable).mp
        (memLp_two_of_bdd_integrable (measurable_kernelSemigroup hK hgm s)
          (abs_kernelSemigroup_le hK hgm hgb hs)
          (integrable_kernelSemigroup_and_le hK hgm hgb hgi hs).1)
    have hPs2 := integrable_kernelSemigroup_and_le hK hgm2 hgb2 hgi2 hs
    calc ∫ x, kernelSemigroup K Λ s g x ^ 2
        ≤ ∫ x, kernelSemigroup K Λ s (fun y ↦ g y ^ 2) x :=
          integral_mono hPs_l2 hPs2.1 (sq_kernelSemigroup_le hK hs hgm hgb)
      _ ≤ ∫ x, |kernelSemigroup K Λ s (fun y ↦ g y ^ 2) x| :=
          integral_mono hPs2.1 hPs2.1.abs fun _ ↦ le_abs_self _
      _ ≤ ∫ x, |g x ^ 2| := hPs2.2
      _ = ∫ x, g x ^ 2 := integral_congr_ae (ae_of_all _ fun _ ↦ abs_of_nonneg (sq_nonneg _))
  refine ⟨fun s hs t ht hst ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [hsq_eq hs, hsq_eq ht]
    have hdiff_nn : 0 ≤ (t - s) / 2 := by linarith
    have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
    have hcomp : ∀ x, kernelSemigroup K Λ (t / 2) f x =
        kernelSemigroup K Λ ((t - s) / 2) (kernelSemigroup K Λ (s / 2) f) x := fun x ↦ by
      have h := kernelSemigroup_add_time hK hf_meas hf_bdd ((t - s) / 2) (s / 2) x
      have heq : (t - s) / 2 + s / 2 = t / 2 := by ring
      rwa [heq] at h
    simp_rw [hcomp]
    exact hcontr hdiff_nn (measurable_kernelSemigroup hK hf_meas (s / 2))
      (abs_kernelSemigroup_le hK hf_meas hf_bdd hs2)
      (integrable_kernelSemigroup_and_le hK hf_meas hf_bdd hf_int hs2).1
  · rw [hsq_eq ht]; exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [hsq_eq ht]; exact hcontr (by linarith) hf_meas hf_bdd hf_int

/-- Whole-space semigroup pairing convergence as the jump truncation $\varepsilon \downarrow 0$:
for all bounded measurable integrable $f, g$ and all $t > 0$,
$\int g\,P_t^{K_\varepsilon} f \to \int g\,P_t f$. -/
theorem tendsto_integral_mul_kernelSemigroup_truncJumpKernel
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {C_J M_f M_g : ℝ}
    (hK : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f) (hf_int : Integrable f volume)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M_g) (hg_int : Integrable g volume)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ ∫ x, g x *
        kernelSemigroup (truncJumpKernel β α ψ κ ε) (C_J / stableLikeScale β α ε) t f x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x, g x * subMarkovOp Set.univ p t f volume x)) := by
  have hdiag : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ},
      Measurable h → (∀ x, |h x| ≤ M) → Integrable h volume →
      Tendsto (fun ε : ℝ ↦ ∫ x, h x *
          kernelSemigroup (truncJumpKernel β α ψ κ ε) (C_J / stableLikeScale β α ε) t h x)
        (nhdsWithin 0 (Ioi 0))
        (nhds (∫ x, h x * subMarkovOp Set.univ p t h volume x)) :=
    fun {h} {M} hh_meas hh_bdd hh_int ↦ by
      have hh_l2 : MemLp h 2 volume := memLp_two_of_bdd_integrable hh_meas hh_bdd hh_int
      have hh_res : MemLp h 2 (volume.restrict Set.univ) := by
        simpa only [Measure.restrict_univ] using hh_l2
      have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hh_bdd 0)
      have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
      let F : {ε : ℝ // 0 < ε} → ℝ → ℝ := fun ε s ↦
        ∫ x, h x * kernelSemigroup (truncJumpKernel β α ψ κ ε.1)
          (C_J / stableLikeScale β α ε.1) s h x
      let G : ℝ → ℝ := fun s ↦ ∫ x, h x * subMarkovOp Set.univ p s h volume x
      have hF_props := fun (ε : {ε : ℝ // 0 < ε}) ↦
        antitoneOn_integral_mul_kernelSemigroup (hK ε.1 ε.2) hh_meas hh_bdd hh_int
      have hG_cont : ContinuousOn G (Ici 0) := by
        have h1 : ContinuousOn (fun s : ℝ ↦
            inner ℝ (hh_res.toLp h) (subMarkovOpLp hsys isOpen_univ s hh_res)) (Ici 0) :=
          (innerSL ℝ (hh_res.toLp h)).continuous.comp_continuousOn
            (continuousOn_subMarkovOpLp hsys isOpen_univ hh_res)
        refine h1.congr fun s _ ↦ ?_
        dsimp only [G]
        rw [inner_eq_integral_L2]
        have hPs : ⇑(subMarkovOpLp hsys isOpen_univ s hh_res) =ᵐ[volume.restrict Set.univ]
            subMarkovOp Set.univ (pD Set.univ) s h volume :=
          MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le
            (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ) s hh_res).1
        have hh_ae : ⇑(hh_res.toLp h) =ᵐ[volume] h := by
          simpa only [Measure.restrict_univ] using hh_res.coeFn_toLp
        simp only [Measure.restrict_univ, hsys.killedFamily.pD_univ] at hPs ⊢
        refine integral_congr_ae ?_
        filter_upwards [hh_ae, hPs] with x hhx hPx
        rw [hhx, hPx]
      have hG_nn : ∀ s ≥ 0, 0 ≤ G s := fun s hs ↦ by
        dsimp only [G]
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simp only [subMarkovOp_zero, Set.indicator_univ]
          exact integral_nonneg fun x ↦ mul_self_nonneg (h x)
        · have hs2 : 0 < s / 2 := by positivity
          have hsemi := integral_subMarkovOp_mul_subMarkovOp_eq hp hs2.le hs2.le hh_res
          rw [add_halves] at hsemi
          simp only [Measure.restrict_univ] at hsemi
          rw [← hsemi]
          exact integral_nonneg fun _ ↦ mul_self_nonneg _
      have hG_le : ∀ s ≥ 0, G s ≤ ∫ x, h x ^ 2 := fun s hs ↦ by
        dsimp only [G]
        have hPs_l2 : MemLp (subMarkovOp Set.univ p s h volume) 2 volume := by
          simpa only [Measure.restrict_univ] using (memLp_two_subMarkovOp_and_le hp s hh_res).1
        have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_L2 hh_l2 hPs_l2)
        have hcontr : ∫ x, subMarkovOp Set.univ p s h volume x ^ 2 ≤ ∫ x, h x ^ 2 := by
          simpa only [Measure.restrict_univ] using (memLp_two_subMarkovOp_and_le hp s hh_res).2
        have hsq : Real.sqrt (∫ x, h x ^ 2) *
            Real.sqrt (∫ x, subMarkovOp Set.univ p s h volume x ^ 2) ≤
            Real.sqrt (∫ x, h x ^ 2) * Real.sqrt (∫ x, h x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcontr) (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
        exact hcs.trans hsq
      have hlap_eq : ∀ (ε : {ε : ℝ // 0 < ε}) (n : ℕ),
          ∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * F ε s =
            ∫ x, h x * kernelResolvent (truncJumpKernel β α ψ κ ε.1)
              (C_J / stableLikeScale β α ε.1) ((n : ℝ) + 1) h x := fun ε n ↦ by
        let lam : ℝ := (n : ℝ) + 1
        have hlam : 0 < lam := by positivity
        let Fprod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
          Real.exp (-(lam * s)) * (h x * kernelSemigroup (truncJumpKernel β α ψ κ ε.1)
            (C_J / stableLikeScale β α ε.1) s h x)
        have hprod_int : Integrable (Function.uncurry Fprod)
            ((volume.restrict (Ioi 0)).prod volume) := by
          have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s))) (Ioi 0) volume :=
            (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0).congr_fun
              (fun s _ ↦ by ring_nf) measurableSet_Ioi
          have hdom : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
              Real.exp (-(lam * z.1)) * (M * |h z.2|))
              ((volume.restrict (Ioi 0)).prod volume) :=
            hexp.mul_prod (hh_int.abs.const_mul M)
          have hmeas : Measurable (Function.uncurry Fprod) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.comp
              measurable_fst).mul
              ((hh_meas.comp measurable_snd).mul
                ((measurable_uncurry_kernelSemigroup (hK ε.1 ε.2) hh_meas).comp measurable_swap))
          refine hdom.mono' hmeas.aestronglyMeasurable ?_
          have hfst : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d)
              ∂((volume.restrict (Ioi 0)).prod volume), z.1 ∈ Ioi (0 : ℝ) :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
          filter_upwards [hfst] with ⟨s, x⟩ hs
          dsimp only [Function.uncurry, Fprod] at hs ⊢
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 := abs_kernelSemigroup_le (hK ε.1 ε.2) hh_meas hh_bdd (le_of_lt hs) x
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_comm _ _))
            (Real.exp_pos _).le
        have hswap := integral_integral_swap (μ := volume.restrict (Ioi 0)) (ν := volume) hprod_int
        have hlhs : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * F ε s =
            ∫ s in Ioi (0 : ℝ), ∫ x, Fprod s x :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (integral_const_mul _ _).symm
        rw [hlhs, hswap]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hres_def : kernelResolvent (truncJumpKernel β α ψ κ ε.1)
              (C_J / stableLikeScale β α ε.1) ((n : ℝ) + 1) h x =
            ∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) *
              kernelSemigroup (truncJumpKernel β α ψ κ ε.1)
                (C_J / stableLikeScale β α ε.1) s h x := rfl
        dsimp only
        rw [hres_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp only [Fprod, lam]; ring
      have hG_lap : ∀ n : ℕ,
          ∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * G s =
            ∫ x, h x * ⇑(subMarkovResolventLp hsys isOpen_univ ((n : ℝ) + 1) hh_res) x :=
        fun n ↦ by
          have h1 := inner_subMarkovResolventLp hsys isOpen_univ
            (by positivity : (0 : ℝ) < (n : ℝ) + 1) hh_res hh_res
          simpa only [Measure.restrict_univ, hsys.killedFamily.pD_univ] using h1.symm
      let lsub : Filter {ε : ℝ // 0 < ε} := comap Subtype.val (nhdsWithin 0 (Ioi 0))
      have hlap_sub : ∀ n : ℕ, Tendsto
          (fun ε : {ε : ℝ // 0 < ε} ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * F ε s)
          lsub (nhds (∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * G s)) := fun n ↦ by
        simp_rw [hlap_eq, hG_lap]
        have h1 := tendsto_integral_mul_kernelResolvent_truncJumpKernel hsys
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) hK hh_meas hh_bdd hh_int hh_l2
        exact h1.comp tendsto_comap
      have hsub_lim := tendsto_of_antitone_of_tendsto_laplace
        (integral_nonneg fun _ ↦ sq_nonneg _)
        (fun ε ↦ (hF_props ε).1) (fun ε ↦ (hF_props ε).2.1) (fun ε ↦ (hF_props ε).2.2)
        hG_cont hG_nn hG_le hlap_sub t ht
      rw [Metric.tendsto_nhds] at hsub_lim ⊢
      intro δ hδ
      have hev := hsub_lim δ hδ
      rw [eventually_comap] at hev
      filter_upwards [hev, self_mem_nhdsWithin] with ε hε (hε_pos : 0 < ε)
      exact hε ⟨ε, hε_pos⟩ rfl
  have hsum := hdiag (hf_meas.add hg_meas)
    (fun x ↦ (abs_add_le _ _).trans (add_le_add (hf_bdd x) (hg_bdd x))) (hf_int.add hg_int)
  have hdiff := hdiag (hf_meas.sub hg_meas)
    (fun x ↦ (abs_sub _ _).trans (add_le_add (hf_bdd x) (hg_bdd x))) (hf_int.sub hg_int)
  have hpol_lim := (hsum.sub hdiff).const_mul (1 / 4 : ℝ)
  have hf_l2 : MemLp f 2 volume := memLp_two_of_bdd_integrable hf_meas hf_bdd hf_int
  have hg_l2 : MemLp g 2 volume := memLp_two_of_bdd_integrable hg_meas hg_bdd hg_int
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hPf_l2 : MemLp (subMarkovOp Set.univ p t f volume) 2 volume := by
    simpa only [Measure.restrict_univ] using
      (memLp_two_subMarkovOp_and_le hp t (by simpa only [Measure.restrict_univ] using hf_l2)).1
  have hPg_l2 : MemLp (subMarkovOp Set.univ p t g volume) 2 volume := by
    simpa only [Measure.restrict_univ] using
      (memLp_two_subMarkovOp_and_le hp t (by simpa only [Measure.restrict_univ] using hg_l2)).1
  have hrhs : (1 / 4 : ℝ) *
      ((∫ x, (f + g) x * subMarkovOp Set.univ p t (f + g) volume x) -
       (∫ x, (f - g) x * subMarkovOp Set.univ p t (f - g) volume x)) =
      ∫ x, g x * subMarkovOp Set.univ p t f volume x := by
    have hPadd : ∀ x, subMarkovOp Set.univ p t (f + g) volume x =
        subMarkovOp Set.univ p t f volume x + subMarkovOp Set.univ p t g volume x := fun x ↦
      subMarkovOp_add (D := Set.univ) (p := p) (μ := volume) t x
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two ht x
          (by simpa only [Measure.restrict_univ] using hf_l2))
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two ht x
          (by simpa only [Measure.restrict_univ] using hg_l2))
    have hPsub : ∀ x, subMarkovOp Set.univ p t (f - g) volume x =
        subMarkovOp Set.univ p t f volume x - subMarkovOp Set.univ p t g volume x := fun x ↦
      subMarkovOp_sub (D := Set.univ) (p := p) (μ := volume) t x
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two ht x
          (by simpa only [Measure.restrict_univ] using hf_l2))
        (fun _ ↦ hp.integrableOn_mul_of_memLp_two ht x
          (by simpa only [Measure.restrict_univ] using hg_l2))
    have hsym : ∫ x, f x * subMarkovOp Set.univ p t g volume x =
        ∫ x, g x * subMarkovOp Set.univ p t f volume x := by
      have h1 := integral_mul_subMarkovOp_eq hp t
        (by simpa only [Measure.restrict_univ] using hf_l2)
        (by simpa only [Measure.restrict_univ] using hg_l2)
      simpa only [Measure.restrict_univ, mul_comm] using h1
    simp_rw [Pi.add_apply, Pi.sub_apply, hPadd, hPsub]
    have h1 : Integrable (fun x ↦ (f x + g x) *
        (subMarkovOp Set.univ p t f volume x + subMarkovOp Set.univ p t g volume x)) volume :=
      (hf_l2.add hg_l2).integrable_mul (hPf_l2.add hPg_l2)
    have h2 : Integrable (fun x ↦ (f x - g x) *
        (subMarkovOp Set.univ p t f volume x - subMarkovOp Set.univ p t g volume x)) volume :=
      (hf_l2.sub hg_l2).integrable_mul (hPf_l2.sub hPg_l2)
    rw [← integral_sub h1 h2]
    have hfun : (fun x ↦ (f x + g x) *
          (subMarkovOp Set.univ p t f volume x + subMarkovOp Set.univ p t g volume x) -
        (f x - g x) *
          (subMarkovOp Set.univ p t f volume x - subMarkovOp Set.univ p t g volume x)) =
        fun x ↦ 2 * (f x * subMarkovOp Set.univ p t g volume x) +
          2 * (g x * subMarkovOp Set.univ p t f volume x) := by ext x; ring
    have hi1 : Integrable (fun x ↦ 2 * (f x * subMarkovOp Set.univ p t g volume x)) volume :=
      (hf_l2.integrable_mul hPg_l2).const_mul 2
    have hi2 : Integrable (fun x ↦ 2 * (g x * subMarkovOp Set.univ p t f volume x)) volume :=
      (hg_l2.integrable_mul hPf_l2).const_mul 2
    rw [hfun, integral_add hi1 hi2, integral_const_mul, integral_const_mul, hsym]
    ring
  rw [hrhs] at hpol_lim
  refine hpol_lim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have hKε := hK ε hε
  let Kε := truncJumpKernel β α ψ κ ε
  let Λε := C_J / stableLikeScale β α ε
  have hKadd : ∀ x, kernelSemigroup Kε Λε t (f + g) x =
      kernelSemigroup Kε Λε t f x + kernelSemigroup Kε Λε t g x := fun x ↦
    kernelSemigroup_add hKε hf_meas hf_bdd hg_meas hg_bdd t x
  have hKsub : ∀ x, kernelSemigroup Kε Λε t (f - g) x =
      kernelSemigroup Kε Λε t f x - kernelSemigroup Kε Λε t g x := fun x ↦ by
    have hneg : f - g = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; simp only [Pi.sub_apply]; ring
    have hneg_meas : Measurable (fun y ↦ (-1 : ℝ) * g y) := measurable_const.mul hg_meas
    rw [hneg, kernelSemigroup_add hKε hf_meas hf_bdd hneg_meas
      (fun y ↦ by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hg_bdd y) t x,
      kernelSemigroup_const_mul (-1) g t x]
    ring
  have hKf_l2 : MemLp (kernelSemigroup Kε Λε t f) 2 volume :=
    memLp_two_of_bdd_integrable (measurable_kernelSemigroup hKε hf_meas t)
      (abs_kernelSemigroup_le hKε hf_meas hf_bdd ht.le)
      (integrable_kernelSemigroup_and_le hKε hf_meas hf_bdd hf_int ht.le).1
  have hKg_l2 : MemLp (kernelSemigroup Kε Λε t g) 2 volume :=
    memLp_two_of_bdd_integrable (measurable_kernelSemigroup hKε hg_meas t)
      (abs_kernelSemigroup_le hKε hg_meas hg_bdd ht.le)
      (integrable_kernelSemigroup_and_le hKε hg_meas hg_bdd hg_int ht.le).1
  have hKsym : ∫ x, f x * kernelSemigroup Kε Λε t g x =
      ∫ x, g x * kernelSemigroup Kε Λε t f x := by
    have h1 := integral_mul_kernelSemigroup_eq hKε hf_meas hf_bdd hf_int
      hg_meas hg_bdd ht.le
    simpa only [mul_comm] using h1
  dsimp only [Kε, Λε] at hKadd hKsub hKf_l2 hKg_l2 hKsym
  simp_rw [Pi.add_apply, Pi.sub_apply, hKadd, hKsub]
  have h1 : Integrable (fun x ↦ (f x + g x) *
      (kernelSemigroup Kε Λε t f x + kernelSemigroup Kε Λε t g x)) volume :=
    (hf_l2.add hg_l2).integrable_mul (hKf_l2.add hKg_l2)
  have h2 : Integrable (fun x ↦ (f x - g x) *
      (kernelSemigroup Kε Λε t f x - kernelSemigroup Kε Λε t g x)) volume :=
    (hf_l2.sub hg_l2).integrable_mul (hKf_l2.sub hKg_l2)
  rw [← integral_sub h1 h2]
  have hfun : (fun x ↦ (f x + g x) *
        (kernelSemigroup Kε Λε t f x + kernelSemigroup Kε Λε t g x) -
      (f x - g x) *
        (kernelSemigroup Kε Λε t f x - kernelSemigroup Kε Λε t g x)) =
      fun x ↦ 2 * (f x * kernelSemigroup Kε Λε t g x) +
        2 * (g x * kernelSemigroup Kε Λε t f x) := by ext x; ring
  have hi1 : Integrable (fun x ↦ 2 * (f x * kernelSemigroup Kε Λε t g x)) volume :=
    (hf_l2.integrable_mul hKg_l2).const_mul 2
  have hi2 : Integrable (fun x ↦ 2 * (g x * kernelSemigroup Kε Λε t f x)) volume :=
    (hg_l2.integrable_mul hKf_l2).const_mul 2
  rw [hfun, integral_add hi1 hi2, integral_const_mul, integral_const_mul, hKsym]
  ring

end LaplaceSemigroupLimit

end ProbabilityTheory

end
