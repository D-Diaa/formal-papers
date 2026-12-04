module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tie-Free Excess Representation and Mason Weak Consistency of the Hill Estimator

This module proves the tie-free excess representation of `ProbabilityTheory.hillEstimator` over
strict exceedances above `ProbabilityTheory.thresholdOrderStat` and establishes Mason's weak
consistency theorem for `hillEstimator` under Pareto upper-tail asymptotics
`t ^ α * P.real {ω | t < X 0 ω} → c` (`0 < α`, `0 < c`), requiring no continuity or atomlessness
assumption on the cumulative distribution function.

## Main results

* `PaperLib.ProbabilityTheory.hillEstimator_eq_inv_mul_sum_log_div_of_pos`:
  tie-free representation of `hillEstimator X n k ω` as
  `(k : ℝ)⁻¹ * ∑ i : Fin n, if v < X i ω then Real.log (X i ω / v) else 0`, where
  `v = thresholdOrderStat X n k ω`, whenever `0 < k < n` and `0 < v`.
* `PaperLib.ProbabilityTheory.tendsto_prob_hillEstimator_of_pareto_tail`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_hillEstimator_of_pareto_tail`:
  Mason-style weak consistency in probability (`P.real` and `TendstoInMeasure` forms) of
  `hillEstimator X (n m) (k m)` to `1 / α` along intermediate sequences satisfying
  `0 < k m < n m` eventually, `k m → ∞`, and `k m / n m → 0`.

## References

* B. M. Hill, *A Simple General Approach to Inference About the Tail of a Distribution*,
  Ann. Statist. **3** (1975), 1163--1174, `doi:10.1214/aos/1176343247`.
* D. M. Mason, *Laws of Large Numbers for Sums of Extreme Values*,
  Ann. Probab. **10** (1982), 754--764, `doi:10.1214/aop/1176993783`.
* L. de Haan and A. Ferreira, *Extreme Value Theory*, Springer, 2006,
  `doi:10.1007/0-387-34471-3`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Tie-Free Representation of the Hill Estimator -/

section TieFreeHill

/-- **Tie-free excess representation of `hillEstimator`**: when `0 < k < n` and the threshold
order statistic `v = thresholdOrderStat X n k ω` is strictly positive, `hillEstimator X n k ω`
equals `(k : ℝ)⁻¹ * ∑ i : Fin n, if v < X i ω then Real.log (X i ω / v) else 0`, cancelling any
sample entries tied with `v` without requiring atomlessness of the underlying distribution. -/
theorem hillEstimator_eq_inv_mul_sum_log_div_of_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) {ω : Ω} (hv : 0 < thresholdOrderStat X n k ω) :
    hillEstimator X n k ω =
      (k : ℝ)⁻¹ * ∑ i : Fin n,
        if thresholdOrderStat X n k ω < X i ω then
          Real.log (X i ω / thresholdOrderStat X n k ω)
        else 0 := by
  classical
  set v : ℝ := thresholdOrderStat X n k ω
  let x : Fin n → ℝ := fun i ↦ X i ω
  let y : Fin n → ℝ := x ∘ Tuple.sort x
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hv_eq : v = y ⟨n - k - 1, by omega⟩ := by
    dsimp [v, y, x]
    rw [thresholdOrderStat_eq_orderStatistic X hkn ω, TauCeti.orderStatistic_def]
  have hup_eq (j : Fin k) : upperOrderStats X n k ω j = y ⟨n - k + j.val, by omega⟩ := by
    dsimp [y, x]
    rw [upperOrderStats_eq_orderStatistic X hkn.le ω j, TauCeti.orderStatistic_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hlhs : hillEstimator X n k ω =
      (k : ℝ)⁻¹ * ∑ j : Fin k, Real.log (y ⟨n - k + j.val, by omega⟩ / v) := by
    rw [hillEstimator_apply]
    have hlog_div : ∑ j : Fin k, Real.log (y ⟨n - k + j.val, by omega⟩ / v) =
        (∑ j : Fin k, Real.log (upperOrderStats X n k ω j)) - (k : ℝ) * Real.log v := by
      have hcongr : ∑ j : Fin k, Real.log (y ⟨n - k + j.val, by omega⟩ / v) =
          ∑ j : Fin k, (Real.log (upperOrderStats X n k ω j) - Real.log v) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hge : v ≤ upperOrderStats X n k ω j := thresholdOrderStat_le_upperOrderStats X hkn ω j
        have hpos_j : 0 < upperOrderStats X n k ω j := lt_of_lt_of_le hv hge
        rw [← hup_eq j, Real.log_div hpos_j.ne' hv.ne']
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hlog_div, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  let g : ℝ → ℝ := fun u ↦ if v < u then Real.log (u / v) else 0
  have hperm : ∑ i : Fin n, g (x i) = ∑ r : Fin n, g (y r) := by
    dsimp [y]
    exact (Equiv.sum_comp (Tuple.sort x) (fun i ↦ g (x i))).symm
  have hlow (r : Fin n) (hr : r.val < n - k) : g (y r) = 0 := by
    have hle : y r ≤ v := by
      rw [hv_eq]
      exact hy_mono (Fin.mk_le_mk.mpr (by omega))
    dsimp [g]
    exact ite_eq_right (not_lt_of_ge hle)
  have hhigh (j : Fin k) :
      g (y ⟨n - k + j.val, by omega⟩) = Real.log (y ⟨n - k + j.val, by omega⟩ / v) := by
    have hge : v ≤ y ⟨n - k + j.val, by omega⟩ := by
      rw [hv_eq]
      exact hy_mono (Fin.mk_le_mk.mpr (by omega))
    dsimp [g]
    split_ifs with hlt
    · rfl
    · have heq : y ⟨n - k + j.val, by omega⟩ = v := le_antisymm (not_lt.mp hlt) hge
      rw [heq, div_self hv.ne', Real.log_one]
  have hsum_split : ∑ r : Fin n, g (y r) = ∑ j : Fin k, g (y ⟨n - k + j.val, by omega⟩) := by
    let hiSet : Finset (Fin n) :=
      Finset.univ.image (fun j : Fin k ↦ (⟨n - k + j.val, by omega⟩ : Fin n))
    have hinj : Function.Injective (fun j : Fin k ↦ (⟨n - k + j.val, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp at this
      omega
    rw [← Finset.sum_subset (Finset.subset_univ hiSet)]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
    · intro r _ hr_not
      apply hlow r
      by_contra hge
      refine hr_not (Finset.mem_image.mpr ⟨⟨r.val - (n - k), by omega⟩, Finset.mem_univ _, ?_⟩)
      ext
      dsimp
      omega
  rw [hlhs]
  congr 1
  change (∑ j : Fin k, Real.log (y ⟨n - k + j.val, by omega⟩ / v)) = ∑ i : Fin n, g (x i)
  rw [hperm, hsum_split]
  exact (Finset.sum_congr rfl fun j _ ↦ hhigh j).symm

end TieFreeHill

/-! ### 2. Mason-Style Weak Consistency of the Hill Estimator -/

section MasonConsistency

private lemma sum_log_div_antitone {n : ℕ} (x : Fin n → ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (h12 : v₁ ≤ v₂) :
    (∑ i : Fin n, if v₂ < x i then Real.log (x i / v₂) else 0) ≤
      ∑ i : Fin n, if v₁ < x i then Real.log (x i / v₁) else 0 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hv₂ : 0 < v₂ := lt_of_lt_of_le hv₁ h12
  by_cases h₂ : v₂ < x i
  · have h₁ : v₁ < x i := lt_of_le_of_lt h12 h₂
    rw [ite_eq_left h₂, ite_eq_left h₁]
    exact Real.log_le_log (div_pos (hv₂.trans h₂) hv₂)
      (div_le_div_of_nonneg_left (hv₂.trans h₂).le hv₁ h12)
  · rw [ite_eq_right h₂]
    by_cases h₁ : v₁ < x i
    · rw [ite_eq_left h₁]
      exact Real.log_nonneg ((one_le_div hv₁).mpr h₁.le)
    · rw [ite_eq_right h₁]

private lemma thresholdOrderStat_lt_iff_count_gt {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hkn : k < n) (ω : Ω) (t : ℝ) :
    thresholdOrderStat X n k ω < t ↔
      ((∑ i : Fin n, if t ≤ X i ω then (1 : ℝ) else 0) ≤ (k : ℝ)) := by
  classical
  rw [thresholdOrderStat_eq_orderStatistic X hkn ω, TauCeti.orderStatistic_lt_iff]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ω < t
  let Sc : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t ≤ X i ω
  have hcomp : S.card + Sc.card = n := by
    have hunion : S ∪ Sc = Finset.univ := by
      ext i
      simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (X i ω) t
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [S, Sc, Finset.mem_filter] at hi₁ hi₂
      exact not_le_of_gt hi₁.2 hi₂.2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hsum : (∑ i : Fin n, if t ≤ X i ω then (1 : ℝ) else 0) = (Sc.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  change n - k - 1 < S.card ↔ (Sc.card : ℝ) ≤ (k : ℝ)
  norm_cast
  omega

private lemma le_thresholdOrderStat_iff_gt_count {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hkn : k < n) (ω : Ω) (t : ℝ) :
    t ≤ thresholdOrderStat X n k ω ↔
      (k : ℝ) < ∑ i : Fin n, if t ≤ X i ω then (1 : ℝ) else 0 := by
  rw [← not_lt, thresholdOrderStat_lt_iff_count_gt X hkn ω t, not_le]

private lemma measureReal_iid_sum_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp (fun ω ↦ g (X 0 ω)) 2 P) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ |(∑ i : Fin n, g (X i ω)) - (n : ℝ) * ∫ ω', g (X 0 ω') ∂P|} ≤
      (n : ℝ) * (∫ ω', (g (X 0 ω')) ^ 2 ∂P) / η ^ 2 := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hZ_indep : iIndepFun Z P :=
    (hindep.precomp Fin.val_injective).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_id0 (i : Fin n) : IdentDistrib (Z i) (fun ω ↦ g (X 0 ω)) P P := by
    refine ⟨(hg_meas.comp (hmeas i)).aemeasurable, (hg_meas.comp (hmeas 0)).aemeasurable, ?_⟩
    change P.map (g ∘ X i) = P.map (g ∘ X 0)
    rw [← Measure.map_map hg_meas (hmeas i), ← Measure.map_map hg_meas (hmeas 0),
      (hident i).map_eq]
  have hZ_lp (i : Fin n) : MemLp (Z i) 2 P := (hZ_id0 i).symm.memLp_snd hg_lp
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin n, Z i ω) 2 P :=
    (memLp_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ Z)).mp
      (memLp_finsetSum' Finset.univ fun i _ ↦ hZ_lp i)
  have hmean_sum : ∫ ω, (∑ i : Fin n, Z i ω) ∂P = (n : ℝ) * ∫ ω', g (X 0 ω') ∂P := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hZ_lp i).integrable one_le_two]
    have hcongr : ∑ i : Fin n, ∫ ω, Z i ω ∂P = ∑ _ : Fin n, ∫ ω', g (X 0 ω') ∂P :=
      Finset.sum_congr rfl fun i _ ↦ (hZ_id0 i).integral_eq
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_sum : Var[fun ω ↦ ∑ i : Fin n, Z i ω; P] ≤
      (n : ℝ) * ∫ ω', (g (X 0 ω')) ^ 2 ∂P := by
    have heq : (fun ω ↦ ∑ i : Fin n, Z i ω) = ∑ i : Fin n, Z i := by
      funext ω; simp only [Finset.sum_apply]
    rw [heq, IndepFun.variance_sum (fun i _ ↦ hZ_lp i)
      (fun i _ j _ hij ↦ hZ_indep.indepFun hij)]
    calc
      ∑ i : Fin n, Var[Z i; P] ≤ ∑ i : Fin n, ∫ ω, (Z i ω) ^ 2 ∂P := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [variance_eq_sub (hZ_lp i)]
        simp only [Pi.pow_apply]
        linarith [sq_nonneg (∫ ω, Z i ω ∂P)]
      _ = ∑ _ : Fin n, ∫ ω', (g (X 0 ω')) ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact ((hZ_id0 i).comp (measurable_id.pow_const 2)).integral_eq
      _ = (n : ℝ) * ∫ ω', (g (X 0 ω')) ^ 2 ∂P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hsum_lp hη
  have hmean_eq : P[fun ω ↦ ∑ i : Fin n, Z i ω] = (n : ℝ) * ∫ ω', g (X 0 ω') ∂P := hmean_sum
  rw [hmean_eq] at hcheb
  rw [measureReal_def]
  have htoReal : (P {ω | η ≤ |(∑ i : Fin n, Z i ω) - (n : ℝ) * ∫ ω', g (X 0 ω') ∂P|}).toReal ≤
      Var[fun ω ↦ ∑ i : Fin n, Z i ω; P] / η ^ 2 := by
    have hnn : 0 ≤ Var[fun ω ↦ ∑ i : Fin n, Z i ω; P] / η ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg η)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)
  exact htoReal.trans (div_le_div_of_nonneg_right hvar_sum (sq_nonneg η))

private lemma memLp_two_excess_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {α : ℝ} (hα : 0 < α) {M T₀ : ℝ}
    (hbd : ∀ t ≥ T₀, P.real {ω | t < Y ω} ≤ M * t ^ (-α))
    {v : ℝ} (hv_pos : 0 < v) (hv_ge : T₀ ≤ v) :
    MemLp (fun ω ↦ if v < Y ω then Real.log (Y ω / v) else 0) 2 P ∧
      ∫ ω, (if v < Y ω then Real.log (Y ω / v) else 0) ^ 2 ∂P ≤
        2 * M * α⁻¹ ^ 2 * v ^ (-α) := by
  let Z : Ω → ℝ := fun ω ↦ if v < Y ω then Real.log (Y ω / v) else 0
  have hZ_meas : Measurable Z :=
    Measurable.ite (measurableSet_lt measurable_const hY)
      (Real.measurable_log.comp (hY.div_const v)) measurable_const
  have htail_eq (s : ℝ) (hs : 0 < s) :
      {ω | s < (Z ω) ^ 2} = {ω | v * Real.exp (√s) < Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z]
    by_cases hlt : v < Y ω
    · rw [ite_eq_left hlt]
      have hlog_pos : 0 < Real.log (Y ω / v) := Real.log_pos ((one_lt_div hv_pos).mpr hlt)
      constructor
      · intro hs_sq
        have hsqrt_lt : √s < Real.log (Y ω / v) := by
          rw [← Real.sqrt_sq hlog_pos.le]
          exact Real.sqrt_lt_sqrt hs.le hs_sq
        have hexp_lt : Real.exp (√s) < Y ω / v :=
          (Real.exp_lt_exp.mpr hsqrt_lt).trans_eq (Real.exp_log (div_pos (hv_pos.trans hlt) hv_pos))
        rwa [lt_div_iff₀ hv_pos, mul_comm] at hexp_lt
      · intro hy_gt
        have hexp_lt : Real.exp (√s) < Y ω / v := by rw [lt_div_iff₀ hv_pos, mul_comm]; exact hy_gt
        have hsqrt_lt : √s < Real.log (Y ω / v) :=
          Real.log_exp (√s) ▸ Real.log_lt_log (Real.exp_pos _) hexp_lt
        have hsq_lt := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg s) two_ne_zero
        rwa [Real.sq_sqrt hs.le] at hsq_lt
    · rw [ite_eq_right hlt, zero_pow two_ne_zero]
      refine ⟨fun h ↦ absurd h (not_lt_of_ge hs.le), fun h ↦ absurd ?_ hlt⟩
      exact (le_mul_of_one_le_right hv_pos.le (Real.one_le_exp (Real.sqrt_nonneg s))).trans_lt h
  have htail_le (s : ℝ) (hs : 0 < s) :
      P.real {ω | s < (Z ω) ^ 2} ≤ M * v ^ (-α) * Real.exp (-α * √s) := by
    rw [htail_eq s hs]
    have hvt_ge : T₀ ≤ v * Real.exp (√s) :=
      hv_ge.trans (le_mul_of_one_le_right hv_pos.le (Real.one_le_exp (Real.sqrt_nonneg s)))
    refine (hbd _ hvt_ge).trans_eq ?_
    rw [Real.mul_rpow hv_pos.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (√s) (-α), mul_assoc]
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * √s)) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi 0, Real.exp (-α * √s) = 2 * α⁻¹ ^ 2 := by
    let F : ℝ → ℝ := fun s ↦ -(2 * α⁻¹ * (√s + α⁻¹) * Real.exp (-α * √s))
    have hF_cont : Continuous F := by dsimp [F]; fun_prop
    have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.exp (-α * √s)) s := by
      intro s (hs_pos : 0 < s)
      have hsq_ne : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have hd_sqrt := Real.hasDerivAt_sqrt hs_pos.ne'
      have hd_prod := (((hd_sqrt.add_const α⁻¹).const_mul (2 * α⁻¹)).mul
        (hd_sqrt.const_mul (-α)).exp).neg
      convert hd_prod using 1; field_simp [hα.ne', hsq_ne]; ring
    have hF_val0 : F 0 = -(2 * α⁻¹ ^ 2) := by dsimp [F]; simp [pow_two]; ring
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have hu_top : Tendsto (fun s : ℝ ↦ α * √s) atTop atTop :=
        Real.tendsto_sqrt_atTop.const_mul_atTop hα
      have hexp_u : Tendsto (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa only [Real.rpow_one, neg_one_mul] using
            tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
        have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa only [add_mul, one_mul, add_zero] using h1.add h2
      have hcomp := (hexp_u.const_mul (-(2 * α⁻¹ ^ 2))).comp hu_top
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
      dsimp [F, Function.comp_def]
      have hα_ne : α ≠ 0 := hα.ne'
      rw [show -α * √s = -(α * √s) by ring]
      field_simp [hα_ne]
    have hint_on : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * √s)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg hF_cont.continuousWithinAt hderiv
        (fun s _ ↦ (Real.exp_pos _).le) hF_top
    have hval_int : ∫ s in Set.Ioi 0, Real.exp (-α * √s) = 0 - F 0 :=
      integral_Ioi_of_hasDerivAt_of_nonneg hF_cont.continuousWithinAt hderiv
        (fun s _ ↦ (Real.exp_pos _).le) hF_top
    rw [hF_val0] at hval_int
    exact ⟨hint_on, by linarith⟩
  have hZ2_int : Integrable (fun ω ↦ (Z ω) ^ 2) P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (hZ_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω)),
      lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω))
        (hZ_meas.pow_const 2).aemeasurable]
    have hdom : IntegrableOn (fun s : ℝ ↦ M * v ^ (-α) * Real.exp (-α * √s)) (Set.Ioi 0) :=
      hexp_int.1.const_mul (M * v ^ (-α))
    have hle_lint : (∫⁻ s in Set.Ioi 0, P {ω | s < (Z ω) ^ 2}) ≤
        ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (M * v ^ (-α) * Real.exp (-α * √s)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (htail_le s hs)
    exact (lt_of_le_of_lt hle_lint hdom.lintegral_lt_top).ne
  have hlp : MemLp Z 2 P :=
    (memLp_two_iff_integrable_sq hZ_meas.aestronglyMeasurable).mpr hZ2_int
  refine ⟨hlp, ?_⟩
  rw [hZ2_int.integral_eq_integral_meas_lt (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω))]
  have hmeas_tail : IntegrableOn (fun s : ℝ ↦ P.real {ω | s < (Z ω) ^ 2}) (Set.Ioi 0) := by
    refine (hexp_int.1.const_mul (M * v ^ (-α))).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable (Measurable.ennreal_toReal ?_)
      exact Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hst h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact htail_le s hs
  calc
    ∫ s in Set.Ioi 0, P.real {ω | s < (Z ω) ^ 2}
        ≤ ∫ s in Set.Ioi 0, (M * v ^ (-α)) * Real.exp (-α * √s) :=
      setIntegral_mono_on hmeas_tail (hexp_int.1.const_mul _) measurableSet_Ioi htail_le
    _ = (M * v ^ (-α)) * ∫ s in Set.Ioi 0, Real.exp (-α * √s) := integral_const_mul _ _
    _ = 2 * M * α⁻¹ ^ 2 * v ^ (-α) := by rw [hexp_int.2]; ring

private lemma integral_excess_log_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ}
    (hint : Integrable (fun ω ↦ if v < Y ω then Real.log (Y ω / v) else 0) P)
    (hv_pos : 0 < v) :
    ∫ ω, (if v < Y ω then Real.log (Y ω / v) else 0) ∂P =
      ∫ s in Set.Ioi 0, P.real {ω | v * Real.exp s < Y ω} := by
  let Z : Ω → ℝ := fun ω ↦ if v < Y ω then Real.log (Y ω / v) else 0
  have hZ_nn : 0 ≤ᵐ[P] Z := Eventually.of_forall fun ω ↦ by
    dsimp [Z]
    split_ifs with hlt
    · exact Real.log_nonneg ((one_le_div hv_pos).mpr hlt.le)
    · exact le_rfl
  rw [hint.integral_eq_integral_meas_lt hZ_nn]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  by_cases hlt : v < Y ω
  · rw [ite_eq_left hlt]
    constructor
    · intro hlog
      have hexp := (Real.exp_lt_exp.mpr hlog).trans_eq
        (Real.exp_log (div_pos (hv_pos.trans hlt) hv_pos))
      rwa [lt_div_iff₀ hv_pos, mul_comm] at hexp
    · intro hy
      rw [← Real.log_exp s]
      refine Real.log_lt_log (Real.exp_pos s) ?_
      rwa [lt_div_iff₀ hv_pos, mul_comm]
  · rw [ite_eq_right hlt]
    refine ⟨fun h ↦ absurd h (not_lt_of_ge hs_pos.le), fun h ↦ absurd ?_ hlt⟩
    exact (le_mul_of_one_le_right hv_pos.le (Real.one_le_exp hs_pos.le)).trans_lt h

private lemma tendsto_pareto_tail_ge_of_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {α c : ℝ}
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < Y ω}) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t ≤ Y ω}) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont_pow : ContinuousAt (fun x : ℝ ↦ x ^ (-α)) 1 :=
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
  have hcont_r : ContinuousAt (fun r : ℝ ↦ r ^ (-α) * c) 1 :=
    hcont_pow.mul continuousAt_const
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_r (η / 2) (half_pos hη)
  let r : ℝ := 1 - min (1 / 2) (ρ / 2)
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (ρ / 2)]
  have hr_lt1 : r < 1 := by
    dsimp [r]
    have : 0 < min (1 / 2) (ρ / 2) := lt_min (by norm_num) (half_pos hρ_pos)
    linarith
  have hr_close : |r ^ (-α) * c - c| < η / 2 := by
    have hd : dist r 1 < ρ := by
      dsimp [r]
      rw [Real.dist_eq, show 1 - min (1 / 2) (ρ / 2) - 1 = -min (1 / 2) (ρ / 2) by ring,
        abs_neg, abs_of_pos (lt_min (by norm_num) (half_pos hρ_pos))]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
    simpa only [Real.dist_eq, Real.one_rpow, one_mul] using hρ hd
  have hr_pow_pos : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr_pos _
  let η' : ℝ := min (η / 2) ((η / 2) / r ^ (-α))
  have hη'_pos : 0 < η' := lt_min (half_pos hη) (div_pos (half_pos hη) hr_pow_pos)
  have hev1 := htail.eventually (Metric.ball_mem_nhds c hη'_pos)
  have hev2 := (htail.comp (tendsto_id.const_mul_atTop hr_pos)).eventually
    (Metric.ball_mem_nhds c hη'_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev1, hev2] with t ht h1 h2
  simp only [Real.dist_eq, Function.comp_apply, id_eq] at h1 h2
  rw [Real.dist_eq]
  have hlo : t ^ α * P.real {ω | t < Y ω} ≤ t ^ α * P.real {ω | t ≤ Y ω} :=
    mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hlt : t < Y _) ↦ hlt.le)
      (Real.rpow_nonneg ht.le α)
  have hhi : t ^ α * P.real {ω | t ≤ Y ω} ≤
      r ^ (-α) * ((r * t) ^ α * P.real {ω | r * t < Y ω}) := by
    have hsub : {ω | t ≤ Y ω} ⊆ {ω | r * t < Y ω} := fun ω (hle : t ≤ Y ω) ↦ by
      simp only [Set.mem_ofPred_eq]; nlinarith
    calc
      t ^ α * P.real {ω | t ≤ Y ω} ≤ t ^ α * P.real {ω | r * t < Y ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg ht.le α)
      _ = r ^ (-α) * ((r * t) ^ α * P.real {ω | r * t < Y ω}) := by
        rw [Real.mul_rpow hr_pos.le ht.le]
        have hrcancel : r ^ (-α) * r ^ α = 1 := by
          rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
        linear_combination -t ^ α * P.real {ω | r * t < Y ω} * hrcancel
  have hη'_le2 : r ^ (-α) * η' ≤ η / 2 := by
    have := min_le_right (η / 2) ((η / 2) / r ^ (-α))
    calc
      r ^ (-α) * η' ≤ r ^ (-α) * ((η / 2) / r ^ (-α)) :=
        mul_le_mul_of_nonneg_left this hr_pow_pos.le
      _ = η / 2 := mul_div_cancel₀ _ hr_pow_pos.ne'
  have h_gt : c - η < t ^ α * P.real {ω | t ≤ Y ω} := by
    have := (abs_lt.mp h1).1; have := min_le_left (η / 2) ((η / 2) / r ^ (-α)); linarith
  have h_lt : t ^ α * P.real {ω | t ≤ Y ω} < c + η := by
    have h2_hi : (r * t) ^ α * P.real {ω | r * t < Y ω} < c + η' := by
      have := (abs_lt.mp h2).2; linarith
    have hmul_hi : r ^ (-α) * ((r * t) ^ α * P.real {ω | r * t < Y ω}) <
        r ^ (-α) * c + r ^ (-α) * η' := by nlinarith
    have hrc : r ^ (-α) * c < c + η / 2 := by
      have := (abs_lt.mp hr_close).2; linarith
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_prob_thresholdOrderStat_lt_pareto_scale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail_ge : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t ≤ X 0 ω}) atTop (𝓝 c))
    {n k : ℕ → ℕ} {u : ℕ → ℝ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop)
    (hu_pos : ∀ᶠ m in atTop, 0 < u m)
    (hu_pow : ∀ᶠ m in atTop, (u m) ^ α = c * (n m : ℝ) / (k m : ℝ))
    (hu_top : Tendsto u atTop atTop) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    Tendsto (fun m ↦ P.real {ω | thresholdOrderStat X (n m) (k m) ω < lam * u m}) atTop (𝓝 0) := by
  set γ : ℝ := lam ^ (-α)
  have hγ_gt1 : 1 < γ := by
    have hinv_gt1 : 1 < lam⁻¹ := (one_lt_inv₀ hlam_pos).mpr hlam_lt
    calc
      (1 : ℝ) = (lam⁻¹) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ < (lam⁻¹) ^ α := Real.rpow_lt_rpow_of_exponent_lt hinv_gt1 hα
      _ = lam ^ (-α) := by
        rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hlam_pos.le]; ring_nf
  have hγ_sub_pos : 0 < γ - 1 := sub_pos.mpr hγ_gt1
  let p_lo : ℕ → ℝ := fun m ↦ P.real {ω | lam * u m ≤ X 0 ω}
  have hmean_ratio : Tendsto (fun m ↦ ((n m : ℝ) * p_lo m) / (k m : ℝ)) atTop (𝓝 γ) := by
    have hcomp := htail_ge.comp (hu_top.const_mul_atTop hlam_pos)
    have htarget : Tendsto (fun m ↦ lam ^ (-α) / c * ((lam * u m) ^ α * p_lo m)) atTop (𝓝 γ) := by
      have hlim : lam ^ (-α) / c * c = γ := div_mul_cancel₀ _ hc.ne'
      rw [← hlim]; exact hcomp.const_mul (lam ^ (-α) / c)
    refine htarget.congr' ?_
    filter_upwards [hkn, hu_pos, hu_pow] with m hm hup hupow
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
    dsimp [p_lo, Function.comp_def]
    rw [Real.mul_rpow hlam_pos.le hup.le, hupow]
    have hcancel : lam ^ (-α) * lam ^ α = 1 := by
      rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
    field_simp [hc.ne', hk_pos.ne']
    linear_combination (n m : ℝ) * P.real {ω | lam * u m ≤ X 0 ω} * hcancel
  have hcheb_bd : Tendsto (fun m ↦ ((n m : ℝ) * p_lo m) / (((γ - 1) / 2) * (k m : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have hev : (fun m ↦ ((n m : ℝ) * p_lo m) / (((γ - 1) / 2) * (k m : ℝ)) ^ 2) =ᶠ[atTop]
        fun m ↦ (((n m : ℝ) * p_lo m) / (k m : ℝ)) *
          (1 / (((γ - 1) / 2) ^ 2 * (k m : ℝ))) := by
      filter_upwards [hkn] with m hm
      have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
      field_simp [hk_pos.ne', hγ_sub_pos.ne']
    refine Tendsto.congr' hev.symm ?_
    have h2 : Tendsto (fun m ↦ 1 / (((γ - 1) / 2) ^ 2 * (k m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hk_real_top.const_mul_atTop (by positivity))
    simpa only [mul_zero] using hmean_ratio.mul h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb_bd
  filter_upwards [hkn, hmean_ratio.eventually (lt_mem_nhds (by linarith : (1 + γ) / 2 < γ))]
    with m hm hmr
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  let g_lo : ℝ → ℝ := fun x ↦ if lam * u m ≤ x then 1 else 0
  have hg_meas : Measurable g_lo :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hg_lp : MemLp (fun ω ↦ g_lo (X 0 ω)) 2 P :=
    MemLp.of_bound (hg_meas.comp (hmeas 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [g_lo]; split_ifs <;> simp)
  have hg_int : ∫ ω', g_lo (X 0 ω') ∂P = p_lo m := by
    have hind : (fun ω' ↦ g_lo (X 0 ω')) = {ω' | lam * u m ≤ X 0 ω'}.indicator 1 := by
      funext ω'; simp [g_lo, Set.indicator]
    rw [hind, integral_indicator_one (measurableSet_le measurable_const (hmeas 0))]
  have hg_sq : ∫ ω', (g_lo (X 0 ω')) ^ 2 ∂P = p_lo m := by
    have hsq_eq : (fun ω' ↦ (g_lo (X 0 ω')) ^ 2) = fun ω' ↦ g_lo (X 0 ω') := by
      funext ω'; dsimp [g_lo]; split_ifs <;> norm_num
    rw [hsq_eq, hg_int]
  have hη_pos : 0 < ((γ - 1) / 2) * (k m : ℝ) := by positivity
  have hsub : {ω | thresholdOrderStat X (n m) (k m) ω < lam * u m} ⊆
      {ω | ((γ - 1) / 2) * (k m : ℝ) ≤
        |(∑ i : Fin (n m), g_lo (X i ω)) - (n m : ℝ) * ∫ ω', g_lo (X 0 ω') ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcnt := (thresholdOrderStat_lt_iff_count_gt X hm.2 ω (lam * u m)).mp hω
    rw [hg_int]
    have hgt_mean : ((1 + γ) / 2) * (k m : ℝ) < (n m : ℝ) * p_lo m :=
      (lt_div_iff₀ hk_pos).mp hmr
    change ((γ - 1) / 2) * (k m : ℝ) ≤ |(∑ i : Fin (n m), g_lo (X i ω)) - (n m : ℝ) * p_lo m|
    rw [abs_sub_comm]
    refine (le_abs_self _).trans' ?_
    change ((γ - 1) / 2) * (k m : ℝ) ≤
      (n m : ℝ) * p_lo m - ∑ i : Fin (n m), if lam * u m ≤ X i ω then (1 : ℝ) else 0
    linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_iid_sum_sub_mean_ge_le hindep hident hmeas hg_meas hg_lp (n m) hη_pos).trans_eq
      (by rw [hg_sq]))

private lemma tendsto_prob_pareto_scale_le_thresholdOrderStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail_ge : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t ≤ X 0 ω}) atTop (𝓝 c))
    {n k : ℕ → ℕ} {u : ℕ → ℝ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop)
    (hu_pos : ∀ᶠ m in atTop, 0 < u m)
    (hu_pow : ∀ᶠ m in atTop, (u m) ^ α = c * (n m : ℝ) / (k m : ℝ))
    (hu_top : Tendsto u atTop atTop) {lam : ℝ} (hlam_gt : 1 < lam) :
    Tendsto (fun m ↦ P.real {ω | lam * u m ≤ thresholdOrderStat X (n m) (k m) ω}) atTop (𝓝 0) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  set γ : ℝ := lam ^ (-α)
  have hγ_lt1 : γ < 1 := by
    calc
      lam ^ (-α) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam_gt (neg_lt_zero.mpr hα)
      _ = 1 := Real.rpow_zero _
  have h1_sub_γ : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  let p_hi : ℕ → ℝ := fun m ↦ P.real {ω | lam * u m ≤ X 0 ω}
  have hmean_ratio : Tendsto (fun m ↦ ((n m : ℝ) * p_hi m) / (k m : ℝ)) atTop (𝓝 γ) := by
    have hcomp := htail_ge.comp (hu_top.const_mul_atTop hlam_pos)
    have htarget : Tendsto (fun m ↦ lam ^ (-α) / c * ((lam * u m) ^ α * p_hi m)) atTop (𝓝 γ) := by
      have hlim : lam ^ (-α) / c * c = γ := div_mul_cancel₀ _ hc.ne'
      rw [← hlim]; exact hcomp.const_mul (lam ^ (-α) / c)
    refine htarget.congr' ?_
    filter_upwards [hkn, hu_pos, hu_pow] with m hm hup hupow
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
    dsimp [p_hi, Function.comp_def]
    rw [Real.mul_rpow hlam_pos.le hup.le, hupow]
    have hcancel : lam ^ (-α) * lam ^ α = 1 := by
      rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
    field_simp [hc.ne', hk_pos.ne']
    linear_combination (n m : ℝ) * P.real {ω | lam * u m ≤ X 0 ω} * hcancel
  have hcheb_bd : Tendsto (fun m ↦ ((n m : ℝ) * p_hi m) / (((1 - γ) / 2) * (k m : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have hev : (fun m ↦ ((n m : ℝ) * p_hi m) / (((1 - γ) / 2) * (k m : ℝ)) ^ 2) =ᶠ[atTop]
        fun m ↦ (((n m : ℝ) * p_hi m) / (k m : ℝ)) *
          (1 / (((1 - γ) / 2) ^ 2 * (k m : ℝ))) := by
      filter_upwards [hkn] with m hm
      have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
      field_simp [hk_pos.ne', h1_sub_γ.ne']
    refine Tendsto.congr' hev.symm ?_
    have h2 : Tendsto (fun m ↦ 1 / (((1 - γ) / 2) ^ 2 * (k m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hk_real_top.const_mul_atTop (by positivity))
    simpa only [mul_zero] using hmean_ratio.mul h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb_bd
  filter_upwards [hkn, hmean_ratio.eventually (gt_mem_nhds (by linarith : γ < (1 + γ) / 2))]
    with m hm hmr
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  let g_hi : ℝ → ℝ := fun x ↦ if lam * u m ≤ x then 1 else 0
  have hg_meas : Measurable g_hi :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hg_lp : MemLp (fun ω ↦ g_hi (X 0 ω)) 2 P :=
    MemLp.of_bound (hg_meas.comp (hmeas 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [g_hi]; split_ifs <;> simp)
  have hg_int : ∫ ω', g_hi (X 0 ω') ∂P = p_hi m := by
    have hind : (fun ω' ↦ g_hi (X 0 ω')) = {ω' | lam * u m ≤ X 0 ω'}.indicator 1 := by
      funext ω'; simp [g_hi, Set.indicator]
    rw [hind, integral_indicator_one (measurableSet_le measurable_const (hmeas 0))]
  have hg_sq : ∫ ω', (g_hi (X 0 ω')) ^ 2 ∂P = p_hi m := by
    have hsq_eq : (fun ω' ↦ (g_hi (X 0 ω')) ^ 2) = fun ω' ↦ g_hi (X 0 ω') := by
      funext ω'; dsimp [g_hi]; split_ifs <;> norm_num
    rw [hsq_eq, hg_int]
  have hη_pos : 0 < ((1 - γ) / 2) * (k m : ℝ) := by positivity
  have hsub : {ω | lam * u m ≤ thresholdOrderStat X (n m) (k m) ω} ⊆
      {ω | ((1 - γ) / 2) * (k m : ℝ) ≤
        |(∑ i : Fin (n m), g_hi (X i ω)) - (n m : ℝ) * ∫ ω', g_hi (X 0 ω') ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcnt := (le_thresholdOrderStat_iff_gt_count X hm.2 ω (lam * u m)).mp hω
    rw [hg_int]
    have hlt_mean : (n m : ℝ) * p_hi m < ((1 + γ) / 2) * (k m : ℝ) :=
      (div_lt_iff₀ hk_pos).mp hmr
    change ((1 - γ) / 2) * (k m : ℝ) ≤ |(∑ i : Fin (n m), g_hi (X i ω)) - (n m : ℝ) * p_hi m|
    refine (le_abs_self _).trans' ?_
    change ((1 - γ) / 2) * (k m : ℝ) ≤
      (∑ i : Fin (n m), if lam * u m ≤ X i ω then (1 : ℝ) else 0) - (n m : ℝ) * p_hi m
    linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_iid_sum_sub_mean_ge_le hindep hident hmeas hg_meas hg_lp (n m) hη_pos).trans_eq
      (by rw [hg_sq]))

private lemma tendsto_mean_excess_log_pareto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < Y ω}) atTop (𝓝 c))
    {T₀ : ℝ} (hbd_tail : ∀ t ≥ T₀, P.real {ω | t < Y ω} ≤ (2 * c) * t ^ (-α))
    {n k : ℕ → ℕ} {u : ℕ → ℝ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hu_pos : ∀ᶠ m in atTop, 0 < u m)
    (hu_pow : ∀ᶠ m in atTop, (u m) ^ α = c * (n m : ℝ) / (k m : ℝ))
    (hu_top : Tendsto u atTop atTop) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun m ↦ (n m : ℝ) / (k m : ℝ) *
        ∫ ω', (if lam * u m < Y ω' then Real.log (Y ω' / (lam * u m)) else 0) ∂P)
      atTop (𝓝 (lam ^ (-α) / α)) := by
  rw [Metric.tendsto_nhds]
  intro ξ hξ
  let ξ' : ℝ := c * α / (2 * lam ^ (-α)) * ξ
  have hlam_pow_pos : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam _
  have hξ'_pos : 0 < ξ' := by positivity
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (htail.eventually (Metric.ball_mem_nhds c hξ'_pos))
  let T_all : ℝ := max T₀ T₂
  filter_upwards [hkn, hu_pos, hu_pow,
    (hu_top.const_mul_atTop hlam).eventually_ge_atTop T_all] with m _ hup hupow hlam_big
  have hv_pos : 0 < lam * u m := mul_pos hlam hup
  have hv_ge_T₀ : T₀ ≤ lam * u m := (le_max_left T₀ T₂).trans hlam_big
  have hv_ge_T₂ : T₂ ≤ lam * u m := (le_max_right T₀ T₂).trans hlam_big
  have hint_m : Integrable
      (fun ω' ↦ if lam * u m < Y ω' then Real.log (Y ω' / (lam * u m)) else 0) P :=
    (memLp_two_excess_log hY hα hbd_tail hv_pos hv_ge_T₀).1.integrable one_le_two
  have hlayer := integral_excess_log_eq hint_m hv_pos
  have hexp_Ioi_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  have hexp_Ioi_val : ∫ s in Set.Ioi 0, Real.exp (-α * s) = 1 / α := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
    simp only [mul_zero, Real.exp_zero] at h
    rw [h]; ring
  have hscale_eq : (n m : ℝ) / (k m : ℝ) = (u m) ^ α / c := by
    rw [hupow]; field_simp [hc.ne']
  have hμ_eq : (n m : ℝ) / (k m : ℝ) *
      (∫ ω', (if lam * u m < Y ω' then Real.log (Y ω' / (lam * u m)) else 0) ∂P) =
      ∫ s in Set.Ioi 0, ((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω} := by
    rw [hscale_eq, hlayer, ← integral_const_mul]
  have htarget_eq : lam ^ (-α) / α = ∫ s in Set.Ioi 0, lam ^ (-α) * Real.exp (-α * s) := by
    rw [integral_const_mul, hexp_Ioi_val, mul_one_div]
  have hint_lhs : IntegrableOn
      (fun s : ℝ ↦ ((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω}) (Set.Ioi 0) := by
    refine (hexp_Ioi_int.const_mul (2 * lam ^ (-α))).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable (Measurable.const_mul ?_ _)
      refine Measurable.ennreal_toReal ?_
      exact Antitone.measurable fun s₁ s₂ hs ↦ measure_mono fun ω hω ↦
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hv_pos.le) hω
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := hs
      have harg_ge : T₀ ≤ lam * u m * Real.exp s :=
        hv_ge_T₀.trans (le_mul_of_one_le_right hv_pos.le (Real.one_le_exp hs_pos.le))
      have hbd_s := hbd_tail (lam * u m * Real.exp s) harg_ge
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
      calc
        ((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω}
            ≤ ((u m) ^ α / c) * (2 * c * (lam * u m * Real.exp s) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hbd_s (by positivity)
        _ = 2 * lam ^ (-α) * Real.exp (-α * s) := by
          rw [Real.mul_rpow hv_pos.le (Real.exp_pos s).le,
            Real.mul_rpow hlam.le hup.le, ← Real.exp_mul, mul_comm s (-α)]
          have hu_cancel : (u m) ^ α * (u m) ^ (-α) = 1 := by
            rw [← Real.rpow_add hup, add_neg_cancel, Real.rpow_zero]
          calc
            ((u m) ^ α / c) * (2 * c * (lam ^ (-α) * (u m) ^ (-α) * Real.exp (-α * s))) =
                2 * (c / c) * ((u m) ^ α * (u m) ^ (-α)) * lam ^ (-α) * Real.exp (-α * s) := by
              ring
            _ = 2 * lam ^ (-α) * Real.exp (-α * s) := by rw [div_self hc.ne', hu_cancel]; ring
  rw [Real.dist_eq, hμ_eq, htarget_eq,
    ← integral_sub hint_lhs (hexp_Ioi_int.const_mul (lam ^ (-α)))]
  have hnorm_le : |∫ s in Set.Ioi 0,
      (((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω} -
        lam ^ (-α) * Real.exp (-α * s))| ≤
      ∫ s in Set.Ioi 0, (ξ' / c) * lam ^ (-α) * Real.exp (-α * s) := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint_lhs.sub (hexp_Ioi_int.const_mul _)).norm
      (hexp_Ioi_int.const_mul ((ξ' / c) * lam ^ (-α))) measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    have harg_ge : T₂ ≤ lam * u m * Real.exp s :=
      hv_ge_T₂.trans (le_mul_of_one_le_right hv_pos.le (Real.one_le_exp hs_pos.le))
    have hclose := hT₂ (lam * u m * Real.exp s) harg_ge
    rw [Real.dist_eq] at hclose
    rw [Real.norm_eq_abs]
    have hid : ((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω} -
        lam ^ (-α) * Real.exp (-α * s) =
        (((lam * u m * Real.exp s) ^ α * P.real {ω | lam * u m * Real.exp s < Y ω} - c) / c) *
          lam ^ (-α) * Real.exp (-α * s) := by
      have hprod_eq :
          (lam * u m * Real.exp s) ^ α * lam ^ (-α) * Real.exp (-α * s) = (u m) ^ α := by
        rw [Real.mul_rpow hv_pos.le (Real.exp_pos s).le, Real.mul_rpow hlam.le hup.le,
          ← Real.exp_mul]
        have hlam_c : lam ^ α * lam ^ (-α) = 1 := by
          rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
        have hexp_c : Real.exp (s * α) * Real.exp (-α * s) = 1 := by
          rw [← Real.exp_add, show s * α + -α * s = 0 by ring, Real.exp_zero]
        calc
          lam ^ α * (u m) ^ α * Real.exp (s * α) * lam ^ (-α) * Real.exp (-α * s) =
              (lam ^ α * lam ^ (-α)) * (Real.exp (s * α) * Real.exp (-α * s)) * (u m) ^ α := by
            ring
          _ = (u m) ^ α := by rw [hlam_c, hexp_c, one_mul, one_mul]
      calc
        ((u m) ^ α / c) * P.real {ω | lam * u m * Real.exp s < Y ω} -
            lam ^ (-α) * Real.exp (-α * s) =
            ((lam * u m * Real.exp s) ^ α * lam ^ (-α) * Real.exp (-α * s) / c) *
              P.real {ω | lam * u m * Real.exp s < Y ω} -
              (c / c) * lam ^ (-α) * Real.exp (-α * s) := by
          rw [hprod_eq, div_self hc.ne', one_mul]
        _ = (((lam * u m * Real.exp s) ^ α * P.real {ω | lam * u m * Real.exp s < Y ω} - c) /
              c) * lam ^ (-α) * Real.exp (-α * s) := by ring
    rw [hid, abs_mul, abs_mul, abs_div, abs_of_pos hc, abs_of_pos hlam_pow_pos,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hclose.le hc.le) hlam_pow_pos.le)
      (Real.exp_pos _).le
  have hrhs_val : ∫ s in Set.Ioi 0, (ξ' / c) * lam ^ (-α) * Real.exp (-α * s) = ξ / 2 := by
    rw [integral_const_mul, hexp_Ioi_val]
    dsimp [ξ']
    field_simp [hc.ne', hα.ne', hlam_pow_pos.ne']
  linarith [half_lt_self hξ]

private lemma tendsto_prob_excess_log_avg_pareto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < X 0 ω}) atTop (𝓝 c))
    {n k : ℕ → ℕ} {u : ℕ → ℝ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop)
    (hu_pos : ∀ᶠ m in atTop, 0 < u m)
    (hu_pow : ∀ᶠ m in atTop, (u m) ^ α = c * (n m : ℝ) / (k m : ℝ))
    (hu_top : Tendsto u atTop atTop) {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m ↦ P.real {ω | η ≤
      |(k m : ℝ)⁻¹ * (∑ i : Fin (n m),
        if lam * u m < X i ω then Real.log (X i ω / (lam * u m)) else 0) -
        lam ^ (-α) / α|}) atTop (𝓝 0) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (htail.eventually (gt_mem_nhds (by linarith : c < 2 * c)))
  let T₀ : ℝ := max 1 T₁
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd_tail : ∀ t ≥ T₀, P.real {ω | t < X 0 ω} ≤ (2 * c) * t ^ (-α) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have ht_lt : t ^ α * P.real {ω | t < X 0 ω} < 2 * c := hT₁ t ((le_max_right 1 T₁).trans ht)
    calc
      P.real {ω | t < X 0 ω} = t ^ (-α) * (t ^ α * P.real {ω | t < X 0 ω}) := by
        rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ t ^ (-α) * (2 * c) := mul_le_mul_of_nonneg_left ht_lt.le (Real.rpow_nonneg ht_pos.le _)
      _ = 2 * c * t ^ (-α) := mul_comm _ _
  let μ_lam : ℕ → ℝ := fun m ↦ (n m : ℝ) / (k m : ℝ) *
    ∫ ω', (if lam * u m < X 0 ω' then Real.log (X 0 ω' / (lam * u m)) else 0) ∂P
  have hμ_tendsto : Tendsto μ_lam atTop (𝓝 (lam ^ (-α) / α)) :=
    tendsto_mean_excess_log_pareto (hmeas 0) hα hc htail hbd_tail hkn hu_pos hu_pow hu_top hlam
  have hvar_zero : Tendsto (fun m ↦
      (4 * c * α⁻¹ ^ 2 * lam ^ (-α)) / ((η / 2) ^ 2 * c * (k m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hk_real_top.const_mul_atTop (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvar_zero
  filter_upwards [hkn, hu_pos, hu_pow,
    (hu_top.const_mul_atTop hlam).eventually_ge_atTop T₀,
    hμ_tendsto.eventually (Metric.ball_mem_nhds (lam ^ (-α) / α) (half_pos hη))]
    with m hm hup hupow hv_ge_T₀ hμ_close
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have hv_pos : 0 < lam * u m := mul_pos hlam hup
  let g_ex : ℝ → ℝ := fun x ↦ if lam * u m < x then Real.log (x / (lam * u m)) else 0
  have hg_meas : Measurable g_ex :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (Real.measurable_log.comp (measurable_id.div_const (lam * u m))) measurable_const
  obtain ⟨hglp, hgsq⟩ := memLp_two_excess_log (hmeas 0) hα hbd_tail hv_pos hv_ge_T₀
  have hsub : {ω | η ≤ |(k m : ℝ)⁻¹ * (∑ i : Fin (n m), g_ex (X i ω)) - lam ^ (-α) / α|} ⊆
      {ω | (η / 2) * (k m : ℝ) ≤
        |(∑ i : Fin (n m), g_ex (X i ω)) - (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq] at hμ_close
    have hrew : (k m : ℝ)⁻¹ * (∑ i : Fin (n m), g_ex (X i ω)) - lam ^ (-α) / α =
        (k m : ℝ)⁻¹ * ((∑ i : Fin (n m), g_ex (X i ω)) - (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P) +
          (μ_lam m - lam ^ (-α) / α) := by
      dsimp [μ_lam, g_ex]; field_simp [hk_pos.ne']; ring
    have htri : |(k m : ℝ)⁻¹ * (∑ i : Fin (n m), g_ex (X i ω)) - lam ^ (-α) / α| ≤
        (k m : ℝ)⁻¹ * |(∑ i : Fin (n m), g_ex (X i ω)) - (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P| +
          |μ_lam m - lam ^ (-α) / α| := by
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have hge : η / 2 ≤ (k m : ℝ)⁻¹ *
        |(∑ i : Fin (n m), g_ex (X i ω)) - (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P| := by linarith
    calc
      (η / 2) * (k m : ℝ) ≤
          ((k m : ℝ)⁻¹ * |(∑ i : Fin (n m), g_ex (X i ω)) -
            (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P|) * (k m : ℝ) :=
        mul_le_mul_of_nonneg_right hge hk_pos.le
      _ = |(∑ i : Fin (n m), g_ex (X i ω)) - (n m : ℝ) * ∫ ω', g_ex (X 0 ω') ∂P| := by
        field_simp [hk_pos.ne']
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_iid_sum_sub_mean_ge_le hindep hident hmeas hg_meas hglp (n m)
    (by positivity)).trans ?_
  have h1 : (n m : ℝ) * (∫ ω', (g_ex (X 0 ω')) ^ 2 ∂P) / ((η / 2) * (k m : ℝ)) ^ 2 ≤
      (n m : ℝ) * (2 * (2 * c) * α⁻¹ ^ 2 * (lam * u m) ^ (-α)) / ((η / 2) * (k m : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgsq hn_pos.le) (by positivity)
  refine h1.trans_eq ?_
  rw [Real.mul_rpow hlam.le hup.le]
  have hu_neg : (u m) ^ (-α) = (k m : ℝ) / (c * (n m : ℝ)) := by
    rw [Real.rpow_neg hup.le, hupow, inv_div]
  rw [hu_neg]
  field_simp [hk_pos.ne', hn_pos.ne', hc.ne', hη.ne']
  ring

/-- **Mason-style weak consistency of `hillEstimator` (`Measure.real` form)**:
for i.i.d. measurable real random variables `X` whose upper tail satisfies
`t ^ α * P.real {ω | t < X 0 ω} → c` (`0 < α`, `0 < c`) as `t → +∞` — with **no** continuity
assumption on the cumulative distribution function — and intermediate sequences `n k : ℕ → ℕ`
with `0 < k m < n m` eventually, `k m → ∞`, and `k m / n m → 0`, `hillEstimator X (n m) (k m)`
converges in probability to `1 / α`. -/
theorem tendsto_prob_hillEstimator_of_pareto_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < X 0 ω}) atTop (𝓝 c))
    {n k : ℕ → ℕ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |hillEstimator X (n m) (k m) ω - 1 / α|})
      atTop (𝓝 0) := by
  intro ε hε
  let u : ℕ → ℝ := fun m ↦ (c * (n m : ℝ) / (k m : ℝ)) ^ (1 / α)
  have hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hu_pos : ∀ᶠ m in atTop, 0 < u m := hkn.mono fun m hm ↦ by
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
    exact Real.rpow_pos_of_pos (by positivity) _
  have hu_pow : ∀ᶠ m in atTop, (u m) ^ α = c * (n m : ℝ) / (k m : ℝ) := hkn.mono fun m hm ↦ by
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
    dsimp [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hu_top : Tendsto u atTop atTop := by
    have hrat_top : Tendsto (fun m ↦ (n m : ℝ) / (k m : ℝ)) atTop atTop := by
      have hpos : ∀ᶠ m in atTop, 0 < (k m : ℝ) / (n m : ℝ) := hkn.mono fun m hm ↦ by
        have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
        positivity
      have hinv := Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkn_zero hpos)
      exact hinv.congr fun m ↦ inv_div (k m : ℝ) (n m : ℝ)
    have hmul_top : Tendsto (fun m ↦ c * ((n m : ℝ) / (k m : ℝ))) atTop atTop :=
      hrat_top.const_mul_atTop hc
    have hmul_eq : (fun m ↦ c * (n m : ℝ) / (k m : ℝ)) = fun m ↦ c * ((n m : ℝ) / (k m : ℝ)) := by
      funext m; ring
    rw [show u = (fun x : ℝ ↦ x ^ (1 / α)) ∘ (fun m ↦ c * (n m : ℝ) / (k m : ℝ)) from rfl,
      hmul_eq]
    exact (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp hmul_top
  have hcont_pow : ContinuousAt (fun x : ℝ ↦ x ^ (-α)) 1 :=
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hcont_pow (α * ε / 4) (by positivity)
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have hpow_lo_close : |(1 - δ) ^ (-α) - 1| < α * ε / 4 := by
    have hd : dist (1 - δ) 1 < δ₀ := by
      rw [Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_δ₀
    simpa only [Real.dist_eq, Real.one_rpow] using hδ₀ hd
  have hpow_hi_close : |(1 + δ) ^ (-α) - 1| < α * ε / 4 := by
    have hd : dist (1 + δ) 1 < δ₀ := by
      rw [Real.dist_eq, show (1 + δ) - 1 = δ by ring, abs_of_pos hδ_pos]; exact hδ_lt_δ₀
    simpa only [Real.dist_eq, Real.one_rpow] using hδ₀ hd
  have htail_ge := tendsto_pareto_tail_ge_of_gt htail
  have hthr_lo := tendsto_prob_thresholdOrderStat_lt_pareto_scale hindep hident hmeas hα hc
    htail_ge hkn hk_real_top hu_pos hu_pow hu_top h1mδ_pos (by linarith)
  have hthr_hi := tendsto_prob_pareto_scale_le_thresholdOrderStat hindep hident hmeas hα hc
    htail_ge hkn hk_real_top hu_pos hu_pow hu_top (by linarith : 1 < 1 + δ)
  have hex_lo := tendsto_prob_excess_log_avg_pareto hindep hident hmeas hα hc htail
    hkn hk_real_top hu_pos hu_pow hu_top h1mδ_pos (half_pos hε)
  have hex_hi := tendsto_prob_excess_log_avg_pareto hindep hident hmeas hα hc htail
    hkn hk_real_top hu_pos hu_pow hu_top h1pδ_pos (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using ((hthr_lo.add hthr_hi).add hex_lo).add hex_hi)
  filter_upwards [hkn, hu_pos] with m hm hup
  let A_lo : Set Ω := {ω | thresholdOrderStat X (n m) (k m) ω < (1 - δ) * u m}
  let A_hi : Set Ω := {ω | (1 + δ) * u m ≤ thresholdOrderStat X (n m) (k m) ω}
  let B_lo : Set Ω := {ω | ε / 2 ≤
      |(k m : ℝ)⁻¹ * (∑ i : Fin (n m),
        if (1 - δ) * u m < X i ω then Real.log (X i ω / ((1 - δ) * u m)) else 0) -
        (1 - δ) ^ (-α) / α|}
  let B_hi : Set Ω := {ω | ε / 2 ≤
      |(k m : ℝ)⁻¹ * (∑ i : Fin (n m),
        if (1 + δ) * u m < X i ω then Real.log (X i ω / ((1 + δ) * u m)) else 0) -
        (1 + δ) ^ (-α) / α|}
  have hsub : {ω | ε ≤ |hillEstimator X (n m) (k m) ω - 1 / α|} ⊆
      ((A_lo ∪ A_hi) ∪ B_lo) ∪ B_hi := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_cases h1 : ω ∈ A_lo
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : ω ∈ A_hi
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : ω ∈ B_lo
        · exact Or.inl (Or.inr h3)
        · right
          by_contra h4
          simp only [A_lo, A_hi, B_lo, B_hi, Set.mem_ofPred_eq, not_lt, not_le] at h1 h2 h3 h4
          have hv_pos : 0 < thresholdOrderStat X (n m) (k m) ω :=
            lt_of_lt_of_le (mul_pos h1mδ_pos hup) h1
          have hhill_eq := hillEstimator_eq_inv_mul_sum_log_div_of_pos X hm.1 hm.2 hv_pos
          have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
          have hmono_hi : hillEstimator X (n m) (k m) ω ≤
              (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
                if (1 - δ) * u m < X i ω then Real.log (X i ω / ((1 - δ) * u m)) else 0 := by
            rw [hhill_eq]
            exact mul_le_mul_of_nonneg_left
              (sum_log_div_antitone (fun i ↦ X i ω) (mul_pos h1mδ_pos hup) h1)
              (inv_nonneg.mpr hk_pos.le)
          have hmono_lo :
              (k m : ℝ)⁻¹ * (∑ i : Fin (n m),
                if (1 + δ) * u m < X i ω then Real.log (X i ω / ((1 + δ) * u m)) else 0) ≤
              hillEstimator X (n m) (k m) ω := by
            rw [hhill_eq]
            exact mul_le_mul_of_nonneg_left
              (sum_log_div_antitone (fun i ↦ X i ω) hv_pos h2.le)
              (inv_nonneg.mpr hk_pos.le)
          have hlo_diff : (1 - δ) ^ (-α) / α - 1 / α < ε / 4 := by
            have hlt := (abs_lt.mp hpow_lo_close).2
            rw [show (1 - δ) ^ (-α) / α - 1 / α = ((1 - δ) ^ (-α) - 1) / α by ring,
              div_lt_iff₀ hα]
            linarith
          have hhi_diff : 1 / α - (1 + δ) ^ (-α) / α < ε / 4 := by
            have hlt := (abs_lt.mp hpow_hi_close).1
            rw [show 1 / α - (1 + δ) ^ (-α) / α = (1 - (1 + δ) ^ (-α)) / α by ring,
              div_lt_iff₀ hα]
            linarith
          have h_upper : hillEstimator X (n m) (k m) ω - 1 / α < ε := by
            have := (abs_lt.mp h3).2; linarith
          have h_lower : -ε < hillEstimator X (n m) (k m) ω - 1 / α := by
            have := (abs_lt.mp h4).1; linarith
          exact not_lt_of_ge hω (abs_lt.mpr ⟨h_lower, h_upper⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
      le_rfl))

/-- **`TendstoInMeasure` form of Mason-style weak consistency of `hillEstimator`**:
under the hypotheses of `PaperLib.ProbabilityTheory.tendsto_prob_hillEstimator_of_pareto_tail`,
`hillEstimator X (n m) (k m)` converges in `P`-measure to the constant `1 / α`. -/
theorem tendstoInMeasure_hillEstimator_of_pareto_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < X 0 ω}) atTop (𝓝 c))
    {n k : ℕ → ℕ} (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ hillEstimator X (n m) (k m) ω) atTop (fun _ ↦ 1 / α) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  simpa only [Real.dist_eq] using
    tendsto_prob_hillEstimator_of_pareto_tail hindep hident hmeas hα hc htail hkn hk_top hkn_zero
      ε hε

end MasonConsistency

end PaperLib.ProbabilityTheory
