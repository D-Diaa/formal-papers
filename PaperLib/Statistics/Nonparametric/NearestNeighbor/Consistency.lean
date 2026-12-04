module

public import PaperLib.Statistics.Nonparametric.NearestNeighbor.Concentration

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support

/-!
# Universal $L^1$ and Strong Consistency of $k$-Nearest Neighbor Regression

Distribution-free universal consistency of the finite-sample $k$-nearest neighbor ($k$-NN)
regression estimator `ProbabilityTheory.knnRegression` on `EuclideanSpace ℝ (Fin p)` for bounded
responses under arbitrary Borel covariate distributions $P_X$ (allowing atoms, singular supports,
and arbitrary Euclidean dimension), following Stone (1977) and Devroye (1981):

- Pointwise $P_X$-almost-everywhere, integrated $L^1(P_X)$, and independent-query $L^1(\mu)$
  universal consistency whenever $k_n \to \infty$ and $k_n / n \to 0$.
- Devroye's strong universal consistency (pointwise $P_X$-almost everywhere almost surely, and
  integrated $L^1(P_X)$ error almost surely) whenever in addition $k_n / \log n \to \infty$.

## Main declarations

- `ProbabilityTheory.tendsto_l1_knnRegression_ae`: pointwise $P_X$-a.e. $L^1(\mu)$ consistency.
- `ProbabilityTheory.tendsto_l1_knnRegression_integrated`: integrated $L^1(\mu \otimes P_X)$
  consistency.
- `ProbabilityTheory.tendsto_l1_knnRegression_indep_query`: $L^1(\mu)$ consistency evaluated at an
  independent test query $X_{\mathrm{test}} \sim P_X$.
- `ProbabilityTheory.tendsto_l1_knnRegression_eval_next`: $L^1(\mu)$ consistency evaluated at the
  next sample point $X_n$.
- `ProbabilityTheory.tendsto_knnRegression_ae`: Devroye's pointwise $P_X$-a.e. almost sure
  consistency under $k_n / \log n \to \infty$ and $k_n / n \to 0$.
- `ProbabilityTheory.tendsto_integrated_knnRegression_ae`: Devroye's strong universal integrated
  $L^1(P_X)$ consistency under $k_n / \log n \to \infty$ and $k_n / n \to 0$.
-/

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section UniversalConsistency

private lemma nonneg_of_ae_abs_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {γ : ℝ} (hf : ∀ᵐ ω ∂μ, |f ω| ≤ γ) : 0 ≤ γ := by
  obtain ⟨ω, hω⟩ := (ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)).nonempty_of_mem hf
  exact (abs_nonneg _).trans hω

private lemma eventually_pos_and_le' {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ n := by
  filter_upwards [hk_top.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hkn_zero.eventually (gt_mem_nhds zero_lt_one)] with n hk₀ hn₀ hdiv
  refine ⟨hk₀, ?_⟩
  have hlt : (k n : ℝ) < (n : ℝ) := (div_lt_one (Nat.cast_pos.mpr hn₀)).mp hdiv
  exact (Nat.cast_lt.mp hlt).le

private lemma tendsto_atTop_of_tendsto_div_log' {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto k atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev := eventually_ge_atTop 2 |>.and (hk_log.eventually_ge_atTop ((b : ℝ) / Real.log 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn2, hdiv⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlog_ge
  have hle1 := (le_div_iff₀ hlog_pos).mp hdiv
  have hle2 : (b : ℝ) ≤ (b : ℝ) / Real.log 2 * Real.log 2 :=
    (div_mul_cancel₀ _ hlog2.ne').symm.le
  have hle3 : (b : ℝ) ≤ (b : ℝ) / Real.log 2 * Real.log (n : ℝ) :=
    hle2.trans (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
  exact Nat.cast_le.mp (hle3.trans hle1)

private lemma summable_exp_neg_mul_of_tendsto_div_log' {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))) := by
  have hpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp [Real.summable_nat_pow_inv]
  refine hpow.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 2, hk_log.eventually_ge_atTop (2 / c)] with n hn2 hdiv
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h2log : 2 * Real.log (n : ℝ) ≤ c * (k n : ℝ) := by
    have h1 := (le_div_iff₀ hlog_pos).mp hdiv
    have h2 : c * (2 / c * Real.log (n : ℝ)) ≤ c * (k n : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (2 / c * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
      field_simp [hc.ne']
    linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-c * (k n : ℝ))
      ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log (((n : ℝ) ^ 2)⁻¹)) := by
          rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    _ = ((n : ℝ) ^ 2)⁻¹ := Real.exp_log (by positivity)

private lemma ae_tendsto_zero_of_tail_summable' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hsumm : ∀ δ : ℝ, 0 < δ → Summable (fun n ↦ μ.real {ω | δ ≤ |f n ω|})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f n ω| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    let δ : ℝ := ((m : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hlim := measure_limsup_eq_zero_of_summable_measureReal (hsumm δ hδ)
    have hnot : ∀ᵐ ω ∂μ, ω ∉ limsup (fun n ↦ {ω' | δ ≤ |f n ω'|}) atTop := by
      rw [ae_iff]; simpa using hlim
    filter_upwards [hnot] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with n hn
    exact lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hinv_lt : ((m : ℝ) + 1)⁻¹ < δ := by
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    rw [inv_lt_comm₀ hm_pos hδ]
    linarith
  filter_upwards [hω m] with n hn
  simpa [Real.dist_eq] using hn.trans hinv_lt

private lemma knnRegression_sub_le_variance_add_bias {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {n k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n) (x_vec : Fin n → 𝒳) (y_vec : Fin n → ℝ)
    (m' : 𝒳 → ℝ) (x : 𝒳) :
    |knnRegression x_vec y_vec k x - m' x| ≤
      |∑ i : Fin n, knnUniformWeight x_vec x k i * (y_vec i - m' (x_vec i))| +
        (k : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x k, |m' (x_vec i) - m' x| := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
  have h1 : knnRegression x_vec y_vec k x =
      ∑ i : Fin n, knnUniformWeight x_vec x k i * y_vec i := by
    rw [knnRegression_eq_linearSmoother, linearSmoother_apply]
  have h2 : ∑ i : Fin n, knnUniformWeight x_vec x k i * m' (x_vec i) =
      (k : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x k, m' (x_vec i) := by
    have hlin := knnRegression_eq_linearSmoother x_vec (fun i ↦ m' (x_vec i)) k x
    rw [knnRegression_apply, linearSmoother_apply] at hlin
    exact hlin.symm
  have h3 : (k : ℝ)⁻¹ * ∑ _i ∈ knnIndices x_vec x k, m' x = m' x := by
    rw [Finset.sum_const, card_knnIndices_eq x_vec x hkn, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hk_ne, one_mul]
  have hdecomp : knnRegression x_vec y_vec k x - m' x =
      (∑ i : Fin n, knnUniformWeight x_vec x k i * (y_vec i - m' (x_vec i))) +
        (k : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x k, (m' (x_vec i) - m' x) := by
    have hsub_w : ∑ i : Fin n, knnUniformWeight x_vec x k i * (y_vec i - m' (x_vec i)) =
        (∑ i : Fin n, knnUniformWeight x_vec x k i * y_vec i) -
          ∑ i : Fin n, knnUniformWeight x_vec x k i * m' (x_vec i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    have hsub_idx : (k : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x k, (m' (x_vec i) - m' x) =
        (k : ℝ)⁻¹ * (∑ i ∈ knnIndices x_vec x k, m' (x_vec i)) -
          (k : ℝ)⁻¹ * ∑ _i ∈ knnIndices x_vec x k, m' x := by
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [h1, hsub_w, h2, hsub_idx, h3]
    ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg k))

private lemma map_X_vec_eq_pi {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ) (n : ℕ) :
    μ.map (fun ω (j : Fin n) ↦ X j ω) = Measure.pi (fun _ : Fin n ↦ μ.map (X 0)) := by
  have hindep_X : iIndepFun X μ := by
    simpa [Function.comp_def] using
      hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindep_fin : iIndepFun (fun (j : Fin n) ω ↦ X j ω) μ :=
    hindep_X.precomp Fin.val_injective
  rw [hindep_fin.map_fun_eq_pi_map fun (j : Fin n) ↦ (hX_meas j).aemeasurable]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  simpa [Function.comp_def] using ((hident j).comp measurable_fst).map_eq

private lemma exists_radius_closedBall_integral_le {p : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P_X]
    {m' : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hx_supp : x ∈ P_X.support)
    (hx_leb : Tendsto (fun r ↦ ⨍ u in closedBall x r, ‖m' u - m' x‖ ∂P_X) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, (0 < P_X.real (closedBall x r₀)) ∧
      ∀ s ∈ Ioc 0 r₀,
        ∫ u in closedBall x s, |m' u - m' x| ∂P_X ≤ ε * P_X.real (closedBall x s) := by
  have hpos_closed : ∀ s > 0, 0 < P_X.real (closedBall x s) := fun s hs ↦ by
    have hμ_pos : 0 < P_X (closedBall x s) :=
      (Measure.mem_support_iff_forall x).mp hx_supp (closedBall x s) (closedBall_mem_nhds x hs)
    exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top P_X _)
  have hev : {s : ℝ | |⨍ u in closedBall x s, ‖m' u - m' x‖ ∂P_X| < ε} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [Metric.tendsto_nhds.mp hx_leb ε hε] with s hs
    simpa only [Real.dist_eq, sub_zero] using hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let r₀ : ℝ := δ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_pos
  refine ⟨r₀, hr₀_pos, hpos_closed r₀ hr₀_pos, fun s ⟨hs_pos, hs_le⟩ ↦ ?_⟩
  have hs_mem : s ∈ ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hs_pos⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    dsimp [r₀] at hs_le
    linarith
  have hlt : |⨍ u in closedBall x s, ‖m' u - m' x‖ ∂P_X| < ε := hδ hs_mem
  rw [setAverage_eq, smul_eq_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg fun _ ↦ norm_nonneg _))] at hlt
  have hps := hpos_closed s hs_pos
  have h1 := (inv_mul_lt_iff₀ hps).mp hlt
  rw [mul_comm] at h1
  simpa only [Real.norm_eq_abs] using h1.le

private lemma bias_tail_eventually_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hγ : 0 ≤ γ) {m' : EuclideanSpace ℝ (Fin p) → ℝ} (hm'_meas : Measurable m')
    (hm'_bdd : ∀ u, |m' u| ≤ γ) {x : EuclideanSpace ℝ (Fin p)}
    (hx_supp : x ∈ (μ.map (X 0)).support)
    (hx_leb : Tendsto (fun r ↦ ⨍ u in closedBall x r, ‖m' u - m' x‖ ∂(μ.map (X 0)))
      (𝓝[>] 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      μ.real {ω | δ ≤ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
          |m' (X i ω) - m' x|} ≤
        Real.exp (-(k n : ℝ) / 6) + Real.exp (-((δ / 7) / (2 * γ + 1)) * (k n : ℝ)) := by
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  let ε : ℝ := δ / 7
  have hε : 0 < ε := by positivity
  let B : ℝ := 2 * γ + 1
  have hB : 0 < B := by positivity
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ |m' u - m' x|
  have hg_meas : Measurable g := continuous_abs.measurable.comp (hm'_meas.sub measurable_const)
  have hg_bdd : ∀ u, 0 ≤ g u ∧ g u ≤ B := fun u ↦ by
    refine ⟨abs_nonneg _, ?_⟩
    have h1 := (abs_sub (m' u) (m' x)).trans (add_le_add (hm'_bdd u) (hm'_bdd x))
    dsimp [g, B]
    linarith
  have hgx : g x = 0 := by simp [g]
  obtain ⟨r₀, hr₀, hp₀, havg⟩ := exists_radius_closedBall_integral_le hx_supp hx_leb hε
  have h2kn_zero : Tendsto (fun n ↦ 2 * (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hkn_zero.const_mul 2
  filter_upwards [eventually_pos_and_le' hk_top hkn_zero, eventually_gt_atTop 0,
    h2kn_zero.eventually (gt_mem_nhds hp₀)] with n ⟨hk₀, _⟩ hn₀ ht_lt
  let X_vec : Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun ω j ↦ X j ω
  have hX_vec_meas : Measurable X_vec := measurable_pi_iff.mpr fun j ↦ hX_meas j
  have hlaw : μ.map X_vec = Measure.pi (fun _ : Fin n ↦ P_X) :=
    map_X_vec_eq_pi hX_meas hindep hident n
  let E_vec : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {x_vec | 6 * ε * (k n : ℝ) ≤ ∑ i ∈ knnIndices x_vec x (k n), g (x_vec i)}
  have hE_meas : MeasurableSet E_vec := by
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
    have hE_eq : E_vec =
        {x_vec | 6 * ε * (k n : ℝ) ≤
          (k n : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x (k n) i * g (x_vec i)} := by
      ext x_vec
      simp only [E_vec, mem_ofPred_eq]
      have h1 := knnRegression_eq_linearSmoother x_vec (fun i ↦ g (x_vec i)) (k n) x
      rw [knnRegression_apply, linearSmoother_apply] at h1
      have h2 : ∑ i ∈ knnIndices x_vec x (k n), g (x_vec i) =
          (k n : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x (k n) i * g (x_vec i) := by
        calc ∑ i ∈ knnIndices x_vec x (k n), g (x_vec i)
            = (k n : ℝ) * ((k n : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x (k n), g (x_vec i)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
          _ = (k n : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x (k n) i * g (x_vec i) := by rw [h1]
      rw [h2]
    rw [hE_eq]
    refine measurableSet_le measurable_const (measurable_const.mul ?_)
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_knnUniformWeight_comp measurable_id measurable_const (k n) i).mul
      (hg_meas.comp (measurable_pi_apply i))
  have hsub : {ω | δ ≤ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (X_vec ω) x (k n), g (X i ω)} ⊆
      X_vec ⁻¹' E_vec := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_preimage, E_vec] at hω ⊢
    have hk_pos : 0 < (k n : ℝ) := Nat.cast_pos.mpr hk₀
    have h1 : δ * (k n : ℝ) ≤ ∑ i ∈ knnIndices (X_vec ω) x (k n), g (X i ω) := by
      have hm := mul_le_mul_of_nonneg_right hω hk_pos.le
      have hcancel : (k n : ℝ)⁻¹ * (∑ i ∈ knnIndices (X_vec ω) x (k n), g (X i ω)) * (k n : ℝ) =
          ∑ i ∈ knnIndices (X_vec ω) x (k n), g (X i ω) := by
        field_simp [hk_pos.ne']
      linarith
    have h6 : 6 * ε * (k n : ℝ) ≤ δ * (k n : ℝ) := by
      dsimp [ε]
      nlinarith
    exact h6.trans h1
  calc μ.real {ω | δ ≤ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (X_vec ω) x (k n), g (X i ω)}
      ≤ μ.real (X_vec ⁻¹' E_vec) := measureReal_mono hsub
    _ = (Measure.pi fun _ : Fin n ↦ P_X).real E_vec := by
          rw [measureReal_def, ← Measure.map_apply hX_vec_meas hE_meas, hlaw, ← measureReal_def]
    _ ≤ Real.exp (-(k n : ℝ) / 6) + Real.exp (-(ε / B) * (k n : ℝ)) :=
          measureReal_knnBiasSum_ge_le P_X x hk₀ hn₀ hr₀ ht_lt.le hε hB hg_meas hg_bdd hgx havg

private lemma ae_abs_Y_all_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, |Y i ω| ≤ γ := by
  rw [ae_all_iff]
  intro i
  have hYi_map : μ.map (Y i) = μ.map (Y 0) := by
    simpa [Function.comp_def] using ((hident i).comp measurable_snd).map_eq
  have hset : MeasurableSet {y : ℝ | ¬ |y| ≤ γ} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff]
  change μ ((Y i) ⁻¹' {y : ℝ | ¬ |y| ≤ γ}) = 0
  rw [← Measure.map_apply (hY_meas i) hset, hYi_map, Measure.map_apply (hY_meas 0) hset]
  exact hY_bdd

/-- **Pointwise Universal $L^1$ Consistency of $k$-NN Regression** (Stone 1977, Devroye 1981):
for i.i.d. pairs $(X_i, Y_i)$ on `EuclideanSpace ℝ (Fin p) × ℝ` with bounded responses
$|Y_0| \le \gamma$ almost surely and arbitrary Borel covariate law $P_X = \mu \circ X_0^{-1}$, if
$k_n \to \infty$ and $k_n / n \to 0$, then for $P_X$-almost every $x \in \mathbb{R}^p$,
$\int_\Omega |\widehat{m}_{n, k_n}(x) - m(x)|\,\mathrm{d}\mu \to 0$. -/
public theorem tendsto_l1_knnRegression_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    ∀ᵐ x ∂(μ.map (X 0)),
      Tendsto (fun n ↦ ∫ ω,
        |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m x| ∂μ)
        atTop (𝓝 0) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le' hY_bdd
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  let m' : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ max (-γ) (min γ (m u))
  have hm'_meas : Measurable m' := measurable_const.max (measurable_const.min hm_meas)
  have hm'_bdd_all : ∀ u, |m' u| ≤ γ := fun u ↦ by
    dsimp [m']
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hm'_eq_ae : ∀ᵐ u ∂P_X, m' u = m u := by
    filter_upwards [hm_bdd] with u hu
    rcases abs_le.mp hu with ⟨hlo, hhi⟩
    dsimp [m']
    rw [min_eq_right hhi, max_eq_right hlo]
  have hm'_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m' u ∂P_X := fun s hs ↦ by
    rw [hm_cond s hs]
    exact (integral_congr_ae (ae_restrict_of_ae hm'_eq_ae)).symm
  have hm'_loc : LocallyIntegrable m' P_X :=
    ((integrable_const γ).mono' hm'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using hm'_bdd_all u)).locallyIntegrable
  have hae_Y : ∀ᵐ ω ∂μ, ∀ i : ℕ, |Y i ω| ≤ γ := ae_abs_Y_all_le hY_meas hident hY_bdd
  filter_upwards [Measure.support_mem_ae (μ := P_X), hm'_eq_ae,
    ae_tendsto_setAverage_closedBall_norm_sub P_X hm'_loc] with x hx_supp hx_eq hx_leb
  have hvar := tendsto_l1_knnVarianceTerm hk_top hkn_zero hX_meas hY_meas hindep hident hY_bdd
    hm'_meas (Filter.Eventually.of_forall hm'_bdd_all) hm'_cond x
  have hbias : Tendsto (fun n ↦ ∫ ω,
      (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x| ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let δ : ℝ := η / 2
    have hδ : 0 < δ := half_pos hη
    let M : ℝ := 2 * γ + 1
    have hM : 0 < M := by positivity
    have htail_lim : Tendsto (fun n ↦ Real.exp (-(k n : ℝ) / 6) +
        Real.exp (-((δ / 7) / (2 * γ + 1)) * (k n : ℝ))) atTop (𝓝 0) := by
      have hl1 : Tendsto (fun n ↦ Real.exp (-(k n : ℝ) / 6)) atTop (𝓝 0) := by
        have hc1 : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) * (k n : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop (by positivity)
        have hcongr : (fun n : ℕ ↦ Real.exp (-(k n : ℝ) / 6)) =
            fun n ↦ Real.exp (-((1 / 6 : ℝ) * (k n : ℝ))) := by ext n; ring_nf
        rw [hcongr]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc1)
      have hl2 : Tendsto (fun n ↦ Real.exp (-((δ / 7) / (2 * γ + 1)) * (k n : ℝ)))
          atTop (𝓝 0) := by
        have hc2 : Tendsto (fun n : ℕ ↦ ((δ / 7) / (2 * γ + 1)) * (k n : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop (by positivity)
        have hcongr : (fun n : ℕ ↦ Real.exp (-((δ / 7) / (2 * γ + 1)) * (k n : ℝ))) =
            fun n ↦ Real.exp (-(((δ / 7) / (2 * γ + 1)) * (k n : ℝ))) := by ext n; ring_nf
        rw [hcongr]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc2)
      simpa using hl1.add hl2
    have hev_small := (htail_lim.eventually (gt_mem_nhds (show 0 < (η / 2) / M by positivity)))
    filter_upwards [eventually_pos_and_le' hk_top hkn_zero,
      bias_tail_eventually_le hk_top hkn_zero hX_meas hindep hident hγ hm'_meas
        hm'_bdd_all hx_supp hx_leb hδ, hev_small] with n ⟨hk₀, hkn⟩ htail_le hlt_M
    let B_fn : Ω → ℝ := fun ω ↦
      (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n), |m' (X i ω) - m' x|
    have hB_meas : Measurable B_fn := by
      have hlin : B_fn = fun ω ↦ ∑ i : Fin n,
          knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * |m' (X i ω) - m' x| := by
        ext ω
        have h := knnRegression_eq_linearSmoother (fun j : Fin n ↦ X j ω)
          (fun i : Fin n ↦ |m' (X i ω) - m' x|) (k n) x
        rw [knnRegression_apply, linearSmoother_apply] at h
        exact h
      rw [hlin]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (measurable_knnUniformWeight_comp (measurable_pi_iff.mpr fun j ↦ hX_meas j)
        measurable_const (k n) i).mul
        (continuous_abs.measurable.comp ((hm'_meas.comp (hX_meas i)).sub measurable_const))
    have hB_nn : ∀ ω, 0 ≤ B_fn ω := fun ω ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hB_le_M : ∀ ω, B_fn ω ≤ M := fun ω ↦ by
      have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
      calc B_fn ω
          ≤ (k n : ℝ)⁻¹ * ∑ _i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n), (2 * γ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
            have h1 := (abs_sub (m' (X i ω)) (m' x)).trans
              (add_le_add (hm'_bdd_all _) (hm'_bdd_all _))
            linarith
        _ = 2 * γ := by
            rw [Finset.sum_const, card_knnIndices_eq _ _ hkn, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hk_ne, one_mul]
        _ ≤ M := by dsimp [M]; linarith
    have hS_meas : MeasurableSet {ω | δ ≤ B_fn ω} := measurableSet_le measurable_const hB_meas
    have hB_int : Integrable B_fn μ :=
      (integrable_const M).mono' hB_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hB_nn ω)]; exact hB_le_M ω)
    have hdom_int : Integrable (fun ω ↦ δ + M * ({ω' | δ ≤ B_fn ω'}).indicator 1 ω) μ :=
      (integrable_const δ).add ((integrable_const (1 : ℝ)).indicator hS_meas |>.const_mul M)
    have hint_le : ∫ ω, B_fn ω ∂μ ≤ δ + M * μ.real {ω | δ ≤ B_fn ω} := by
      calc ∫ ω, B_fn ω ∂μ
          ≤ ∫ ω, (δ + M * ({ω' | δ ≤ B_fn ω'}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
            refine integral_mono hB_int hdom_int fun ω ↦ ?_
            by_cases hge : δ ≤ B_fn ω
            · rw [Set.indicator_of_mem hge, mul_one]; linarith [hB_le_M ω]
            · rw [Set.indicator_of_notMem hge, mul_zero, add_zero]; linarith
        _ = δ + M * μ.real {ω | δ ≤ B_fn ω} := by
            rw [integral_add (integrable_const δ)
              ((integrable_const (1 : ℝ)).indicator hS_meas |>.const_mul M),
              integral_const, probReal_univ, one_smul, integral_const_mul,
              integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hB_nn)]
    have htail_lt : M * μ.real {ω | δ ≤ B_fn ω} < η / 2 := by
      have hlt2 : μ.real {ω | δ ≤ B_fn ω} < (η / 2) / M := htail_le.trans_lt hlt_M
      calc M * μ.real {ω | δ ≤ B_fn ω}
          < M * ((η / 2) / M) := mul_lt_mul_of_pos_left hlt2 hM
        _ = η / 2 := mul_div_cancel₀ _ hM.ne'
    dsimp [δ] at hint_le
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    ?_ (by simpa using hvar.add hbias)
  filter_upwards [eventually_pos_and_le' hk_top hkn_zero] with n ⟨hk₀, hkn⟩
  rw [← hx_eq]
  have hf_meas : Measurable (fun ω ↦
      |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m' x|) := by
    refine continuous_abs.measurable.comp ((measurable_knnRegression_comp
      (measurable_pi_iff.mpr fun j ↦ hX_meas j) (measurable_pi_iff.mpr fun j ↦ hY_meas j)
      measurable_const (k n)).sub measurable_const)
  have hf_int : Integrable (fun ω ↦
      |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m' x|) μ := by
    refine (integrable_const (2 * γ)).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_Y] with ω hω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 := abs_knnRegression_le (fun j : Fin n ↦ X j ω) x hk₀ hkn (fun j ↦ hω j)
    have h2 := (abs_sub _ _).trans (add_le_add h1 (hm'_bdd_all x))
    linarith
  have hv_meas : Measurable (fun ω ↦
      |∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m' (X i ω))|) := by
    refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (measurable_knnUniformWeight_comp (measurable_pi_iff.mpr fun j ↦ hX_meas j)
      measurable_const (k n) i).mul ((hY_meas i).sub (hm'_meas.comp (hX_meas i)))
  have hv_int : Integrable (fun ω ↦
      |∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m' (X i ω))|) μ := by
    refine (integrable_const (2 * γ)).mono' hv_meas.aestronglyMeasurable ?_
    filter_upwards [hae_Y] with ω hω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m' (X i ω))|
        ≤ ∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (2 * γ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (knnUniformWeight_nonneg _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (knnUniformWeight_nonneg _ _ _ _)
          have h1 := (abs_sub (Y i ω) (m' (X i ω))).trans
            (add_le_add (hω i) (hm'_bdd_all _))
          linarith
      _ = 2 * γ := by rw [← Finset.sum_mul, sum_knnUniformWeight_eq_one _ _ hk₀ hkn, one_mul]
  have hb_meas : Measurable (fun ω ↦
      (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|) := by
    have hlin : (fun ω ↦ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|) = fun ω ↦ ∑ i : Fin n,
          knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * |m' (X i ω) - m' x| := by
      ext ω
      have h := knnRegression_eq_linearSmoother (fun j : Fin n ↦ X j ω)
        (fun i : Fin n ↦ |m' (X i ω) - m' x|) (k n) x
      rw [knnRegression_apply, linearSmoother_apply] at h
      exact h
    rw [hlin]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_knnUniformWeight_comp (measurable_pi_iff.mpr fun j ↦ hX_meas j)
      measurable_const (k n) i).mul
      (continuous_abs.measurable.comp ((hm'_meas.comp (hX_meas i)).sub measurable_const))
  have hb_int : Integrable (fun ω ↦
      (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|) μ := by
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
    refine (integrable_const (2 * γ)).mono' hb_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
    calc (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n), |m' (X i ω) - m' x|
        ≤ (k n : ℝ)⁻¹ * ∑ _i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n), (2 * γ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          have h1 := (abs_sub (m' (X i ω)) (m' x)).trans
            (add_le_add (hm'_bdd_all _) (hm'_bdd_all _))
          linarith
      _ = 2 * γ := by
          rw [Finset.sum_const, card_knnIndices_eq _ _ hkn, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hk_ne, one_mul]
  calc ∫ ω, |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m' x| ∂μ
      ≤ ∫ ω, (|∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i *
          (Y i ω - m' (X i ω))| +
          (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
            |m' (X i ω) - m' x|) ∂μ :=
        integral_mono hf_int (hv_int.add hb_int) fun ω ↦
          knnRegression_sub_le_variance_add_bias hk₀ hkn _ _ m' x
    _ = (∫ ω, |∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i *
          (Y i ω - m' (X i ω))| ∂μ) +
        ∫ ω, (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
          |m' (X i ω) - m' x| ∂μ :=
        integral_add hv_int hb_int

/-- **Integrated Universal $L^1$ Consistency of $k$-NN Regression** (Stone 1977, Devroye 1981):
under $k_n \to \infty$ and $k_n / n \to 0$,
$\int_\Omega (\int_{\mathbb{R}^p} |\widehat{m}_{n, k_n}(x) - m(x)|\,dP_X(x))\,d\mu \to 0$.
-/
public theorem tendsto_l1_knnRegression_integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    Tendsto (fun n ↦ ∫ ω,
      (∫ x, |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m x|
        ∂(μ.map (X 0))) ∂μ) atTop (𝓝 0) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le' hY_bdd
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hae_Y : ∀ᵐ ω ∂μ, ∀ i : ℕ, |Y i ω| ≤ γ := ae_abs_Y_all_le hY_meas hident hY_bdd
  have hae_lim := tendsto_l1_knnRegression_ae hk_top hkn_zero hX_meas hY_meas hindep hident
    hY_bdd hm_meas hm_bdd hm_cond
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pos_and_le' hk_top hkn_zero)
  have hjoint_meas : ∀ n : ℕ, Measurable (fun q : Ω × EuclideanSpace ℝ (Fin p) ↦
      |knnRegression (fun j : Fin n ↦ X j q.1) (fun j : Fin n ↦ Y j q.1) (k n) q.2 - m q.2|) :=
    fun n ↦ continuous_abs.measurable.comp ((measurable_knnRegression_comp
      (measurable_pi_iff.mpr fun j ↦ (hX_meas j).comp measurable_fst)
      (measurable_pi_iff.mpr fun j ↦ (hY_meas j).comp measurable_fst)
      measurable_snd (k n)).sub (hm_meas.comp measurable_snd))
  have hprod_int : ∀ n ≥ N, Integrable (fun q : Ω × EuclideanSpace ℝ (Fin p) ↦
      |knnRegression (fun j : Fin n ↦ X j q.1) (fun j : Fin n ↦ Y j q.1) (k n) q.2 - m q.2|)
      (μ.prod P_X) := fun n hn ↦ by
    rcases hN n hn with ⟨hk₀, hkn⟩
    refine (integrable_const (2 * γ)).mono' (hjoint_meas n).aestronglyMeasurable ?_
    have hae_prod : ∀ᵐ q : Ω × EuclideanSpace ℝ (Fin p) ∂(μ.prod P_X),
        (∀ i : ℕ, |Y i q.1| ≤ γ) ∧ |m q.2| ≤ γ :=
      (MeasureTheory.measurePreserving_fst (μ := μ) (ν := P_X)).quasiMeasurePreserving.ae hae_Y
        |>.and ((MeasureTheory.measurePreserving_snd (μ := μ) (ν := P_X)).quasiMeasurePreserving.ae
          hm_bdd)
    filter_upwards [hae_prod] with q ⟨hqY, hqm⟩
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 := abs_knnRegression_le (fun j : Fin n ↦ X j q.1) q.2 hk₀ hkn (fun j ↦ hqY j)
    have h2 := (abs_sub _ _).trans (add_le_add h1 hqm)
    linarith
  have hdct : Tendsto (fun r : ℕ ↦ ∫ x, (∫ ω,
      |knnRegression (fun j : Fin (r + N) ↦ X j ω) (fun j : Fin (r + N) ↦ Y j ω)
        (k (r + N)) x - m x| ∂μ) ∂P_X) atTop (𝓝 (∫ _x, (0 : ℝ) ∂P_X)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * γ)
      (fun r ↦ ((hprod_int (r + N)
        (Nat.le_add_left N r)).swap).integral_prod_left.aestronglyMeasurable)
      (integrable_const (2 * γ)) (fun r ↦ ?_) ?_
    · filter_upwards [hm_bdd] with x hxm
      rcases hN (r + N) (Nat.le_add_left N r) with ⟨hk₀, hkn⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      calc ∫ ω, |knnRegression (fun j : Fin (r + N) ↦ X j ω) (fun j : Fin (r + N) ↦ Y j ω)
              (k (r + N)) x - m x| ∂μ
          ≤ ∫ _ω, (2 * γ) ∂μ := by
            refine integral_mono_ae ?_ (integrable_const (2 * γ)) ?_
            · refine (integrable_const (2 * γ)).mono'
                (((hjoint_meas (r + N)).comp
                  (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
              filter_upwards [hae_Y] with ω hω
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              have h1 := abs_knnRegression_le (fun j ↦ X j ω) x hk₀ hkn (fun j ↦ hω j)
              have h2 := (abs_sub _ _).trans (add_le_add h1 hxm)
              linarith
            · filter_upwards [hae_Y] with ω hω
              have h1 := abs_knnRegression_le (fun j ↦ X j ω) x hk₀ hkn (fun j ↦ hω j)
              have h2 := (abs_sub _ _).trans (add_le_add h1 hxm)
              linarith
        _ = 2 * γ := by simp
    · filter_upwards [hae_lim] with x hx
      exact hx.comp (tendsto_add_atTop_nat N)
  simp only [integral_zero] at hdct
  have hshift : Tendsto (fun r : ℕ ↦ ∫ ω, (∫ x,
      |knnRegression (fun j : Fin (r + N) ↦ X j ω) (fun j : Fin (r + N) ↦ Y j ω)
        (k (r + N)) x - m x| ∂P_X) ∂μ) atTop (𝓝 0) := by
    refine hdct.congr fun r ↦ ?_
    exact (integral_integral_swap (hprod_int (r + N) (Nat.le_add_left N r))).symm
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- **Independent-Query Universal $L^1$ Consistency of $k$-NN Regression**: if for each $n$,
$X_{\mathrm{query}}(n)$ has law $\mu \circ X_0^{-1}$ and is independent of the training tuple
$((X_0, Y_0), \dots, (X_{n-1}, Y_{n-1}))$, then
$\int_\Omega |\widehat{m}_{n, k_n}(X_{\mathrm{query}}(n)) - m(X_{\mathrm{query}}(n))|\,d\mu \to 0$.
-/
public theorem tendsto_l1_knnRegression_indep_query {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    {X_query : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hXq_meas : ∀ n, Measurable (X_query n))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hq_indep : ∀ n, IndepFun (fun ω (j : Fin n) ↦ (X j ω, Y j ω)) (X_query n) μ)
    (hq_ident : ∀ n, IdentDistrib (X_query n) (X 0) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    Tendsto (fun n ↦ ∫ ω,
      |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) (X_query n ω) -
        m (X_query n ω)| ∂μ) atTop (𝓝 0) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le' hY_bdd
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hae_Y : ∀ᵐ ω ∂μ, ∀ i : ℕ, |Y i ω| ≤ γ := ae_abs_Y_all_le hY_meas hident hY_bdd
  have hint_lim := tendsto_l1_knnRegression_integrated hk_top hkn_zero hX_meas hY_meas hindep
    hident hY_bdd hm_meas hm_bdd hm_cond
  refine hint_lim.congr' ?_
  filter_upwards [eventually_pos_and_le' hk_top hkn_zero] with n ⟨hk₀, hkn⟩
  let D_n : Ω → Fin n → EuclideanSpace ℝ (Fin p) × ℝ := fun ω j ↦ (X j ω, Y j ω)
  have hD_meas : Measurable D_n := measurable_pi_iff.mpr fun j ↦ (hX_meas j).prodMk (hY_meas j)
  let Φ : (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) × EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦
    |knnRegression (fun j ↦ (z.1 j).1) (fun j ↦ (z.1 j).2) (k n) z.2 - m z.2|
  have hΦ_meas : Measurable Φ :=
    continuous_abs.measurable.comp ((measurable_knnRegression_comp
      (measurable_pi_iff.mpr fun j ↦
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
      (measurable_pi_iff.mpr fun j ↦
        measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
      measurable_snd (k n)).sub (hm_meas.comp measurable_snd))
  have hmap_prod : μ.map (fun ω ↦ (D_n ω, X_query n ω)) = (μ.map D_n).prod P_X := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hD_meas.aemeasurable
      (hXq_meas n).aemeasurable).mp (hq_indep n), (hq_ident n).map_eq]
  have hΦ_int : Integrable Φ ((μ.map D_n).prod P_X) := by
    refine (integrable_const (2 * γ)).mono' hΦ_meas.aestronglyMeasurable ?_
    have hae_D : ∀ᵐ d ∂(μ.map D_n), ∀ j : Fin n, |(d j).2| ≤ γ := by
      have hgood_meas : MeasurableSet {d : Fin n → EuclideanSpace ℝ (Fin p) × ℝ |
          ∀ j : Fin n, |(d j).2| ≤ γ} := by
        have heq : {d : Fin n → EuclideanSpace ℝ (Fin p) × ℝ | ∀ j : Fin n, |(d j).2| ≤ γ} =
            ⋂ j : Fin n, {d | |(d j).2| ≤ γ} := by ext d; simp
        rw [heq]
        refine MeasurableSet.iInter fun j ↦ ?_
        exact measurableSet_le (continuous_abs.measurable.comp
          (measurable_snd.comp (measurable_pi_apply j))) measurable_const
      refine (ae_map_iff hD_meas.aemeasurable hgood_meas).mpr ?_
      filter_upwards [hae_Y] with ω hω j
      exact hω j
    have hae_prod : ∀ᵐ z : (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) × EuclideanSpace ℝ (Fin p)
        ∂((μ.map D_n).prod P_X), (∀ j : Fin n, |(z.1 j).2| ≤ γ) ∧ |m z.2| ≤ γ :=
      (MeasureTheory.measurePreserving_fst (μ := μ.map D_n) (ν := P_X)).quasiMeasurePreserving.ae
        hae_D |>.and ((MeasureTheory.measurePreserving_snd (μ := μ.map D_n)
          (ν := P_X)).quasiMeasurePreserving.ae hm_bdd)
    filter_upwards [hae_prod] with z ⟨hzY, hzm⟩
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h1 := abs_knnRegression_le (fun j ↦ (z.1 j).1) z.2 hk₀ hkn hzY
    have h2 := (abs_sub _ _).trans (add_le_add h1 hzm)
    linarith
  calc ∫ ω, (∫ x, |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m x|
          ∂P_X) ∂μ
      = ∫ d, (∫ x, Φ (d, x) ∂P_X) ∂(μ.map D_n) := by
          have hg_meas : AEStronglyMeasurable (fun d : Fin n → EuclideanSpace ℝ (Fin p) × ℝ ↦
              ∫ x, Φ (d, x) ∂P_X) (μ.map D_n) :=
            hΦ_int.integral_prod_left.aestronglyMeasurable
          exact (integral_map hD_meas.aemeasurable hg_meas).symm
    _ = ∫ z, Φ z ∂((μ.map D_n).prod P_X) := (integral_prod Φ hΦ_int).symm
    _ = ∫ z, Φ z ∂(μ.map (fun ω ↦ (D_n ω, X_query n ω))) := by rw [← hmap_prod]
    _ = ∫ ω, Φ (D_n ω, X_query n ω) ∂μ :=
          integral_map (hD_meas.prodMk (hXq_meas n)).aemeasurable
            (by rw [hmap_prod]; exact hΦ_int.aestronglyMeasurable)

/-- **Next-Sample Universal $L^1$ Consistency of $k$-NN Regression**: evaluating on $X_n$ yields
$\int_\Omega |\widehat{m}_{n, k_n}(X_n) - m(X_n)|\,\mathrm{d}\mu \to 0$. -/
public theorem tendsto_l1_knnRegression_eval_next {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    Tendsto (fun n ↦ ∫ ω,
      |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) (X n ω) -
        m (X n ω)| ∂μ) atTop (𝓝 0) := by
  refine tendsto_l1_knnRegression_indep_query hk_top hkn_zero hX_meas hY_meas hX_meas hindep hident
    (fun n ↦ ?_) (fun n ↦ by simpa [Function.comp_def] using (hident n).comp measurable_fst)
    hY_bdd hm_meas hm_bdd hm_cond
  let P_XY : Measure (EuclideanSpace ℝ (Fin p) × ℝ) := μ.map (fun ω ↦ (X 0 ω, Y 0 ω))
  have _ : IsProbabilityMeasure P_XY :=
    (Measure.isProbabilityMeasure_map_iff ((hX_meas 0).prodMk (hY_meas 0)).aemeasurable).mpr
      inferInstance
  let D_n : Ω → Fin n → EuclideanSpace ℝ (Fin p) × ℝ := fun ω j ↦ (X j ω, Y j ω)
  have hD_meas : Measurable D_n := measurable_pi_iff.mpr fun j ↦ (hX_meas j).prodMk (hY_meas j)
  let Z_all : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin p) × ℝ := fun ω j ↦ (X j ω, Y j ω)
  have hZ_meas : Measurable Z_all := measurable_pi_iff.mpr fun j ↦ (hX_meas j).prodMk (hY_meas j)
  have hZ_law : μ.map Z_all = Measure.pi (fun _ : Fin (n + 1) ↦ P_XY) := by
    have hindep_all : iIndepFun (fun (j : Fin (n + 1)) ω ↦ (X j ω, Y j ω)) μ :=
      hindep.precomp Fin.val_injective
    rw [hindep_all.map_fun_eq_pi_map fun (j : Fin (n + 1)) ↦
      ((hX_meas j).prodMk (hY_meas j)).aemeasurable]
    exact congrArg Measure.pi (funext fun j ↦ (hident j).map_eq)
  have hD_law : μ.map D_n = Measure.pi (fun _ : Fin n ↦ P_XY) := by
    have hindep_D : iIndepFun (fun (j : Fin n) ω ↦ (X j ω, Y j ω)) μ :=
      hindep.precomp Fin.val_injective
    rw [hindep_D.map_fun_eq_pi_map fun (j : Fin n) ↦
      ((hX_meas j).prodMk (hY_meas j)).aemeasurable]
    exact congrArg Measure.pi (funext fun j ↦ (hident j).map_eq)
  refine (indepFun_iff_map_prod_eq_prod_map_map hD_meas.aemeasurable
    (hX_meas n).aemeasurable).mpr ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin p) × ℝ)
    (Fin.last n)
  have hmp_e := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ P_XY) (Fin.last n)
  let ψ : (EuclideanSpace ℝ (Fin p) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) × EuclideanSpace ℝ (Fin p) :=
    fun p ↦ (p.2, p.1.1)
  have hψ_meas : Measurable ψ := measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hcomp : (fun ω ↦ (D_n ω, X n ω)) = (ψ ∘ e) ∘ Z_all := by
    ext ω : 1
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [ψ, e, Z_all, D_n, Fin.init]
  have hXn_law : μ.map (X n) = P_XY.map Prod.fst := by
    have hn_eq : μ.map (X n) = μ.map (X 0) := by
      simpa [Function.comp_def] using ((hident n).comp measurable_fst).map_eq
    rw [hn_eq]
    exact (Measure.map_map measurable_fst ((hX_meas 0).prodMk (hY_meas 0))).symm
  rw [hcomp, ← Measure.map_map (hψ_meas.comp e.measurable) hZ_meas, hZ_law,
    ← Measure.map_map hψ_meas e.measurable, hmp_e.map_eq, hD_law, hXn_law]
  have hmp_swap := MeasureTheory.Measure.prod_swap (μ := P_XY)
    (ν := Measure.pi fun _ : Fin n ↦ P_XY)
  have hψ_eq : ψ = Prod.map id Prod.fst ∘ Prod.swap := rfl
  rw [hψ_eq, ← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_swap,
    hmp_swap, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id]

/-- **Pointwise Strong Universal Consistency of $k$-NN Regression** (Devroye 1981):
under $k_n / \log n \to \infty$ and $k_n / n \to 0$, for $P_X$-almost every $x \in \mathbb{R}^p$,
$\widehat{m}_{n, k_n}(x) \to m(x)$ almost surely. -/
public theorem tendsto_knnRegression_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    ∀ᵐ x ∂(μ.map (X 0)), ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x)
        atTop (𝓝 (m x)) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le' hY_bdd
  have hk_top : Tendsto k atTop atTop := tendsto_atTop_of_tendsto_div_log' hk_log
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  let m' : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ max (-γ) (min γ (m u))
  have hm'_meas : Measurable m' := measurable_const.max (measurable_const.min hm_meas)
  have hm'_bdd_all : ∀ u, |m' u| ≤ γ := fun u ↦ by
    dsimp [m']
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hm'_eq_ae : ∀ᵐ u ∂P_X, m' u = m u := by
    filter_upwards [hm_bdd] with u hu
    rcases abs_le.mp hu with ⟨hlo, hhi⟩
    dsimp [m']
    rw [min_eq_right hhi, max_eq_right hlo]
  have hm'_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m' u ∂P_X := fun s hs ↦ by
    rw [hm_cond s hs]
    exact (integral_congr_ae (ae_restrict_of_ae hm'_eq_ae)).symm
  have hm'_loc : LocallyIntegrable m' P_X :=
    ((integrable_const γ).mono' hm'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using hm'_bdd_all u)).locallyIntegrable
  filter_upwards [Measure.support_mem_ae (μ := P_X), hm'_eq_ae,
    ae_tendsto_setAverage_closedBall_norm_sub P_X hm'_loc] with x hx_supp hx_eq hx_leb
  have hvar_ae := ae_tendsto_knnVarianceTerm hk_log hkn_zero hX_meas hY_meas hindep hident hY_bdd
    hm'_meas (Filter.Eventually.of_forall hm'_bdd_all) hm'_cond x
  have hbias_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tail_summable' fun δ hδ ↦ ?_
    have hs1 : Summable (fun n : ℕ ↦ Real.exp (-(1 / 6 : ℝ) * (k n : ℝ))) :=
      summable_exp_neg_mul_of_tendsto_div_log' (by positivity) hk_log
    have hs2 : Summable (fun n : ℕ ↦ Real.exp (-((δ / 7) / (2 * γ + 1)) * (k n : ℝ))) :=
      summable_exp_neg_mul_of_tendsto_div_log' (by positivity) hk_log
    refine (hs1.add hs2).of_norm_bounded_eventually_nat ?_
    filter_upwards [bias_tail_eventually_le hk_top hkn_zero hX_meas hindep hident hγ
      hm'_meas hm'_bdd_all hx_supp hx_leb hδ] with n htail
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hnn : ∀ ω, 0 ≤ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x| := fun ω ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have heq_set : {ω | δ ≤ |((k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|)|} =
      {ω | δ ≤ (k n : ℝ)⁻¹ * ∑ i ∈ knnIndices (fun j : Fin n ↦ X j ω) x (k n),
        |m' (X i ω) - m' x|} := by
      ext ω; simp only [mem_ofPred_eq, abs_of_nonneg (hnn ω)]
    rw [heq_set]
    refine htail.trans_eq ?_
    have hexp : Real.exp (-(k n : ℝ) / 6) = Real.exp (-(1 / 6 : ℝ) * (k n : ℝ)) := by
      congr 1; ring
    rw [hexp]
  filter_upwards [hvar_ae, hbias_ae] with ω hvar hbias
  rw [← hx_eq, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by simpa using hvar.norm.add hbias)
  filter_upwards [eventually_pos_and_le' hk_top hkn_zero] with n ⟨hk₀, hkn⟩
  simpa only [Real.norm_eq_abs] using knnRegression_sub_le_variance_add_bias hk₀ hkn _ _ m' x

/-- **Devroye's Strong Universal Consistency of $k$-NN Regression** (Devroye 1981):
under $k_n / \log n \to \infty$ and $k_n / n \to 0$, for $\mu$-almost every $\omega \in \Omega$,
$\int_{\mathbb{R}^p} |\widehat{m}_{n, k_n}(x)(\omega) - m(x)|\,\mathrm{d}P_X(x) \to 0$. -/
public theorem tendsto_integrated_knnRegression_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : EuclideanSpace ℝ (Fin p) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ ∫ x,
        |knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m x|
          ∂(μ.map (X 0))) atTop (𝓝 0) := by
  have hk_top : Tendsto k atTop atTop := tendsto_atTop_of_tendsto_div_log' hk_log
  let P_X : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hae_Y : ∀ᵐ ω ∂μ, ∀ i : ℕ, |Y i ω| ≤ γ := ae_abs_Y_all_le hY_meas hident hY_bdd
  have hae_x := tendsto_knnRegression_ae hk_log hkn_zero hX_meas hY_meas hindep hident hY_bdd
    hm_meas hm_bdd hm_cond
  have hE_meas : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin p) |
      Tendsto (fun n ↦
        knnRegression (fun j : Fin n ↦ X j q.1) (fun j : Fin n ↦ Y j q.1) (k n) q.2 - m q.2)
        atTop (𝓝 0)} := by
    refine measurableSet_tendsto (𝓝 (0 : ℝ)) fun n ↦ ?_
    exact (measurable_knnRegression_comp
      (measurable_pi_iff.mpr fun j ↦ (hX_meas j).comp measurable_fst)
      (measurable_pi_iff.mpr fun j ↦ (hY_meas j).comp measurable_fst)
      measurable_snd (k n)).sub (hm_meas.comp measurable_snd)
  have hae_ω : ∀ᵐ ω ∂μ, ∀ᵐ x ∂P_X,
      Tendsto (fun n ↦
        knnRegression (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) (k n) x - m x)
        atTop (𝓝 0) := by
    rw [Measure.ae_ae_comm hE_meas]
    filter_upwards [hae_x] with x hx
    filter_upwards [hx] with ω hω
    exact tendsto_sub_nhds_zero_iff.mpr hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pos_and_le' hk_top hkn_zero)
  filter_upwards [hae_ω, hae_Y] with ω hω_lim hω_Y
  have hshift : Tendsto (fun r : ℕ ↦ ∫ x,
      |knnRegression (fun j : Fin (r + N) ↦ X j ω) (fun j : Fin (r + N) ↦ Y j ω)
        (k (r + N)) x - m x| ∂P_X) atTop (𝓝 (∫ _x, (0 : ℝ) ∂P_X)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * γ)
      (fun r ↦ ?_) (integrable_const (2 * γ)) (fun r ↦ ?_) ?_
    · refine (continuous_abs.measurable.comp ((measurable_knnRegression_comp
        measurable_const measurable_const measurable_id (k (r + N))).sub
        hm_meas)).aestronglyMeasurable
    · filter_upwards [hm_bdd] with x hxm
      rcases hN (r + N) (Nat.le_add_left N r) with ⟨hk₀, hkn⟩
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := abs_knnRegression_le (fun j : Fin (r + N) ↦ X j ω) x hk₀ hkn (fun j ↦ hω_Y j)
      have h2 := (abs_sub _ _).trans (add_le_add h1 hxm)
      linarith
    · filter_upwards [hω_lim] with x hx
      simpa only [Function.comp_def, Real.norm_eq_abs, norm_zero] using
        hx.norm.comp (tendsto_add_atTop_nat N)
  simp only [integral_zero] at hshift
  exact (tendsto_add_atTop_iff_nat N).mp hshift

end UniversalConsistency

end ProbabilityTheory
