module

public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.CadlagStopping
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.DiscreteRosenthal

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Continuous-Time Càdlàg Martingale Rosenthal Inequality with Pre-Stopping and Box Exhaustion

This module develops the continuous-time dyadic $p = 2^r$ Burkholder–Rosenthal inequality for
smooth deterministic space-time kernels integrated against càdlàg lattice martingales on
$[a, b] \times \mathbb{Z}$, combining fixed-mesh discrete dyadic Rosenthal bounds, martingale
covariation bracket dominance, dominated càdlàg mesh passage ($n \to \infty$), pre-stopping via
`ProbabilityTheory.DiscreteHeat.latticeExitTime` ($K \to \infty$), and lattice-box exhaustion
($L \to \infty$).

## Main declarations

* `ProbabilityTheory.DiscreteHeat.integral_partialSups_dyadicKernelSum_dyadic_pow_le`: fixed-mesh
  dyadic $p = 2^r$ Burkholder–Rosenthal inequality for `dyadicKernelSum` under a predictable
  dominating variance density $V$.
* `ProbabilityTheory.DiscreteHeat.condExp_sq_dyadic_increment_le_of_bracket`: derives conditional
  square-increment dominance from a martingale covariation bracket and a pointwise kernel bound.
* `ProbabilityTheory.DiscreteHeat.lintegral_pathwiseKernelIntegral_of_dominated_cadlag_rosenthal`:
  continuous-time dyadic Rosenthal inequality (`lintegral` form) under a dominated càdlàg
  increment majorant via Fatou's lemma and dominated convergence on the vanishing jump overshoot.
* `ProbabilityTheory.DiscreteHeat.lintegral_pathwiseKernelIntegral_of_stopped_seq_rosenthal`,
  `ProbabilityTheory.DiscreteHeat.integral_pathwiseKernelIntegral_of_stopped_seq_rosenthal`:
  pre-stopping limit ($K \to \infty$) in `lintegral` and Bochner `integral` forms (including
  $L^{2 \cdot 2^r}$ integrability).
* `ProbabilityTheory.DiscreteHeat.integral_pathwiseKernelIntegral_cadlag_martingale_rosenthal`:
  end-to-end unstopped continuous-time càdlàg martingale Rosenthal inequality via `latticeExitTime`
  pre-stopping.
* `ProbabilityTheory.DiscreteHeat.integral_limit_latticeBox_rosenthal`: lattice-box exhaustion
  ($L \to \infty$) transferring the Rosenthal bound along convergence in measure.
* `ProbabilityTheory.DiscreteHeat.exists_nontrivial_cadlag_martingale_rosenthal_witness`: concrete
  probabilistic non-vacuity witness on the fair-coin `Bool` space.
-/

public section

open Filter Set MeasureTheory TopologicalSpace Bornology
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.DiscreteHeat

/-! ### Part 1: Fixed-mesh dyadic Rosenthal inequality and bracket dominance -/

section ContinuousTimeRosenthal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma aemeasurable_ofReal_abs_pow {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (k : ℕ) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (|f ω| ^ k)) μ :=
  (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
    ((continuous_abs.comp_aestronglyMeasurable hf).pow k)).aemeasurable

private lemma memLp_nat_of_integrable_pow_nonneg {f : Ω → ℝ} {p : ℕ} (hp : p ≠ 0)
    (hm : AEStronglyMeasurable f μ) (hnn : 0 ≤ᵐ[μ] f) (hint : Integrable (fun ω ↦ f ω ^ p) μ) :
    MemLp f p μ := by
  refine (integrable_norm_rpow_iff hm (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top _)).mp ?_
  rw [ENNReal.toReal_natCast]
  refine hint.congr (hnn.mono fun ω hω ↦ ?_)
  change f ω ^ p = ‖f ω‖ ^ (p : ℝ)
  rw [Real.norm_of_nonneg hω, Real.rpow_natCast]

private lemma intervalIntegral_sub_left_of_ab {a b s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ u in a..t, f u) - ∫ u in a..s, f u = ∫ u in s..t, f u := by
  have hab : a ≤ b := hs.1.trans hs.2
  have h_as : IntervalIntegrable f volume a s :=
    hf.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2)
  have h_st : IntervalIntegrable f volume s t :=
    hf.mono_set (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
  exact intervalIntegral.integral_interval_sub_left (h_as.trans h_st) h_as

private lemma intervalIntegrable_ite_le {a b σ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u ↦ if u ≤ σ then f u else 0) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf ⊢
  exact (hf.indicator (measurableSet_Iic (a := σ))).congr
    (.of_forall fun u ↦ by by_cases h : u ≤ σ <;> simp [h])

private lemma intervalIntegral_ite_le_eq_min {a b σ t : ℝ} (hab : a ≤ b)
    (hσ : σ ∈ Icc a b) (ht : t ∈ Icc a b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ u in a..t, (if u ≤ σ then f u else 0) = ∫ u in a..min t σ, f u := by
  rcases le_or_gt t σ with hts | hst
  · rw [min_eq_left hts]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    exact .of_forall fun u hu ↦ ite_eq_left (hu.2.trans hts)
  · rw [min_eq_right hst.le]
    have h1 := intervalIntegrable_ite_le hσ.1 (σ := σ) (hf.mono_set (by
      rw [uIcc_of_le hσ.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hσ.2))
    have h2 := intervalIntegrable_ite_le hst.le (σ := σ) (hf.mono_set (by
      rw [uIcc_of_le hst.le, uIcc_of_le hab]; exact Icc_subset_Icc hσ.1 ht.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ u in a..σ, (if u ≤ σ then f u else 0) = ∫ u in a..σ, f u :=
      intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le hσ.1]; exact .of_forall fun u hu ↦ ite_eq_left hu.2)
    have hi2 : ∫ u in σ..t, (if u ≤ σ then f u else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hst.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ite_eq_right hu.1.not_ge
    rw [hi1, hi2, add_zero]

private lemma pathwiseKernelIntegral_congr_Icc {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ)
    (K K' : ℝ → ℤ → ℝ) {M₁ M₂ : ℝ → ℤ → ℝ}
    (h : ∀ t ∈ Icc a b, ∀ y ∈ S, M₁ t y = M₂ t y) :
    pathwiseKernelIntegral a b S K K' M₁ = pathwiseKernelIntegral a b S K K' M₂ := by
  simp only [pathwiseKernelIntegral_def]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [h b ⟨hab, le_rfl⟩ y hy, h a ⟨le_rfl, hab⟩ y hy]
  congr 1
  exact intervalIntegral.integral_congr_ae (by
    rw [uIoc_of_le hab]
    exact .of_forall fun u hu ↦ by rw [h u (Ioc_subset_Icc_self hu) y hy])

private lemma condExp_dyadicDiff_eq_zero [IsFiniteMeasure μ]
    {a b : ℝ} {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) {t : ℕ → ℝ} (ht_mem : ∀ k, t k ∈ Icc a b)
    (ht_mono : Monotone t) {dmk : ℕ → Ω → ℝ} {r N : ℕ}
    (hd_ae : ∀ j < N, dmk j =ᵐ[μ] fun ω ↦ ∑ y ∈ S, K (t j) y * (M (t (j + 1)) y ω - M (t j) y ω))
    (hM_asm : ∀ u ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ u] (M u y) μ)
    (hM_lp : ∀ u ∈ Icc a b, ∀ y ∈ S, MemLp (M u y) (2 * 2 ^ r) μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, s ≤ u → ∀ y ∈ S, μ[M u y | ℱ s] =ᵐ[μ] M s y)
    {j : ℕ} (hj : j < N) :
    μ[dmk j | ℱ (t j)] =ᵐ[μ] 0 := by
  have hm_ge1 : (1 : ℝ≥0∞) ≤ 2 * 2 ^ r := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (Nat.two_pow_pos r))
  have hce_y : ∀ y ∈ S,
      μ[fun ω ↦ K (t j) y * (M (t (j + 1)) y ω - M (t j) y ω) | ℱ (t j)] =ᵐ[μ] 0 :=
    fun y hy ↦ by
      have hsub : μ[fun ω ↦ M (t (j + 1)) y ω - M (t j) y ω | ℱ (t j)] =ᵐ[μ] 0 := by
        filter_upwards [condExp_sub ((hM_lp (t (j + 1)) (ht_mem _) y hy).integrable hm_ge1)
            ((hM_lp (t j) (ht_mem _) y hy).integrable hm_ge1) (ℱ (t j)),
          hM_mg (t j) (ht_mem j) (t (j + 1)) (ht_mem _) (ht_mono (Nat.le_succ j)) y hy,
          condExp_of_aestronglyMeasurable' (m := ℱ (t j)) (ℱ.le (t j))
            (hM_asm (t j) (ht_mem j) y hy)
            ((hM_lp (t j) (ht_mem j) y hy).integrable hm_ge1)] with ω ha hb hc
        change μ[M (t (j + 1)) y - M (t j) y | ℱ (t j)] ω = 0
        rw [ha]; simp only [Pi.sub_apply] at *; rw [hb, hc, sub_self]
      refine (condExp_smul (K (t j) y) _ (ℱ (t j))).trans (hsub.mono fun ω hω ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
  refine (condExp_congr_ae (hd_ae j hj)).trans ?_
  rw [show (fun ω ↦ ∑ y ∈ S, K (t j) y * (M (t (j + 1)) y ω - M (t j) y ω)) =
      ∑ y ∈ S, fun ω ↦ K (t j) y * (M (t (j + 1)) y ω - M (t j) y ω) by ext; simp]
  refine (condExp_finsetSum (fun y hy ↦ (MemLp.const_mul ((hM_lp (t (j + 1)) (ht_mem _) y hy).sub
    (hM_lp (t j) (ht_mem _) y hy)) _).integrable hm_ge1) (ℱ (t j))).trans ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr hce_y] with ω hω
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun y hy ↦ hω y hy

private lemma integral_sum_condExp_sq_le_condExp_av
    {ℱd : Filtration ℕ mΩ} {dmk a_v : ℕ → Ω → ℝ} {r N : ℕ}
    (hdmk_lp : ∀ j < N, MemLp (dmk j) (2 * 2 ^ r) μ)
    (ha_meas : ∀ j < N, AEStronglyMeasurable (a_v j) μ)
    (ha_nn : ∀ j < N, 0 ≤ᵐ[μ] a_v j)
    (ha_sum_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range N, a_v j ω) ^ (2 ^ r)) μ)
    (hce_term : ∀ j ∈ Finset.range N,
      μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j] ≤ᵐ[μ] μ[a_v j | ℱd j]) :
    ∫ ω, (∑ j ∈ Finset.range N, (μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j]) ω) ^ (2 ^ r) ∂μ ≤
      ∫ ω, (∑ j ∈ Finset.range N, (μ[a_v j | ℱd j]) ω) ^ (2 ^ r) ∂μ := by
  have h2r_ne : (2 ^ r : ℕ) ≠ 0 := (Nat.two_pow_pos r).ne'
  have h2r_ge1 : (1 : ℝ≥0∞) ≤ (2 ^ r : ℕ) := by
    exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
  have hce_nn_d : ∀ j < N, 0 ≤ᵐ[μ] μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j] := fun j _ ↦
    condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  have hce_d_int : Integrable (fun ω ↦
      (∑ j ∈ Finset.range N, (μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j]) ω) ^ (2 ^ r)) μ := by
    have hlp_sum : MemLp (fun ω ↦ ∑ j ∈ Finset.range N,
        (μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j]) ω) (2 ^ r : ℕ) μ :=
      memLp_finsetSum _ fun j hj ↦ by
        have hraw : MemLp (dmk j) ((2 : ℕ) * (2 ^ r : ℕ) : ℕ) μ := by
          simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
            hdmk_lp j (Finset.mem_range.mp hj)
        have hlp2 : MemLp (fun ω' ↦ dmk j ω' ^ 2) (2 ^ r : ℕ) μ :=
          memLp_nat_of_integrable_pow_nonneg h2r_ne (hraw.aestronglyMeasurable.pow 2)
            (.of_forall fun _ ↦ sq_nonneg _) ((hraw.integrable_norm_pow
              (Nat.mul_ne_zero (by norm_num) h2r_ne)).congr (.of_forall fun ω ↦ by
                dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs]))
        exact hlp2.condExp h2r_ge1
    refine (hlp_sum.integrable_norm_pow h2r_ne).congr ?_
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
      fun j hj ↦ hce_nn_d j (Finset.mem_range.mp hj)] with ω hω
    exact congrArg (· ^ (2 ^ r)) (Real.norm_of_nonneg (Finset.sum_nonneg hω))
  have hce_av_int : Integrable (fun ω ↦
      (∑ j ∈ Finset.range N, (μ[a_v j | ℱd j]) ω) ^ (2 ^ r)) μ := by
    have hall_nn := (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
      fun j hj ↦ ha_nn j (Finset.mem_range.mp hj)
    have hsum_lp : MemLp (fun ω ↦ ∑ j ∈ Finset.range N, a_v j ω) (2 ^ r : ℕ) μ :=
      memLp_nat_of_integrable_pow_nonneg h2r_ne
        (by rw [show (fun ω ↦ ∑ j ∈ Finset.range N, a_v j ω) = ∑ j ∈ Finset.range N, a_v j
              by ext; simp]
            exact Finset.aestronglyMeasurable_sum _ fun j hj ↦
              ha_meas j (Finset.mem_range.mp hj))
        (hall_nn.mono fun ω hω ↦ Finset.sum_nonneg hω) ha_sum_int
    have hlp_sum : MemLp (fun ω ↦ ∑ j ∈ Finset.range N, (μ[a_v j | ℱd j]) ω) (2 ^ r : ℕ) μ :=
      memLp_finsetSum _ fun j hj ↦ (hsum_lp.mono' (ha_meas j (Finset.mem_range.mp hj))
        (hall_nn.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (hω j hj)]; exact Finset.single_le_sum hω hj)).condExp h2r_ge1
    refine (hlp_sum.integrable_norm_pow h2r_ne).congr ?_
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
      fun j hj ↦ condExp_nonneg (ha_nn j (Finset.mem_range.mp hj))] with ω hω
    exact congrArg (· ^ (2 ^ r)) (Real.norm_of_nonneg (Finset.sum_nonneg hω))
  refine integral_mono_ae hce_d_int hce_av_int ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
      fun j hj ↦ hce_nn_d j (Finset.mem_range.mp hj),
    (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hce_term] with ω hnn hle
  exact pow_le_pow_left₀ (Finset.sum_nonneg hnn) (Finset.sum_le_sum hle) _

/-- **Fixed-mesh dyadic Rosenthal inequality** for a finite-box martingale $M$ on $[a, b]$ with
deterministic spatial-temporal kernel $K$ and predictable dominating density $V$ controlling the
conditional variance of every spatial increment. Accepts `AEStronglyMeasurable[ℱ t] (M t y) μ`
directly via `.mk` grid representatives. -/
theorem integral_partialSups_dyadicKernelSum_dyadic_pow_le [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) (V : ℝ → Ω → ℝ) (r n : ℕ)
    (hM_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hM_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (M t y) (2 * 2 ^ r) μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_step_meas : ∀ j < 2 ^ n, AEStronglyMeasurable
      (fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1), V u ω) μ)
    (hV_sum_int : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hV_dom : ∀ j < 2 ^ n,
      μ[fun ω ↦ (∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω -
          M (dyadicGridPoint a b n j) y ω)) ^ 2 | ℱ (dyadicGridPoint a b n j)] ≤ᵐ[μ]
      μ[fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
        V u ω | ℱ (dyadicGridPoint a b n j)]) :
    ∫ ω, partialSups (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
        (2 ^ n) ω ^ (2 * 2 ^ r) ∂μ ≤
      discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
        ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r *
        ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
          ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
            (M (dyadicGridPoint a b n (j + 1)) y ω -
              M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ (2 * 2 ^ r) ∂μ := by
  let t : ℕ → ℝ := fun k ↦ dyadicGridPoint a b n (min k (2 ^ n))
  have ht_mem : ∀ k, t k ∈ Icc a b := fun k ↦ dyadicGridPoint_mem_Icc hab (min_le_right k (2 ^ n))
  have ht_mono : Monotone t :=
    fun _ _ h ↦ monotone_dyadicGridPoint hab n (min_le_min_right (2 ^ n) h)
  let ℱd : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (t k), fun _ _ h ↦ ℱ.mono (ht_mono h), fun k ↦ ℱ.le (t k)⟩
  let Mmk : ℕ → ℤ → Ω → ℝ := fun k y ↦
    if hy : y ∈ S then (hM_asm (t k) (ht_mem k) y hy).mk (M (t k) y) else 0
  have hMmk_sm : ∀ k, ∀ y ∈ S, StronglyMeasurable[ℱd k] (Mmk k y) := fun k y hy ↦ by
    dsimp only [Mmk]; rw [dite_eq_left hy]
    exact (hM_asm (t k) (ht_mem k) y hy).stronglyMeasurable_mk
  have hMmk_ae : ∀ k, ∀ y ∈ S, M (t k) y =ᵐ[μ] Mmk k y := fun k y hy ↦ by
    dsimp only [Mmk]; rw [dite_eq_left hy]; exact (hM_asm (t k) (ht_mem k) y hy).ae_eq_mk
  let d : ℕ → Ω → ℝ := fun j ω ↦ ∑ y ∈ S, K (t j) y * (M (t (j + 1)) y ω - M (t j) y ω)
  let dmk : ℕ → Ω → ℝ := fun j ω ↦ ∑ y ∈ S, K (t j) y * (Mmk (j + 1) y ω - Mmk j y ω)
  have hd_ae : ∀ j < 2 ^ n, dmk j =ᵐ[μ] d j := fun j _ ↦ by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr fun y hy ↦
      (hMmk_ae (j + 1) y hy).symm.sub (hMmk_ae j y hy).symm] with ω hω
    exact Finset.sum_congr rfl fun y hy ↦ by
      have h := hω y hy; simp only [Pi.sub_apply] at h; simp only [h]
  have hdmk_sm : ∀ j < 2 ^ n, StronglyMeasurable[ℱd (j + 1)] (dmk j) := fun j _ ↦ by
    rw [show dmk j = ∑ y ∈ S, (fun ω ↦ K (t j) y * (Mmk (j + 1) y ω - Mmk j y ω)) by
      ext; simp [dmk]]
    exact Finset.stronglyMeasurable_sum S fun y hy ↦ stronglyMeasurable_const.mul
      ((hMmk_sm (j + 1) y hy).sub ((hMmk_sm j y hy).mono (ℱd.mono (Nat.le_succ j))))
  have hdmk_lp : ∀ j < 2 ^ n, MemLp (dmk j) (2 * 2 ^ r) μ := fun j hj ↦
    (memLp_finsetSum S fun y hy ↦ MemLp.const_mul
      ((hM_lp (t (j + 1)) (ht_mem _) y hy).sub
        (hM_lp (t j) (ht_mem _) y hy)) _).ae_eq (hd_ae j hj).symm
  have hdmk_ce : ∀ j < 2 ^ n, μ[dmk j | ℱd j] =ᵐ[μ] 0 := fun j hj ↦
    condExp_dyadicDiff_eq_zero S K ht_mem ht_mono hd_ae hM_asm hM_lp hM_mg hj
  have hros := integral_partialSups_sum_martingaleDiff_dyadic_pow_le_rosenthal (ℱ := ℱd)
    r (2 ^ n) hdmk_sm hdmk_lp hdmk_ce
  have h_all_d := (ae_ball_iff (Finset.countable_toSet (Finset.range (2 ^ n)))).mpr
    fun j hj ↦ hd_ae j (Finset.mem_range.mp hj)
  have hL_ae : (fun ω ↦ partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, dmk j ω'|) (2 ^ n) ω ^
      (2 * 2 ^ r)) =ᵐ[μ] fun ω ↦ partialSups
      (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω ^ (2 * 2 ^ r) :=
    h_all_d.mono fun ω hω ↦ congrArg (· ^ (2 * 2 ^ r)) (by
      simp only [partialSups_abs_eq_sup'_Iic]
      refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ congrArg abs ?_
      rw [dyadicKernelSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 ^ n := (Finset.mem_range.mp hj).trans_le (Finset.mem_Iic.mp hk)
      rw [hω j (Finset.mem_range.mpr hj_lt)]; simp [d, t, hj_lt.le, Nat.succ_le_of_lt hj_lt])
  have hM_ae : (fun ω ↦ (((Finset.range (2 ^ n)).sup fun j ↦ ‖dmk j ω‖₊ : ℝ≥0) : ℝ) ^
      (2 * 2 ^ r)) =ᵐ[μ] fun ω ↦ (((Finset.range (2 ^ n)).sup fun j ↦
      ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y * (M (dyadicGridPoint a b n (j + 1)) y ω -
        M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ (2 * 2 ^ r) :=
    h_all_d.mono fun ω hω ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ) ^ (2 * 2 ^ r))
      (Finset.sup_congr rfl fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        rw [hω j hj]; simp [d, t, hj_lt.le, Nat.succ_le_of_lt hj_lt])
  let a_v : ℕ → Ω → ℝ := fun j ω ↦
    ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1), V u ω
  have ha_nn : ∀ j < 2 ^ n, 0 ≤ᵐ[μ] a_v j := fun j hj ↦
    hV_nn_path.mono fun ω hω ↦ intervalIntegral.integral_nonneg
      (monotone_dyadicGridPoint hab n (Nat.le_succ j)) fun u hu ↦ hω u (Icc_subset_Icc
        (dyadicGridPoint_mem_Icc hab hj.le).1
        (dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)).2 hu)
  have hsum_av_ae : (fun ω ↦ ∑ j ∈ Finset.range (2 ^ n), a_v j ω) =ᵐ[μ]
      fun ω ↦ ∫ u in a..b, V u ω :=
    hV_int_path.mono fun ω hω ↦ by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals fun j (hj : j < 2 ^ n) ↦
        hω.mono_set (by
          rw [uIcc_of_le (monotone_dyadicGridPoint hab n (Nat.le_succ j)), uIcc_of_le hab]
          exact Icc_subset_Icc (dyadicGridPoint_mem_Icc hab hj.le).1
            (dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)).2)
      rwa [dyadicGridPoint_zero, dyadicGridPoint_two_pow] at hsum
  have ha_sum_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range (2 ^ n), a_v j ω) ^ (2 ^ r)) μ :=
    hV_sum_int.congr (hsum_av_ae.symm.mono fun ω hω ↦ congrArg (· ^ (2 ^ r)) hω)
  have hce_d_le_av : ∫ ω, (∑ j ∈ Finset.range (2 ^ n),
      (μ[fun ω' ↦ dmk j ω' ^ 2 | ℱd j]) ω) ^ (2 ^ r) ∂μ ≤
      ∫ ω, (∑ j ∈ Finset.range (2 ^ n), (μ[a_v j | ℱd j]) ω) ^ (2 ^ r) ∂μ :=
    integral_sum_condExp_sq_le_condExp_av hdmk_lp hV_step_meas ha_nn ha_sum_int fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have ht_j : t j = dyadicGridPoint a b n j := by simp [t, hj'.le]
      have ht_j1 : t (j + 1) = dyadicGridPoint a b n (j + 1) := by
        simp [t, Nat.succ_le_of_lt hj']
      refine (condExp_congr_ae ((hd_ae j hj').mono fun ω hω ↦ congrArg (· ^ 2) hω)).trans_le ?_
      rw [show (fun ω ↦ d j ω ^ 2) = fun ω ↦ (∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)) ^ 2 by
        ext; simp [d, ht_j, ht_j1]]
      simpa only [ℱd, ht_j] using hV_dom j hj'
  have htel : ∫ ω, (∑ j ∈ Finset.range (2 ^ n), (μ[a_v j | ℱd j]) ω) ^ (2 ^ r) ∂μ ≤
      ((2 ^ r : ℝ) ^ (2 ^ r)) * ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ := by
    have hpow_ae := hsum_av_ae.mono fun ω hω ↦ congrArg (· ^ (2 ^ r)) hω
    have hbase := integral_sum_condExp_pow_le_of_integrable_sum (ℱ := ℱd)
      (Nat.one_le_pow r 2 (by norm_num)) hV_step_meas ha_nn ha_sum_int
    rw [show (∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ) =
        ∫ ω, (∑ j ∈ Finset.range (2 ^ n), a_v j ω) ^ (2 ^ r) ∂μ from
      (integral_congr_ae hpow_ae).symm]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbase
  rw [← integral_congr_ae hL_ae, ← integral_congr_ae hM_ae]
  simpa only [mul_assoc] using hros.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hce_d_le_av.trans htel) (discreteRosenthalConst_pos r).le) le_rfl)

private lemma condExp_mul_sub_eq_of_bracket [IsFiniteMeasure μ]
    {a b s t : ℝ} (hst : s ≤ t) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {ℱ : Filtration ℝ mΩ} {Mx My : ℝ → Ω → ℝ} {γxy : ℝ → Ω → ℝ}
    (hx_asm : AEStronglyMeasurable[ℱ s] (Mx s) μ) (hy_asm : AEStronglyMeasurable[ℱ s] (My s) μ)
    (hx_lp2 : ∀ u ∈ Icc a b, MemLp (Mx u) 2 μ) (hy_lp2 : ∀ u ∈ Icc a b, MemLp (My u) 2 μ)
    (hx_mg : μ[Mx t | ℱ s] =ᵐ[μ] Mx s) (hy_mg : μ[My t | ℱ s] =ᵐ[μ] My s)
    (hγ_int_t : Integrable (fun ω ↦ ∫ u in a..t, γxy u ω) μ)
    (hγ_int_s : Integrable (fun ω ↦ ∫ u in a..s, γxy u ω) μ)
    (hγ_int_ω : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ γxy u ω) volume a b)
    (hbr_mg : μ[fun ω ↦ Mx t ω * My t ω - ∫ u in a..t, γxy u ω | ℱ s] =ᵐ[μ]
      fun ω ↦ Mx s ω * My s ω - ∫ u in a..s, γxy u ω) :
    μ[fun ω ↦ (Mx t ω - Mx s ω) * (My t ω - My s ω) | ℱ s] =ᵐ[μ]
      μ[fun ω ↦ ∫ u in s..t, γxy u ω | ℱ s] := by
  have hxy := (hx_lp2 t ht).integrable_mul (hy_lp2 t ht)
  have hsx := (hx_lp2 s hs).integrable_mul (hy_lp2 t ht)
  have htx := (hx_lp2 t ht).integrable_mul (hy_lp2 s hs)
  have hss := (hx_lp2 s hs).integrable_mul (hy_lp2 s hs)
  have hpull1 : μ[Mx s * My t | ℱ s] =ᵐ[μ] Mx s * My s := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hx_asm hsx
      ((hy_lp2 t ht).integrable one_le_two), hy_mg] with ω h1 h2
    rw [h1]; exact congrArg (Mx s ω * ·) h2
  have hpull2 : μ[Mx t * My s | ℱ s] =ᵐ[μ] Mx s * My s := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right hy_asm htx
      ((hx_lp2 t ht).integrable one_le_two), hx_mg] with ω h1 h2
    rw [h1]; exact congrArg (· * My s ω) h2
  have hγs_asm : AEStronglyMeasurable[ℱ s] (fun ω ↦ ∫ u in a..s, γxy u ω) μ :=
    ((hx_asm.mul hy_asm).sub stronglyMeasurable_condExp.aestronglyMeasurable).congr
      (hbr_mg.mono fun ω hω ↦ by simp only [Pi.sub_apply, Pi.mul_apply] at hω ⊢; rw [hω]; ring)
  have hγs_ce := condExp_of_aestronglyMeasurable' (ℱ.le s) hγs_asm hγ_int_s
  have hmt_ce : μ[Mx t * My t | ℱ s] =ᵐ[μ]
      fun ω ↦ Mx s ω * My s ω + μ[fun ω' ↦ ∫ u in s..t, γxy u ω' | ℱ s] ω := by
    rw [show Mx t * My t =
        (Mx t * My t - fun ω ↦ ∫ u in a..t, γxy u ω) + fun ω ↦ ∫ u in a..t, γxy u ω by
      ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring]
    filter_upwards [condExp_add (hxy.sub hγ_int_t) hγ_int_t (ℱ s), hbr_mg,
      condExp_sub hγ_int_t hγ_int_s (ℱ s), hγs_ce,
      condExp_congr_ae (m := ℱ s) (hγ_int_ω.mono fun ω hω ↦
        intervalIntegral_sub_left_of_ab hst hs ht hω)] with ω ha hb hc hce_s hd
    rw [ha]; simp only [Pi.add_apply, Pi.sub_apply] at hb hc hce_s hd ⊢
    change μ[fun ω ↦ Mx t ω * My t ω - ∫ u in a..t, γxy u ω | ℱ s] ω +
      μ[fun ω ↦ ∫ u in a..t, γxy u ω | ℱ s] ω = _
    have hce_sub : μ[fun ω ↦ (∫ u in a..t, γxy u ω) - ∫ u in a..s, γxy u ω | ℱ s] ω =
        μ[fun ω ↦ ∫ u in a..t, γxy u ω | ℱ s] ω -
          μ[fun ω ↦ ∫ u in a..s, γxy u ω | ℱ s] ω := hc
    rw [hb, ← hd, hce_sub, hce_s]; ring
  rw [show (fun ω ↦ (Mx t ω - Mx s ω) * (My t ω - My s ω)) =
      (Mx t * My t - Mx s * My t) - (Mx t * My s - Mx s * My s) by
    ext; simp only [Pi.sub_apply, Pi.mul_apply]; ring]
  filter_upwards [condExp_sub (hxy.sub hsx) (htx.sub hss) (ℱ s), condExp_sub hxy hsx (ℱ s),
    condExp_sub htx hss (ℱ s), hmt_ce, hpull1, hpull2,
    condExp_of_aestronglyMeasurable' (ℱ.le s) (hx_asm.mul hy_asm) hss] with
    ω hall hl hr hmt hp1 hp2 hss'
  simp only [Pi.sub_apply, Pi.mul_apply] at hall hl hr hmt hp1 hp2 hss' ⊢
  rw [hall, hl, hr, hmt, hp1, hp2, hss']; ring

/-- **Conditional bracket dominance helper**: derives the conditional square increment bound
required by `integral_partialSups_dyadicKernelSum_dyadic_pow_le` from a martingale covariation
bracket $M_t(x) M_t(y) - \int_a^t \gamma(u, x, y)\,du$ on $[a, b]$ and a deterministic kernel
dominance $\sum_{x, y \in S} K(s, x) K(s, y) \gamma(u, x, y) \le V(u)$ on $[s, t]$. -/
theorem condExp_sq_dyadic_increment_le_of_bracket [IsFiniteMeasure μ]
    {a b : ℝ} {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    {γ : ℝ → ℤ → ℤ → Ω → ℝ} {V : ℝ → Ω → ℝ} (S : Finset ℤ) (K : ℝ → ℤ → ℝ)
    {s t : ℝ} (hst : s ≤ t) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM_asm : ∀ y ∈ S, AEStronglyMeasurable[ℱ s] (M s y) μ)
    (hM_lp2 : ∀ u ∈ Icc a b, ∀ y ∈ S, MemLp (M u y) 2 μ)
    (hM_mg : ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hγ_int_t : ∀ x ∈ S, ∀ y ∈ S, Integrable (fun ω ↦ ∫ u in a..t, γ u x y ω) μ)
    (hγ_int_s : ∀ x ∈ S, ∀ y ∈ S, Integrable (fun ω ↦ ∫ u in a..s, γ u x y ω) μ)
    (hV_int_ω : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume s t)
    (hV_int : Integrable (fun ω ↦ ∫ u in s..t, V u ω) μ)
    (hγ_int_ω : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hbr_mg : ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M t x ω * M t y ω - ∫ u in a..t, γ u x y ω | ℱ s] =ᵐ[μ]
        fun ω ↦ M s x ω * M s y ω - ∫ u in a..s, γ u x y ω)
    (hdom_pt : ∀ᵐ ω ∂μ, ∀ u ∈ Icc s t,
      ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω ≤ V u ω) :
    μ[fun ω ↦ (∑ y ∈ S, K s y * (M t y ω - M s y ω)) ^ 2 | ℱ s] ≤ᵐ[μ]
      μ[fun ω ↦ ∫ u in s..t, V u ω | ℱ s] := by
  have hγ_st_int : ∀ x ∈ S, ∀ y ∈ S, Integrable (fun ω ↦ ∫ u in s..t, γ u x y ω) μ :=
    fun x hx y hy ↦ ((hγ_int_t x hx y hy).sub (hγ_int_s x hx y hy)).congr
      (hγ_int_ω.mono fun ω hω ↦ intervalIntegral_sub_left_of_ab hst hs ht (hω x hx y hy))
  have hsub_sq : ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ (M t x ω - M s x ω) * (M t y ω - M s y ω) | ℱ s] =ᵐ[μ]
        μ[fun ω ↦ ∫ u in s..t, γ u x y ω | ℱ s] := fun x hx y hy ↦
    condExp_mul_sub_eq_of_bracket hst hs ht (hM_asm x hx) (hM_asm y hy)
      (fun u hu ↦ hM_lp2 u hu x hx) (fun u hu ↦ hM_lp2 u hu y hy) (hM_mg x hx) (hM_mg y hy)
      (hγ_int_t x hx y hy) (hγ_int_s x hx y hy) (hγ_int_ω.mono fun ω hω ↦ hω x hx y hy)
      (hbr_mg x hx y hy)
  have hterm_int : ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ (K s x * K s y) • ((M t x ω - M s x ω) * (M t y ω - M s y ω))) μ :=
    fun x hx y hy ↦ (((hM_lp2 t ht x hx).sub (hM_lp2 s hs x hx)).integrable_mul
      ((hM_lp2 t ht y hy).sub (hM_lp2 s hs y hy))).smul (K s x * K s y)
  have hdom_int : (fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω) ≤ᵐ[μ]
      fun ω ↦ ∫ u in s..t, V u ω := by
    filter_upwards [hγ_int_ω, hV_int_ω, hdom_pt] with ω hγω hVω hptω
    have hi : ∀ x ∈ S, ∀ y ∈ S,
        IntervalIntegrable (fun u ↦ K s x * K s y * γ u x y ω) volume s t := fun x hx y hy ↦
      ((hγω x hx y hy).mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le (hs.1.trans (hst.trans ht.2))]
        exact Icc_subset_Icc hs.1 ht.2)).const_mul _
    have hi_sum : IntervalIntegrable
        (fun u ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω) volume s t := by
      rw [show (fun u ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω) =
          ∑ x ∈ S, ∑ y ∈ S, fun u ↦ K s x * K s y * γ u x y ω by ext; simp]
      exact IntervalIntegrable.sum S fun x hx ↦ IntervalIntegrable.sum S fun y hy ↦ hi x hx y hy
    have hsum_int : ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω =
        ∫ u in s..t, ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω := by
      symm
      rw [intervalIntegral.integral_finsetSum
        (f := fun x u ↦ ∑ y ∈ S, K s x * K s y * γ u x y ω)
        fun x hx ↦ by
          rw [show (fun u ↦ ∑ y ∈ S, K s x * K s y * γ u x y ω) =
              ∑ y ∈ S, fun u ↦ K s x * K s y * γ u x y ω by ext; simp]
          exact IntervalIntegrable.sum S fun y hy ↦ hi x hx y hy]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun y u ↦ K s x * K s y * γ u x y ω) fun y hy ↦ hi x hx y hy]
      exact Finset.sum_congr rfl fun y hy ↦ intervalIntegral.integral_const_mul _ _
    rw [hsum_int]
    exact intervalIntegral.integral_mono_on hst hi_sum hVω hptω
  have hsum_γ_int :
      Integrable (fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω) μ := by
    rw [show (fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω) =
        ∑ x ∈ S, ∑ y ∈ S, fun ω ↦ K s x * K s y * ∫ u in s..t, γ u x y ω by ext; simp]
    exact integrable_finsetSum' S fun x hx ↦ integrable_finsetSum' S fun y hy ↦
      (hγ_st_int x hx y hy).const_mul _
  have hce_eq : μ[fun ω ↦ (∑ y ∈ S, K s y * (M t y ω - M s y ω)) ^ 2 | ℱ s] =ᵐ[μ]
      μ[fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω | ℱ s] := by
    rw [show (fun ω ↦ (∑ y ∈ S, K s y * (M t y ω - M s y ω)) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S,
          fun ω ↦ (K s x * K s y) • ((M t x ω - M s x ω) * (M t y ω - M s y ω)) by
      ext; simp only [Finset.sum_apply, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    have h1 : μ[∑ x ∈ S, ∑ y ∈ S, fun ω ↦ (K s x * K s y) •
        ((M t x ω - M s x ω) * (M t y ω - M s y ω)) | ℱ s] =ᵐ[μ]
        ∑ x ∈ S, ∑ y ∈ S, μ[fun ω ↦ (K s x * K s y) •
          ((M t x ω - M s x ω) * (M t y ω - M s y ω)) | ℱ s] := by
      refine (condExp_finsetSum
        (fun x hx ↦ integrable_finsetSum' S fun y hy ↦ hterm_int x hx y hy) (ℱ s)).trans ?_
      filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr fun x hx ↦
        condExp_finsetSum (fun y hy ↦ hterm_int x hx y hy) (ℱ s)] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun x hx ↦ by simpa only [Finset.sum_apply] using hω x hx
    have h2 : μ[fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω | ℱ s] =ᵐ[μ]
        ∑ x ∈ S, ∑ y ∈ S, μ[fun ω ↦ K s x * K s y * ∫ u in s..t, γ u x y ω | ℱ s] := by
      rw [show (fun ω ↦ ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * ∫ u in s..t, γ u x y ω) =
          ∑ x ∈ S, ∑ y ∈ S, fun ω ↦ K s x * K s y * ∫ u in s..t, γ u x y ω by ext; simp]
      refine (condExp_finsetSum (fun x hx ↦ integrable_finsetSum' S fun y hy ↦
        (hγ_st_int x hx y hy).const_mul _) (ℱ s)).trans ?_
      filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr fun x hx ↦
        condExp_finsetSum (fun y hy ↦ (hγ_st_int x hx y hy).const_mul _) (ℱ s)] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun x hx ↦ by simpa only [Finset.sum_apply] using hω x hx
    have hxy_ae : ∀ x ∈ S, ∀ y ∈ S,
        μ[fun ω ↦ (K s x * K s y) • ((M t x ω - M s x ω) * (M t y ω - M s y ω)) | ℱ s] =ᵐ[μ]
        μ[fun ω ↦ K s x * K s y * ∫ u in s..t, γ u x y ω | ℱ s] := fun x hx y hy ↦ by
      filter_upwards [condExp_smul (K s x * K s y)
          (fun ω' ↦ (M t x ω' - M s x ω') * (M t y ω' - M s y ω')) (ℱ s),
        condExp_smul (K s x * K s y) (fun ω' ↦ ∫ u in s..t, γ u x y ω') (ℱ s),
        hsub_sq x hx y hy] with ω ha hb hc
      change μ[(K s x * K s y) •
          fun ω' ↦ (M t x ω' - M s x ω') * (M t y ω' - M s y ω') | ℱ s] ω =
        μ[(K s x * K s y) • fun ω' ↦ ∫ u in s..t, γ u x y ω' | ℱ s] ω
      rw [ha, hb]; simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢; rw [hc]
    have hmid : (∑ x ∈ S, ∑ y ∈ S, μ[fun ω ↦ (K s x * K s y) •
        ((M t x ω - M s x ω) * (M t y ω - M s y ω)) | ℱ s]) =ᵐ[μ]
        ∑ x ∈ S, ∑ y ∈ S, μ[fun ω ↦ K s x * K s y * ∫ u in s..t, γ u x y ω | ℱ s] := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr fun x hx ↦
        (ae_ball_iff (Finset.countable_toSet S)).mpr fun y hy ↦ hxy_ae x hx y hy] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hω x hx y hy
    exact h1.trans (hmid.trans h2.symm)
  exact hce_eq.trans_le (condExp_mono hsum_γ_int hV_int hdom_int)

/-! ### Part 2: Dominated càdlàg mesh limit (`n → ∞`) and pre-stopping limit (`K → ∞`) -/

private lemma eventually_integral_dyadicSup_pow_le
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) (J G : Ω → ℝ) (m : ℕ)
    (hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b))
    (hM_cad : ∀ᵐ ω ∂μ, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hM_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ m) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hG_int : Integrable (fun ω ↦ G ω ^ m) μ)
    (hG_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω -
            M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ≤ G ω) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω -
            M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ ≤
      ∫ ω, J ω ^ m ∂μ + ε := by
  let Δn : ℕ → Ω → ℝ := fun n ω ↦
    (((Finset.range (2 ^ n)).sup fun j ↦
      ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω -
          M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ)
  have hstep_asm : ∀ n, ∀ j < 2 ^ n, AEStronglyMeasurable (fun ω ↦
      ∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)) μ :=
    fun n j hj ↦ by
      rw [show (fun ω ↦ ∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)) =
          ∑ y ∈ S, fun ω ↦ K (dyadicGridPoint a b n j) y *
            (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω) by
        ext; simp]
      exact Finset.aestronglyMeasurable_sum S fun y hy ↦ AEStronglyMeasurable.const_mul
        (((hM_asm _ (dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)) y hy).mono (ℱ.le _)).sub
          ((hM_asm _ (dyadicGridPoint_mem_Icc hab hj.le) y hy).mono (ℱ.le _))) _
  have hΔn_meas : ∀ n, AEStronglyMeasurable (Δn n) μ := fun n ↦ by
    have hne : (Finset.range (2 ^ n)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos n)⟩
    rw [show Δn n = (Finset.range (2 ^ n)).sup' hne (fun j ω ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)‖) by
      ext ω; simp only [Δn, Finset.sup'_apply]
      refine le_antisymm ?_ (Finset.sup'_le hne _ fun j hj ↦ ?_)
      · let c : ℝ := (Finset.range (2 ^ n)).sup' hne fun j ↦
          ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
            (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)‖
        have hc : 0 ≤ c := (norm_nonneg _).trans
          (Finset.le_sup' (f := fun j ↦ ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
            (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)‖)
            (Finset.mem_range.mpr (Nat.two_pow_pos n)))
        change _ ≤ c
        rw [← Real.coe_toNNReal c hc]
        refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ ?_)
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal c hc]
        exact Finset.le_sup' (f := fun j ↦ ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)‖) hj
      · rw [← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖∑ y ∈ S,
          K (dyadicGridPoint a b n j) y * (M (dyadicGridPoint a b n (j + 1)) y ω -
            M (dyadicGridPoint a b n j) y ω)‖₊) hj)]
    exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ AEStronglyMeasurable g μ)
      (fun _ hf _ hg ↦ hf.sup hg) fun j hj ↦ (hstep_asm n j (Finset.mem_range.mp hj)).norm
  have hΔn_diff_tend : Tendsto (fun n ↦ ∫ ω, max (Δn n ω ^ m - J ω ^ m) 0 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ G ω ^ m)
      (F := fun n ω ↦ max (Δn n ω ^ m - J ω ^ m) 0) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (((hΔn_meas n).pow m).sub (hJ_meas.pow m)).sup aestronglyMeasurable_const) hG_int
      (fun n ↦ by
        filter_upwards [hG_dom n, hJ_nn] with ω hGω hJnn
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (pow_nonneg ((NNReal.coe_nonneg _).trans hGω) m)
        linarith [pow_le_pow_left₀ (NNReal.coe_nonneg _) hGω m, pow_nonneg hJnn m])
      (by
        filter_upwards [hM_cad, hJ_nn, hJ_jump] with ω hcad hJnn hJω
        refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun _ ↦ hε.trans_le (le_max_right _ _),
          fun δ hδ ↦ ?_⟩
        filter_upwards [eventually_sup_dyadic_increment_pow_le_of_isCadlag
          hab hJnn (half_pos hδ) m S hK_cont hcad hJω] with n hn
        change max (Δn n ω ^ m - J ω ^ m) 0 < δ
        have hsub : Δn n ω ^ m - J ω ^ m < δ := by
          have hn' : Δn n ω ^ m ≤ J ω ^ m + δ / 2 := hn
          linarith
        exact max_lt hsub hδ)
  intro ε hε
  filter_upwards [(tendsto_order.1 hΔn_diff_tend).2 ε hε] with n hn
  have hΔn_int : Integrable (fun ω ↦ Δn n ω ^ m) μ :=
    hG_int.mono ((hΔn_meas n).pow m) ((hG_dom n).mono fun ω hGω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) m),
        Real.norm_of_nonneg (pow_nonneg ((NNReal.coe_nonneg _).trans hGω) m)]
      exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hGω m)
  have hle := integral_mono (f := fun ω ↦ Δn n ω ^ m - J ω ^ m)
    (g := fun ω ↦ max (Δn n ω ^ m - J ω ^ m) 0)
    (hΔn_int.sub hJ_int) ((hΔn_int.sub hJ_int).sup (integrable_zero _ _ μ))
    fun ω ↦ le_max_left _ _
  rw [integral_sub hΔn_int hJ_int] at hle; linarith

private lemma memLp_partialSups_dyadicKernelSum {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) (n : ℕ) {p : ℝ≥0∞}
    (hM_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (M t y) p μ) :
    MemLp (fun ω ↦ partialSups
      (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω) p μ := by
  rw [show (fun ω ↦ partialSups (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
        (2 ^ n) ω) = (Finset.Iic (2 ^ n)).sup' Finset.nonempty_Iic
      (fun k ω ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω) k|) by
    ext; simp [partialSups_abs_eq_sup'_Iic]]
  refine Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ MemLp g p μ)
    (fun _ hf _ hg ↦ hf.sup hg) fun k hk ↦ ?_
  rw [show (fun ω ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω) k|) =
      fun ω ↦ ‖∑ j ∈ Finset.range k, ∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω)‖ by
    ext; rw [Real.norm_eq_abs, dyadicKernelSum_def]]
  refine MemLp.norm (memLp_finsetSum _ fun j hj ↦ memLp_finsetSum S fun y hy ↦ MemLp.const_mul
    ((hM_lp _ (dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt
        ((Finset.mem_range.mp hj).trans_le (Finset.mem_Iic.mp hk)))) y hy).sub
      (hM_lp _ (dyadicGridPoint_mem_Icc hab
        ((Finset.mem_range.mp hj).trans_le (Finset.mem_Iic.mp hk)).le) y hy)) _)

/-- **Continuous-time dyadic Rosenthal inequality (`lintegral` form) under a dominated càdlàg
increment majorant**: passes $n \to \infty$ from
`integral_partialSups_dyadicKernelSum_dyadic_pow_le` via Fatou and dominated convergence. -/
theorem lintegral_pathwiseKernelIntegral_of_dominated_cadlag_rosenthal [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} {M : ℝ → ℤ → Ω → ℝ}
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (V : ℝ → Ω → ℝ) (J G : Ω → ℝ) (r : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM_cad : ∀ᵐ ω ∂μ, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hM_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hM_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (M t y) (2 * 2 ^ r) μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_step_meas : ∀ n : ℕ, ∀ j < 2 ^ n, AEStronglyMeasurable
      (fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1), V u ω) μ)
    (hV_sum_int : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hV_dom : ∀ n : ℕ, ∀ j < 2 ^ n,
      μ[fun ω ↦ (∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω -
          M (dyadicGridPoint a b n j) y ω)) ^ 2 | ℱ (dyadicGridPoint a b n j)] ≤ᵐ[μ]
      μ[fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
        V u ω | ℱ (dyadicGridPoint a b n j)])
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hG_int : Integrable (fun ω ↦ G ω ^ (2 * 2 ^ r)) μ)
    (hG_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω -
            M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ≤ G ω) :
    ∫⁻ ω, ENNReal.ofReal (|pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) ∂μ ≤
      ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ) := by
  let m : ℕ := 2 * 2 ^ r
  have hK_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b) := fun y hy u hu ↦
    (hK y hy u hu).continuousWithinAt
  let Xn : ℕ → Ω → ℝ := fun n ω ↦ dyadicKernelSum a b n S K (fun t y ↦ M t y ω) (2 ^ n)
  have hXn_meas : ∀ n, AEStronglyMeasurable (Xn n) μ := fun n ↦ by
    rw [show Xn n = ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S, fun ω ↦ K (dyadicGridPoint a b n j) y *
        (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω) by
      ext; simp [Xn, dyadicKernelSum_def]]
    exact Finset.aestronglyMeasurable_sum _ fun j hj ↦ Finset.aestronglyMeasurable_sum S
      fun y hy ↦ AEStronglyMeasurable.const_mul
        (((hM_asm _ (dyadicGridPoint_mem_Icc hab
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) y hy).mono (ℱ.le _)).sub
          ((hM_asm _ (dyadicGridPoint_mem_Icc hab (Finset.mem_range.mp hj).le) y hy).mono
            (ℱ.le _))) _
  have hΔn_lim := eventually_integral_dyadicSup_pow_le hab S K J G m hK_cont hM_cad hM_asm
    hJ_meas hJ_nn hJ_int hJ_jump hG_int hG_dom
  have hfatou :
      ∫⁻ ω, ENNReal.ofReal (|pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ m) ∂μ ≤
        atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal (|Xn n ω| ^ m) ∂μ :=
    (lintegral_mono_ae (hM_cad.mono fun ω hcad ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK' hcad).abs.pow m)
          ).liminf_eq.ge)).trans
      (lintegral_liminf_le' fun n ↦ aemeasurable_ofReal_abs_pow (hXn_meas n) m)
  have hbound_n : ∀ n, ∫⁻ ω, ENNReal.ofReal (|Xn n ω| ^ m) ∂μ ≤
      ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r *
          ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
            ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
              (M (dyadicGridPoint a b n (j + 1)) y ω -
                M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ) := fun n ↦ by
    have hros_n := integral_partialSups_dyadicKernelSum_dyadic_pow_le hab S K V r n
      hM_asm hM_lp hM_mg hV_int_path hV_nn_path (hV_step_meas n) hV_sum_int (hV_dom n)
    have hXn_le : ∀ ω, |Xn n ω| ^ m ≤ partialSups
        (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω ^ m :=
      fun ω ↦ pow_le_pow_left₀ (abs_nonneg _)
        (le_partialSups_of_le (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
          le_rfl ω) m
    have hsup_lp : MemLp (fun ω ↦ partialSups
        (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω) (m : ℕ) μ :=
      memLp_partialSups_dyadicKernelSum hab S K n (by simpa [m] using hM_lp)
    have hsup_nn : ∀ ω, 0 ≤ partialSups
        (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω := fun ω ↦
      (abs_nonneg _).trans
        (le_partialSups_of_le (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|)
          (Nat.zero_le _) ω)
    have hsup_int : Integrable (fun ω ↦ partialSups
        (fun k ω' ↦ |dyadicKernelSum a b n S K (fun t y ↦ M t y ω') k|) (2 ^ n) ω ^ m) μ :=
      (hsup_lp.integrable_norm_pow (Nat.mul_ne_zero (by norm_num) (Nat.two_pow_pos r).ne')).congr
        (.of_forall fun ω ↦ congrArg (· ^ m) (Real.norm_of_nonneg (hsup_nn ω)))
    have hXn_int : Integrable (fun ω ↦ |Xn n ω| ^ m) μ :=
      hsup_int.mono ((continuous_abs.comp_aestronglyMeasurable (hXn_meas n)).pow m)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m),
            Real.norm_of_nonneg (pow_nonneg (hsup_nn ω) m)]
          exact hXn_le ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hXn_int
      (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) m)]
    exact ENNReal.ofReal_le_ofReal ((integral_mono hXn_int hsup_int hXn_le).trans hros_n)
  refine hfatou.trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  refine (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (Filter.limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hΔn_lim ((ε : ℝ) / discreteRosenthalConst r)
    (div_pos hε (discreteRosenthalConst_pos r))] with n hn
  have hmul := mul_le_mul_of_nonneg_left hn (discreteRosenthalConst_pos r).le
  rw [mul_add, mul_div_cancel₀ _ (discreteRosenthalConst_pos r).ne'] at hmul
  have hV_nn_int : 0 ≤ ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ :=
    integral_nonneg_of_ae (hV_nn_path.mono fun ω hω ↦
      pow_nonneg (intervalIntegral.integral_nonneg hab hω) _)
  have hJ_nn_int : 0 ≤ ∫ ω, J ω ^ m ∂μ :=
    integral_nonneg_of_ae (hJ_nn.mono fun ω hω ↦ pow_nonneg hω _)
  have hR_nn : 0 ≤ discreteRosenthalConst r := (discreteRosenthalConst_pos r).le
  have hreal_le : discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
        ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r * ∫ ω, (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω -
            M (dyadicGridPoint a b n j) y ω)‖₊ : ℝ≥0) : ℝ) ^ m ∂μ ≤
      discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
        ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r * ∫ ω, J ω ^ m ∂μ + (ε : ℝ) := by
    linarith
  refine (hbound_n n).trans ((ENNReal.ofReal_le_ofReal hreal_le).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq (by dsimp only [m])) ?_)))
  rw [ENNReal.ofReal_coe_nnreal]

/-- **Pre-stopping limit (`K → ∞`) for `pathwiseKernelIntegral`** (`lintegral` form). -/
theorem lintegral_pathwiseKernelIntegral_of_stopped_seq_rosenthal
    {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    (M : ℝ → ℤ → Ω → ℝ) (MK : ℕ → ℝ → ℤ → Ω → ℝ) (V : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ)
    (hM_ev_eq : ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc a b, ∀ y ∈ S, MK k t y ω = M t y ω)
    (hMK_meas : ∀ k, AEStronglyMeasurable
      (fun ω ↦ pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)) μ)
    (hMK_bound : ∀ k, ∫⁻ ω, ENNReal.ofReal
      (|pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)| ^ (2 * 2 ^ r)) ∂μ ≤
        ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
          discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ)) :
    ∫⁻ ω, ENNReal.ofReal (|pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) ∂μ ≤
      ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ) := by
  let m : ℕ := 2 * 2 ^ r
  have hae_eq : ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω) =
        pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω) :=
    hM_ev_eq.mono fun ω ⟨K₀, hK₀⟩ ↦ ⟨K₀, fun k hk ↦
      pathwiseKernelIntegral_congr_Icc hab S K K' (hK₀ k hk)⟩
  have hlim_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦
      ENNReal.ofReal (|pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)| ^ m)) atTop
      (𝓝 (ENNReal.ofReal
        (|pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ m))) :=
    hae_eq.mono fun ω ⟨K₀, hK₀⟩ ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by dsimp only; rw [hK₀ k hk]⟩)
  exact ((lintegral_mono_ae (hlim_ae.mono fun _ hω ↦ hω.liminf_eq.ge)).trans
    (lintegral_liminf_le' fun k ↦ aemeasurable_ofReal_abs_pow (hMK_meas k) m)).trans
    ((Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall hMK_bound)))

/-- Bochner `integral` form of `lintegral_pathwiseKernelIntegral_of_stopped_seq_rosenthal`, also
proving `Integrable` of the $(2 \cdot 2^r)$-th power. -/
theorem integral_pathwiseKernelIntegral_of_stopped_seq_rosenthal
    {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    (M : ℝ → ℤ → Ω → ℝ) (MK : ℕ → ℝ → ℤ → Ω → ℝ) (V : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ)
    (hM_ev_eq : ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc a b, ∀ y ∈ S, MK k t y ω = M t y ω)
    (hMK_meas : ∀ k, AEStronglyMeasurable
      (fun ω ↦ pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)) μ)
    (hMK_bound : ∀ k, ∫⁻ ω, ENNReal.ofReal
      (|pathwiseKernelIntegral a b S K K' (fun t y ↦ MK k t y ω)| ^ (2 * 2 ^ r)) ∂μ ≤
        ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
          discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ))
    (hV_nn : 0 ≤ᵐ[μ] fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r))
    (hJ_nn : 0 ≤ᵐ[μ] fun ω ↦ J ω ^ (2 * 2 ^ r)) :
    Integrable (fun ω ↦ |pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) μ ∧
      ∫ ω, |pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ (2 * 2 ^ r) ∂μ ≤
        discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ := by
  have hlin := lintegral_pathwiseKernelIntegral_of_stopped_seq_rosenthal hab S K K' M MK V J r
    hM_ev_eq hMK_meas hMK_bound
  have hM_asm : AEStronglyMeasurable
      (fun ω ↦ pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hMK_meas (hM_ev_eq.mono fun ω ⟨K₀, hK₀⟩ ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦
        (pathwiseKernelIntegral_congr_Icc hab S K K' (hK₀ k hk)).symm⟩))
  have hint : Integrable (fun ω ↦ |pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
      (2 * 2 ^ r)) μ :=
    ⟨(continuous_abs.comp_aestronglyMeasurable hM_asm).pow _, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
      exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hV_int_nn := integral_nonneg_of_ae hV_nn
  have hJ_int_nn := integral_nonneg_of_ae hJ_nn
  have hR_nn := (discreteRosenthalConst_pos r).le
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  exact hlin

/-! ### Part 3: Unstopped càdlàg martingale Rosenthal inequality and box exhaustion -/

private lemma continuousWithinAt_Ioi_of_isCadlag {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ioi t ∩ Icc a b) t := fun V hV ↦ by
  obtain ⟨U, hU_open, h_t, hU_sub⟩ := mem_nhdsWithin.mp ((hf.isRightContinuous ⟨t, ht⟩) hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, h_t,
    fun u ⟨huW, htu, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, htu⟩⟩

private lemma continuousWithinAt_Ici_of_isCadlag {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt f (Ici t ∩ Icc a b) t := fun V hV ↦ by
  obtain ⟨U, hU_open, h_t, hU_sub⟩ := mem_nhdsWithin.mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous ⟨t, ht⟩)) hV)
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  exact mem_nhdsWithin.mpr ⟨W, hW_open, h_t,
    fun u ⟨huW, htu, huIcc⟩ ↦ hU_sub (a := ⟨u, huIcc⟩) ⟨huW, htu⟩⟩

private lemma exists_uniform_bound_on_finset_Icc {a b : ℝ} (S : Finset ℤ) {K : ℝ → ℤ → ℝ}
    (hK : ∀ y ∈ S, ContinuousOn (fun u ↦ K u y) (Icc a b)) :
    ∃ CK ≥ (0 : ℝ), ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK := by
  classical
  choose CKy hCKy using fun y (hy : y ∈ S) ↦
    isCompact_Icc.exists_bound_of_continuousOn (hK y hy)
  refine ⟨∑ y ∈ S.attach, max (CKy y.1 y.2) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun y hy u hu ↦ ((Real.norm_eq_abs _ ▸ hCKy y hy u hu).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun v : {v // v ∈ S} ↦ max (CKy v.1 v.2) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_attach S ⟨y, hy⟩))⟩

private lemma stopped_abs_le_of_latticeExitTime {a b C_jump Ca : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C_jump) (S : Finset ℤ) {M z : ℝ → ℤ → Ω → ℝ} (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    {y : ℤ} (hy : y ∈ S) {ω : Ω} (hCa : |M a y ω| ≤ Ca)
    (hM_cad : IsCadlag (fun u : Icc a b ↦ M u.1 y ω))
    (hz_cad : IsCadlag (fun u : Icc a b ↦ z u.1 y ω))
    (hjump_z : ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |M τ y ω - mLeft| ≤ C_jump * |zLeft|) :
    |M (min t (latticeExitTime a b S (k : ℝ)
      (fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|) ω)) y ω| ≤
      Ca + (1 + C_jump) * (k : ℝ) := by
  let w : ℝ → ℤ → Ω → ℝ := fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|
  let σ := latticeExitTime a b S (k : ℝ) w ω
  have hσ_mem := latticeExitTime_mem_Icc hab S (k : ℝ) w ω
  let τ : ℝ := min t σ
  have hτ_Icc : τ ∈ Icc a b := ⟨le_min ht.1 hσ_mem.1, (min_le_left _ _).trans ht.2⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  rcases eq_or_lt_of_le (min_le_right t σ) with _ | hτ_lt
  · rcases eq_or_lt_of_le hτ_Icc.1 with hτa | haτ
    · change |M τ y ω| ≤ _; rw [← hτa]; nlinarith
    · obtain ⟨mLeft, hmLeft⟩ :=
        tendsto_subseq_Iio_leftLim ⟨haτ, hτ_Icc.2⟩ (f := fun u ↦ M u y ω) hM_cad
      obtain ⟨zLeft, hzLeft⟩ :=
        tendsto_subseq_Iio_leftLim ⟨haτ, hτ_Icc.2⟩ (f := fun u ↦ z u y ω) hz_cad
      have h_w : ∀ u ∈ Iio τ ∩ Icc a b,
          |z u y ω| ≤ (k : ℝ) ∧ |M u y ω - M a y ω| ≤ (k : ℝ) := fun u hu ↦ by
        have hle := (le_abs_self _).trans (abs_le_of_lt_latticeExitTime hu.2.1
          (hu.1.trans_le (min_le_right t σ)) hy (z := w) (K_lvl := (k : ℝ)))
        exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      have hne := nhdsWithin_Iio_inter_Icc_neBot ⟨haτ, hτ_Icc.2⟩
      have hm_bd : |mLeft - M a y ω| ≤ (k : ℝ) := le_of_tendsto (hmLeft.sub tendsto_const_nhds).abs
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (h_w u hu).2)
      have hz_bd : |zLeft| ≤ (k : ℝ) := le_of_tendsto hzLeft.abs
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (h_w u hu).1)
      have hjb := (hjump_z τ ⟨haτ, hτ_Icc.2⟩ mLeft zLeft hmLeft hzLeft).trans
        (mul_le_mul_of_nonneg_left hz_bd hC)
      have htri : |M τ y ω| ≤ |M τ y ω - mLeft| + |mLeft - M a y ω| + |M a y ω| := by
        calc |M τ y ω| = |(M τ y ω - mLeft) + (mLeft - M a y ω) + M a y ω| := by ring_nf
          _ ≤ |(M τ y ω - mLeft) + (mLeft - M a y ω)| + |M a y ω| := abs_add_le _ _
          _ ≤ (|M τ y ω - mLeft| + |mLeft - M a y ω|) + |M a y ω| :=
            add_le_add_left (abs_add_le _ _) _
      change |M τ y ω| ≤ _; linarith
  · have hle : |M τ y ω - M a y ω| ≤ (k : ℝ) := (le_max_right _ _).trans ((le_abs_self _).trans
      (abs_le_of_lt_latticeExitTime hτ_Icc.1 hτ_lt hy (z := w) (K_lvl := (k : ℝ))))
    change |M τ y ω| ≤ _; nlinarith [abs_sub_abs_le_abs_sub (M τ y ω) (M a y ω)]

private lemma stopped_jump_le_of_unstopped_jump {a b : ℝ} (S : Finset ℤ)
    (K : ℝ → ℤ → ℝ) {M : ℝ → ℤ → Ω → ℝ} {J : Ω → ℝ} (σ : Ω → ℝ)
    (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω) :
    ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mStopLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M (min u (σ ω)) y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mStopLeft y))) →
      |∑ y ∈ S, K τ y * (M (min τ (σ ω)) y ω - mStopLeft y)| ≤ J ω := by
  filter_upwards [hJ_jump, hJ_nn] with ω hJω hJnn τ hτ mStopLeft hmStopLeft
  have hne := nhdsWithin_Iio_inter_Icc_neBot hτ
  rcases lt_or_ge (σ ω) τ with hgt | hle
  · rw [Finset.sum_eq_zero fun y hy ↦ by
      have hev : (fun u ↦ M (min u (σ ω)) y ω) =ᶠ[𝓝[Iio τ ∩ Icc a b] τ]
          fun _ ↦ M (σ ω) y ω := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u (hu : σ ω < u)
        exact congrArg (fun v ↦ M v y ω) (min_eq_right hu.le)
      rw [min_eq_right hgt.le, tendsto_nhds_unique (hmStopLeft y hy)
        (tendsto_const_nhds.congr' hev.symm), sub_self, mul_zero], abs_zero]
    exact hJnn
  · rw [show ∑ y ∈ S, K τ y * (M (min τ (σ ω)) y ω - mStopLeft y) =
        ∑ y ∈ S, K τ y * (M τ y ω - mStopLeft y) from
      Finset.sum_congr rfl fun y _ ↦ by rw [min_eq_left hle]]
    exact hJω τ hτ mStopLeft fun y hy ↦ (hmStopLeft y hy).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u ⟨hult, _⟩
      exact congrArg (fun v ↦ M v y ω) (min_eq_left (hult.le.trans hle)))

private lemma condExp_sq_stopped_dyadic_increment_le [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} (S : Finset ℤ) (K : ℝ → ℤ → ℝ)
    {M : ℝ → ℤ → Ω → ℝ} {γ : ℝ → ℤ → ℤ → Ω → ℝ} {V : ℝ → Ω → ℝ} {σ : Ω → ℝ} (r : ℕ)
    (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hMK_asm : ∀ t ∈ Icc a b, ∀ y ∈ S,
      AEStronglyMeasurable[ℱ t] (fun ω ↦ M (min t (σ ω)) y ω) μ)
    (hMK_lp2 : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (fun ω ↦ M (min t (σ ω)) y ω) 2 μ)
    (hMK_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) y ω | ℱ s] =ᵐ[μ] fun ω ↦ M (min s (σ ω)) y ω)
    (h_stopped_br : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) x ω * M (min t (σ ω)) y ω -
        ∫ u in a..min t (σ ω), γ u x y ω | ℱ s] =ᵐ[μ]
      fun ω ↦ M (min s (σ ω)) x ω * M (min s (σ ω)) y ω -
        ∫ u in a..min s (σ ω), γ u x y ω)
    (hγ_int : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hγ_stop_int : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ ∫ u in a..min t (σ ω), γ u x y ω) μ)
    (hVk_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ if u ≤ σ ω then V u ω else 0) volume a b)
    (hVk_nn : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ if u ≤ σ ω then V u ω else 0)
    (hVk_step_meas : ∀ n : ℕ, ∀ j < 2 ^ n, AEStronglyMeasurable
      (fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
        (if u ≤ σ ω then V u ω else 0)) μ)
    (hVk_sum_int : Integrable
      (fun ω ↦ (∫ u in a..b, (if u ≤ σ ω then V u ω else 0)) ^ (2 ^ r)) μ)
    (hdom_pt : ∀ᵐ ω ∂μ, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω ≤ V u ω) :
    ∀ n : ℕ, ∀ j < 2 ^ n,
      μ[fun ω ↦ (∑ y ∈ S, K (dyadicGridPoint a b n j) y *
        (M (min (dyadicGridPoint a b n (j + 1)) (σ ω)) y ω -
          M (min (dyadicGridPoint a b n j) (σ ω)) y ω)) ^ 2 |
        ℱ (dyadicGridPoint a b n j)] ≤ᵐ[μ]
      μ[fun ω ↦ ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
        (if u ≤ σ ω then V u ω else 0) | ℱ (dyadicGridPoint a b n j)] := fun n j hj ↦ by
  let Vk : ℝ → Ω → ℝ := fun u ω ↦ if u ≤ σ ω then V u ω else 0
  let γk : ℝ → ℤ → ℤ → Ω → ℝ := fun u x y ω ↦ if u ≤ σ ω then γ u x y ω else 0
  let s := dyadicGridPoint a b n j
  let t := dyadicGridPoint a b n (j + 1)
  have hst : s ≤ t := monotone_dyadicGridPoint hab n (Nat.le_succ j)
  have hs : s ∈ Icc a b := dyadicGridPoint_mem_Icc hab hj.le
  have ht : t ∈ Icc a b := dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj)
  have hmeas_ab : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, Vk u ω) μ := by
    have h0 := hVk_step_meas 0 0 (by norm_num)
    rw [dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_two_pow] at h0
    exact h0
  have hint_ab : Integrable (fun ω ↦ ∫ u in a..b, Vk u ω) μ :=
    (memLp_nat_of_integrable_pow_nonneg (Nat.two_pow_pos r).ne' hmeas_ab
      (hVk_nn.mono fun ω hω ↦ intervalIntegral.integral_nonneg hab hω) hVk_sum_int).integrable
      (by exact_mod_cast Nat.one_le_pow r 2 (by norm_num))
  refine condExp_sq_dyadic_increment_le_of_bracket (M := fun u y ω ↦ M (min u (σ ω)) y ω)
    (γ := γk) (V := Vk) S K hst hs ht (hMK_asm s hs) hMK_lp2 (hMK_mg s hs t ht hst)
    (fun x hx y hy ↦ (hγ_stop_int t ht x hx y hy).congr
      (hγ_int.mono fun ω hω ↦
        (intervalIntegral_ite_le_eq_min hab (hσ_mem ω) ht (hω x hx y hy)).symm))
    (fun x hx y hy ↦ (hγ_stop_int s hs x hx y hy).congr
      (hγ_int.mono fun ω hω ↦
        (intervalIntegral_ite_le_eq_min hab (hσ_mem ω) hs (hω x hx y hy)).symm))
    (hVk_int_path.mono fun ω hω ↦ hω.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2))
    (hint_ab.mono (hVk_step_meas n j hj) (by
      filter_upwards [hVk_int_path, hVk_nn] with ω hVω hVnnω
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hst fun u hu ↦
            hVnnω u (Icc_subset_Icc hs.1 ht.2 hu)),
        Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab hVnnω)]
      exact intervalIntegral.integral_mono_interval hs.1 hst ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          hVnnω u (Ioc_subset_Icc_self hu)) hVω))
    (hγ_int.mono fun ω hω x hx y hy ↦ intervalIntegrable_ite_le hab (hω x hx y hy))
    (fun x hx y hy ↦ (condExp_congr_ae (hγ_int.mono fun ω hω ↦ by
        dsimp only [γk]
        rw [intervalIntegral_ite_le_eq_min hab (hσ_mem ω) ht (hω x hx y hy)])).trans
      ((h_stopped_br s hs t ht hst x hx y hy).trans
        (hγ_int.mono fun ω hω ↦ by
          dsimp only [γk]
          rw [intervalIntegral_ite_le_eq_min hab (hσ_mem ω) hs (hω x hx y hy)])))
    (hdom_pt.mono fun ω hω u hu ↦ by
      dsimp only [γk, Vk]; split_ifs
      · exact hω s hs u (Icc_subset_Icc hs.1 ht.2 hu)
      · simp only [mul_zero, Finset.sum_const_zero, le_refl])

private lemma aestronglyMeasurable_pathwiseKernelIntegral_of_cadlag
    {a b : ℝ} (hab : a ≤ b) {ℱ : Filtration ℝ mΩ} (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ)
    {M : ℝ → ℤ → Ω → ℝ}
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (M t y) μ)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω)) :
    AEStronglyMeasurable (fun ω ↦ pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ by
    rw [show (fun ω ↦ dyadicKernelSum a b n S K (fun t y ↦ M t y ω) (2 ^ n)) =
        ∑ j ∈ Finset.range (2 ^ n), ∑ y ∈ S, fun ω ↦ K (dyadicGridPoint a b n j) y *
          (M (dyadicGridPoint a b n (j + 1)) y ω - M (dyadicGridPoint a b n j) y ω) by
      ext; simp [dyadicKernelSum_def]]
    exact Finset.aestronglyMeasurable_sum _ fun j hj ↦ Finset.aestronglyMeasurable_sum S
      fun y hy ↦ AEStronglyMeasurable.const_mul
        (((hM_asm _ (dyadicGridPoint_mem_Icc hab
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) y hy).mono (ℱ.le _)).sub
          ((hM_asm _ (dyadicGridPoint_mem_Icc hab (Finset.mem_range.mp hj).le) y hy).mono
            (ℱ.le _))) _)
    (.of_forall fun ω ↦ tendsto_dyadicKernelSum_pathwiseKernelIntegral hab S hK hK' (hM_cad ω))

private lemma lintegral_stopped_pathwiseKernelIntegral_le [IsFiniteMeasure μ]
    {a b C_jump Ca CK : ℝ} (hab : a ≤ b) (hCK0 : 0 ≤ CK) {ℱ : Filtration ℝ mΩ}
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → Ω → ℝ) (γ : ℝ → ℤ → ℤ → Ω → ℝ)
    (V : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ) (σ : Ω → ℝ) (k : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hCK : ∀ y ∈ S, ∀ u ∈ Icc a b, |K u y| ≤ CK)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hσ_mem : ∀ ω, σ ω ∈ Icc a b)
    (hMK_abs_le : ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ ω,
      |M (min t (σ ω)) y ω| ≤ Ca + (1 + C_jump) * (k : ℝ))
    (hMK_asm : ∀ t ∈ Icc a b, ∀ y ∈ S, AEStronglyMeasurable[ℱ t] (fun ω ↦ M (min t (σ ω)) y ω) μ)
    (hMK_lp : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (fun ω ↦ M (min t (σ ω)) y ω) (2 * 2 ^ r) μ)
    (hMK_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) y ω | ℱ s] =ᵐ[μ] fun ω ↦ M (min s (σ ω)) y ω)
    (hMK_lp2 : ∀ t ∈ Icc a b, ∀ y ∈ S, MemLp (fun ω ↦ M (min t (σ ω)) y ω) 2 μ)
    (h_stopped_br : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
      μ[fun ω ↦ M (min t (σ ω)) x ω * M (min t (σ ω)) y ω -
        ∫ u in a..min t (σ ω), γ u x y ω | ℱ s] =ᵐ[μ]
      fun ω ↦ M (min s (σ ω)) x ω * M (min s (σ ω)) y ω -
        ∫ u in a..min s (σ ω), γ u x y ω)
    (hγ_int : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hγ_stop_int : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      Integrable (fun ω ↦ ∫ u in a..min t (σ ω), γ u x y ω) μ)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_stop_step_meas : ∀ n : ℕ, ∀ j < 2 ^ n, AEStronglyMeasurable (fun ω ↦
      ∫ u in dyadicGridPoint a b n j..dyadicGridPoint a b n (j + 1),
        (if u ≤ σ ω then V u ω else 0)) μ)
    (hV_int_r : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hdom_pt : ∀ᵐ ω ∂μ, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω ≤ V u ω)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hCa_nn : 0 ≤ Ca) (hC : 0 ≤ C_jump) :
    ∫⁻ ω, ENNReal.ofReal (|pathwiseKernelIntegral a b S K K'
        (fun t y ↦ M (min t (σ ω)) y ω)| ^ (2 * 2 ^ r)) ∂μ ≤
      ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ) := by
  let Vk : ℝ → Ω → ℝ := fun u ω ↦ if u ≤ σ ω then V u ω else 0
  have hVk_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ Vk u ω) volume a b :=
    hV_int_path.mono fun ω hVω ↦ intervalIntegrable_ite_le hab hVω
  have hVk_nn : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ Vk u ω := hV_nn_path.mono fun ω hω u hu ↦ by
    dsimp only [Vk]; split_ifs
    · exact hω u hu
    · exact le_rfl
  have hVk_ae_le : (fun ω ↦ (∫ u in a..b, Vk u ω) ^ (2 ^ r)) ≤ᵐ[μ]
      fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r) := by
    filter_upwards [hV_int_path, hV_nn_path, hVk_int_path, hVk_nn] with ω hVω hVnn hVkω hVknn
    refine pow_le_pow_left₀ (intervalIntegral.integral_nonneg hab hVknn)
      (intervalIntegral.integral_mono_on hab hVkω hVω fun u hu ↦ ?_) (2 ^ r)
    dsimp only [Vk]; split_ifs
    · exact le_rfl
    · exact hVnn u hu
  have hmeas_ab : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, Vk u ω) μ := by
    have h0 := hV_stop_step_meas 0 0 (by norm_num)
    rw [dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_two_pow] at h0
    exact h0
  have hVk_sum_int : Integrable (fun ω ↦ (∫ u in a..b, Vk u ω) ^ (2 ^ r)) μ :=
    hV_int_r.mono (hmeas_ab.pow _) (by
      filter_upwards [hVk_ae_le, hV_nn_path, hVk_nn] with ω hle hVnn hVknn
      rw [Real.norm_of_nonneg (pow_nonneg (intervalIntegral.integral_nonneg hab hVknn) _),
        Real.norm_of_nonneg (pow_nonneg (intervalIntegral.integral_nonneg hab hVnn) _)]
      exact hle)
  have hVk_dom := condExp_sq_stopped_dyadic_increment_le hab S K r hσ_mem hMK_asm hMK_lp2 hMK_mg
    h_stopped_br hγ_int hγ_stop_int hVk_int_path hVk_nn hV_stop_step_meas hVk_sum_int hdom_pt
  let Gk : ℝ := ∑ _y ∈ S, CK * (2 * (Ca + (1 + C_jump) * (k : ℝ)))
  have hGk_nn : 0 ≤ Gk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hGk_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      (((Finset.range (2 ^ n)).sup fun j ↦
        ‖∑ y ∈ S, K (dyadicGridPoint a b n j) y *
          (M (min (dyadicGridPoint a b n (j + 1)) (σ ω)) y ω -
            M (min (dyadicGridPoint a b n j) (σ ω)) y ω)‖₊ : ℝ≥0) : ℝ) ≤ Gk :=
    fun n ↦ .of_forall fun ω ↦ by
      rw [← Real.coe_toNNReal Gk hGk_nn]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal Gk hGk_nn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
      rw [abs_mul]
      have hj' := Finset.mem_range.mp hj
      exact mul_le_mul (hCK y hy _ (dyadicGridPoint_mem_Icc hab hj'.le))
        ((abs_sub _ _).trans (by
          linarith [hMK_abs_le _ (dyadicGridPoint_mem_Icc hab (Nat.succ_le_of_lt hj')) y hy ω,
            hMK_abs_le _ (dyadicGridPoint_mem_Icc hab hj'.le) y hy ω])) (abs_nonneg _) hCK0
  have hlin_k := lintegral_pathwiseKernelIntegral_of_dominated_cadlag_rosenthal
    (M := fun t y ω ↦ M (min t (σ ω)) y ω) hab S K K' Vk J (fun _ ↦ Gk) r hK hK'
    (.of_forall fun ω y hy ↦ isCadlag_stopped_Icc (f := fun u ↦ M u y ω) (hσ_mem ω) (hM_cad ω y hy))
    hMK_asm hMK_lp hMK_mg hVk_int_path hVk_nn hV_stop_step_meas hVk_sum_int hVk_dom hJ_meas hJ_nn
    hJ_int (stopped_jump_le_of_unstopped_jump S K σ hJ_nn hJ_jump) (integrable_const _) hGk_dom
  exact hlin_k.trans (ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (integral_mono_ae hVk_sum_int hV_int_r hVk_ae_le)
      (mul_nonneg (discreteRosenthalConst_pos r).le (pow_nonneg (by positivity) _)))
    le_rfl))

/-- **End-to-end unstopped continuous-time càdlàg martingale Rosenthal inequality via
`latticeExitTime` pre-stopping**: stops $M$ at the open-threshold exit time of
$w(\tau, y, \omega) = \max(|z(\tau, y, \omega)|, |M(\tau, y, \omega) - M(a, y, \omega)|)$ at level
$k \in \mathbb{N}$ so that each stopped path has deterministically bounded increments, applies
`lintegral_pathwiseKernelIntegral_of_dominated_cadlag_rosenthal`, and passes $k \to \infty$. -/
theorem integral_pathwiseKernelIntegral_cadlag_martingale_rosenthal [IsFiniteMeasure μ]
    {a b C_jump : ℝ} (hab : a ≤ b) (hC : 0 ≤ C_jump) {ℱ : Filtration ℝ mΩ} [ℱ.IsRightContinuous]
    (S : Finset ℤ) (K K' : ℝ → ℤ → ℝ) (M z : ℝ → ℤ → Ω → ℝ)
    (γ : ℝ → ℤ → ℤ → Ω → ℝ) (V : ℝ → Ω → ℝ) (J : Ω → ℝ) (r : ℕ)
    (hK : ∀ y ∈ S, ∀ u ∈ Icc a b, HasDerivWithinAt (fun s ↦ K s y) (K' u y) (Icc a b) u)
    (hK' : ∀ y ∈ S, ContinuousOn (fun u ↦ K' u y) (Icc a b))
    (hM_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, StronglyMeasurable[ℱ t] (M t y))
    (hz_sm : ∀ t ∈ Icc a b, ∀ y ∈ S, Measurable[ℱ t] (z t y))
    (hM_lp2 : ∀ y ∈ S, MemLp (M b y) 2 μ)
    (hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ y ∈ S, μ[M t y | ℱ s] =ᵐ[μ] M s y)
    (hM_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ M t.1 y ω))
    (hz_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ z t.1 y ω))
    (h_stopped_br : ∀ (σ : Ω → ℝ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ S, ∀ y ∈ S,
        μ[fun ω ↦ M (min t (σ ω)) x ω * M (min t (σ ω)) y ω -
          ∫ u in a..min t (σ ω), γ u x y ω | ℱ s] =ᵐ[μ]
        fun ω ↦ M (min s (σ ω)) x ω * M (min s (σ ω)) y ω -
          ∫ u in a..min s (σ ω), γ u x y ω)
    (hγ_int : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, IntervalIntegrable (fun u ↦ γ u x y ω) volume a b)
    (hV_int_path : ∀ᵐ ω ∂μ, IntervalIntegrable (fun u ↦ V u ω) volume a b)
    (hV_nn_path : ∀ᵐ ω ∂μ, ∀ u ∈ Icc a b, 0 ≤ V u ω)
    (hV_stop_step_meas : ∀ (σ : Ω → ℝ) (n : ℕ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)) →
      ∀ j < 2 ^ n, AEStronglyMeasurable (fun ω ↦ ∫ u in dyadicGridPoint a b n j..
        dyadicGridPoint a b n (j + 1), (if u ≤ σ ω then V u ω else 0)) μ)
    (hV_int_r : Integrable (fun ω ↦ (∫ u in a..b, V u ω) ^ (2 ^ r)) μ)
    (hγ_stop_int : ∀ (σ : Ω → ℝ) (t : ℝ), (∀ ω, σ ω ∈ Icc a b) →
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ)) → t ∈ Icc a b →
      ∀ x ∈ S, ∀ y ∈ S, Integrable (fun ω ↦ ∫ u in a..min t (σ ω), γ u x y ω) μ)
    (hdom_pt : ∀ᵐ ω ∂μ, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      ∑ x ∈ S, ∑ y ∈ S, K s x * K s y * γ u x y ω ≤ V u ω)
    (hjump_z : ∀ ω, ∀ y ∈ S, ∀ τ ∈ Ioc a b, ∀ mLeft zLeft : ℝ,
      Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 mLeft) →
      Tendsto (fun u ↦ z u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 zLeft) →
      |M τ y ω - mLeft| ≤ C_jump * |zLeft|)
    (hJ_meas : AEStronglyMeasurable J μ) (hJ_nn : 0 ≤ᵐ[μ] J)
    (hJ_int : Integrable (fun ω ↦ J ω ^ (2 * 2 ^ r)) μ)
    (hJ_jump : ∀ᵐ ω ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ S, Tendsto (fun u ↦ M u y ω) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ S, K τ y * (M τ y ω - mLeft y)| ≤ J ω)
    (hMa_bdd : ∃ Ca ≥ (0 : ℝ), ∀ ω, ∀ y ∈ S, |M a y ω| ≤ Ca) :
    Integrable (fun ω ↦ |pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) μ ∧
      ∫ ω, |pathwiseKernelIntegral a b S K K' (fun t y ↦ M t y ω)| ^ (2 * 2 ^ r) ∂μ ≤
        discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ ω, (∫ u in a..b, V u ω) ^ (2 ^ r) ∂μ +
        discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ := by
  let w : ℝ → ℤ → Ω → ℝ := fun τ y ω ↦ max |z τ y ω| |M τ y ω - M a y ω|
  let σ : ℕ → Ω → ℝ := fun k ω ↦ latticeExitTime a b S (k : ℝ) w ω
  let MK : ℕ → ℝ → ℤ → Ω → ℝ := fun k t y ω ↦ M (min t (σ k ω)) y ω
  have hσ_mem : ∀ k ω, σ k ω ∈ Icc a b := fun k ω ↦ latticeExitTime_mem_Icc hab S (k : ℝ) w ω
  have hw_cad : ∀ ω, ∀ y ∈ S, IsCadlag (fun t : Icc a b ↦ w t.1 y ω) := fun ω y hy ↦
    ((hz_cad ω y hy).continuous_comp continuous_abs).continuous_comp₂
      (((hM_cad ω y hy).continuous_comp (continuous_id.sub continuous_const)).continuous_comp
        continuous_abs) (continuous_fst.max continuous_snd)
  have hσ_st : ∀ k, IsStoppingTime ℱ (fun ω ↦ (σ k ω : WithTop ℝ)) := fun k ↦
    isStoppingTime_latticeExitTime hab S (k : ℝ)
      (fun t ht y hy ↦ (continuous_abs.measurable.comp (hz_sm t ht y hy)).max
        (continuous_abs.measurable.comp ((hM_sm t ht y hy).measurable.sub
          ((hM_sm a ⟨le_rfl, hab⟩ y hy).measurable.mono (ℱ.mono ht.1) le_rfl))))
      (fun ω y hy _ ht ↦ continuousWithinAt_Ioi_of_isCadlag (hw_cad ω y hy) ht)
  obtain ⟨Ca, hCa_nn, hCa⟩ := hMa_bdd
  have hMK_abs_le : ∀ k, ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ ω,
      |MK k t y ω| ≤ Ca + (1 + C_jump) * (k : ℝ) := fun k t ht y hy ω ↦
    stopped_abs_le_of_latticeExitTime hab hC S k ht hy (hCa ω y hy)
      (hM_cad ω y hy) (hz_cad ω y hy) (hjump_z ω y hy)
  have hMK_stop : ∀ k, ∀ y ∈ S,
      (∀ t ∈ Icc a b, AEStronglyMeasurable[ℱ t] (MK k t y) μ) ∧
      (∀ t ∈ Icc a b, MemLp (MK k t y) (2 * 2 ^ r) μ) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[MK k t y | ℱ s] =ᵐ[μ] MK k s y) ∧
      (∀ t ∈ Icc a b, MemLp (MK k t y) 2 μ) := fun k y hy ↦ by
    obtain ⟨hasm, hlp2, hmg, _⟩ := martingaleOn_stopped_of_rightContinuous_memLp hab one_le_two
      (fun t ht ↦ hM_sm t ht y hy) (hM_lp2 y hy) (fun s hs t ht hst ↦ hM_mg s hs t ht hst y hy)
      (.of_forall fun ω _ ht ↦ continuousWithinAt_Ici_of_isCadlag (hM_cad ω y hy) ht)
      (hσ_mem k) (hσ_st k)
    exact ⟨hasm, fun t ht ↦ MemLp.of_bound ((hasm t ht).mono (ℱ.le t))
      (Ca + (1 + C_jump) * (k : ℝ))
      (.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hMK_abs_le k t ht y hy ω), hmg, hlp2⟩
  obtain ⟨CK, hCK0, hCK⟩ := exists_uniform_bound_on_finset_Icc S
    fun y hy u hu ↦ (hK y hy u hu).continuousWithinAt
  refine integral_pathwiseKernelIntegral_of_stopped_seq_rosenthal hab S K K' M MK V J r
    (.of_forall fun ω ↦ by
      obtain ⟨K₀, _, hK₀⟩ := eventually_latticeExitTime_eq_right_of_isCadlag S (hw_cad ω)
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge K₀
      exact ⟨k₀, fun k hk t ht y _ ↦ by
        change M (min t (σ k ω)) y ω = M t y ω
        have hσ_eq : σ k ω = b := hK₀ (k : ℝ) (hk₀.trans (Nat.cast_le.mpr hk))
        rw [hσ_eq, min_eq_left ht.2]⟩)
    (fun k ↦ aestronglyMeasurable_pathwiseKernelIntegral_of_cadlag hab S K K' hK hK'
      (fun t ht y hy ↦ (hMK_stop k y hy).1 t ht)
      (fun ω y hy ↦ isCadlag_stopped_Icc (f := fun u ↦ M u y ω) (hσ_mem k ω) (hM_cad ω y hy)))
    (fun k ↦ lintegral_stopped_pathwiseKernelIntegral_le hab hCK0 S K K' M γ V J r (σ k) k
      hK hK' hCK hM_cad (hσ_mem k) (hMK_abs_le k)
      (fun t ht y hy ↦ (hMK_stop k y hy).1 t ht) (fun t ht y hy ↦ (hMK_stop k y hy).2.1 t ht)
      (fun s hs t ht hst y hy ↦ (hMK_stop k y hy).2.2.1 s hs t ht hst)
      (fun t ht y hy ↦ (hMK_stop k y hy).2.2.2 t ht) (h_stopped_br (σ k) (hσ_mem k) (hσ_st k))
      hγ_int (fun t ht x hx y hy ↦ hγ_stop_int (σ k) t (hσ_mem k) (hσ_st k) ht x hx y hy)
      hV_int_path hV_nn_path (hV_stop_step_meas (σ k) · (hσ_mem k) (hσ_st k))
      hV_int_r hdom_pt hJ_meas hJ_nn hJ_int hJ_jump hCa_nn hC)
    (hV_nn_path.mono fun ω hVnn ↦ pow_nonneg (intervalIntegral.integral_nonneg hab hVnn) _)
    (hJ_nn.mono fun ω hJnn ↦ pow_nonneg hJnn _)

/-- **Lattice-box exhaustion (`L → ∞`)**: passes `L → ∞` along any sequence of finite boxes
`latticeBox L` whose `pathwiseKernelIntegral` functionals converge in measure to $Y$,
using `TendstoInMeasure.exists_seq_tendsto_ae` and Fatou's lemma for the Rosenthal bound. -/
theorem integral_limit_latticeBox_rosenthal
    {a b : ℝ} (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → Ω → ℝ)
    (Y : Ω → ℝ) (V_lim J_lim : ℝ) (r : ℕ)
    (hV_nn : 0 ≤ V_lim) (hJ_nn : 0 ≤ J_lim)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hBox_meas : ∀ L : ℕ, AEStronglyMeasurable
      (fun ω ↦ pathwiseKernelIntegral a b (latticeBox L) K K' (fun t y ↦ M t y ω)) μ)
    (hBox_tend : TendstoInMeasure μ
      (fun L ω ↦ pathwiseKernelIntegral a b (latticeBox L) K K' (fun t y ↦ M t y ω)) atTop Y)
    (hBox_bound : ∀ L : ℕ,
      ∫ ω, |pathwiseKernelIntegral a b (latticeBox L) K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r) ∂μ ≤
        discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) * V_lim +
        discreteRosenthalConst r * J_lim)
    (hBox_int : ∀ L : ℕ, Integrable
      (fun ω ↦ |pathwiseKernelIntegral a b (latticeBox L) K K' (fun t y ↦ M t y ω)| ^
        (2 * 2 ^ r)) μ) :
    Integrable (fun ω ↦ |Y ω| ^ (2 * 2 ^ r)) μ ∧
      ∫ ω, |Y ω| ^ (2 * 2 ^ r) ∂μ ≤
        discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) * V_lim +
        discreteRosenthalConst r * J_lim := by
  let m : ℕ := 2 * 2 ^ r
  obtain ⟨ns, _, hns_ae⟩ := hBox_tend.exists_seq_tendsto_ae
  have hlin : ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ m) ∂μ ≤
      ENNReal.ofReal (discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) * V_lim +
        discreteRosenthalConst r * J_lim) :=
    ((lintegral_mono_ae (hns_ae.mono fun _ hω ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.abs.pow m)).liminf_eq.ge)).trans
      (lintegral_liminf_le' fun k ↦ aemeasurable_ofReal_abs_pow (hBox_meas (ns k)) m)).trans
      ((Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun k ↦ by
          change ∫⁻ ω, ENNReal.ofReal
            (|pathwiseKernelIntegral a b (latticeBox (ns k)) K K' (fun t y ↦ M t y ω)| ^ m) ∂μ ≤ _
          rw [← ofReal_integral_eq_lintegral_ofReal (hBox_int (ns k))
            (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) m)]
          exact ENNReal.ofReal_le_ofReal (hBox_bound (ns k)))))
  have hint : Integrable (fun ω ↦ |Y ω| ^ m) μ :=
    ⟨(continuous_abs.comp_aestronglyMeasurable hY_meas).pow m, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
      exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hR := (discreteRosenthalConst_pos r).le
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  exact hlin

end ContinuousTimeRosenthal

/-! ### Part 4: Concrete nontrivial probabilistic non-vacuity witness -/

section Witnesses

/-- Probabilistic non-vacuity witness on the fair-coin `Bool` space for the dyadic martingale
Rosenthal inequality (`integral_partialSups_dyadicKernelSum_dyadic_pow_le`): every dyadic level
$r \in \mathbb{N}$ has strictly positive moment equal to $1$ bounded by the Rosenthal RHS. -/
theorem exists_nontrivial_cadlag_martingale_rosenthal_witness :
    ∃ (μ : Measure Bool) (_ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool))
      (K K' : ℝ → ℤ → ℝ) (M : ℝ → ℤ → Bool → ℝ) (V : ℝ → Bool → ℝ) (J : Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ r : ℕ,
        0 < ∫ ω, |pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K' (fun t y ↦ M t y ω)| ^
          (2 * 2 ^ r) ∂μ ∧
        0 < ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ ∧
        ∫ ω, |pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K' (fun t y ↦ M t y ω)| ^
          (2 * 2 ^ r) ∂μ ≤
          discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            ∫ ω, (∫ u in (0 : ℝ)..1, V u ω) ^ (2 ^ r) ∂μ +
          discreteRosenthalConst r * ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun t ↦ if (1 / 2 : ℝ) ≤ t then ⊤ else ⊥,
     fun s t hst ↦ by
       change (if (1 / 2 : ℝ) ≤ s then (⊤ : MeasurableSpace Bool) else ⊥) ≤
         if (1 / 2 : ℝ) ≤ t then ⊤ else ⊥
       split_ifs with hs ht ht <;>
         first | exact le_rfl | exact bot_le | exact (ht (hs.trans hst)).elim,
     fun t ↦ by split_ifs <;> exact le_top⟩
  let K : ℝ → ℤ → ℝ := fun _ _ ↦ 1
  let K' : ℝ → ℤ → ℝ := fun _ _ ↦ 0
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let M : ℝ → ℤ → Bool → ℝ := fun t _ b ↦ if (1 / 2 : ℝ) ≤ t then sgn b else 0
  let V : ℝ → Bool → ℝ := fun _ _ ↦ 2
  let J : Bool → ℝ := fun _ ↦ 1
  refine ⟨μ, ℱ, K, K', M, V, J, inferInstance, fun r ↦ ?_⟩
  have hval : ∀ b : Bool,
      |pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K' (fun t y ↦ M t y b)| = 1 := fun b ↦ by
    simp only [pathwiseKernelIntegral_def, Finset.sum_singleton, K, K', zero_mul,
      intervalIntegral.integral_zero, sub_zero, one_mul]
    cases b <;> norm_num [M, sgn]
  have h1_pos : 0 < ∫ ω, |pathwiseKernelIntegral 0 1 ({0} : Finset ℤ) K K'
      (fun t y ↦ M t y ω)| ^ (2 * 2 ^ r) ∂μ := by
    simp_rw [hval, one_pow]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  have hJ_pos : 0 < ∫ ω, J ω ^ (2 * 2 ^ r) ∂μ := by
    simp_rw [show ∀ ω, J ω ^ (2 * 2 ^ r) = 1 by intro; dsimp only [J]; norm_num]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  refine ⟨h1_pos, hJ_pos, ?_⟩
  have hM_asm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Finset ℤ),
      AEStronglyMeasurable[ℱ t] (M t y) μ := fun t _ _ _ ↦ by
    by_cases ht : (1 / 2 : ℝ) ≤ t
    · change AEStronglyMeasurable[ℱ t] (M t 0) μ
      rw [show M t 0 = sgn from funext fun _ ↦ ite_eq_left ht]
      exact (Measurable.aestronglyMeasurable fun _ _ ↦ by
        change MeasurableSet[if (1 / 2 : ℝ) ≤ t then ⊤ else ⊥] _; rw [ite_eq_left ht]; trivial)
    · change AEStronglyMeasurable[ℱ t] (M t 0) μ
      rw [show M t 0 = 0 from funext fun _ ↦ ite_eq_right ht]; exact aestronglyMeasurable_const
  have hM_lp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Finset ℤ), MemLp (M t y) (2 * 2 ^ r) μ :=
    fun t _ _ _ ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun b ↦ by
        rw [Real.norm_eq_abs]; dsimp only [M]
        split_ifs
        · cases b <;> norm_num [sgn]
        · norm_num)
  have hM_mg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → ∀ y ∈ ({0} : Finset ℤ),
      μ[M t y | ℱ s] =ᵐ[μ] M s y := fun s _ t _ hst _ _ ↦ by
    by_cases hs : (1 / 2 : ℝ) ≤ s
    · rw [show M t 0 = M s 0 from funext fun _ ↦ by
        dsimp only [M]; rw [ite_eq_left (hs.trans hst), ite_eq_left hs]]
      exact (condExp_of_stronglyMeasurable (ℱ.le s) (Measurable.stronglyMeasurable fun _ _ ↦ by
        change MeasurableSet[if (1 / 2 : ℝ) ≤ s then ⊤ else ⊥] _
        rw [ite_eq_left hs]; trivial) .of_finite).eventuallyEq
    · by_cases ht : (1 / 2 : ℝ) ≤ t
      · rw [show ℱ s = ⊥ from ite_eq_right hs,
          show M t 0 = sgn from funext fun _ ↦ ite_eq_left ht,
          show M s 0 = 0 from funext fun _ ↦ ite_eq_right hs, condExp_bot]
        have hmean : ∫ ω, sgn ω ∂μ = 0 := by
          simp only [μ, sgn, ProbabilityTheory.integral_bernoulliMeasure]; norm_num
        rw [hmean]; exact .of_forall fun _ ↦ rfl
      · rw [show M t 0 = 0 from funext fun _ ↦ ite_eq_right ht,
          show M s 0 = 0 from funext fun _ ↦ ite_eq_right hs, condExp_zero]
  have hros0 := integral_partialSups_dyadicKernelSum_dyadic_pow_le (by norm_num : (0 : ℝ) ≤ 1)
    ({0} : Finset ℤ) K V r 0 hM_asm hM_lp hM_mg
    (.of_forall fun _ ↦ intervalIntegrable_const)
    (.of_forall fun _ _ _ ↦ by dsimp only [V]; norm_num)
    (fun j _ ↦ by
      rw [show (fun ω ↦ ∫ u in dyadicGridPoint 0 1 0 j..dyadicGridPoint 0 1 0 (j + 1),
          V u ω) = fun _ ↦ (dyadicGridPoint 0 1 0 (j + 1) - dyadicGridPoint 0 1 0 j) * 2 by
        ext; simp [V]]
      exact aestronglyMeasurable_const)
    (by simp [V])
    (fun j hj ↦ by
      obtain rfl : j = 0 := by simpa using hj
      rw [dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_two_pow,
        show (fun ω ↦ (∑ y ∈ ({0} : Finset ℤ), K 0 y * (M 1 y ω - M 0 y ω)) ^ 2) =
            fun _ ↦ (1 : ℝ) by
          ext b; simp [K, M]; cases b <;> norm_num [sgn],
        show (fun ω ↦ ∫ u in (0 : ℝ)..1, V u ω) = fun _ ↦ (2 : ℝ) by ext; simp [V],
        condExp_const (ℱ.le 0), condExp_const (ℱ.le 0)]
      exact .of_forall fun _ ↦ by norm_num)
  have hL_eq : ∀ b : Bool, partialSups
      (fun k ω' ↦ |dyadicKernelSum 0 1 0 ({0} : Finset ℤ) K (fun t y ↦ M t y ω') k|)
      (2 ^ 0) b = 1 := fun b ↦ by
    rw [partialSups_abs_eq_sup'_Iic]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk : k ≤ 1) with rfl | rfl
      · simp
      · rw [dyadicKernelSum_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
          dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_two_pow]
        dsimp only [K, M]; cases b <;> norm_num [sgn]
    · have h1 := Finset.le_sup'
        (fun k ↦ |dyadicKernelSum 0 1 0 ({0} : Finset ℤ) K (fun t y ↦ M t y b) k|)
        (by decide : (1 : ℕ) ∈ Finset.Iic (2 ^ 0))
      have hs1 : |dyadicKernelSum 0 1 0 ({0} : Finset ℤ) K (fun t y ↦ M t y b) 1| = 1 := by
        rw [dyadicKernelSum_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
          dyadicGridPoint_zero, show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_two_pow]
        dsimp only [K, M]; cases b <;> norm_num [sgn]
      linarith
  have hM_eq : ∀ b : Bool, (((Finset.range (2 ^ 0)).sup fun j ↦
      ‖∑ y ∈ ({0} : Finset ℤ), K (dyadicGridPoint 0 1 0 j) y *
        (M (dyadicGridPoint 0 1 0 (j + 1)) y b - M (dyadicGridPoint 0 1 0 j) y b)‖₊ : ℝ≥0) :
      ℝ) = 1 := fun b ↦ by
    simp [dyadicGridPoint_def, K, M]; cases b <;> norm_num [sgn]
  simp_rw [hL_eq, hM_eq, hval, one_pow] at hros0 ⊢
  simpa [J] using hros0

end Witnesses

end ProbabilityTheory.DiscreteHeat
