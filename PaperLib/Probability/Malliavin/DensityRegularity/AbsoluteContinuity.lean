module

public import PaperLib.Probability.Malliavin.DensityRegularity.CameronMartin
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Integration-by-Parts Absolute Continuity Criterion and Malliavin Density Regularity

This module develops the general integration-by-parts criterion yielding Lipschitz cumulative
distribution functions, global Borel domination by Lebesgue measure, and almost-everywhere bounded
Radon–Nikodym densities for real probability laws on arbitrary probability spaces, and specializes
it to smooth polynomial-growth Gaussian observables satisfying a uniform Malliavin gradient lower
bound alongside nontrivial positive and degenerate negative witnesses.

## Main declarations

- `ProbabilityTheory.measureReal_map_Ioc_le_of_abs_integral_deriv_le`,
  `ProbabilityTheory.map_Ioc_le_mul_volume_of_abs_integral_deriv_le`,
  `ProbabilityTheory.lipschitzWith_cdf_map_of_abs_integral_deriv_le`,
  `ProbabilityTheory.map_apply_le_mul_volume_of_abs_integral_deriv_le`,
  `ProbabilityTheory.absolutelyContinuous_map_of_abs_integral_deriv_le`,
  `ProbabilityTheory.rnDeriv_map_le_of_abs_integral_deriv_le`,
  `ProbabilityTheory.absolutelyContinuous_and_rnDeriv_le_of_sSup_deriv_bound`,
  `ProbabilityTheory.absolutelyContinuous_and_lipschitzWith_cdf_of_ibp_weight`: general
  integration-by-parts absolute continuity criterion on an arbitrary probability space, with
  supremum-norm and $L^1(P)$-weight specializations.
- `ProbabilityTheory.absolutelyContinuous_map_of_malliavinGradSq_ge`,
  `ProbabilityTheory.lipschitzWith_cdf_map_of_malliavinGradSq_ge`,
  `ProbabilityTheory.rnDeriv_map_le_of_malliavinGradSq_ge`,
  `ProbabilityTheory.exists_isAdmissibleObservable_malliavinGradSq_ge_and_absolutelyContinuous`,
  `ProbabilityTheory.not_absolutelyContinuous_map_const_pi_gaussianReal`,
  `ProbabilityTheory.exists_isAdmissibleObservable_not_absolutelyContinuous_map`: Malliavin density
  regularity under uniform gradient nondegeneracy alongside nontrivial positive and degenerate
  negative witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace ProbabilityTheory

section AbsoluteContinuityCriterion

private noncomputable def iocBump (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) * (n : ℝ)) * (1 - Real.smoothTransition ((t - b) * (n : ℝ)))

private lemma contDiff_iocBump (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (iocBump a b n) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))

private lemma iocBump_mem_Icc (a b : ℝ) (n : ℕ) (t : ℝ) : iocBump a b n t ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))).trans
      (by linarith [Real.smoothTransition.nonneg ((t - b) * (n : ℝ))])⟩

private lemma iocBump_eq_zero_of_le {a b : ℝ} (n : ℕ) {t : ℝ} (ht : t ≤ a) :
    iocBump a b n t = 0 := by
  rw [iocBump, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) n.cast_nonneg), zero_mul]

private lemma iocBump_eq_zero_of_ge {a b : ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : b + 1 / (n : ℝ) ≤ t) : iocBump a b n t = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 1 ≤ (t - b) * (n : ℝ) := by
    calc (1 : ℝ) = (1 / (n : ℝ)) * (n : ℝ) := by field_simp
      _ ≤ (t - b) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  rw [iocBump, Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]

private lemma tendsto_iocBump_indicator {a b : ℝ} (t : ℝ) :
    Tendsto (fun n : ℕ ↦ iocBump a b (n + 1) t) atTop (𝓝 ((Ioc a b).indicator 1 t)) := by
  by_cases ht1 : t ≤ a
  · simp only [indicator_of_notMem (fun h : t ∈ Ioc a b ↦ not_lt_of_ge ht1 h.1),
      iocBump_eq_zero_of_le _ ht1, tendsto_const_nhds]
  · push Not at ht1
    by_cases ht2 : t ≤ b
    · have hmem : t ∈ Ioc a b := ⟨ht1, ht2⟩
      rw [indicator_of_mem hmem, Pi.one_apply]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - a))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have h1 : 1 ≤ (t - a) * ((n + 1 : ℕ) : ℝ) :=
        le_of_lt ((div_lt_iff₀' (sub_pos.mpr ht1)).mp
          (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)))
      have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht2) ((n + 1).cast_nonneg)
      dsimp only
      rw [iocBump, Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos h2]; ring
    · push Not at ht2
      rw [indicator_of_notMem (fun h : t ∈ Ioc a b ↦ not_le_of_gt ht2 h.2)]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - b))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hinv : 1 / ((n + 1 : ℕ) : ℝ) < t - b := (div_lt_iff₀ hn1_pos).mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr ht2)).mp
          (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)))
      exact (iocBump_eq_zero_of_ge (Nat.succ_pos n) (by linarith)).symm

private noncomputable def iocPrim (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ := ∫ t in a..y, iocBump a b n t

private lemma hasDerivAt_iocPrim (a b : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (iocPrim a b n) (iocBump a b n y) y :=
  ((contDiff_iocBump a b n).continuous.integral_hasStrictDerivAt a y).hasDerivAt

private lemma contDiff_iocPrim (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (iocPrim a b n) :=
  contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_iocPrim a b n y).differentiableAt,
    (funext fun y ↦ (hasDerivAt_iocPrim a b n y).deriv) ▸ contDiff_iocBump a b n⟩

private lemma iocPrim_mem_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    iocPrim a b n y ∈ Icc 0 (b - a + 1 / (n : ℝ)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (iocBump a b n) volume u v :=
    fun u v ↦ (contDiff_iocBump a b n).continuous.intervalIntegrable u v
  have hm : Monotone (iocPrim a b n) := fun u v huv ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a u) (hint u v)
    have hnn : 0 ≤ ∫ t in u..v, iocBump a b n t :=
      intervalIntegral.integral_nonneg huv fun t _ ↦ (iocBump_mem_Icc a b n t).1
    change ∫ t in a..u, iocBump a b n t ≤ ∫ t in a..v, iocBump a b n t; linarith
  constructor
  · rcases le_or_gt y a with hya | hay
    · have heq : EqOn (iocBump a b n) (fun _ ↦ 0) (uIcc y a) := fun _ ht ↦
        iocBump_eq_zero_of_le n ((uIcc_of_le hya ▸ ht).2)
      rw [iocPrim, intervalIntegral.integral_symm, intervalIntegral.integral_congr heq,
        intervalIntegral.integral_zero, neg_zero]
    · exact (show iocPrim a b n a = 0 by simp [iocPrim]) ▸ hm hay.le
  · let B := b + 1 / (n : ℝ)
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have haB : a ≤ B := by dsimp [B]; linarith
    have hleB : iocPrim a b n y ≤ iocPrim a b n B := by
      rcases le_or_gt y B with hyB | hBy
      · exact hm hyB
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a B) (hint B y)
        have heq : EqOn (iocBump a b n) (fun _ ↦ 0) (uIcc B y) := fun _ ht ↦
          iocBump_eq_zero_of_ge hn ((uIcc_of_le hBy.le ▸ ht).1)
        have htail : ∫ t in B..y, iocBump a b n t = 0 := by
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
        change ∫ t in a..y, iocBump a b n t ≤ ∫ t in a..B, iocBump a b n t; linarith
    exact hleB.trans <| (intervalIntegral.integral_mono_on haB (hint a B)
      (continuous_const.intervalIntegrable a B) fun t _ ↦ (iocBump_mem_Icc a b n t).2).trans_eq
      (by simp [B]; ring)

private noncomputable def scaleCutoff (k : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (2 - y / ((k + 1 : ℕ) : ℝ)) *
    Real.smoothTransition (2 + y / ((k + 1 : ℕ) : ℝ))

private lemma contDiff_scaleCutoff (k : ℕ) : ContDiff ℝ ∞ (scaleCutoff k) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _)))

private lemma hasCompactSupport_scaleCutoff (k : ℕ) : HasCompactSupport (scaleCutoff k) := by
  let R : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun y hy ↦ ?_
  rw [Function.mem_support] at hy; by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rcases hnot with hlt | hgt
  · have hdiv : y / ((k + 1 : ℕ) : ℝ) < -2 :=
      (div_lt_iff₀ hk_pos).mpr (by dsimp [R] at hlt; linarith)
    have h2 : 2 + y / ((k + 1 : ℕ) : ℝ) ≤ 0 := by linarith
    exact hy (by rw [scaleCutoff, Real.smoothTransition.zero_of_nonpos h2, mul_zero])
  · have hdiv : 2 < y / ((k + 1 : ℕ) : ℝ) :=
      (lt_div_iff₀ hk_pos).mpr (by dsimp [R] at hgt; linarith)
    have h1 : 2 - y / ((k + 1 : ℕ) : ℝ) ≤ 0 := by linarith
    exact hy (by rw [scaleCutoff, Real.smoothTransition.zero_of_nonpos h1, zero_mul])

private lemma scaleCutoff_mem_Icc (k : ℕ) (y : ℝ) : scaleCutoff k y ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans
      (by simpa only [one_mul] using Real.smoothTransition.le_one (2 + y / ((k + 1 : ℕ) : ℝ)))⟩

private lemma scaleCutoff_eq_one_of_abs_le {k : ℕ} {y : ℝ} (hy : |y| ≤ ((k + 1 : ℕ) : ℝ)) :
    scaleCutoff k y = 1 := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [abs_le] at hy
  have h1 := (div_le_one hk_pos).mpr hy.2
  have h2 : -1 ≤ y / ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
  rw [scaleCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma tendsto_scaleCutoff_one (y : ℝ) :
    Tendsto (fun k : ℕ ↦ scaleCutoff k y) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt |y|
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦
    (scaleCutoff_eq_one_of_abs_le (hK.le.trans (by exact_mod_cast Nat.le_succ_of_le hk))).symm⟩)

private lemma exists_deriv_scaleCutoff_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (y : ℝ), |deriv (scaleCutoff k) y| ≤ M / ((k + 1 : ℕ) : ℝ) := by
  have hc0 : ContDiff ℝ ∞ (scaleCutoff 0) := contDiff_scaleCutoff 0
  obtain ⟨B, hB⟩ := (hasCompactSupport_scaleCutoff 0).deriv.exists_bound_of_continuous
    (hc0.continuous_deriv (by simp))
  let M := max B 0
  refine ⟨M, le_max_right B 0, fun k y ↦ ?_⟩
  have hscale : scaleCutoff k = fun z ↦ scaleCutoff 0 (z / ((k + 1 : ℕ) : ℝ)) := by
    ext z; simp [scaleCutoff]
  have hd : HasDerivAt (scaleCutoff k)
      (deriv (scaleCutoff 0) (y / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ))⁻¹) y := by
    rw [hscale]
    exact ((hc0.differentiable (by simp)) _).hasDerivAt.comp y
      (by simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const ((k + 1 : ℕ) : ℝ))
  rw [hd.deriv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ))⁻¹),
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (((Real.norm_eq_abs _).symm.trans_le (hB _)).trans (le_max_left B 0)) (by positivity)

/-- **Integration-by-parts half-open interval bound**: if $(\Omega, P)$ is a probability space,
$X : \Omega \to \mathbb{R}$ is measurable, and $|\int_\Omega \varphi'(X)\,dP| \le C M$ holds for
every $\varphi \in C_c^\infty(\mathbb{R})$ bounded by $|\varphi| \le M$ ($M \ge 0$), then
$(P.\mathrm{map}\,X).\mathrm{real}((a, b]) \le C (b - a)$ for all $a \le b$. -/
theorem measureReal_map_Ioc_le_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {C : ℝ}
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M)
    {a b : ℝ} (hab : a ≤ b) :
    (P.map X).real (Ioc a b) ≤ C * (b - a) := by
  let μ : Measure ℝ := P.map X
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨Mχ, hMχ_nn, hMχ_deriv⟩ := exists_deriv_scaleCutoff_bound
  have hstep_n : ∀ n : ℕ, ∫ y, iocBump a b (n + 1) y ∂μ ≤
      C * (b - a + 1 / ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
    let B_n : ℝ := b - a + 1 / ((n + 1 : ℕ) : ℝ)
    have hBn_nn : 0 ≤ B_n := by
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp [B_n]; linarith
    let φ_k : ℕ → ℝ → ℝ := fun k y ↦ scaleCutoff k y * iocPrim a b (n + 1) y
    have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ_k k) :=
      fun k ↦ (contDiff_scaleCutoff k).mul (contDiff_iocPrim a b (n + 1))
    have hφ_supp : ∀ k, HasCompactSupport (φ_k k) := fun k ↦
      (hasCompactSupport_scaleCutoff k).mul_right
    have hφ_bound : ∀ k y, |φ_k k y| ≤ B_n := fun k y ↦ by
      have hχ := scaleCutoff_mem_Icc k y; have hψ := iocPrim_mem_Icc hab (Nat.succ_pos n) y
      dsimp only [φ_k]; rw [abs_of_nonneg (mul_nonneg hχ.1 hψ.1)]
      exact (mul_le_mul hχ.2 hψ.2 hψ.1 zero_le_one).trans_eq (one_mul B_n)
    have hdφ : ∀ k y, deriv (φ_k k) y = deriv (scaleCutoff k) y * iocPrim a b (n + 1) y +
        scaleCutoff k y * iocBump a b (n + 1) y := fun k y ↦
      ((((contDiff_scaleCutoff k).differentiable (by simp)) y).hasDerivAt.mul
        (hasDerivAt_iocPrim a b (n + 1) y)).deriv
    have hbound_k : ∀ k : ℕ, ∫ y, deriv (φ_k k) y ∂μ ≤ C * B_n := fun k ↦ by
      rw [integral_map hX.aemeasurable
        (((hφ_cd k).continuous_deriv (by simp)).aestronglyMeasurable)]
      exact (le_abs_self _).trans (hibp (φ_k k) (hφ_cd k) (hφ_supp k) B_n hBn_nn (hφ_bound k))
    have htend_k : Tendsto (fun k : ℕ ↦ ∫ y, deriv (φ_k k) y ∂μ) atTop
        (𝓝 (∫ y, iocBump a b (n + 1) y ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mχ * B_n + 1)
        (fun k ↦ ((hφ_cd k).continuous_deriv (by simp)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
      · rw [Real.norm_eq_abs, hdφ k y]
        have hχ := scaleCutoff_mem_Icc k y; have hψ := iocPrim_mem_Icc hab (Nat.succ_pos n) y
        have hdχ := (hMχ_deriv k y).trans (div_le_self hMχ_nn (by exact_mod_cast Nat.succ_pos k))
        have hg := iocBump_mem_Icc a b (n + 1) y
        calc _ ≤ |deriv (scaleCutoff k) y| * |iocPrim a b (n + 1) y| +
              |scaleCutoff k y| * |iocBump a b (n + 1) y| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ Mχ * B_n + 1 * 1 := by
              rw [abs_of_nonneg hψ.1, abs_of_nonneg hχ.1, abs_of_nonneg hg.1]
              exact add_le_add (mul_le_mul hdχ hψ.2 hψ.1 hMχ_nn)
                (mul_le_mul hχ.2 hg.2 hg.1 zero_le_one)
          _ = Mχ * B_n + 1 := by ring
      · simp_rw [hdφ _ y]
        have ht1 : Tendsto (fun k : ℕ ↦ deriv (scaleCutoff k) y * iocPrim a b (n + 1) y)
            atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun k ↦ ?_)
            ((tendsto_const_div_atTop_nhds_zero_nat (Mχ * B_n)).comp (tendsto_add_atTop_nat 1))
          have hψ := iocPrim_mem_Icc hab (Nat.succ_pos n) y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ.1]
          dsimp only [Function.comp_apply]
          exact (mul_le_mul (hMχ_deriv k y) hψ.2 hψ.1 (by positivity)).trans_eq
            (div_mul_eq_mul_div Mχ _ B_n)
        have ht2 : Tendsto (fun k : ℕ ↦ scaleCutoff k y * iocBump a b (n + 1) y)
            atTop (𝓝 (iocBump a b (n + 1) y)) := by
          simpa only [one_mul] using (tendsto_scaleCutoff_one y).mul tendsto_const_nhds
        simpa only [zero_add] using ht1.add ht2
    exact le_of_tendsto htend_k (Eventually.of_forall hbound_k)
  have htend_n : Tendsto (fun n : ℕ ↦ ∫ y, iocBump a b (n + 1) y ∂μ) atTop
      (𝓝 (∫ y, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (contDiff_iocBump a b (n + 1)).continuous.aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (iocBump_mem_Icc a b (n + 1) y).1]
        exact (iocBump_mem_Icc a b (n + 1) y).2)
      (ae_of_all _ fun y ↦ tendsto_iocBump_indicator y)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ C * (b - a + 1 / ((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 (C * (b - a))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
    simpa only [add_zero] using (tendsto_const_nhds.add h0).const_mul C
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_Ioc]
  exact le_of_tendsto_of_tendsto htend_n hrhs_tend (Eventually.of_forall hstep_n)

/-- Half-open interval measure domination $(P.\mathrm{map}\,X)((a, b]) \le C\,\mathrm{vol}((a, b])$
in $[0, \infty]$ under the integration-by-parts derivative bound. -/
theorem map_Ioc_le_mul_volume_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M)
    {a b : ℝ} (hab : a ≤ b) :
    (P.map X) (Ioc a b) ≤ ENNReal.ofReal C * volume (Ioc a b) := by
  have hprob : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hC,
    ← ofReal_measureReal (measure_ne_top (P.map X) (Ioc a b))]
  exact ENNReal.ofReal_le_ofReal (measureReal_map_Ioc_le_of_abs_integral_deriv_le hX hibp hab)

/-- **Lipschitz cumulative distribution function from integration by parts**: under the
$C_c^\infty(\mathbb{R})$ derivative bound $|\int \varphi'(X)\,dP| \le C M$, `cdf (P.map X)` is
$C$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_cdf_map_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M) :
    LipschitzWith (Real.toNNReal C) (cdf (P.map X)) := by
  set μ : Measure ℝ := P.map X
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [lipschitzWith_iff_dist_le_mul]
  have hle : ∀ a b : ℝ, a ≤ b → cdf μ b - cdf μ a ≤ C * (b - a) := fun a b hab ↦ by
    have hdisj : Disjoint (Iic a) (Ioc a b) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hcdf_diff : cdf μ b - cdf μ a = μ.real (Ioc a b) := by
      rw [cdf_eq_real μ b, cdf_eq_real μ a, ← Iic_union_Ioc_eq_Iic hab,
        measureReal_union hdisj measurableSet_Ioc (measure_ne_top μ _) (measure_ne_top μ _)]
      ring
    exact hcdf_diff ▸ measureReal_map_Ioc_le_of_abs_integral_deriv_le hX hibp hab
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC]
  rcases le_total x y with hxy | hyx
  · rw [← abs_neg (cdf μ x - cdf μ y), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hxy)),
      ← abs_neg (x - y), neg_sub, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

private lemma measure_le_smul_volume_of_lipschitz_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C) (hlip : LipschitzWith (Real.toNNReal C) (cdf μ)) (B : Set ℝ) :
    μ B ≤ ENNReal.ofReal C * volume B := by
  let g : StieltjesFunction ℝ :=
    { toFun := fun x ↦ C * x - cdf μ x
      mono' := fun a b hab ↦ by
        have hd := hlip.dist_le_mul b a
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC,
          abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hab)),
          abs_of_nonneg (sub_nonneg.mpr hab)] at hd
        linarith
      right_continuous' := fun x ↦
        (continuous_const.mul continuous_id).continuousWithinAt.sub ((cdf μ).right_continuous x) }
  have hsum : cdf μ + g = Real.toNNReal C • StieltjesFunction.id := by
    ext x; change cdf μ x + (C * x - cdf μ x) = (Real.toNNReal C : ℝ) * x
    rw [Real.coe_toNNReal C hC]; ring
  have hmeas : (cdf μ).measure + g.measure = (Real.toNNReal C • StieltjesFunction.id).measure := by
    rw [← StieltjesFunction.measure_add, hsum]
  rw [ProbabilityTheory.measure_cdf μ, StieltjesFunction.measure_smul,
    ← Real.volume_eq_stieltjes_id] at hmeas
  calc μ B ≤ (μ + g.measure) B := Measure.le_add_right le_rfl B
    _ = (Real.toNNReal C • (volume : Measure ℝ)) B := by rw [hmeas]
    _ = ENNReal.ofReal C * volume B := by simp [ENNReal.ofReal]

/-- **Global Borel measure domination from integration by parts**: for every $B \subseteq
\mathbb{R}$, $(P.\mathrm{map}\,X)(B) \le C\,\mathrm{vol}(B)$ in $[0, \infty]$. -/
theorem map_apply_le_mul_volume_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M)
    (B : Set ℝ) :
    (P.map X) B ≤ ENNReal.ofReal C * volume B := by
  have hprob : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact measure_le_smul_volume_of_lipschitz_cdf hC
    (lipschitzWith_cdf_map_of_abs_integral_deriv_le hX hC hibp) B

/-- **Integration-by-parts absolute continuity criterion**: under the $C_c^\infty(\mathbb{R})$
derivative bound, $P.\mathrm{map}\,X \ll \mathrm{volume}$. -/
theorem absolutelyContinuous_map_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M) :
    P.map X ≪ volume :=
  Measure.absolutelyContinuous_of_le_smul
    (fun B ↦ map_apply_le_mul_volume_of_abs_integral_deriv_le hX hC hibp B)

/-- **Radon–Nikodym density bound from integration by parts**: under the $C_c^\infty(\mathbb{R})$
derivative bound, $(P.\mathrm{map}\,X).\mathrm{rnDeriv}\,\mathrm{volume} \le C$ a.e. -/
theorem rnDeriv_map_le_of_abs_integral_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M) :
    (P.map X).rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal C := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((P.map X).measurable_rnDeriv volume)
    fun s _ _ ↦ ?_
  calc ∫⁻ x in s, (P.map X).rnDeriv volume x ∂volume
      ≤ (P.map X) s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ ENNReal.ofReal C * volume s := map_apply_le_mul_volume_of_abs_integral_deriv_le hX hC hibp s
    _ = ∫⁻ _ in s, ENNReal.ofReal C ∂volume := by simp

/-- Supremum-norm formulation of the integration-by-parts absolute continuity and bounded-density
criterion using `sSup (Set.range fun y ↦ |φ y|)`. -/
theorem absolutelyContinuous_and_rnDeriv_le_of_sSup_deriv_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      |(∫ z, deriv φ (X z) ∂P)| ≤ C * sSup (Set.range fun y ↦ |φ y|)) :
    LipschitzWith (Real.toNNReal C) (cdf (P.map X)) ∧
      (∀ B : Set ℝ, (P.map X) B ≤ ENNReal.ofReal C * volume B) ∧
      P.map X ≪ volume ∧
      (P.map X).rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal C := by
  have hibpM : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M :=
    fun φ hcd hsupp M _ hbound ↦ (hibp φ hcd hsupp).trans (mul_le_mul_of_nonneg_left
      (csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hbound y)) hC)
  exact ⟨lipschitzWith_cdf_map_of_abs_integral_deriv_le hX hC hibpM,
    map_apply_le_mul_volume_of_abs_integral_deriv_le hX hC hibpM,
    absolutelyContinuous_map_of_abs_integral_deriv_le hX hC hibpM,
    rnDeriv_map_le_of_abs_integral_deriv_le hX hC hibpM⟩

/-- $L^1(P)$ integration-by-parts weight criterion: if $H \in L^1(P)$ satisfies
$\int_\Omega \varphi'(X)\,dP = \int_\Omega \varphi(X)\,H\,dP$ for all $\varphi \in
C_c^\infty(\mathbb{R})$, then $P.\mathrm{map}\,X$ has $\lVert H \rVert_{L^1(P)}$-Lipschitz CDF and
is absolutely continuous with respect to `volume` with density bounded a.e. by $\int |H|\,dP$. -/
theorem absolutelyContinuous_and_lipschitzWith_cdf_of_ibp_weight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X H : Ω → ℝ} (hX : Measurable X)
    (hH : Integrable H P)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, deriv φ (X z) ∂P = ∫ z, φ (X z) * H z ∂P) :
    let C := ∫ z, |H z| ∂P
    LipschitzWith (Real.toNNReal C) (cdf (P.map X)) ∧
      (∀ B : Set ℝ, (P.map X) B ≤ ENNReal.ofReal C * volume B) ∧
      P.map X ≪ volume ∧
      (P.map X).rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal C := by
  intro C
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hibpM : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ M ≥ 0, (∀ y, |φ y| ≤ M) → |(∫ z, deriv φ (X z) ∂P)| ≤ C * M :=
    fun φ hcd hsupp M _ hbound ↦ by
      rw [hibp φ hcd hsupp]
      have hint_prod : Integrable (fun z ↦ φ (X z) * H z) P :=
        (hH.abs.const_mul M).mono'
          ((hcd.continuous.measurable.comp hX).aestronglyMeasurable.mul hH.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hbound (X z)) (abs_nonneg _))
      calc |(∫ z, φ (X z) * H z ∂P)| ≤ ∫ z, |φ (X z) * H z| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ z, M * |H z| ∂P := integral_mono hint_prod.abs (hH.abs.const_mul M) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbound (X z)) (abs_nonneg _)
        _ = C * M := by rw [integral_const_mul, mul_comm]
  exact ⟨lipschitzWith_cdf_map_of_abs_integral_deriv_le hX hC hibpM,
    map_apply_le_mul_volume_of_abs_integral_deriv_le hX hC hibpM,
    absolutelyContinuous_map_of_abs_integral_deriv_le hX hC hibpM,
    rnDeriv_map_le_of_abs_integral_deriv_le hX hC hibpM⟩

end AbsoluteContinuityCriterion

section MalliavinDensityConsequences

private lemma malliavin_law_regularity_of_gradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x, c ≤ malliavinGradSq F x) :
    let C := ∫ x, |malliavinIBPWeight F (fun _ ↦ 1) x| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    LipschitzWith (Real.toNNReal C) (cdf ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F)) ∧
      (∀ B : Set ℝ, ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F) B ≤
        ENNReal.ofReal C * volume B) ∧
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F ≪ volume ∧
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F).rnDeriv volume ≤ᵐ[volume]
        fun _ ↦ ENNReal.ofReal C := by
  refine absolutelyContinuous_and_lipschitzWith_cdf_of_ibp_weight hF.contDiff.continuous.measurable
    (integrable_malliavinIBPWeight_of_malliavinGradSq_ge hF (isAdmissibleObservable_const 1) hc hge)
    fun φ hφ hsupp ↦ ?_
  have hibp := integral_deriv_comp_mul_eq_of_malliavinGradSq_ge hF (isAdmissibleObservable_const 1)
    hc hge (hφ.of_le (by simp))
    (by simpa only [Real.norm_eq_abs] using
      hsupp.deriv.exists_bound_of_continuous (hφ.continuous_deriv (by simp)))
  simpa only [mul_one] using hibp

/-- **Malliavin absolute continuity theorem under uniform gradient nondegeneracy**: if $F \in
\mathcal{P}^\infty(\iota \to \mathbb{R})$ satisfies $\sigma_F^2(x) \ge c > 0$ everywhere, then
$F_\# \gamma^\iota \ll \mathrm{volume}$. -/
theorem absolutelyContinuous_map_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x, c ≤ malliavinGradSq F x) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F ≪ volume :=
  (malliavin_law_regularity_of_gradSq_ge hF hc hge).2.2.1

/-- **Lipschitz CDF under uniform Malliavin gradient nondegeneracy**: if $F \in
\mathcal{P}^\infty(\iota \to \mathbb{R})$ satisfies $\sigma_F^2(x) \ge c > 0$ everywhere, then
`cdf (γ^ι.map F)` is $\lVert H(F, 1) \rVert_{L^1(\gamma^\iota)}$-Lipschitz. -/
theorem lipschitzWith_cdf_map_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x, c ≤ malliavinGradSq F x) :
    LipschitzWith
      (Real.toNNReal
        (∫ x, |malliavinIBPWeight F (fun _ ↦ 1) x| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)))
      (cdf ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F)) :=
  (malliavin_law_regularity_of_gradSq_ge hF hc hge).1

/-- Almost-everywhere Radon–Nikodym density bound for $F_\# \gamma^\iota$ by
$\int |H(F, 1)|\,d\gamma^\iota$ under uniform Malliavin gradient nondegeneracy $\sigma_F^2(x) \ge c
> 0$. -/
theorem rnDeriv_map_le_of_malliavinGradSq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x, c ≤ malliavinGradSq F x) :
    ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F).rnDeriv volume ≤ᵐ[volume]
      fun _ ↦ ENNReal.ofReal
        (∫ x, |malliavinIBPWeight F (fun _ ↦ 1) x| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :=
  (malliavin_law_regularity_of_gradSq_ge hF hc hge).2.2.2

/-- **Positive non-vacuity witness**: on any nonempty finite index set $\iota$ (where $\iota \to
\mathbb{R}$ is `[Nontrivial]`), coordinate evaluation $x \mapsto x_{i_0}$ is an admissible
observable with $\sigma_F^2 \equiv 1 \ge 1$ whose law under $\gamma^\iota$ is absolutely continuous
with respect to Lebesgue measure. -/
theorem exists_isAdmissibleObservable_malliavinGradSq_ge_and_absolutelyContinuous
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ F : (ι → ℝ) → ℝ, IsAdmissibleObservable F ∧ (∀ x, 1 ≤ malliavinGradSq F x) ∧
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F ≪ volume := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hge : ∀ x : ι → ℝ, 1 ≤ malliavinGradSq (fun y : ι → ℝ ↦ y i₀) x := fun x ↦ by
    rw [malliavinGradSq_apply]
    have hle := Finset.single_le_sum
      (f := fun i : ι ↦ (coordPartial i (fun y : ι → ℝ ↦ y i₀) x) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have h1 : (coordPartial i₀ (fun y : ι → ℝ ↦ y i₀) x) ^ 2 = 1 := by simp
    rwa [h1] at hle
  exact ⟨fun y ↦ y i₀, isAdmissibleObservable_eval i₀, hge,
    absolutelyContinuous_map_of_malliavinGradSq_ge (isAdmissibleObservable_eval i₀)
      zero_lt_one hge⟩

/-- **Degeneracy obstruction**: for every constant observable $x \mapsto c_0$ on $\iota \to
\mathbb{R}$, the pushforward law $(x \mapsto c_0)_\# \gamma^\iota = \delta_{c_0}$ fails to be
absolutely continuous with respect to one-dimensional Lebesgue measure `volume`. -/
theorem not_absolutelyContinuous_map_const_pi_gaussianReal
    (ι : Type*) [Fintype ι] (c₀ : ℝ) :
    ¬ ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun _ : ι → ℝ ↦ c₀) ≪ volume) := by
  intro hac
  have hmap := hac (Real.volume_singleton (a := c₀))
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (mem_singleton c₀)]
    at hmap
  exact one_ne_zero hmap

/-- **Negative non-tautology witness**: on any finite index set $\iota$, there exists $F \in
\mathcal{P}^\infty(\iota \to \mathbb{R})$ whose law under $\gamma^\iota$ is not absolutely
continuous with respect to `volume`. -/
theorem exists_isAdmissibleObservable_not_absolutelyContinuous_map
    (ι : Type*) [Fintype ι] :
    ∃ F : (ι → ℝ) → ℝ, IsAdmissibleObservable F ∧
      ¬ ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map F ≪ volume) :=
  ⟨fun _ ↦ 0, isAdmissibleObservable_const 0,
    not_absolutelyContinuous_map_const_pi_gaussianReal ι 0⟩

end MalliavinDensityConsequences

end ProbabilityTheory
