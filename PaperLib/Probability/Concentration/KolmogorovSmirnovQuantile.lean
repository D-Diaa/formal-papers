/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy

/-!
# Dvoretzky–Kiefer–Wolfowitz Concentration Inequality and Quantile Inversion

This module establishes the distribution-free $O(n^{-1/2})$ expected Kolmogorov–Smirnov
rate, the Dvoretzky–Kiefer–Wolfowitz sub-Gaussian tail inequality for empirical distributions
of i.i.d. real samples, deterministic quantile inversion under Kolmogorov–Smirnov closeness
and local CDF growth or Lebesgue density lower bounds, and concrete non-vacuity and sharpness
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `ProbabilityTheory.exists_integral_kolmogorovSmirnovDist_le_inv_sqrt`:
  universal $O(n^{-1/2})$ bound on $\mathbb{E}[D_{\mathrm{KS}}(\hat{P}_n, Q)]$ for all
  Borel probability measures $Q$ on $\mathbb{R}$.
- `ProbabilityTheory.exists_dvoretzkyKieferWolfowitz_tail`:
  distribution-free Dvoretzky–Kiefer–Wolfowitz sub-Gaussian tail inequality
  $Q^{\otimes n}(D_{\mathrm{KS}}(\hat{P}_n, Q) \ge t) \le K \exp(-n t^2 / 2)$ under product
  laws.
- `ProbabilityTheory.exists_dvoretzkyKieferWolfowitz_tail_iIndepFun`:
  general i.i.d. random-variable form of the Dvoretzky–Kiefer–Wolfowitz tail inequality.
- `ProbabilityTheory.abs_quantile_sub_le_of_kolmogorovSmirnovDist_le`:
  deterministic quantile stability bound $|q_P(b) - q_Q(b)| \le 2\Delta / c_0$ from
  $D_{\mathrm{KS}}(P, Q) \le \Delta$ and local linear growth of $F_Q$.
- `ProbabilityTheory.abs_quantile_sub_le_of_withDensity`:
  specialization of deterministic quantile inversion to measures with a local Lebesgue density
  lower bound $f \ge c_0$ around $q_Q(b)$.
- `ProbabilityTheory.abs_quantile_sub_le_gaussianReal`,
  `ProbabilityTheory.exists_uniform_quantile_stability_witness`,
  `ProbabilityTheory.exists_flatCdf_quantile_jump_witness`:
  standard Gaussian and uniform quantile stability witnesses and a flat-CDF jump counterexample
  demonstrating sharpness of the neighborhood radius threshold.

## References

- A. Dvoretzky, J. Kiefer, and J. Wolfowitz (1956), *Asymptotic Minimax Character of the Sample
  Distribution Function and of the Classical Multinomial Estimator*, The Annals of Mathematical
  Statistics **27**, no. 3, 642–669, `doi:10.1214/aoms/1177728174`.
- P. Massart (1990), *The Tight Constant in the Dvoretzky–Kiefer–Wolfowitz Inequality*, The Annals
  of Probability **18**, no. 3, 1269–1283, `doi:10.1214/aop/1176990746`.
- N. V. Smirnov (1948), *Table for Estimating the Goodness of Fit of Empirical Distributions*,
  The Annals of Mathematical Statistics **19**, no. 2, 279–281, `doi:10.1214/aoms/1177730256`.
- R. J. Serfling (1980), *Approximation Theorems of Mathematical Statistics*, John Wiley & Sons,
  `doi:10.1002/9780470316481`.
- G. R. Shorack and J. A. Wellner (2009), *Empirical Processes with Applications to Statistics*,
  Society for Industrial and Applied Mathematics, `doi:10.1137/1.9780898719017`.
- A. W. van der Vaart and J. A. Wellner (1996), *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer, `doi:10.1007/978-1-4757-2545-2`.

## Tags

Dvoretzky-Kiefer-Wolfowitz inequality, Kolmogorov-Smirnov distance, empirical distribution function,
quantile inversion, star discrepancy
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Expected Kolmogorov–Smirnov Distance $O(n^{-1/2})$ -/

section ExpectedKS

open NumberTheory.Discrepancy

private lemma ae_mem_Ioo_restrict_Icc :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma ae_ne_restrict_Icc (c : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ c :=
  ae_restrict_of_ae (ae_iff.mpr (by simp))

private lemma kolmogorovSmirnovDist_quantile_le_inv_mul_linfStarDiscrepancy
    (Q : Measure ℝ) (n : ℕ) [NeZero n] {u : Fin n → Fin 1 → ℝ}
    (hu_Ioo : ∀ k : Fin n, u k 0 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_ne : ∀ q : ℚ, ∀ k : Fin n, u k 0 ≠ cdf Q (q : ℝ)) :
    kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ Q.quantile (u k 0)) : Measure ℝ)
        Q ≤
      (n : ℝ)⁻¹ * linfStarDiscrepancy u := by
  rw [kolmogorovSmirnovDist_eq_sSup_rat]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  dsimp only
  let B : Set (Fin 1 → ℝ) := axisBox 0 (fun _ : Fin 1 ↦ cdf Q (q : ℝ))
  have hmem_iff : ∀ k : Fin n, Q.quantile (u k 0) ≤ (q : ℝ) ↔ u k ∈ B := by
    intro k
    rw [Measure.quantile_le_iff Q (hu_Ioo k).1 (hu_Ioo k).2]
    have hlt_iff : u k 0 ≤ cdf Q (q : ℝ) ↔ u k 0 < cdf Q (q : ℝ) :=
      ⟨fun hle ↦ lt_of_le_of_ne hle (hu_ne q k), le_of_lt⟩
    rw [hlt_iff, mem_axisBox, Fin.forall_fin_one]
    simp [(hu_Ioo k).1.le]
  have hind : (∑ k : Fin n, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (Q.quantile (u k 0))) =
      ∑ k : Fin n, B.indicator (1 : (Fin 1 → ℝ) → ℝ) (u k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Q.quantile (u k 0) ≤ (q : ℝ)
    · have hkB : u k ∈ B := (hmem_iff k).mp hk
      simp [hk, hkB]
    · have hkB : u k ∉ B := fun h ↦ hk ((hmem_iff k).mpr h)
      simp [hk, hkB]
  have hvol : volume.real B = cdf Q (q : ℝ) := by
    rw [volume_real_axisBox_zero (fun _ ↦ cdf_nonneg Q (q : ℝ)), Fintype.prod_unique]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiff :
      cdf (TauCeti.Probability.empiricalMeasureOfFintype
          (fun k ↦ Q.quantile (u k 0)) : Measure ℝ) (q : ℝ) - cdf Q (q : ℝ) =
        (n : ℝ)⁻¹ * localDiscrepancy u B := by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin, hind,
      ← cast_pointCount_eq_sum_indicator, localDiscrepancy_def, hvol]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact abs_localDiscrepancy_le_linfStarDiscrepancy u
    ⟨fun _ ↦ cdf_nonneg Q (q : ℝ), fun _ ↦ cdf_le_one Q (q : ℝ)⟩

/-- **Expected Kolmogorov–Smirnov rate $O(n^{-1/2})$**: there exists a universal constant $C > 0$
such that for every Borel probability measure $Q$ on $\mathbb{R}$ and every sample size $n \ge 1$,
$\mathbb{E}_{X \sim Q^{\otimes n}}[D_{\mathrm{KS}}(\hat{P}_X, Q)] \le C / \sqrt{n}$. -/
theorem exists_integral_kolmogorovSmirnovDist_le_inv_sqrt :
    ∃ C > 0, ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) [NeZero n],
      ∫ x : Fin n → ℝ,
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
        ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ C / Real.sqrt n := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_integral_linfStarDiscrepancy_le_sqrt 1
  refine ⟨C₁, hC₁_pos, fun Q _ n _ ↦ ?_⟩
  -- Step 1: Couple Q^n with the 1D uniform product via inverse transform sampling.
  let μ₀ : Measure (Fin 1 → ℝ) := uniformCubeMeasure 1
  let μn : Measure (Fin n → Fin 1 → ℝ) := Measure.pi fun _ : Fin n ↦ μ₀
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have heval0 : MeasurePreserving (fun z : Fin 1 → ℝ ↦ z 0) μ₀ ν₀ :=
    measurePreserving_eval (fun _ : Fin 1 ↦ ν₀) 0
  have hq_mp : MeasurePreserving Q.quantile ν₀ Q := by
    simpa only [ν₀, MeasureTheory.restrict_Ioo_eq_restrict_Icc] using
      Measure.measurePreserving_quantile Q
  have hg_mp : MeasurePreserving (fun z : Fin 1 → ℝ ↦ Q.quantile (z 0)) μ₀ Q :=
    hq_mp.comp heval0
  have hG_mp : MeasurePreserving (fun (u : Fin n → Fin 1 → ℝ) (k : Fin n) ↦ Q.quantile (u k 0))
      μn (Measure.pi fun _ : Fin n ↦ Q) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ μ₀) (fun _ : Fin n ↦ Q)
      (fun _ ↦ hg_mp)
  -- Step 2: Bound the quantile empirical KS distance a.e. by n⁻¹ * D_n^*(u).
  have hcoord_mp : ∀ k : Fin n, MeasurePreserving (fun u : Fin n → Fin 1 → ℝ ↦ u k 0) μn ν₀ :=
    fun k ↦ heval0.comp (measurePreserving_eval (fun _ : Fin n ↦ μ₀) k)
  have hae_Ioo : ∀ᵐ u ∂μn, ∀ k : Fin n, u k 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun k ↦ (hcoord_mp k).quasiMeasurePreserving.ae ae_mem_Ioo_restrict_Icc
  have hae_ne : ∀ᵐ u ∂μn, ∀ q : ℚ, ∀ k : Fin n, u k 0 ≠ cdf Q (q : ℝ) :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun k ↦
      (hcoord_mp k).quasiMeasurePreserving.ae (ae_ne_restrict_Icc (cdf Q (q : ℝ)))
  have hae_bound : ∀ᵐ u ∂μn,
      kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun k ↦ Q.quantile (u k 0)) : Measure ℝ) Q ≤
        (n : ℝ)⁻¹ * linfStarDiscrepancy u := by
    filter_upwards [hae_Ioo, hae_ne] with u hu_Ioo hu_ne
    exact kolmogorovSmirnovDist_quantile_le_inv_mul_linfStarDiscrepancy Q n hu_Ioo hu_ne
  -- Step 3: Integrate the a.e. bound and apply the O(√n) expected star discrepancy bound.
  have hmeas_q : Measurable (fun u : Fin n → Fin 1 → ℝ ↦
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ Q.quantile (u k 0)) : Measure ℝ)
        Q) :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
      (measurable_pi_iff.mpr fun k ↦
        (Measure.measurable_quantile Q).comp ((measurable_pi_apply 0).comp (measurable_pi_apply k)))
  have hint_lhs : Integrable (fun u : Fin n → Fin 1 → ℝ ↦
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ Q.quantile (u k 0)) : Measure ℝ)
        Q) μn := by
    refine Integrable.of_bound hmeas_q.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
    exact kolmogorovSmirnovDist_le_one _ _
  have hint_disc : Integrable (fun u : Fin n → Fin 1 → ℝ ↦ linfStarDiscrepancy u) μn := by
    refine Integrable.of_bound (measurable_linfStarDiscrepancy 1 n).aestronglyMeasurable (n : ℝ)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (linfStarDiscrepancy_nonneg _), linfStarDiscrepancy_eq_iSup_rat]
    refine ciSup_le fun q ↦ abs_localDiscrepancy_le _ ?_
    rw [volume_real_axisBox_zero fun i ↦ (ratVecCast_mem_Icc q).1 i]
    exact Finset.prod_le_one₀ (fun i _ ↦ (ratVecCast_mem_Icc q).1 i)
      (fun i _ ↦ (ratVecCast_mem_Icc q).2 i)
  have hφ_inj : Function.Injective (fun k : Fin n ↦ 0 + k.val + 1) := by
    intro k₁ k₂ h
    dsimp only at h
    exact Fin.ext (by omega)
  have hφ_mp : MeasurePreserving (fun (ω : ℕ → Fin 1 → ℝ) (k : Fin n) ↦ ω (0 + k.val + 1))
      (uniformCubeSeqMeasure 1) μn :=
    measurePreserving_comp_uniformCubeSeqMeasure 1 hφ_inj
  have hdisc_int : ∫ u : Fin n → Fin 1 → ℝ, linfStarDiscrepancy u ∂μn ≤
      C₁ * Real.sqrt (n : ℝ) := by
    rw [← hφ_mp.map_eq, integral_map hφ_mp.measurable.aemeasurable
      (measurable_linfStarDiscrepancy 1 n).aestronglyMeasurable]
    exact hC₁ 0 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc
    ∫ x : Fin n → ℝ,
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
        ∂(Measure.pi fun _ : Fin n ↦ Q)
      = ∫ u : Fin n → Fin 1 → ℝ,
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype
              (fun k ↦ Q.quantile (u k 0)) : Measure ℝ) Q ∂μn := by
        rw [← hG_mp.map_eq, integral_map hG_mp.measurable.aemeasurable
          (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).aestronglyMeasurable]
    _ ≤ ∫ u : Fin n → Fin 1 → ℝ, (n : ℝ)⁻¹ * linfStarDiscrepancy u ∂μn :=
        integral_mono_ae hint_lhs (hint_disc.const_mul _) hae_bound
    _ = (n : ℝ)⁻¹ * ∫ u : Fin n → Fin 1 → ℝ, linfStarDiscrepancy u ∂μn :=
        integral_const_mul _ _
    _ ≤ (n : ℝ)⁻¹ * (C₁ * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hdisc_int (inv_nonneg.mpr hn_pos.le)
    _ = C₁ / Real.sqrt (n : ℝ) := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        rw [inv_mul_eq_div, div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', mul_assoc,
          Real.mul_self_sqrt hn_pos.le]

end ExpectedKS

/-! ### 2. Distribution-Free Dvoretzky–Kiefer–Wolfowitz Tail Inequality -/

section DKWTail

/-- **Distribution-free Dvoretzky–Kiefer–Wolfowitz sub-Gaussian tail inequality**: there exists a
universal constant $K > 0$ such that for every Borel probability measure $Q$ on $\mathbb{R}$,
every sample size $n \ge 1$, and every $t \ge 0$,
$Q^{\otimes n}(\{x : D_{\mathrm{KS}}(\hat{P}_x, Q) \ge t\}) \le K \exp(-n t^2 / 2)$. -/
theorem exists_dvoretzkyKieferWolfowitz_tail :
    ∃ K > 0, ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) [NeZero n] {t : ℝ},
      0 ≤ t →
      (Measure.pi fun _ : Fin n ↦ Q).real
        {x : Fin n → ℝ | t ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
        K * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_integral_kolmogorovSmirnovDist_le_inv_sqrt
  refine ⟨2 * Real.exp (2 * C₁ ^ 2), by positivity, fun Q _ n _ t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases le_or_gt t (2 * C₁ / Real.sqrt n) with ht_le | ht_gt
  · -- Step 1: Handle small thresholds `t ≤ 2 * C₁ / √n` via the trivial probability bound `1`.
    have hprob_le : (Measure.pi fun _ : Fin n ↦ Q).real
        {x : Fin n → ℝ | t ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤ 1 :=
      measureReal_le_one
    have htsq : t ^ 2 ≤ 4 * C₁ ^ 2 / (n : ℝ) := by
      have h1 : t ^ 2 ≤ (2 * C₁ / Real.sqrt n) ^ 2 := sq_le_sq' (by linarith) ht_le
      have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc
        t ^ 2 ≤ (2 * C₁ / Real.sqrt n) ^ 2 := h1
        _ = 4 * C₁ ^ 2 / (Real.sqrt n) ^ 2 := by ring
        _ = 4 * C₁ ^ 2 / (n : ℝ) := by rw [hsq]
    have hexp_ge : 0 ≤ 2 * C₁ ^ 2 + (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) := by
      have hnt : (n : ℝ) * t ^ 2 ≤ 4 * C₁ ^ 2 := by
        calc
          (n : ℝ) * t ^ 2 ≤ (n : ℝ) * (4 * C₁ ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left htsq hn_pos.le
          _ = 4 * C₁ ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
      linarith
    have h1_le : 1 ≤ Real.exp (2 * C₁ ^ 2) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp hexp_ge
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) := Real.exp_pos _
    have hK_ge : Real.exp (2 * C₁ ^ 2) ≤ 2 * Real.exp (2 * C₁ ^ 2) := by
      linarith [Real.exp_pos (2 * C₁ ^ 2)]
    exact hprob_le.trans (h1_le.trans (mul_le_mul_of_nonneg_right hK_ge hexp_pos.le))
  · -- Step 2: For `t > 2 * C₁ / √n`, center around `E ≤ t / 2` and apply McDiarmid's bound.
    set E : ℝ := ∫ y : Fin n → ℝ,
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Q
      ∂(Measure.pi fun _ : Fin n ↦ Q)
    have hE_le : E ≤ C₁ / Real.sqrt n := hC₁ Q n
    have h2E_lt : 2 * E < t := by
      calc
        2 * E ≤ 2 * (C₁ / Real.sqrt n) := by linarith
        _ = 2 * C₁ / Real.sqrt n := by ring
        _ < t := ht_gt
    set ε : ℝ := t - E
    have hε_ge : t / 2 ≤ ε := by
      dsimp only [ε]
      linarith
    have hε_pos : 0 ≤ ε := by linarith
    have hsub : {x : Fin n → ℝ | t ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ⊆
        {x : Fin n → ℝ | ε ≤
          |kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q - E|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact (show ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q - E by
        dsimp only [ε]; linarith).trans (le_abs_self _)
    have hmcd := measureReal_abs_kolmogorovSmirnovDist_sub_ge_le (κ := Fin n) Q hε_pos
    rw [Fintype.card_fin] at hmcd
    have hεsq : t ^ 2 / 4 ≤ ε ^ 2 := by
      have h1 : (t / 2) ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) hε_ge
      linarith
    have hexp_le : -2 * (n : ℝ) * ε ^ 2 ≤ -(1 / 2 : ℝ) * (n : ℝ) * t ^ 2 := by
      nlinarith
    have h2_le : (2 : ℝ) ≤ 2 * Real.exp (2 * C₁ ^ 2) := by
      have h1 : 1 ≤ Real.exp (2 * C₁ ^ 2) := Real.one_le_exp (by positivity)
      linarith
    calc
      (Measure.pi fun _ : Fin n ↦ Q).real
          {x : Fin n → ℝ | t ≤
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
        ≤ (Measure.pi fun _ : Fin n ↦ Q).real
            {x : Fin n → ℝ | ε ≤
              |kolmogorovSmirnovDist
                (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q - E|} :=
          measureReal_mono hsub
      _ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := hmcd
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
      _ ≤ 2 * Real.exp (2 * C₁ ^ 2) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le

/-- **Dvoretzky–Kiefer–Wolfowitz tail inequality for i.i.d. random variables**: there exists a
universal constant $K > 0$ such that for any independent identically distributed measurable real
random variables $X_0, \dots, X_{n-1}$ with common law $Q$ on a probability space $(\Omega, P)$
($n \ge 1$) and any $t \ge 0$,
$P(\{\omega : D_{\mathrm{KS}}(\hat{P}_{X(\omega)}, Q) \ge t\}) \le K \exp(-n t^2 / 2)$. -/
theorem exists_dvoretzkyKieferWolfowitz_tail_iIndepFun :
    ∃ K > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ},
      (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = Q) →
      ∀ {t : ℝ}, 0 ≤ t →
      P.real
        {ω | t ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
        K * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t ^ 2) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_dvoretzkyKieferWolfowitz_tail
  refine ⟨K, hK_pos, fun {Ω} _ {P} _ Q _ {n} _ {X} hX hindep hmap {t} ht ↦ ?_⟩
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | t ≤
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)
  let Φ : Ω → Fin n → ℝ := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX
  have hpre : {ω | t ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
      Φ ⁻¹' S := rfl
  have hpi : P.map Φ = Measure.pi fun _ : Fin n ↦ Q := by
    rw [hindep.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
    simp_rw [hmap]
  rw [hpre, ← map_measureReal_apply hΦ_meas hS_meas, hpi]
  exact hK Q n ht

end DKWTail

/-! ### 3. Deterministic Quantile Inversion from Kolmogorov–Smirnov Closeness -/

section QuantileInversion

/-- **Deterministic quantile inversion from Kolmogorov–Smirnov closeness**: if Borel probability
measures $P, Q$ on $\mathbb{R}$ satisfy $D_{\mathrm{KS}}(P, Q) \le \Delta$, $F_Q(q_Q(b)) = b$
at an interior level $b \in (0, 1)$, and $F_Q(x_2) - F_Q(x_1) \ge c_0 (x_2 - x_1)$ on
$[q_Q(b) - \eta_0, q_Q(b) + \eta_0]$ with $2\Delta / c_0 < \eta_0$, then
$|q_P(b) - q_Q(b)| \le 2\Delta / c_0$. -/
theorem abs_quantile_sub_le_of_kolmogorovSmirnovDist_le
    (P Q : Measure ℝ)
    {b c₀ η₀ Δ : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hc₀ : 0 < c₀) (hη₀ : 0 < η₀)
    (hΔ : 0 ≤ Δ) (hPQ : kolmogorovSmirnovDist P Q ≤ Δ) (hΔ_lt : 2 * Δ / c₀ < η₀)
    (hcdf : cdf Q (Q.quantile b) = b)
    (hgrowth : ∀ x₁ x₂, Q.quantile b - η₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ Q.quantile b + η₀ →
      c₀ * (x₂ - x₁) ≤ cdf Q x₂ - cdf Q x₁) :
    |P.quantile b - Q.quantile b| ≤ 2 * Δ / c₀ := by
  set q : ℝ := Q.quantile b
  -- Step 1: Upper bound `P.quantile b ≤ q + 2 * Δ / c₀` using growth to the right of `q`.
  have hupper : P.quantile b ≤ q + 2 * Δ / c₀ := by
    rw [Measure.quantile_le_iff P hb.1 hb.2]
    have hδ_nn : 0 ≤ 2 * Δ / c₀ := div_nonneg (mul_nonneg zero_le_two hΔ) hc₀.le
    have hg := hgrowth q (q + 2 * Δ / c₀) (by linarith) (by linarith) (by linarith)
    have hmul : c₀ * (q + 2 * Δ / c₀ - q) = 2 * Δ := by
      have : q + 2 * Δ / c₀ - q = 2 * Δ / c₀ := by ring
      rw [this, mul_div_cancel₀ _ hc₀.ne']
    have hks := (abs_sub_le_iff.mp
      ((abs_cdf_sub_le_kolmogorovSmirnovDist P Q (q + 2 * Δ / c₀)).trans hPQ)).2
    linarith
  -- Step 2: Lower bound `q - 2 * Δ / c₀ ≤ P.quantile b` by contradiction at `q - ε`.
  have hlower : q - 2 * Δ / c₀ ≤ P.quantile b := by
    by_contra! hlt
    let ε : ℝ := min η₀ ((2 * Δ / c₀ + (q - P.quantile b)) / 2)
    have hε_gt : 2 * Δ / c₀ < ε :=
      lt_min hΔ_lt (by linarith)
    have hε_le : ε ≤ η₀ := min_le_left _ _
    have hε_gap : ε < q - P.quantile b :=
      (min_le_right _ _).trans_lt (by linarith)
    have hε_pos : 0 < ε :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg zero_le_two hΔ) hc₀.le) hε_gt
    have hg := hgrowth (q - ε) q (by linarith) (by linarith) (by linarith)
    have hcε : 2 * Δ < c₀ * ε := by
      have h1 := (div_lt_iff₀ hc₀).mp hε_gt
      linarith
    have hks := (abs_sub_le_iff.mp
      ((abs_cdf_sub_le_kolmogorovSmirnovDist P Q (q - ε)).trans hPQ)).1
    have hcdf_lt : cdf P (q - ε) < b := by
      have hsub : q - (q - ε) = ε := by ring
      rw [hsub, hcdf] at hg
      linarith
    have hq_lt : q - ε < P.quantile b := (Measure.lt_quantile_iff P hb.1 hb.2).mpr hcdf_lt
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Quantile inversion from a local Lebesgue density lower bound**: if $Q$ has Lebesgue
density $f \ge c_0 > 0$ on $[q_Q(b) - \eta_0, q_Q(b) + \eta_0]$, $D_{\mathrm{KS}}(P, Q) \le \Delta$,
and $2\Delta / c_0 < \eta_0$, then $|q_P(b) - q_Q(b)| \le 2\Delta / c_0$. -/
theorem abs_quantile_sub_le_of_withDensity
    (P Q : Measure ℝ) [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} (hQ : Q = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {b c₀ η₀ Δ : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hc₀ : 0 < c₀) (hη₀ : 0 < η₀)
    (hΔ : 0 ≤ Δ) (hPQ : kolmogorovSmirnovDist P Q ≤ Δ) (hΔ_lt : 2 * Δ / c₀ < η₀)
    (hf : ∀ y ∈ Set.Icc (Q.quantile b - η₀) (Q.quantile b + η₀), c₀ ≤ f y) :
    |P.quantile b - Q.quantile b| ≤ 2 * Δ / c₀ := by
  -- Step 1: Show `Q` is atomless so `cdf Q (Q.quantile b) = b`.
  have hnoAtoms : NullSingletonClass Q := by
    refine ⟨fun x ↦ ?_⟩
    rw [hQ, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]
  have hcdf : cdf Q (Q.quantile b) = b := Measure.cdf_quantile_of_noAtoms Q hb.1 hb.2
  -- Step 2: Integrate the density lower bound `f ≥ c₀` over `(x₁, x₂]` and apply inversion.
  refine abs_quantile_sub_le_of_kolmogorovSmirnovDist_le P Q hb hc₀ hη₀ hΔ hPQ hΔ_lt hcdf ?_
  intro x₁ x₂ hx₁ hx₁₂ hx₂
  rw [← Q.measureReal_Ioc_eq_cdf_sub hx₁₂, Measure.real, hQ,
    withDensity_apply _ measurableSet_Ioc]
  have hmono_lint : ∫⁻ _ in Set.Ioc x₁ x₂, ENNReal.ofReal c₀ ∂volume ≤
      ∫⁻ y in Set.Ioc x₁ x₂, ENNReal.ofReal (f y) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ Set.Ioc x₁ x₂
    · simp only [Set.indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (hf y ⟨hx₁.trans hy.1.le, hy.2.trans hx₂⟩)
    · simp [hy]
  have hconst_lint : ∫⁻ _ in Set.Ioc x₁ x₂, ENNReal.ofReal c₀ ∂volume =
      ENNReal.ofReal (c₀ * (x₂ - x₁)) := by
    rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hc₀.le]
  have hfin : (∫⁻ y in Set.Ioc x₁ x₂, ENNReal.ofReal (f y) ∂volume) ≠ ⊤ := by
    rw [← withDensity_apply _ measurableSet_Ioc, ← hQ]
    exact measure_ne_top Q _
  calc
    c₀ * (x₂ - x₁) = (ENNReal.ofReal (c₀ * (x₂ - x₁))).toReal :=
      (ENNReal.toReal_ofReal (mul_nonneg hc₀.le (sub_nonneg.mpr hx₁₂))).symm
    _ = (∫⁻ _ in Set.Ioc x₁ x₂, ENNReal.ofReal c₀ ∂volume).toReal := by rw [hconst_lint]
    _ ≤ (∫⁻ y in Set.Ioc x₁ x₂, ENNReal.ofReal (f y) ∂volume).toReal :=
      ENNReal.toReal_mono hfin hmono_lint

end QuantileInversion

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma restrict_eq_withDensity_indicator {S : Set ℝ} (hS : MeasurableSet S) :
    volume.restrict S =
      volume.withDensity (fun y ↦ ENNReal.ofReal (S.indicator (1 : ℝ → ℝ) y)) := by
  ext s hs
  rw [Measure.restrict_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hfun : s.indicator (fun y ↦ ENNReal.ofReal (S.indicator (1 : ℝ → ℝ) y)) =
      (s ∩ S).indicator (1 : ℝ → ℝ≥0∞) := by
    ext y
    by_cases hys : y ∈ s <;> by_cases hyS : y ∈ S <;> simp [hys, hyS]
  rw [hfun, lintegral_indicator_one (hs.inter hS)]

private lemma volume_restrict_Icc_real_Iic (a b x : ℝ) :
    (volume.restrict (Set.Icc a b)).real (Set.Iic x) = max 0 (min x b - a) := by
  have hinter : Set.Iic x ∩ Set.Icc a b = Set.Icc a (min x b) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc,
    ENNReal.toReal_ofReal', max_comm]

private lemma eq_quantile_of_cdf_eq_of_forall_le (μ : Measure ℝ)
    {b q : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hq : cdf μ q = b)
    (huniq : ∀ x, b ≤ cdf μ x → q ≤ x) :
    μ.quantile b = q :=
  le_antisymm
    ((Measure.quantile_le_iff μ hb.1 hb.2).mpr hq.ge)
    (huniq _ ((Measure.quantile_le_iff μ hb.1 hb.2).mp le_rfl))

/-- **Positive Gaussian witness**: quantile stability for the standard normal law
$\mathcal{N}(0, 1)$ at any interior level $b \in (0, 1)$. -/
theorem abs_quantile_sub_le_gaussianReal
    (P : Measure ℝ) {b η₀ Δ : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hη₀ : 0 < η₀) (hΔ : 0 ≤ Δ)
    (hP : kolmogorovSmirnovDist P (gaussianReal 0 1) ≤ Δ)
    (hΔ_lt :
      2 * Δ / gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile b| + η₀) < η₀) :
    |P.quantile b - (gaussianReal 0 1).quantile b| ≤
      2 * Δ / gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile b| + η₀) := by
  set q : ℝ := (gaussianReal 0 1).quantile b
  set M : ℝ := |q| + η₀
  set c₀ : ℝ := gaussianPDFReal 0 1 M
  have hc₀_pos : 0 < c₀ := gaussianPDFReal_pos 0 1 M one_ne_zero
  have hQ : gaussianReal 0 1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  refine abs_quantile_sub_le_of_withDensity P (gaussianReal 0 1) hQ hb hc₀_pos hη₀ hΔ hP hΔ_lt ?_
  intro y hy
  have hy_abs : |y| ≤ M := abs_le.mpr
    ⟨by linarith [hy.1, neg_abs_le q], by linarith [hy.2, le_abs_self q]⟩
  have hysq : y ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg y, hy_abs]) hy_abs
  dsimp only [c₀, gaussianPDFReal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hneg : -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -y ^ 2 / 2 := by norm_num
  have hnegM : -(M - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -M ^ 2 / 2 := by norm_num
  rw [hneg, hnegM]
  linarith

/-- **Non-vacuity witness on $\mathbb{R}$**: there exist genuine Borel probability measures $P, Q$
(shifted and standard uniform distributions on intervals of length $1$) and parameters
$b = 1/2, c_0 = 1, \eta_0 = 1/4, \Delta = 1/16$ satisfying every hypothesis of
`abs_quantile_sub_le_of_withDensity` with $D_{\mathrm{KS}}(P, Q) = 1/16 > 0$ and
$|q_P(1/2) - q_Q(1/2)| = 1/16 \le 1/8 = 2\Delta / c_0$. -/
theorem exists_uniform_quantile_stability_witness :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (f : ℝ → ℝ) (b c₀ η₀ Δ : ℝ),
      Q = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      b ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c₀ ∧ 0 < η₀ ∧ 0 < Δ ∧
      kolmogorovSmirnovDist P Q ≤ Δ ∧ 2 * Δ / c₀ < η₀ ∧
      (∀ y ∈ Set.Icc (Q.quantile b - η₀) (Q.quantile b + η₀), c₀ ≤ f y) ∧
      |P.quantile b - Q.quantile b| ≤ 2 * Δ / c₀ := by
  -- Step 1: Construct uniform laws `Q` on `[0, 1]` and `P` on `[1/16, 17/16]` with `D_KS ≤ 1/16`.
  let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let P : Measure ℝ := volume.restrict (Set.Icc (1 / 16 : ℝ) (17 / 16))
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)
  have hQ_dens : Q = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) :=
    restrict_eq_withDensity_indicator measurableSet_Icc
  have hcdf_Q : ∀ x : ℝ, cdf Q x = max 0 (min x 1 - 0) := fun x ↦ by
    rw [cdf_eq_real]
    exact volume_restrict_Icc_real_Iic 0 1 x
  have hcdf_P : ∀ x : ℝ, cdf P x = max 0 (min x (17 / 16) - 1 / 16) := fun x ↦ by
    rw [cdf_eq_real]
    exact volume_restrict_Icc_real_Iic (1 / 16) (17 / 16) x
  have hKS : kolmogorovSmirnovDist P Q ≤ 1 / 16 := by
    rw [kolmogorovSmirnovDist_le_iff]
    intro x
    rw [hcdf_P x, hcdf_Q x, abs_le]
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  -- Step 2: Evaluate `Q.quantile (1/2) = 1/2`, verify `f ≥ 1` on `[1/4, 3/4]`, and apply inversion.
  have hqQ : Q.quantile (1 / 2) = 1 / 2 := by
    refine eq_quantile_of_cdf_eq_of_forall_le Q (by norm_num) ?_ ?_
    · rw [hcdf_Q]; norm_num
    · intro x hx
      rw [hcdf_Q] at hx
      by_contra! hlt
      have h1 : min x 1 - 0 < 1 / 2 := by linarith [min_le_left x 1]
      have h2 : max 0 (min x 1 - 0) < 1 / 2 := max_lt (by norm_num) h1
      linarith
  have hf_lb : ∀ y ∈ Set.Icc (Q.quantile (1 / 2) - 1 / 4) (Q.quantile (1 / 2) + 1 / 4),
      1 ≤ f y := fun y hy ↦ by
    rw [hqQ] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [f, hyIcc]
  have hinv := abs_quantile_sub_le_of_withDensity P Q hQ_dens
    (b := 1 / 2) (c₀ := 1) (η₀ := 1 / 4) (Δ := 1 / 16)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) hKS (by norm_num) hf_lb
  exact ⟨P, Q, hP_prob, hQ_prob, f, 1 / 2, 1, 1 / 4, 1 / 16, hQ_dens,
    by norm_num, zero_lt_one, by norm_num, by norm_num, hKS, by norm_num, hf_lb, hinv⟩

/-- **Sharpness witness for the neighborhood radius threshold**: for every jump gap $L > 1/2$,
there exist genuine Lebesgue-density probability measures $P, Q$ on $\mathbb{R}$ and parameters
$b = 1/4, c_0 = 1, \eta_0 = 1/4, \Delta = 1/2$ satisfying every hypothesis of
`abs_quantile_sub_le_of_withDensity` except $2\Delta / c_0 < \eta_0$ (with $2\Delta / c_0 = 1 >
1/4 = \eta_0$), yet $|q_P(b) - q_Q(b)| = L + 1/2 > 2\Delta / c_0$. -/
theorem exists_flatCdf_quantile_jump_witness {L : ℝ} (hL : 1 / 2 < L) :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (f : ℝ → ℝ) (b c₀ η₀ Δ : ℝ),
      Q = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      b ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c₀ ∧ 0 < η₀ ∧ 0 < Δ ∧
      kolmogorovSmirnovDist P Q ≤ Δ ∧
      (∀ y ∈ Set.Icc (Q.quantile b - η₀) (Q.quantile b + η₀), c₀ ≤ f y) ∧
      |P.quantile b - Q.quantile b| = L + 1 / 2 ∧
      2 * Δ / c₀ < |P.quantile b - Q.quantile b| := by
  -- Step 1: Construct bimodal `Q` on `[0, 1/2] ∪ [1/2 + L, 1 + L]` and `P` on `[1/2 + L, 3/2 + L]`.
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  let I₂ : Set ℝ := Set.Icc (1 / 2 + L) (1 + L)
  let Q : Measure ℝ := volume.restrict I₁ + volume.restrict I₂
  let P : Measure ℝ := volume.restrict (Set.Icc (1 / 2 + L) (3 / 2 + L))
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Icc, Real.volume_Icc]
    have h1 : (1 / 2 : ℝ) - 0 = 1 / 2 := by norm_num
    have h2 : (1 + L) - (1 / 2 + L) = 1 / 2 := by ring
    rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    have h1 : (3 / 2 + L) - (1 / 2 + L) = 1 := by ring
    rw [h1, ENNReal.ofReal_one]
  let f : ℝ → ℝ := (I₁ ∪ I₂).indicator (1 : ℝ → ℝ)
  have hdisj : Disjoint I₁ I₂ :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1]
  have hQ_dens : Q = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
    have hQ_union : Q = volume.restrict (I₁ ∪ I₂) :=
      (Measure.restrict_union hdisj measurableSet_Icc).symm
    rw [hQ_union]
    exact restrict_eq_withDensity_indicator (measurableSet_Icc.union measurableSet_Icc)
  -- Step 2: Compute both CDFs explicitly and verify `D_KS(P, Q) ≤ 1/2`.
  have hcdf_Q : ∀ x : ℝ, cdf Q x =
      max 0 (min x (1 / 2) - 0) + max 0 (min x (1 + L) - (1 / 2 + L)) := fun x ↦ by
    rw [cdf_eq_real, measureReal_add_apply]
    exact congrArg₂ (· + ·)
      (volume_restrict_Icc_real_Iic 0 (1 / 2) x)
      (volume_restrict_Icc_real_Iic (1 / 2 + L) (1 + L) x)
  have hcdf_P : ∀ x : ℝ, cdf P x = max 0 (min x (3 / 2 + L) - (1 / 2 + L)) := fun x ↦ by
    rw [cdf_eq_real]
    exact volume_restrict_Icc_real_Iic (1 / 2 + L) (3 / 2 + L) x
  have hKS : kolmogorovSmirnovDist P Q ≤ 1 / 2 := by
    rw [kolmogorovSmirnovDist_le_iff]
    intro x
    rw [hcdf_P x, hcdf_Q x, abs_le]
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  -- Step 3: Evaluate both `1/4`-quantiles across the plateau and verify the jump `L + 1/2`.
  have hqQ : Q.quantile (1 / 4) = 1 / 4 := by
    refine eq_quantile_of_cdf_eq_of_forall_le Q (by norm_num) ?_ ?_
    · rw [hcdf_Q]
      have h1 : min (1 / 4 : ℝ) (1 / 2) - 0 = 1 / 4 := by norm_num
      have h2 : min (1 / 4 : ℝ) (1 + L) - (1 / 2 + L) ≤ 0 := by
        linarith [min_le_left (1 / 4 : ℝ) (1 + L)]
      rw [h1, max_eq_right (by norm_num), max_eq_left h2]
      norm_num
    · intro x hx
      rw [hcdf_Q] at hx
      by_contra! hlt
      have h1 : max 0 (min x (1 / 2) - 0) < 1 / 4 :=
        max_lt (by norm_num) (by linarith [min_le_left x (1 / 2)])
      have h2 : max 0 (min x (1 + L) - (1 / 2 + L)) = 0 :=
        max_eq_left (by linarith [min_le_left x (1 + L)])
      linarith
  have hqP : P.quantile (1 / 4) = 3 / 4 + L := by
    refine eq_quantile_of_cdf_eq_of_forall_le P (by norm_num) ?_ ?_
    · rw [hcdf_P]
      have h1 : min (3 / 4 + L) (3 / 2 + L) - (1 / 2 + L) = 1 / 4 := by
        rw [min_eq_left (by linarith)]
        ring
      rw [h1, max_eq_right (by norm_num)]
    · intro x hx
      rw [hcdf_P] at hx
      by_contra! hlt
      have h1 : min x (3 / 2 + L) - (1 / 2 + L) < 1 / 4 := by
        linarith [min_le_left x (3 / 2 + L)]
      have h2 : max 0 (min x (3 / 2 + L) - (1 / 2 + L)) < 1 / 4 := max_lt (by norm_num) h1
      linarith
  have hgap : |P.quantile (1 / 4) - Q.quantile (1 / 4)| = L + 1 / 2 := by
    rw [hqP, hqQ, show (3 / 4 + L) - (1 / 4 : ℝ) = L + 1 / 2 by ring]
    exact abs_of_pos (by linarith)
  exact ⟨P, Q, hP_prob, hQ_prob, f, 1 / 4, 1, 1 / 4, 1 / 2, hQ_dens,
    by norm_num, zero_lt_one, by norm_num, by norm_num, hKS,
    fun y hy ↦ by
      rw [hqQ] at hy
      have hyIcc : y ∈ I₁ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp [f, Set.mem_union, hyIcc],
    hgap, by rw [hgap]; norm_num; linarith⟩

end Witnesses

end ProbabilityTheory
