/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResolventProd
public import PaperLib.Probability.RandomMatrixUniversality.GoeBulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.GoeResolventMoment

/-!
# Reduction of `bulk_goe_correlation_universality` to Multi-Point Resolvent Comparison

Combines `BulkPoissonLimit.tendsto_sub_empiricalCorrelationSum_of_comparison`,
`GoeResolventMoment.goe_bulk_resolvent_moment_bound`, and
`GoeBulkCorrelation.tendsto_goe_empiricalCorrelationSum` to reduce
`bulk_goe_correlation_universality` to showing that for each `E ∈ (-2, 2)`, `k ≥ 1`,
`R > 0`, `η > 0`, the expected `bulkResolventProd` of `H_N` and `GOE(N)` agree as `N → ∞`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

private lemma measurable_gaussianEnsemble_one_corr (N : ℕ) :
    ∀ i j : Fin N, Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl hji]; fun_prop

/-- If a sequence of Hermitian random matrix ensembles `(H, P)` matches `GOE(N)` in expectation
on every multi-point `bulkResolventProd` at `E ∈ (-2, 2)`, then its rescaled `k`-point empirical
correlation expectations converge to the same limit `L` as `GOE(N)`. -/
theorem bulk_goe_correlation_universality_of_bulkResolventProd_comparison
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ s, (H N s).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun s ↦ H N s i j)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (hComp : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E (n + 1) (x r) η)
            (H (n + 1) s) ∂(P (n + 1))) -
         (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E (n + 1) (x r) η)
            (gaussianEnsemble 1 (n + 1) g) ∂(gaussianMatrixMeasure (n + 1)))| ≤ ε)
    {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ ∫ s, empiricalCorrelationSum (H (n + 1) s)
          (hH (n + 1) (Nat.succ_pos n) s) k E (stdSemicircleDensity E) O ∂(P (n + 1)))
        atTop (nhds L) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) := by
  have hGreen : ∀ (k' : ℕ), 1 ≤ k' → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k' → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ s, ∏ r : Fin k', (resolventTransform ((H (n + 1) s).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) s) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ g, ∏ r : Fin k', (resolventTransform ((gaussianEnsemble 1 (n + 1) g).spectralMeasure
            (isHermitian_gaussianEnsemble 1 (n + 1) g) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(gaussianMatrixMeasure (n + 1)))| ≤ ε := by
    intro k' hk' R η hR hη ε hε
    obtain ⟨N₀, hN₀⟩ := hComp k' hk' hR hη ε hε
    refine ⟨N₀, fun n hn x hx ↦ ?_⟩
    have hz_ne : ∀ r, (bulkScaledZ E (n + 1) (x r) η).im ≠ 0 := fun r ↦ by
      rw [bulkScaledZ_im]
      have hρ := stdSemicircleDensity_pos_iff.mpr hE
      positivity
    have hL_eq : (fun s ↦ ∏ r : Fin k', (resolventTransform ((H (n + 1) s).spectralMeasure
          (hH (n + 1) (Nat.succ_pos n) s) : Measure ℝ)
          (bulkScaledZ E (n + 1) (x r) η)).im) =
        fun s ↦ bulkResolventProd (fun r ↦ bulkScaledZ E (n + 1) (x r) η) (H (n + 1) s) := by
      funext s
      exact bulkResolventProd_eq_spectralMeasure (hH (n + 1) (Nat.succ_pos n) s) hz_ne
    have hR_eq : (fun g ↦ ∏ r : Fin k', (resolventTransform
          ((gaussianEnsemble 1 (n + 1) g).spectralMeasure
            (isHermitian_gaussianEnsemble 1 (n + 1) g) : Measure ℝ)
          (bulkScaledZ E (n + 1) (x r) η)).im) =
        fun g ↦ bulkResolventProd (fun r ↦ bulkScaledZ E (n + 1) (x r) η)
          (gaussianEnsemble 1 (n + 1) g) := by
      funext g
      exact bulkResolventProd_eq_spectralMeasure (isHermitian_gaussianEnsemble 1 (n + 1) g) hz_ne
    rw [hL_eq, hR_eq]
    exact hN₀ n hn x hx
  have hMoment : ∀ (k' : ℕ), 1 ≤ k' → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ g, ((resolventTransform ((gaussianEnsemble 1 (n + 1) g).spectralMeasure
          (isHermitian_gaussianEnsemble 1 (n + 1) g) : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k' ∂(gaussianMatrixMeasure (n + 1)) ≤ C :=
    goe_bulk_resolvent_moment_bound hE
  obtain ⟨L, hL_goe⟩ := tendsto_goe_empiricalCorrelationSum hO_cont hO_supp
  have hgoe_lim := hL_goe hE
  have hUniv' : ∀ (φ : Fin k → ℝ → ℝ),
      (∀ r, Continuous (φ r)) → (∀ r, HasCompactSupport (φ r)) →
      ∃ I : ℝ, Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r))
          ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds I) := by
    intro φ hφ_cont hφ_supp
    have hprod_cont : Continuous (fun x : Fin k → ℝ ↦ ∏ r : Fin k, φ r (x r)) :=
      continuous_finsetProd Finset.univ fun r _ ↦ (hφ_cont r).comp (continuous_apply r)
    have hprod_supp : HasCompactSupport (fun x : Fin k → ℝ ↦ ∏ r : Fin k, φ r (x r)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun r ↦ (hφ_supp r).isCompact) fun x hx r _ ↦ ?_
      exact subset_tsupport (φ r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    obtain ⟨I, hI⟩ := tendsto_goe_empiricalCorrelationSum hprod_cont hprod_supp
    exact ⟨I, hI hE⟩
  have hsub := tendsto_sub_empiricalCorrelationSum_of_comparison
    (H' := fun N ↦ gaussianEnsemble 1 N) (P' := gaussianMatrixMeasure)
    hH hH_meas (fun N _ g ↦ isHermitian_gaussianEnsemble 1 N g)
    (fun N _ ↦ measurable_gaussianEnsemble_one_corr N)
    hE hGreen hMoment hk hUniv' hO_cont hO_supp
  refine ⟨L, ?_, hgoe_lim⟩
  have hadd := hsub.add hgoe_lim
  simpa only [sub_add_cancel, zero_add] using hadd

end ProbabilityTheory

end
