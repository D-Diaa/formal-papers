module

public import PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.UniformDRI
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Gaussian-Weighted DRI Local Limit, Random Walks, and Sharpness Witnesses

This module derives the uniform Gaussian-weighted local central limit theorem on diffusive windows
`[-γ n, γ n]` (`γ = O(√n)`) from Stone's (1965) uniform DRI limit in
`PaperLib.Probability.CentralLimitTheorem.NonLatticeLocal.UniformDRI`, transfers it to i.i.d.
random walks `S_n = ∑ i ∈ Finset.range n, X i`, specializes to the one-sided exponential function
`if 0 ≤ x then exp (-θ * x) else 0` (`θ > 0`), and establishes positive Gaussian and negative
Rademacher witnesses demonstrating non-vacuity and sharpness of `ProbabilityTheory.IsNonLattice`.

## Main declarations

* `ProbabilityTheory.bddAbove_range_ite_abs_sqrt_mul_exp_mul_integral_sub`,
  `ProbabilityTheory.tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_convolutionPower_sub`,
  `ProbabilityTheory.tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub`,
  `ProbabilityTheory.tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub_of_isBigO`.
* `ProbabilityTheory.exists_pos_forall_sqrt_mul_integral_abs_finsetSum_le`,
  `ProbabilityTheory.tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_finsetSum_sub`,
  `ProbabilityTheory.tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_finsetSum_sub`.
* `ProbabilityTheory.isDirectlyRiemannIntegrable_ite_nonneg_exp`,
  `ProbabilityTheory.integral_ite_nonneg_exp`,
  `ProbabilityTheory.tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_exp_sub`,
  `ProbabilityTheory.tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_finsetSum_exp_sub`,
  `ProbabilityTheory.exists_pos_forall_sqrt_mul_integral_convolutionPower_exp_le`.
* `ProbabilityTheory.isNonLattice_gaussianReal`,
  `ProbabilityTheory.exists_nonLattice_localCLT_gaussianReal_witness`,
  `ProbabilityTheory.not_isNonLattice_rademacherMeasure`,
  `ProbabilityTheory.norm_charFun_rademacherMeasure_pi`,
  `ProbabilityTheory.not_tendsto_sqrt_mul_convolutionPower_rademacherMeasure_Ico_zero_one`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian-Weighted DRI Local Limit on Diffusive Windows -/

section GaussianWeightedLimit

/-- `BddAbove` guard for the Gaussian-weighted supremum over `y ∈ Set.Icc (-γ n) (γ n)` in the
diffusive-window DRI local central limit theorem. -/
theorem bddAbove_range_ite_abs_sqrt_mul_exp_mul_integral_sub
    (ν : Measure ℝ) [IsFiniteMeasure ν] {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g)
    (γ : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    BddAbove (Set.range fun y : ℝ ↦ ⨆ (_ : y ∈ Set.Icc (-γ n) (γ n)),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g (x + y) ∂ν -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) * ∫ x, g x|) := by
  obtain ⟨M, _, hbd⟩ := hg.exists_bound
  refine ⟨max 0 (Real.sqrt (n : ℝ) * max 1 (Real.exp ((γ n) ^ 2 / (2 * v * (n : ℝ)))) *
      (M * ν.real Set.univ) + |∫ x, g x| / (Real.sqrt (2 * Real.pi) * Real.sqrt v)), ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ Set.Icc (-γ n) (γ n)
  · simp only [ciSup_pos hy]
    have hysq : y ^ 2 ≤ (γ n) ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) 2
    have hexp_bd : Real.exp (y ^ 2 / (2 * v * (n : ℝ))) ≤
        max 1 (Real.exp ((γ n) ^ 2 / (2 * v * (n : ℝ)))) := by
      by_cases hv : 0 ≤ v
      · exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hysq (by positivity))).trans
          (le_max_right _ _)
      · push Not at hv
        have hnonpos : y ^ 2 / (2 * v * (n : ℝ)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg y)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
        exact (Real.exp_le_one_iff.mpr hnonpos).trans (le_max_left _ _)
    have h1 : |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g (x + y) ∂ν| ≤
        Real.sqrt (n : ℝ) * max 1 (Real.exp ((γ n) ^ 2 / (2 * v * (n : ℝ)))) *
          (M * ν.real Set.univ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd (Real.sqrt_nonneg _)) ?_
        (abs_nonneg _) (by positivity)
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := ν) (f := fun x ↦ g (x + y)) (C := M)
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hbd (x + y))
    have h2 : |(1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) * ∫ x, g x| ≤
        |∫ x, g x| / (Real.sqrt (2 * Real.pi) * Real.sqrt v) := by
      rw [abs_mul, abs_of_nonneg (by positivity :
        0 ≤ 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v))]
      ring_nf; rfl
    exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (le_max_right (0 : ℝ) _)
  · simp [hy]

/-- **Gaussian-weighted uniform DRI local limit (uniform `∀ ε, ∀ᶠ n, ∀ |y| ≤ γ n` form)**: for any
centered finite-variance non-lattice probability measure `μ` on `ℝ`, any measurable DRI function
`g`, and any sequence `γ` with `γ n ≤ B * √n` eventually (`B ≥ 0`),
`√n · exp(y^2 / (2 σ^2 n)) · ∫ g (x + y) ∂(μ^{*n})` converges uniformly on `|y| ≤ γ n` to
`(√(2π) σ)⁻¹ · ∫ g`. -/
theorem tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_convolutionPower_sub
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    {γ : ℕ → ℝ} (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y| ≤ γ n →
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x| < ε := by
  obtain ⟨B, _, hγ_ev⟩ := hγ
  set v : ℝ := variance id μ
  set M_exp : ℝ := Real.exp (B ^ 2 / (2 * v))
  have hM_exp : 0 < M_exp := Real.exp_pos _
  intro ε hε
  have hlim := tendsto_forall_sqrt_mul_integral_convolutionPower_sub_gaussian
    hNonLat hL2 hMean hVar hg hg_meas (ε / M_exp) (div_pos hε hM_exp)
  filter_upwards [Filter.eventually_ge_atTop 1, hγ_ev, hlim] with n hn hγn hlim_n y hy
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_B : |y| ≤ B * Real.sqrt (n : ℝ) := hy.trans hγn
  have hsq : y ^ 2 ≤ B ^ 2 * (n : ℝ) := by
    rw [← sq_abs y]
    calc |y| ^ 2 ≤ (B * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_B 2
      _ = B ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := mul_pow _ _ _
      _ = B ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
  have hexp_le : Real.exp (y ^ 2 / (2 * v * (n : ℝ))) ≤ M_exp := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc y ^ 2 * (2 * v) ≤ (B ^ 2 * (n : ℝ)) * (2 * v) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = B ^ 2 * (2 * v * (n : ℝ)) := by ring
  have hcancel :
      Real.exp (y ^ 2 / (2 * v * (n : ℝ))) * Real.exp (-y ^ 2 / (2 * v * (n : ℝ))) = 1 := by
    rw [← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero]
  have hfact :
      Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * v * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) * ∫ x, g x =
      Real.exp (y ^ 2 / (2 * v * (n : ℝ))) *
        (Real.sqrt (n : ℝ) * ∫ x, g (x + y) ∂(μ.convolutionPower n) -
          (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
            Real.exp (-y ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x) := by
    rw [mul_sub]
    congr 1
    · ring
    · symm
      calc Real.exp (y ^ 2 / (2 * v * (n : ℝ))) *
            ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
              Real.exp (-y ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x)
          = (Real.exp (y ^ 2 / (2 * v * (n : ℝ))) * Real.exp (-y ^ 2 / (2 * v * (n : ℝ)))) *
              ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) * ∫ x, g x) := by ring
        _ = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) * ∫ x, g x := by rw [hcancel, one_mul]
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (y ^ 2 / (2 * v * (n : ℝ))) *
        |Real.sqrt (n : ℝ) * ∫ x, g (x + y) ∂(μ.convolutionPower n) -
          (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt v)) *
            Real.exp (-y ^ 2 / (2 * v * (n : ℝ))) * ∫ x, g x|
      < M_exp * (ε / M_exp) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hexp_le (hlim_n y) (abs_nonneg _) hM_exp
    _ = ε := mul_div_cancel₀ _ hM_exp.ne'

/-- **Gaussian-weighted uniform DRI local limit (supremum over `[-γ n, γ n]`)**: under
`γ n ≤ B * √n` eventually,
`⨆ y ∈ Set.Icc (-γ n) (γ n), |√n · exp(y^2 / (2 σ^2 n)) · ∫ g (x + y) ∂(μ^{*n}) - (√(2π) σ)⁻¹ ∫ g|`
tends to `0`. -/
theorem tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    {γ : ℕ → ℝ} (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_convolutionPower_sub
      hNonLat hL2 hMean hVar hg hg_meas hγ (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x| := by
    have h0 : 0 ≤ ⨆ (_ : (0 : ℝ) ∈ Set.Icc (-γ n) (γ n)),
        |Real.sqrt (n : ℝ) * Real.exp ((0 : ℝ) ^ 2 / (2 * variance id μ * (n : ℝ))) *
            ∫ x, g (x + 0) ∂(μ.convolutionPower n) -
          (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x| := by
      by_cases hmem : (0 : ℝ) ∈ Set.Icc (-γ n) (γ n)
      · simp [hmem, abs_nonneg]
      · simp [hmem]
    exact h0.trans (le_ciSup (bddAbove_range_ite_abs_sqrt_mul_exp_mul_integral_sub
      (μ.convolutionPower n) hg γ n (variance id μ)) 0)
  have hsup_le : (⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x|) ≤ ε / 2 := by
    refine ciSup_le fun y ↦ ?_
    by_cases hy : y ∈ Set.Icc (-γ n) (γ n)
    · simp only [ciSup_pos hy]
      exact (hN n hn y (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)).le
    · simp [hy, (half_pos hε).le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- **Gaussian-weighted uniform DRI local limit (`IsBigO` form)**: when
`γ =O[atTop] (fun n ↦ √n)`. -/
theorem tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub_of_isBigO
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    {γ : ℕ → ℝ} (hγ : γ =O[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, g (x + y) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) * ∫ x, g x|)
      atTop (𝓝 0) := by
  obtain ⟨B, hB_ev⟩ := Asymptotics.isBigO_iff.mp hγ
  refine tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub
    hNonLat hL2 hMean hVar hg hg_meas ⟨max B 0, le_max_right _ _, ?_⟩
  filter_upwards [hB_ev] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  exact (le_abs_self (γ n)).trans (hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.sqrt_nonneg _)))

end GaussianWeightedLimit

/-! ### 2. Random Walk DRI Limits and Exponential-Indicator Corollary -/

section RandomWalkAndExp

private lemma iid_finsetSum_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hMean : ∫ ω, X 0 ω ∂P = 0) :
    IsProbabilityMeasure (P.map (X 0)) ∧
    MemLp id 2 (P.map (X 0)) ∧
    ∫ x, x ∂(P.map (X 0)) = 0 ∧
    variance id (P.map (X 0)) = variance (X 0) P ∧
    (∀ (n : ℕ) {g : ℝ → ℝ} (_ : Measurable g) (y : ℝ),
      ∫ ω, g ((∑ i ∈ Finset.range n, X i ω) + y) ∂P =
        ∫ x, g (x + y) ∂((P.map (X 0)).convolutionPower n)) := by
  have hX0 : AEMeasurable (X 0) P := (hIdent 0).aemeasurable_fst
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX0 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hL2m : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX0).mpr hL2
  have hMm : ∫ x, x ∂(P.map (X 0)) = 0 := by
    simpa only [id_eq] using (integral_map hX0 aestronglyMeasurable_id).trans hMean
  have hVm : variance id (P.map (X 0)) = variance (X 0) P :=
    (HasLaw.variance_eq ⟨hX0, rfl⟩).symm
  refine ⟨hprob, hL2m, hMm, hVm, fun n g hg_meas y ↦ ?_⟩
  have hLaw : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)
      ((P.map (X 0)).convolutionPower n) P := by
    simpa only [Finset.sum_fn, Finset.card_range] using
      hindep.hasLaw_finset_sum_convolutionPower
        (fun i ↦ ⟨(hIdent i).aemeasurable_fst, (hIdent i).map_eq⟩) (Finset.range n)
  rw [← hLaw.map_eq]
  simpa only [Function.comp_def, id_eq] using
    (integral_map hLaw.aemeasurable
      (hg_meas.comp (measurable_id.add_const y)).aestronglyMeasurable).symm

/-- **Global uniform DRI expectation bound for i.i.d. random walks**. -/
theorem exists_pos_forall_sqrt_mul_integral_abs_finsetSum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) * ∫ ω, |g ((∑ i ∈ Finset.range n, X i ω) + s)| ∂P ≤ C := by
  obtain ⟨_, hL2m, hMm, hVm, hint_eq⟩ :=
    iid_finsetSum_integral_eq hindep hIdent hL2 hMean
  obtain ⟨C, hC, hbd⟩ := exists_pos_forall_sqrt_mul_integral_abs_convolutionPower_le
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hg hg_meas
  refine ⟨C, hC, fun n hn s ↦ ?_⟩
  rw [hint_eq n (g := fun z ↦ |g z|) (continuous_abs.measurable.comp hg_meas) s]
  exact hbd n hn s

/-- **Gaussian-weighted uniform DRI local limit for i.i.d. random walks (uniform
`∀ ε, ∀ᶠ n, ∀ |y| ≤ γ n` form)**. -/
theorem tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_finsetSum_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    {γ : ℕ → ℝ} (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y| ≤ γ n →
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance (X 0) P * (n : ℝ))) *
          ∫ ω, g ((∑ i ∈ Finset.range n, X i ω) + y) ∂P -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) * ∫ x, g x| < ε := by
  obtain ⟨hprob, hL2m, hMm, hVm, hint_eq⟩ :=
    iid_finsetSum_integral_eq hindep hIdent hL2 hMean
  have hlim := tendsto_forall_abs_le_sqrt_mul_exp_mul_integral_convolutionPower_sub
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hg hg_meas hγ
  intro ε hε
  filter_upwards [hlim ε hε] with n hn y hy
  rw [hint_eq n hg_meas y, ← hVm]
  exact hn y hy

/-- **Gaussian-weighted uniform DRI local limit for i.i.d. random walks (supremum over
`[-γ n, γ n]`)**. -/
theorem tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_finsetSum_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P)
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    {γ : ℕ → ℝ} (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance (X 0) P * (n : ℝ))) *
          ∫ ω, g ((∑ i ∈ Finset.range n, X i ω) + y) ∂P -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P))) * ∫ x, g x|)
      atTop (𝓝 0) := by
  obtain ⟨hprob, hL2m, hMm, hVm, hint_eq⟩ :=
    iid_finsetSum_integral_eq hindep hIdent hL2 hMean
  have hlim := tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub
    hNonLat hL2m hMm (hVm.symm ▸ hVar) hg hg_meas hγ
  refine hlim.congr fun n ↦ ?_
  congr 1; ext y; congr 1
  rw [hint_eq n hg_meas y, hVm]

/-- For `θ > 0`, the one-sided exponential function `x ↦ if 0 ≤ x then exp (-θ * x) else 0` is
directly Riemann integrable on `ℝ`. -/
theorem isDirectlyRiemannIntegrable_ite_nonneg_exp {θ : ℝ} (hθ : 0 < θ) :
    IsDirectlyRiemannIntegrable (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-θ * x) else 0) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-θ * x) else 0
  refine isDirectlyRiemannIntegrable_of_exp_decay (t₀ := 0) (C := 1) hθ (fun a b ↦ ?_)
    (fun t ht ↦ by simp [not_le.mpr ht])
    (fun t ht ↦ by simp [ht, abs_of_pos (Real.exp_pos _)])
  refine isRiemannIntegrableOn_of_bdd_countable_not_continuousAt ⟨1, fun x _ ↦ ?_⟩ ?_
  · split_ifs with hx
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith
    · simp
  · refine (Set.countable_singleton (0 : ℝ)).mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        simp [g, not_le.mpr hy]
      exact hx (continuousAt_const.congr hev.symm)
    · have hev : g =ᶠ[𝓝 x] fun y : ℝ ↦ Real.exp (-θ * y) := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        simp [g, hy.le]
      exact hx (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-θ * y)).continuousAt).congr
        hev.symm)

/-- For `θ > 0`, `∫ x : ℝ, (if 0 ≤ x then exp (-(θ * x)) else 0) = θ⁻¹`. -/
theorem integral_ite_nonneg_exp {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, (if 0 ≤ x then Real.exp (-(θ * x)) else 0) = θ⁻¹ := by
  have heq : (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-(θ * x)) else 0) =
      Set.indicator (Set.Ici 0) (fun x : ℝ ↦ Real.exp ((-θ) * x)) := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [hx, neg_mul]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- **One-sided exponential specialization of the Gaussian-weighted DRI local limit (convolution
powers)**: for `θ > 0`, `√n · exp(y^2 / (2 σ^2 n)) · ∫_{x + y ≥ 0} exp(-θ (x + y)) ∂(μ^{*n})`
converges uniformly on `y ∈ [-γ n, γ n]` to `(√(2π) σ θ)⁻¹`. -/
theorem tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_exp_sub
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {θ : ℝ} (hθ : 0 < θ) {γ : ℕ → ℝ}
    (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance id μ * (n : ℝ))) *
          ∫ x, (if 0 ≤ x + y then Real.exp (-θ * (x + y)) else 0) ∂(μ.convolutionPower n) -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ) * θ))|)
      atTop (𝓝 0) := by
  have hmeas : Measurable (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-θ * x) else 0) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hlim := tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_convolutionPower_sub
    hNonLat hL2 hMean hVar (isDirectlyRiemannIntegrable_ite_nonneg_exp hθ) hmeas hγ
  refine hlim.congr fun n ↦ ?_
  congr 1; ext y; congr 1; ext _
  have hint_eq : (∫ x : ℝ, if 0 ≤ x then Real.exp (-θ * x) else 0) = θ⁻¹ := by
    simpa [neg_mul] using integral_ite_nonneg_exp hθ
  rw [hint_eq]
  congr 2; ring

/-- **One-sided exponential specialization of the Gaussian-weighted DRI local limit (i.i.d. random
walks)**. -/
theorem tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_finsetSum_exp_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNonLat : IsNonLattice (P.map (X 0))) (hL2 : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (hVar : 0 < variance (X 0) P)
    {θ : ℝ} (hθ : 0 < θ) {γ : ℕ → ℝ}
    (hγ : ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, γ n ≤ B * Real.sqrt (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ y ∈ Set.Icc (-γ n) (γ n),
      |Real.sqrt (n : ℝ) * Real.exp (y ^ 2 / (2 * variance (X 0) P * (n : ℝ))) *
          ∫ ω, (if 0 ≤ (∑ i ∈ Finset.range n, X i ω) + y
            then Real.exp (-θ * ((∑ i ∈ Finset.range n, X i ω) + y)) else 0) ∂P -
        (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance (X 0) P) * θ))|)
      atTop (𝓝 0) := by
  have hmeas : Measurable (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-θ * x) else 0) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hlim := tendsto_iSup_Icc_abs_sqrt_mul_exp_mul_integral_finsetSum_sub
    hindep hIdent hNonLat hL2 hMean hVar (isDirectlyRiemannIntegrable_ite_nonneg_exp hθ) hmeas hγ
  refine hlim.congr fun n ↦ ?_
  congr 1; ext y; congr 1; ext _
  have hint_eq : (∫ x : ℝ, if 0 ≤ x then Real.exp (-θ * x) else 0) = θ⁻¹ := by
    simpa [neg_mul] using integral_ite_nonneg_exp hθ
  rw [hint_eq]
  congr 2; ring

/-- **Uniform upper bound for the exponential-indicator expectation across `n ≥ 1` and `s ∈ ℝ`**:
for `θ > 0`, `√n · ∫_{x + s ≥ 0} exp(-θ (x + s)) ∂(μ^{*n}) ≤ C`. -/
theorem exists_pos_forall_sqrt_mul_integral_convolutionPower_exp_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hNonLat : IsNonLattice μ)
    (hL2 : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (hVar : 0 < variance id μ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      Real.sqrt (n : ℝ) *
        ∫ x, (if 0 ≤ x + s then Real.exp (-θ * (x + s)) else 0) ∂(μ.convolutionPower n) ≤ C := by
  have hmeas : Measurable (fun x : ℝ ↦ if 0 ≤ x then Real.exp (-θ * x) else 0) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  exact exists_pos_forall_sqrt_mul_integral_convolutionPower_le
    hNonLat hL2 hMean hVar (fun x ↦ by split_ifs <;> positivity)
    (isDirectlyRiemannIntegrable_ite_nonneg_exp hθ) hmeas

end RandomWalkAndExp

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every non-degenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) is non-lattice on `ℝ`. -/
theorem isNonLattice_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsNonLattice (gaussianReal m v) := by
  let _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  exact isNonLattice_of_nullSingletonClass (IsProbabilityMeasure.ne_zero (gaussianReal m v))

/-- **Positive non-vacuity witness**: the standard normal distribution `gaussianReal 0 1` on `ℝ`
satisfies all hypotheses of Stone's non-lattice local CLT and the Gaussian-weighted DRI local
limit theorem. -/
theorem exists_nonLattice_localCLT_gaussianReal_witness :
    Nontrivial ℝ ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsNonLattice μ ∧ MemLp id 2 μ ∧
        (∫ x, x ∂μ = 0) ∧ 0 < variance id μ ∧
        (∀ h > 0, Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
          |Real.sqrt (n : ℝ) * (μ.convolutionPower n).real (Set.Ico s (s + h)) -
            (h / (Real.sqrt (2 * Real.pi) * Real.sqrt (variance id μ))) *
              Real.exp (-s ^ 2 / (2 * variance id μ * (n : ℝ)))|) atTop (𝓝 0)) := by
  have hnl : IsNonLattice (gaussianReal 0 1) := isNonLattice_gaussianReal one_ne_zero
  have hL2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hMean : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hVar : 0 < variance id (gaussianReal 0 1) := by simp
  exact ⟨inferInstance, gaussianReal 0 1, inferInstance, hnl, hL2, hMean, hVar,
    fun h hh ↦ tendsto_iSup_abs_sqrt_mul_convolutionPower_Ico_sub_gaussian
      hnl hL2 hMean hVar hh⟩

/-- **Negative sharpness witness**: `TauCeti.Probability.rademacherMeasure` is concentrated on the
shifted lattice `-1 + 2 ℤ` and hence is **not** non-lattice. -/
theorem not_isNonLattice_rademacherMeasure :
    ¬ IsNonLattice TauCeti.Probability.rademacherMeasure := by
  intro hnl
  refine hnl (-1) 2 ?_
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))] with x hx
  rcases hx with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- At frequency `π ≠ 0`, `charFun rademacherMeasure π = -1` has unit modulus `1`. -/
theorem norm_charFun_rademacherMeasure_pi :
    charFun TauCeti.Probability.rademacherMeasure Real.pi = -1 ∧
      ‖charFun TauCeti.Probability.rademacherMeasure Real.pi‖ = 1 := by
  rw [TauCeti.Probability.charFun_rademacherMeasure, Real.cos_pi]
  simp

private lemma ae_mem_shift_two_int_convolutionPower_rademacher (n : ℕ) :
    ∀ᵐ x ∂(TauCeti.Probability.rademacherMeasure.convolutionPower n),
      ∃ k : ℤ, x = (n : ℝ) + 2 * (k : ℝ) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, ae_dirac_eq]
    exact Filter.eventually_pure.mpr ⟨0, by simp⟩
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv]
    have hset : MeasurableSet {z : ℝ | ∃ k : ℤ, z = ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ)} := by
      have heq : {z : ℝ | ∃ k : ℤ, z = ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ)} =
          Set.range fun k : ℤ ↦ ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) := by ext z; simp [eq_comm]
      rw [heq]; exact (Set.countable_range _).measurableSet
    rw [ae_map_iff measurable_add.aemeasurable hset]
    have h1 : ∀ᵐ p : ℝ × ℝ
        ∂((TauCeti.Probability.rademacherMeasure.convolutionPower n).prod
          TauCeti.Probability.rademacherMeasure),
        ∃ k : ℤ, p.1 = (n : ℝ) + 2 * (k : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae ih
    have h2 : ∀ᵐ p : ℝ × ℝ
        ∂((TauCeti.Probability.rademacherMeasure.convolutionPower n).prod
          TauCeti.Probability.rademacherMeasure),
        p.2 = 1 ∨ p.2 = -1 :=
      Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure)))
    filter_upwards [h1, h2] with ⟨x, y⟩ ⟨k, hxk⟩ hy
    rcases hy with rfl | rfl
    · exact ⟨k, by rw [hxk]; push_cast; ring⟩
    · exact ⟨k - 1, by rw [hxk]; push_cast; ring⟩

/-- **Negative witness refuting Stone's LLT without `IsNonLattice`**: for `rademacherMeasure`,
all odd convolution powers vanish on `[0, 1)`, so both the pointwise `[0, 1)` limit and the
uniform `⨆ s : ℝ` Stone local CLT fail at `h = 1`. -/
theorem not_tendsto_sqrt_mul_convolutionPower_rademacherMeasure_Ico_zero_one :
    ¬ Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) *
          (TauCeti.Probability.rademacherMeasure.convolutionPower n).real (Set.Ico 0 1))
        atTop (𝓝 (1 / (Real.sqrt (2 * Real.pi) *
          Real.sqrt (variance id TauCeti.Probability.rademacherMeasure)))) ∧
      ¬ Tendsto (fun n : ℕ ↦ ⨆ s : ℝ,
        |Real.sqrt (n : ℝ) *
            (TauCeti.Probability.rademacherMeasure.convolutionPower n).real (Set.Ico s (s + 1)) -
          (1 / (Real.sqrt (2 * Real.pi) *
            Real.sqrt (variance id TauCeti.Probability.rademacherMeasure))) *
            Real.exp (-s ^ 2 / (2 * variance id TauCeti.Probability.rademacherMeasure * (n : ℝ)))|)
        atTop (𝓝 0) := by
  have hodd_zero : ∀ m : ℕ,
      (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * m + 1)).real
        (Set.Ico 0 1) = 0 := by
    intro m
    rw [measureReal_def]
    have hnull :
        (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * m + 1)) (Set.Ico 0 1) = 0 := by
      have hae0 : (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * m + 1))
          {x : ℝ | ¬ ∃ k : ℤ, x = ((2 * m + 1 : ℕ) : ℝ) + 2 * (k : ℝ)} = 0 :=
        ae_iff.mp (ae_mem_shift_two_int_convolutionPower_rademacher (2 * m + 1))
      have hsub : Set.Ico (0 : ℝ) 1 ⊆
          {x : ℝ | ¬ ∃ k : ℤ, x = ((2 * m + 1 : ℕ) : ℝ) + 2 * (k : ℝ)} := by
        intro x hx ⟨k, hxk⟩
        push_cast at hxk
        have h1 : (0 : ℝ) ≤ ((2 * (m : ℤ) + 1 + 2 * k : ℤ) : ℝ) := by
          push_cast; linarith [hx.1, hxk]
        have h2 : ((2 * (m : ℤ) + 1 + 2 * k : ℤ) : ℝ) < 1 := by
          push_cast; linarith [hx.2, hxk]
        have h1' : (0 : ℤ) ≤ 2 * (m : ℤ) + 1 + 2 * k := by exact_mod_cast h1
        have h2' : 2 * (m : ℤ) + 1 + 2 * k < 1 := by exact_mod_cast h2
        omega
      exact measure_mono_null hsub hae0
    rw [hnull, ENNReal.toReal_zero]
  have hvar : variance id TauCeti.Probability.rademacherMeasure = 1 :=
    TauCeti.Probability.variance_id_rademacherMeasure
  have hL_pos : 0 < 1 / (Real.sqrt (2 * Real.pi) *
      Real.sqrt (variance id TauCeti.Probability.rademacherMeasure)) := by
    rw [hvar]; positivity
  constructor
  · intro hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hL_pos
    have hdist := hN (2 * N + 1) (by omega)
    rw [hodd_zero N, mul_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hL_pos] at hdist
    exact hdist.false
  · intro hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hL_pos
    have hdist := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    have hle : 1 / (Real.sqrt (2 * Real.pi) *
          Real.sqrt (variance id TauCeti.Probability.rademacherMeasure)) ≤
        ⨆ s : ℝ, |Real.sqrt ((2 * N + 1 : ℕ) : ℝ) *
            (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * N + 1)).real
              (Set.Ico s (s + 1)) -
          (1 / (Real.sqrt (2 * Real.pi) *
            Real.sqrt (variance id TauCeti.Probability.rademacherMeasure))) *
            Real.exp (-s ^ 2 / (2 * variance id TauCeti.Probability.rademacherMeasure *
              ((2 * N + 1 : ℕ) : ℝ)))| := by
      have hterm := le_ciSup (bddAbove_range_abs_sqrt_mul_interval_sub_gaussian
        (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * N + 1)) Set.Ico
        (2 * N + 1) 1 (variance id TauCeti.Probability.rademacherMeasure)) 0
      simpa only [zero_add, hodd_zero N, mul_zero, neg_zero, sq, zero_div, Real.exp_zero, mul_one,
        zero_sub, abs_neg, abs_of_pos hL_pos] using hterm
    linarith [le_abs_self (⨆ s : ℝ, |Real.sqrt ((2 * N + 1 : ℕ) : ℝ) *
        (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * N + 1)).real
          (Set.Ico s (s + 1)) -
      (1 / (Real.sqrt (2 * Real.pi) *
        Real.sqrt (variance id TauCeti.Probability.rademacherMeasure))) *
        Real.exp (-s ^ 2 / (2 * variance id TauCeti.Probability.rademacherMeasure *
          ((2 * N + 1 : ℕ) : ℝ)))|)]

end Witnesses

end ProbabilityTheory
