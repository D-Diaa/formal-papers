module

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.Reversible.DetailedBalance

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Gap, Rayleigh–Dirichlet Identification, Variance Decay, and Mixing Bounds

This module bridges the spectral theory of finite reversible Markov chains
(`Matrix.secondEigenvalue`, `Matrix.spectralGap`, `Matrix.absSpectralGap`, `Matrix.mixingTime`)
with the variational kernel framework (`ProbabilityTheory.Kernel.spectralGap`,
`ProbabilityTheory.Kernel.bottleneckRatio`, Cheeger's inequality) and establishes:

1. **Real spectrum in `[-1, 1]` and eigenvalue `1` on constants** for row-stochastic matrices,
   together with strict positivity of the absolute spectral gap for lazy irreducible chains.
2. **Rayleigh–Dirichlet identification**: for every finite reversible stochastic matrix `P` with
   strictly positive stationary distribution `π`,
   `(stochasticMatrixToKernel hP).spectralGap hπ.toPMF.toMeasure = P.spectralGap`
   `= 1 - P.secondEigenvalue`, and symmetrically `κ.spectralGap π = κ.toRealMatrix.spectralGap`
   for any finite reversible Markov kernel `κ` with strictly positive probability measure `π`. This
   immediately transfers Cheeger's inequality between `Kernel.bottleneckRatio` and
   `Matrix.spectralGap`.
3. **Unrestricted variance decay and Cauchy–Schwarz `L²(π)`-to-TV bounds** in both matrix and
   kernel formulations: `l2Var π (P ^ t *ᵥ f) ≤ (1 - P.absSpectralGap) ^ (2 * t) * l2Var π f`
   for arbitrary `f : S → ℝ`, and
   `2 * tvDistVec ((P ^ t) x) π ≤ √((1 - π x) / π x) * (1 - P.absSpectralGap) ^ t`.
4. **Canonical kernel mixing time** (`ProbabilityTheory.Kernel.maxTvDist`,
   `ProbabilityTheory.Kernel.mixingTime`), exact identification with `Matrix.maxTvDist` and
   `Matrix.mixingTime`, Levin–Peres–Wilmer upper and lower bounds (Theorems 12.3 and 12.4) in
   both matrix and kernel form, and the Cheeger-to-mixing-time upper bound for lazy reversible
   irreducible kernels.

## Main declarations

* `Matrix.mem_Icc_of_mem_spectrum_real_of_isStochasticMatrix`,
  `Matrix.mulVec_const_of_isStochasticMatrix`,
  `Matrix.one_mem_spectrum_real_of_isStochasticMatrix`,
  `Matrix.absSpectralGap_lazyChain_pos_of_isIrreducible`,
  `Matrix.absSpectralGap_lazyChain_eq_half_spectralGap`.
* `ProbabilityTheory.Kernel.spectralGap_stochasticMatrixToKernel`,
  `ProbabilityTheory.Kernel.one_sub_secondEigenvalue_eq_kernel_spectralGap`,
  `ProbabilityTheory.Kernel.spectralGap_eq_toRealMatrix_spectralGap`,
  `ProbabilityTheory.Kernel.IsReversible.cheeger_inequality_toRealMatrix`,
  `Matrix.cheeger_inequality_spectralGap`.
* `Matrix.l2Var_pow_mulVec_le_absSpectralGap`,
  `Matrix.l2Var_pow_mulVec_le_spectralGap_of_spectrum_nonneg`,
  `Matrix.l2Var_lazyChain_pow_mulVec_le`,
  `ProbabilityTheory.Kernel.IsReversible.stationaryVar_iterate_le`,
  `Matrix.two_mul_tvDistVec_pow_row_le_absSpectralGap`,
  `ProbabilityTheory.Kernel.IsReversible.tvDist_pow_le_absSpectralGap`,
  `ProbabilityTheory.Kernel.IsReversible.probTvDist_pow_le_absSpectralGap`.
* `ProbabilityTheory.Kernel.maxTvDist`, `ProbabilityTheory.Kernel.mixingTime`,
  `ProbabilityTheory.Kernel.maxTvDist_stochasticMatrixToKernel`,
  `ProbabilityTheory.Kernel.mixingTime_stochasticMatrixToKernel`,
  `ProbabilityTheory.Kernel.mixingTime_eq_toRealMatrix_mixingTime`,
  `Matrix.mixingTime_le_ceil_absSpectralGap_inv_mul_log`,
  `Matrix.absSpectralGap_inv_sub_one_mul_log_le_mixingTime`,
  `ProbabilityTheory.Kernel.IsReversible.mixingTime_le_ceil_absSpectralGap_inv_mul_log`,
  `ProbabilityTheory.Kernel.IsReversible.absSpectralGap_inv_sub_one_mul_log_le_mixingTime`,
  `ProbabilityTheory.Kernel.IsReversible.mixingTime_stdLazyKernel_le_ceil_bottleneckRatio`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory

/-! ### 1. Real spectrum in `[-1, 1]`, constant eigenvector, and lazy gap positivity -/

namespace Matrix
open ProbabilityTheory

section SpectrumAndLazyGap
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every real eigenvalue of a finite row-stochastic matrix lies in `[-1, 1]`. -/
theorem mem_Icc_of_mem_spectrum_real_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {r : ℝ} (hr : r ∈ spectrum ℝ P) :
    r ∈ Set.Icc (-1 : ℝ) 1 := by
  have hrootR : P.charpoly.IsRoot r := by
    rwa [← Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hrootC : (P.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
    have hchar : (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map P Complex.ofRealHom
    rw [hchar, Polynomial.IsRoot.def]
    change Polynomial.eval (Complex.ofRealHom r) (P.charpoly.map Complex.ofRealHom) = 0
    rw [Polynomial.eval_map_apply, Polynomial.IsRoot.def.mp hrootR, map_zero]
  have hspecC : (r : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootC
  have hnorm : ‖(r : ℂ)‖ ≤ 1 := norm_le_one_of_mem_spectrum_of_isStochasticMatrix hP hspecC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
  exact hnorm

omit [DecidableEq S] in
/-- A row-stochastic matrix fixes every constant observable `fun _ ↦ c`. -/
theorem mulVec_const_of_isStochasticMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (c : ℝ) :
    P *ᵥ (fun _ : S ↦ c) = fun _ : S ↦ c := by
  ext x
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hP.row_sum x, one_mul]

/-- Every row-stochastic matrix on a nonempty finite state space has `1` in its real spectrum. -/
theorem one_mem_spectrum_real_of_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    (1 : ℝ) ∈ spectrum ℝ P := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, Matrix.isUnit_iff_isUnit_det]
  intro hunit
  have hmul : (1 - P) *ᵥ (fun _ : S ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_const_of_isStochasticMatrix hP 1, sub_self]
  have hzero : (fun _ : S ↦ (1 : ℝ)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hunit) hmul
  have x₀ : S := Classical.arbitrary S
  have h10 : (1 : ℝ) = 0 := congr_fun hzero x₀
  norm_num at h10

/-- The lazy chain of any irreducible row-stochastic matrix has strictly positive absolute
spectral gap. -/
theorem absSpectralGap_lazyChain_pos_of_isIrreducible {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    0 < P.lazyChain.absSpectralGap :=
  absSpectralGap_pos_of_isPrimitive (isStochasticMatrix_lazyChain hP)
    (isPrimitive_lazyChain_of_isIrreducible hIrr)

/-- For a nontrivial finite reversible chain, the absolute spectral gap of the lazy chain equals
half the spectral gap of the original chain. -/
theorem absSpectralGap_lazyChain_eq_half_spectralGap [Nontrivial S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.absSpectralGap = (1 / 2 : ℝ) * P.spectralGap := by
  rw [absSpectralGap_lazyChain hP hrev hπ_prob hπ, spectralGap_def]
  ring

end SpectrumAndLazyGap

/-! ### 2. Unrestricted variance decay and Cauchy–Schwarz `L²(π)`-to-TV bounds -/

section VarianceAndTvDecay
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Unrestricted variance decay for a reversible stochastic matrix: for every observable
`f : S → ℝ` and every step `t : ℕ`,
`Var_π(P ^ t *ᵥ f) ≤ (1 - P.absSpectralGap) ^ (2 * t) * Var_π(f)`. -/
theorem l2Var_pow_mulVec_le_absSpectralGap {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (t : ℕ) (f : S → ℝ) :
    l2Var π (P ^ t *ᵥ f) ≤ (1 - P.absSpectralGap) ^ (2 * t) * l2Var π f := by
  set c : ℝ := l2Inner π f (fun _ ↦ 1)
  set g : S → ℝ := fun x ↦ f x - c
  have hg_mean : l2Inner π g (fun _ ↦ 1) = 0 := by
    simp only [g, l2Inner_def, mul_one]
    have hsub : ∑ x : S, π x * (f x - c) = (∑ x : S, π x * f x) - c * ∑ x : S, π x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsub, hπ_prob.sum_eq_one, mul_one]
    simp [c, l2Inner_def]
  have hPg : P ^ t *ᵥ g = fun x ↦ (P ^ t *ᵥ f) x - c := by
    ext x
    have hconst : (P ^ t *ᵥ (fun _ : S ↦ c)) x = c :=
      congr_fun (mulVec_const_of_isStochasticMatrix (hP.pow t) c) x
    have hg_eq : g = f - fun _ : S ↦ c := rfl
    rw [hg_eq, Matrix.mulVec_sub, Pi.sub_apply, hconst]
  have hvar_lhs : l2Var π (P ^ t *ᵥ f) = l2Inner π (P ^ t *ᵥ g) (P ^ t *ᵥ g) := by
    have hstat : IsStationaryMeasure (P ^ t) π := (hrev.isStationaryMeasure hP).pow t
    rw [l2Var_eq_l2Inner_sub_mean hπ_prob, l2Inner_mulVec_one_eq hstat, hPg]
  have hvar_rhs : l2Var π f = l2Inner π g g := l2Var_eq_l2Inner_sub_mean hπ_prob f
  rw [hvar_lhs, hvar_rhs, absSpectralGap_def, sub_sub_cancel]
  exact l2Inner_pow_mulVec_le hP hrev hπ_prob hπ t hg_mean

/-- Variance decay controlled by `P.spectralGap` when all real eigenvalues of `P` are nonnegative.
-/
theorem l2Var_pow_mulVec_le_spectralGap_of_spectrum_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r) (t : ℕ) (f : S → ℝ) :
    l2Var π (P ^ t *ᵥ f) ≤ (1 - P.spectralGap) ^ (2 * t) * l2Var π f := by
  by_cases hnt : Nontrivial S
  · have hgap : P.absSpectralGap = P.spectralGap := by
      rw [absSpectralGap_def, spectralGap_def,
        secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hπ_prob hπ hspec]
    rw [← hgap]
    exact l2Var_pow_mulVec_le_absSpectralGap hP hrev hπ_prob hπ t f
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [l2Var_of_subsingleton hπ_prob, l2Var_of_subsingleton hπ_prob, mul_zero]

/-- Variance decay for the lazy chain of any reversible stochastic matrix, controlled directly by
`P.lazyChain.spectralGap`. -/
theorem l2Var_lazyChain_pow_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (t : ℕ) (f : S → ℝ) :
    l2Var π (P.lazyChain ^ t *ᵥ f) ≤ (1 - P.lazyChain.spectralGap) ^ (2 * t) * l2Var π f :=
  l2Var_pow_mulVec_le_spectralGap_of_spectrum_nonneg (isStochasticMatrix_lazyChain hP)
    (isReversibleMeasure_lazyChain hrev) hπ_prob hπ
    (fun _ hr ↦ nonneg_of_mem_spectrum_lazyChain hP hrev hπ_prob hπ hr) t f

/-- Cauchy–Schwarz `L²(π)`-to-TV bound written directly in terms of `1 - P.absSpectralGap`:
`2 * tvDistVec ((P ^ t) x) π ≤ √((1 - π x) / π x) * (1 - P.absSpectralGap) ^ t`. -/
theorem two_mul_tvDistVec_pow_row_le_absSpectralGap {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) (x : S) :
    2 * tvDistVec ((P ^ t) x) π ≤ √((1 - π x) / π x) * (1 - P.absSpectralGap) ^ t := by
  have h := tvDistVec_pow_row_le_sqrt_sub hP hrev hπ_prob hπ t x
  rw [absSpectralGap_def, sub_sub_cancel]
  linarith

end VarianceAndTvDecay

/-! ### 3. Levin–Peres–Wilmer upper and lower mixing-time bounds (Theorems 12.3 & 12.4) -/

section LpwMatrixBounds
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Levin–Peres–Wilmer Theorem 12.3 (explicit `⌈γ_*⁻¹ * log (1 / (ε * π_min))⌉₊` upper bound) for
every primitive reversible row-stochastic matrix and every `ε > 0`. -/
theorem mixingTime_le_ceil_absSpectralGap_inv_mul_log [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    P.mixingTime π ε ≤
      ⌈P.absSpectralGap⁻¹ * Real.log (1 / (ε * univ.inf' univ_nonempty π))⌉₊ := by
  set m : ℝ := univ.inf' univ_nonempty π
  by_cases hεm : ε * m ≤ 1
  · have hle := mixingTime_le_relaxationTime_mul_log_inv_mul hP hPrim hrev hπ_prob hε hεm
    have hcast : (P.mixingTime π ε : ℝ) ≤
        (⌈P.absSpectralGap⁻¹ * Real.log (1 / (ε * m))⌉₊ : ℝ) := by
      rw [relaxationTime_def, one_div] at hle
      rw [one_div]
      exact hle.trans (Nat.le_ceil _)
    exact_mod_cast hcast
  · push Not at hεm
    have hm_le : m ≤ 1 := hπ_prob.inf'_le_one
    have h1_le_ε : 1 ≤ ε := by nlinarith
    have hmix0 : P.mixingTime π ε ≤ 0 := by
      refine mixingTime_le_of_le ?_
      refine maxTvDist_le_of_forall hε.le fun ν hν ↦ ?_
      rw [pow_zero, Matrix.vecMul_one]
      exact (tvDistVec_le_one hν hπ_prob).trans h1_le_ε
    exact hmix0.trans (Nat.zero_le _)

/-- Levin–Peres–Wilmer Theorem 12.4 (explicit `(γ_*⁻¹ - 1) * log (1 / (2 * ε))` lower bound) for
every primitive reversible row-stochastic matrix and every `ε > 0`. -/
theorem absSpectralGap_inv_sub_one_mul_log_le_mixingTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    (P.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * ε)) ≤ (P.mixingTime π ε : ℝ) := by
  have h := relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime hP hPrim hrev hπ_prob hε
  simpa [relaxationTime_def, one_div] using h

end LpwMatrixBounds

end Matrix

/-! ### 4. Rayleigh–Dirichlet bridge (`Matrix.spectralGap` ↔ `Kernel.spectralGap`) and Cheeger -/

namespace ProbabilityTheory

section RayleighDirichletBridge
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Rayleigh–Dirichlet identification: for every finite reversible stochastic matrix `P` with
strictly positive stationary probability distribution `π`, the variational kernel spectral gap of
`stochasticMatrixToKernel hP` equals the algebraic spectral gap `P.spectralGap`. -/
theorem Kernel.spectralGap_stochasticMatrixToKernel {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    (stochasticMatrixToKernel hP).spectralGap hπ_prob.toPMF.toMeasure = P.spectralGap := by
  classical
  have : Nonempty S := hπ_prob.nonempty
  by_cases hnt : Nontrivial S
  · obtain ⟨f₀, hf₀_var, _⟩ :=
      Matrix.exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ
    have hex : ∃ f : S → ℝ, 0 < Kernel.stationaryVar hπ_prob.toPMF.toMeasure f := by
      refine ⟨f₀, ?_⟩
      rw [Kernel.stationaryVar_toPMF_toMeasure, hf₀_var]
      norm_num
    rw [Kernel.spectralGap_def, Matrix.spectralGap_eq_sInf_div hP hrev hπ_prob hπ]
    split_ifs
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, ?_, ?_⟩
      · change 0 < l2Var π f
        rwa [← Kernel.stationaryVar_toPMF_toMeasure hπ_prob]
      · rw [Kernel.dirichletEnergy_stochasticMatrixToKernel, Kernel.stationaryVar_toPMF_toMeasure]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, ?_, ?_⟩
      · change 0 < Kernel.stationaryVar hπ_prob.toPMF.toMeasure f
        rwa [Kernel.stationaryVar_toPMF_toMeasure hπ_prob]
      · rw [Kernel.dirichletEnergy_stochasticMatrixToKernel, Kernel.stationaryVar_toPMF_toMeasure]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hno : ¬ ∃ f : S → ℝ, 0 < Kernel.stationaryVar hπ_prob.toPMF.toMeasure f := by
      rintro ⟨f, hf⟩
      rw [Kernel.stationaryVar_toPMF_toMeasure, l2Var_of_subsingleton hπ_prob] at hf
      exact lt_irrefl 0 hf
    rw [Kernel.spectralGap_def, Matrix.spectralGap_of_subsingleton hP]
    split_ifs
    rfl

/-- Explicit Rayleigh–Dirichlet eigenvalue identity:
`1 - P.secondEigenvalue = (stochasticMatrixToKernel hP).spectralGap hπ_prob.toPMF.toMeasure`. -/
theorem Kernel.one_sub_secondEigenvalue_eq_kernel_spectralGap {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    1 - P.secondEigenvalue =
      (stochasticMatrixToKernel hP).spectralGap hπ_prob.toPMF.toMeasure := by
  rw [← Matrix.spectralGap_def,
    Kernel.spectralGap_stochasticMatrixToKernel hP hrev hπ_prob hπ]

/-- Symmetrically, for any finite reversible Markov kernel `κ` with strictly positive probability
measure `π`, `κ.spectralGap π = κ.toRealMatrix.spectralGap`. -/
theorem Kernel.spectralGap_eq_toRealMatrix_spectralGap (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ : ∀ x : S, 0 < π.real {x}) :
    κ.spectralGap π = κ.toRealMatrix.spectralGap := by
  have hrevM : IsReversibleMeasure κ.toRealMatrix (fun x ↦ π.real {x}) :=
    (Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev
  have h := Kernel.spectralGap_stochasticMatrixToKernel κ.isStochasticMatrix_toRealMatrix
    hrevM (isProbDist_measureReal_singleton π) hπ
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix,
    toPMF_toMeasure_measureReal_singleton] using h

/-- Cheeger's inequality transferred to `κ.toRealMatrix.spectralGap` for any finite reversible
Markov kernel `κ` with strictly positive probability measure `π`. -/
theorem Kernel.IsReversible.cheeger_inequality_toRealMatrix {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ : ∀ x : S, 0 < π.real {x}) :
    κ.bottleneckRatio π ^ 2 / 2 ≤ κ.toRealMatrix.spectralGap ∧
      κ.toRealMatrix.spectralGap ≤ 2 * κ.bottleneckRatio π := by
  rw [← Kernel.spectralGap_eq_toRealMatrix_spectralGap κ π hrev hπ]
  exact hrev.cheeger_inequality

end RayleighDirichletBridge

end ProbabilityTheory

namespace Matrix
open ProbabilityTheory

/-- Cheeger's inequality for a reversible stochastic matrix `P` via its canonical Markov kernel. -/
theorem cheeger_inequality_spectralGap {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    (stochasticMatrixToKernel hP).bottleneckRatio hπ_prob.toPMF.toMeasure ^ 2 / 2 ≤
        P.spectralGap ∧
      P.spectralGap ≤
        2 * (stochasticMatrixToKernel hP).bottleneckRatio hπ_prob.toPMF.toMeasure := by
  rw [← Kernel.spectralGap_stochasticMatrixToKernel hP hrev hπ_prob hπ]
  have hrevK : (stochasticMatrixToKernel hP).IsReversible hπ_prob.toPMF.toMeasure :=
    (isReversible_stochasticMatrixToKernel_iff hP hπ_prob).mpr hrev
  exact hrevK.cheeger_inequality

end Matrix

namespace ProbabilityTheory

/-! ### 5. Kernel variance decay, `L²(π)`-to-TV bounds, and canonical kernel mixing time -/

section KernelMixingTheory
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Unrestricted variance decay for a finite reversible Markov kernel `κ` with strictly positive
probability measure `π`. -/
theorem Kernel.IsReversible.stationaryVar_iterate_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ : ∀ x : S, 0 < π.real {x}) (t : ℕ) (f : S → ℝ) :
    Kernel.stationaryVar π ((markovStepOp κ)^[t] f) ≤
      (1 - κ.toRealMatrix.absSpectralGap) ^ (2 * t) * Kernel.stationaryVar π f := by
  rw [Kernel.markovStepOp_iterate_eq_toRealMatrix_pow_mulVec,
    Kernel.stationaryVar_eq_l2Var_measureReal, Kernel.stationaryVar_eq_l2Var_measureReal]
  exact Matrix.l2Var_pow_mulVec_le_absSpectralGap κ.isStochasticMatrix_toRealMatrix
    ((Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev)
    (isProbDist_measureReal_singleton π) hπ t f

/-- Cauchy–Schwarz `L²(π)`-to-TV decay bound for a finite reversible Markov kernel `κ` in terms of
`MeasureTheory.tvDist`. -/
theorem Kernel.IsReversible.tvDist_pow_le_absSpectralGap {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ : ∀ y : S, 0 < π.real {y}) (t : ℕ) (x : S) :
    MeasureTheory.tvDist ((κ ^ t) x) π ≤
      √((1 - π.real {x}) / π.real {x}) * (1 - κ.toRealMatrix.absSpectralGap) ^ t := by
  have htv : MeasureTheory.tvDist ((κ ^ t) x) π =
      2 * tvDistVec ((κ.toRealMatrix ^ t) x) (fun y ↦ π.real {y}) := by
    rw [← Kernel.probTvDist_kernel_pow_eq_tvDistVec_toRealMatrix κ π t x, probTvDist_def]
    ring
  rw [htv]
  exact Matrix.two_mul_tvDistVec_pow_row_le_absSpectralGap κ.isStochasticMatrix_toRealMatrix
    ((Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev)
    (isProbDist_measureReal_singleton π) hπ t x

/-- Cauchy–Schwarz `L²(π)`-to-TV decay bound for a finite reversible Markov kernel `κ` in terms of
`ProbabilityTheory.probTvDist`. -/
theorem Kernel.IsReversible.probTvDist_pow_le_absSpectralGap {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ : ∀ y : S, 0 < π.real {y}) (t : ℕ) (x : S) :
    probTvDist ((κ ^ t) x) π ≤
      (1 / 2 : ℝ) * √((1 - π.real {x}) / π.real {x}) *
        (1 - κ.toRealMatrix.absSpectralGap) ^ t := by
  rw [probTvDist_def]
  have h := hrev.tvDist_pow_le_absSpectralGap hπ t x
  linarith

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Worst-case probability total-variation distance to `π` at step `t` for a Markov kernel `κ`. -/
noncomputable def Kernel.maxTvDist (κ : Kernel S S) (π : Measure S) (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ν : Measure S, IsProbabilityMeasure ν ∧ r = probTvDist ((κ ^ t) ∘ₘ ν) π}

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Definitional equality for `Kernel.maxTvDist`. -/
lemma Kernel.maxTvDist_def (κ : Kernel S S) (π : Measure S) (t : ℕ) :
    κ.maxTvDist π t =
      sSup {r : ℝ | ∃ ν : Measure S, IsProbabilityMeasure ν ∧ r = probTvDist ((κ ^ t) ∘ₘ ν) π} := by
  rfl

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- `Kernel.maxTvDist` is nonnegative. -/
lemma Kernel.maxTvDist_nonneg (κ : Kernel S S) (π : Measure S) (t : ℕ) :
    0 ≤ κ.maxTvDist π t := by
  rw [Kernel.maxTvDist_def]
  exact Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ probTvDist_nonneg _ _

/-- `Kernel.maxTvDist` of `stochasticMatrixToKernel hP` coincides with `P.maxTvDist π t`. -/
theorem Kernel.maxTvDist_stochasticMatrixToKernel {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ : IsProbDist π) (t : ℕ) :
    (stochasticMatrixToKernel hP).maxTvDist hπ.toPMF.toMeasure t = P.maxTvDist π t := by
  rw [Kernel.maxTvDist_def, Matrix.maxTvDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨fun x ↦ ν.real {x}, isProbDist_measureReal_singleton ν, ?_⟩
    rw [tvDistVec_vecMul_pow_eq_probTvDist_stochasticMatrixToKernel hP
      (isProbDist_measureReal_singleton ν) hπ t, toPMF_toMeasure_measureReal_singleton ν]
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨hν.toPMF.toMeasure, inferInstance, ?_⟩
    exact tvDistVec_vecMul_pow_eq_probTvDist_stochasticMatrixToKernel hP hν hπ t

/-- `Kernel.maxTvDist` of a finite Markov kernel equals `Matrix.maxTvDist` of `κ.toRealMatrix`. -/
theorem Kernel.maxTvDist_eq_toRealMatrix_maxTvDist (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (t : ℕ) :
    κ.maxTvDist π t = κ.toRealMatrix.maxTvDist (fun x ↦ π.real {x}) t := by
  have h := Kernel.maxTvDist_stochasticMatrixToKernel κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π) t
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix,
    toPMF_toMeasure_measureReal_singleton] using h

omit [DecidableEq S] in
/-- Pointwise `Finset.sup'` formula for `Kernel.maxTvDist` on a nonempty finite state space. -/
theorem Kernel.maxTvDist_eq_sup' [Nonempty S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (t : ℕ) :
    κ.maxTvDist π t = univ.sup' univ_nonempty (fun x : S ↦ probTvDist ((κ ^ t) x) π) := by
  classical
  rw [Kernel.maxTvDist_eq_toRealMatrix_maxTvDist, Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_congr _ rfl fun x _ ↦ ?_
  exact (Kernel.probTvDist_kernel_pow_eq_tvDistVec_toRealMatrix κ π t x).symm

omit [Fintype S] [DecidableEq S] in
/-- `Kernel.maxTvDist` is antitone in `t` for any finite Markov kernel `κ` preserving `π`. -/
theorem Kernel.maxTvDist_antitone [Finite S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) :
    Antitone (κ.maxTvDist π) := by
  have := Fintype.ofFinite S
  classical
  have hstat : IsStationaryMeasure κ.toRealMatrix (fun x ↦ π.real {x}) :=
    (Kernel.invariant_iff_isStationaryMeasure_toRealMatrix κ π).mp hinv
  intro s t hst
  rw [Kernel.maxTvDist_eq_toRealMatrix_maxTvDist, Kernel.maxTvDist_eq_toRealMatrix_maxTvDist]
  exact Matrix.maxTvDist_antitone κ.isStochasticMatrix_toRealMatrix hstat hst

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Discrete-time mixing time `t_mix(κ, π, ε)` of a Markov kernel `κ` with target measure `π`. -/
noncomputable def Kernel.mixingTime (κ : Kernel S S) (π : Measure S) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | κ.maxTvDist π t ≤ ε}

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Definitional equality for `Kernel.mixingTime`. -/
lemma Kernel.mixingTime_def (κ : Kernel S S) (π : Measure S) (ε : ℝ) :
    κ.mixingTime π ε = sInf {t : ℕ | κ.maxTvDist π t ≤ ε} := by
  rfl

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Upper bound criterion for `Kernel.mixingTime`. -/
lemma Kernel.mixingTime_le_of_le (κ : Kernel S S) (π : Measure S) {ε : ℝ} {t : ℕ}
    (ht : κ.maxTvDist π t ≤ ε) :
    κ.mixingTime π ε ≤ t :=
  Nat.sInf_le ht

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Attainment of the mixing threshold at `κ.mixingTime π ε` whenever some step achieves `≤ ε`. -/
theorem Kernel.maxTvDist_mixingTime_le (κ : Kernel S S) (π : Measure S) {ε : ℝ}
    (h : ∃ t : ℕ, κ.maxTvDist π t ≤ ε) :
    κ.maxTvDist π (κ.mixingTime π ε) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | κ.maxTvDist π t ≤ ε}.Nonempty from h)

/-- `Kernel.mixingTime` of `stochasticMatrixToKernel hP` coincides with `P.mixingTime π ε`. -/
@[simp, grind =]
theorem Kernel.mixingTime_stochasticMatrixToKernel {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ : IsProbDist π) (ε : ℝ) :
    (stochasticMatrixToKernel hP).mixingTime hπ.toPMF.toMeasure ε = P.mixingTime π ε := by
  rw [Kernel.mixingTime_def, Matrix.mixingTime_def]
  congr 1
  ext t
  simp [Kernel.maxTvDist_stochasticMatrixToKernel hP hπ t]

/-- `Kernel.mixingTime` of a finite Markov kernel coincides with `Matrix.mixingTime` of
`κ.toRealMatrix`. -/
theorem Kernel.mixingTime_eq_toRealMatrix_mixingTime (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (ε : ℝ) :
    κ.mixingTime π ε = κ.toRealMatrix.mixingTime (fun x ↦ π.real {x}) ε := by
  have h := Kernel.mixingTime_stochasticMatrixToKernel κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π) ε
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix,
    toPMF_toMeasure_measureReal_singleton] using h

/-- Levin–Peres–Wilmer Theorem 12.3 for finite primitive reversible Markov kernels. -/
theorem Kernel.IsReversible.mixingTime_le_ceil_absSpectralGap_inv_mul_log [Nonempty S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hPrim : κ.toRealMatrix.IsPrimitive) {ε : ℝ} (hε : 0 < ε) :
    κ.mixingTime π ε ≤
      ⌈κ.toRealMatrix.absSpectralGap⁻¹ *
        Real.log (1 / (ε * univ.inf' univ_nonempty (fun x : S ↦ π.real {x})))⌉₊ := by
  rw [Kernel.mixingTime_eq_toRealMatrix_mixingTime]
  exact Matrix.mixingTime_le_ceil_absSpectralGap_inv_mul_log κ.isStochasticMatrix_toRealMatrix
    hPrim ((Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev)
    (isProbDist_measureReal_singleton π) hε

/-- Levin–Peres–Wilmer Theorem 12.4 for finite primitive reversible Markov kernels. -/
theorem Kernel.IsReversible.absSpectralGap_inv_sub_one_mul_log_le_mixingTime
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hPrim : κ.toRealMatrix.IsPrimitive) {ε : ℝ} (hε : 0 < ε) :
    (κ.toRealMatrix.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * ε)) ≤
      (κ.mixingTime π ε : ℝ) := by
  rw [Kernel.mixingTime_eq_toRealMatrix_mixingTime]
  exact Matrix.absSpectralGap_inv_sub_one_mul_log_le_mixingTime κ.isStochasticMatrix_toRealMatrix
    hPrim ((Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev)
    (isProbDist_measureReal_singleton π) hε

omit [DecidableEq S] in
/-- Conductance (Cheeger) mixing-time upper bound for the lazy version of a nontrivial finite
irreducible reversible Markov kernel:
`t_mix(κ_lazy, π, ε) ≤ ⌈(4 / Φ(κ, π)²) * log(1 / (ε * π_min))⌉₊`. -/
theorem Kernel.IsReversible.mixingTime_stdLazyKernel_le_ceil_bottleneckRatio [Nontrivial S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hIrr : κ.toRealMatrix.IsIrreducible) {ε : ℝ} (hε : 0 < ε) :
    κ.stdLazyKernel.mixingTime π ε ≤
      ⌈(4 / κ.bottleneckRatio π ^ 2) *
        Real.log (1 / (ε * univ.inf' univ_nonempty (fun x : S ↦ π.real {x})))⌉₊ := by
  classical
  set P := κ.toRealMatrix
  set p : S → ℝ := fun x ↦ π.real {x}
  set m : ℝ := univ.inf' univ_nonempty p
  have hP : IsStochasticMatrix P := κ.isStochasticMatrix_toRealMatrix
  have hp_prob : IsProbDist p := isProbDist_measureReal_singleton π
  have hrevP : IsReversibleMeasure P p :=
    (Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev
  have hp_pos : ∀ x : S, 0 < p x :=
    hp_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrevP.isStationaryMeasure hP)
  have hPrimLazy : κ.stdLazyKernel.toRealMatrix.IsPrimitive := by
    rw [Kernel.toRealMatrix_stdLazyKernel]
    exact Matrix.isPrimitive_lazyChain_of_isIrreducible hIrr
  have hbase := hrev.stdLazyKernel.mixingTime_le_ceil_absSpectralGap_inv_mul_log hPrimLazy hε
  by_cases hεm : ε * m ≤ 1
  · have hlog_nonneg : 0 ≤ Real.log (1 / (ε * m)) := by
      have hm_pos : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun x _ ↦ hp_pos x
      exact Real.log_nonneg ((one_le_div (mul_pos hε hm_pos)).mpr hεm)
    have hgap_eq : κ.stdLazyKernel.toRealMatrix.absSpectralGap =
        (1 / 2 : ℝ) * κ.spectralGap π := by
      rw [Kernel.toRealMatrix_stdLazyKernel,
        Matrix.absSpectralGap_lazyChain_eq_half_spectralGap hP hrevP hp_prob hp_pos,
        Kernel.spectralGap_eq_toRealMatrix_spectralGap κ π hrev hp_pos]
    have hgap_pos : 0 < κ.spectralGap π := by
      rw [Kernel.spectralGap_eq_toRealMatrix_spectralGap κ π hrev hp_pos]
      have hlazy_pos : 0 < P.lazyChain.absSpectralGap :=
        Matrix.absSpectralGap_lazyChain_pos_of_isIrreducible hP hIrr
      rw [Matrix.absSpectralGap_lazyChain_eq_half_spectralGap hP hrevP hp_prob hp_pos] at hlazy_pos
      linarith
    have hphi_pos : 0 < κ.bottleneckRatio π := by
      have hch := hrev.spectralGap_le_two_mul_bottleneckRatio
      linarith
    have hcheeger : κ.bottleneckRatio π ^ 2 / 4 ≤ κ.stdLazyKernel.toRealMatrix.absSpectralGap := by
      rw [hgap_eq]
      have hch := hrev.half_sq_bottleneckRatio_le_spectralGap
      linarith
    have hinv_le : κ.stdLazyKernel.toRealMatrix.absSpectralGap⁻¹ ≤
        4 / κ.bottleneckRatio π ^ 2 := by
      have hpos1 : 0 < κ.bottleneckRatio π ^ 2 / 4 := by positivity
      have h := inv_anti₀ hpos1 hcheeger
      simpa [inv_div] using h
    refine hbase.trans (Nat.ceil_mono ?_)
    exact mul_le_mul_of_nonneg_right hinv_le hlog_nonneg
  · push Not at hεm
    have h1_le_ε : 1 ≤ ε := by
      have hm_le : m ≤ 1 := hp_prob.inf'_le_one
      nlinarith
    have hmix0 : κ.stdLazyKernel.mixingTime π ε ≤ 0 := by
      rw [Kernel.mixingTime_eq_toRealMatrix_mixingTime]
      refine Matrix.mixingTime_le_of_le ?_
      refine Matrix.maxTvDist_le_of_forall hε.le fun ν hν ↦ ?_
      rw [pow_zero, Matrix.vecMul_one]
      exact (tvDistVec_le_one hν hp_prob).trans h1_le_ε
    exact hmix0.trans (Nat.zero_le _)

end KernelMixingTheory

/-! ### 6. Non-degenerate witnesses and sharpness examples -/

section SpectralMixingWitnesses

/-- Non-degenerate three-state Rayleigh–Dirichlet witness: for `Matrix.birthDeathFinThree` with
asymmetric stationary distribution `(1/4, 1/2, 1/4)`, the matrix spectral gap, absolute spectral
gap, and variational kernel spectral gap all equal `1 / 4`. -/
theorem spectralGap_birthDeathFinThree_witness :
    let κ := stochasticMatrixToKernel Matrix.isStochasticMatrix_birthDeathFinThree
    let μ := Matrix.isProbDist_birthDeathPiFinThree.toPMF.toMeasure
    Matrix.birthDeathFinThree.spectralGap = 1 / 4 ∧
      Matrix.birthDeathFinThree.absSpectralGap = 1 / 4 ∧
      κ.spectralGap μ = 1 / 4 := by
  have hpi_pos : ∀ x : Fin 3, 0 < Matrix.birthDeathPiFinThree x := fun x ↦ by
    fin_cases x <;> simp [Matrix.birthDeathPiFinThree_apply]
  have hroots : ∀ r : ℝ,
      (r ≠ 1 ∧ Matrix.birthDeathFinThree.charpoly.IsRoot r) ∨
        (r = 1 ∧ 2 ≤ Matrix.birthDeathFinThree.charpoly.rootMultiplicity 1) ↔
      r = 3 / 4 ∨ r = 1 / 2 := by
    intro r
    rw [Matrix.charpoly_birthDeathFinThree]
    constructor
    · rintro (⟨hne, hroot⟩ | ⟨rfl, hmult⟩)
      · simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hroot
        rcases hroot with (h1 | h2) | h3
        · exact absurd (sub_eq_zero.mp h1) hne
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (sub_eq_zero.mp h3)
      · exfalso
        have hnz1 : (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        have hnz2 : (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        have hnz0 : (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hnz0 hnz1) hnz2),
          Polynomial.rootMultiplicity_mul (mul_ne_zero hnz0 hnz1),
          Polynomial.rootMultiplicity_X_sub_C_self] at hmult
        have hm1 : (Polynomial.X - Polynomial.C (3 / 4 : ℝ)).rootMultiplicity 1 = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def]; norm_num)
        have hm2 : (Polynomial.X - Polynomial.C (1 / 2 : ℝ)).rootMultiplicity 1 = 0 :=
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def]; norm_num)
        omega
    · rintro (rfl | rfl)
      · left
        refine ⟨by norm_num, ?_⟩
        simp [Polynomial.IsRoot.def]
      · left
        refine ⟨by norm_num, ?_⟩
        simp [Polynomial.IsRoot.def]
  have hlam2 : Matrix.birthDeathFinThree.secondEigenvalue = 3 / 4 := by
    rw [Matrix.secondEigenvalue_def]
    have hset : {r : ℝ | (r ≠ 1 ∧ Matrix.birthDeathFinThree.charpoly.IsRoot r) ∨
        (r = 1 ∧ 2 ≤ Matrix.birthDeathFinThree.charpoly.rootMultiplicity 1)} =
        {3 / 4, 1 / 2} := by
      ext r
      simpa using hroots r
    rw [hset, csSup_pair]
    norm_num
  have hgap : Matrix.birthDeathFinThree.spectralGap = 1 / 4 := by
    rw [Matrix.spectralGap_def, hlam2]; norm_num
  have habs : Matrix.birthDeathFinThree.absSpectralGap = 1 / 4 := by
    have hpos : ∀ r ∈ spectrum ℝ Matrix.birthDeathFinThree, 0 ≤ r :=
      fun r hr ↦ (Matrix.pos_of_mem_spectrum_birthDeathFinThree r hr).le
    rw [Matrix.absSpectralGap_def,
      Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
        Matrix.isStochasticMatrix_birthDeathFinThree Matrix.isReversibleMeasure_birthDeathFinThree
        Matrix.isProbDist_birthDeathPiFinThree hpi_pos hpos,
      hlam2]
    norm_num
  have hk : (stochasticMatrixToKernel Matrix.isStochasticMatrix_birthDeathFinThree).spectralGap
      Matrix.isProbDist_birthDeathPiFinThree.toPMF.toMeasure = 1 / 4 := by
    rw [Kernel.spectralGap_stochasticMatrixToKernel Matrix.isStochasticMatrix_birthDeathFinThree
      Matrix.isReversibleMeasure_birthDeathFinThree Matrix.isProbDist_birthDeathPiFinThree
      hpi_pos, hgap]
  exact ⟨hgap, habs, hk⟩

/-- Kernel mixing-time witness for the two-state flip chain matching `Matrix.mixingTime`. -/
theorem mixingTime_flipChainFinTwo_kernel_witness :
    let hπ : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      rw [isProbDist_iff]; constructor <;> norm_num
    let κ := stochasticMatrixToKernel Matrix.isStochasticMatrix_flipChainFinTwo
    κ.mixingTime hπ.toPMF.toMeasure (1 / 4) = 1 ∧
      κ.mixingTime hπ.toPMF.toMeasure (1 / 8) = 2 := by
  have hπ : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [isProbDist_iff]; constructor <;> norm_num
  exact ⟨by
      rw [Kernel.mixingTime_stochasticMatrixToKernel _ hπ]
      exact Matrix.mixingTime_flipChainFinTwo_quarter,
    by
      rw [Kernel.mixingTime_stochasticMatrixToKernel _ hπ]
      exact Matrix.mixingTime_flipChainFinTwo_eighth⟩

/-- Sharpness witness separating `spectralGap` from `absSpectralGap`: on the periodic swap chain
`swapMatrixFinTwo`, the spectral gap is `2` while the absolute spectral gap is `0` (due to the
eigenvalue `-1`), whereas lazy damping yields `absSpectralGap = 1`. -/
theorem swapMatrixFinTwo_spectralGap_gap_separation :
    swapMatrixFinTwo.spectralGap = 2 ∧
      swapMatrixFinTwo.absSpectralGap = 0 ∧
      swapMatrixFinTwo.lazyChain.absSpectralGap = 1 := by
  refine ⟨?_, ?_, Matrix.absSpectralGap_lazyChain_swapMatrixFinTwo⟩
  · rw [Matrix.spectralGap_def, Matrix.secondEigenvalue_swapMatrixFinTwo]; norm_num
  · rw [Matrix.absSpectralGap_def, Matrix.secondEigenvalueAbs_swapMatrixFinTwo]; norm_num

end SpectralMixingWitnesses

end ProbabilityTheory
