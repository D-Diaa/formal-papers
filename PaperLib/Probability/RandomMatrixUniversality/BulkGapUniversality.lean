module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrixUniversality.BulkFourierMollifier
public import PaperLib.Probability.RandomMatrixUniversality.BulkUniversality
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.RandomMatrixUniversality.AnchorShiftInv
import PaperLib.Probability.RandomMatrixUniversality.BulkResReduction
import PaperLib.Probability.RandomMatrixUniversality.DysonBulkUniversality
import PaperLib.Probability.RandomMatrixUniversality.BGG.BulkGapProof
import PaperLib.Probability.RandomMatrixUniversality.FourMomentUniversality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bulk `H^{1/2}` Number-Variance Law, GOE Correlation Universality, and Fixed-Index Gap Universality

Builds on `bulk_sine_kernel_universality` and `BulkFourierMollifier` to establish:

1. **Microscopic `H^{1/2}` number-variance law (`β = 2`)**: for every complex Hermitian asymptotic
   generalized Wigner ensemble with uniform subexponential tails, `E ∈ (-2, 2)`, and `φ ∈ C_c(ℝ)`,
   the linear statistic expectation converges to `∫ φ` and its variance converges to
   `(1 / 2) ∬ (φ(x) - φ(y))² K_sin(x, y)² dx dy = ∫ min |ξ| 1 ‖𝓕 φ ξ‖² dξ`.
2. **Increasing eigenvalues and bulk gap tuples**: proved under standard Lean axioms,
   `increasingEigenvalue` and
   `dysonBulkGapTuple` APIs, diagonal/zero evaluations, and odd-midpoint classical locations.
3. **Canonical bulk GOE correlation and Bourgade--Erdős--Yau fixed-index gap universality
   megatheorems** (`bulk_goe_correlation_universality`,
   `bourgade_erdos_yau_bulk_gap_universality_goe`, `bourgade_erdos_yau_bulk_gap_universality_gue`)
   and their `@[megatheorem_corollary]` consequences (two-ensemble matching, subexponential
   transfer, `m = 1` single-gap universality, qualitative bulk-sequence convergence, and discrete
   Gauss--Hermite specialization).
4. **Base-case (under standard Lean axioms) witnesses and sharpness counterexamples**: GOE/GUE
   self-comparisons, exact
   `2 × 2` bulk gap formulas linked to `goe_two_gap_rayleigh_cdf` and `gue_two_gap_cubic_repulsion`,
   zero-matrix linear/correlation evaluations, zero-matrix correlation divergence, and simultaneous
   gap-universality refutation by zero vs. uniformly-spaced diagonal matrices.

## Main declarations

* Under standard Lean axioms, eigenvalue & gap API: `increasingEigenvalue`,
  `monotone_increasingEigenvalue`,
  `increasingEigenvalue_zero`, `increasingEigenvalue_last`, `isHermitian_diagonal_ofReal`,
  `increasingEigenvalue_diagonal_of_monotone`, `increasingEigenvalue_zero_matrix`,
  `dysonBulkGapTuple`, `dysonBulkGapTuple_of_lt`, `dysonBulkGapTuple_of_le`,
  `dysonBulkGapTuple_nonneg`, `dysonBulkGapTuple_zero_matrix`,
  `semicircleClassicalLocation_odd_mid`.
* standard Lean axioms `H^{1/2}` number-variance law:
  `tendsto_integral_dysonBulkLinearStatistic`,
  `tendsto_variance_dysonBulkLinearStatistic_pairRepulsion`,
  `tendsto_variance_dysonBulkLinearStatistic_plancherel`,
  `gue_dysonBulkLinearStatistic_plancherel`.
* Canonical `megatheorem` pillars: `bulk_goe_correlation_universality`,
  `bourgade_erdos_yau_bulk_gap_universality_goe`,
  `bourgade_erdos_yau_bulk_gap_universality_gue`.
* `@[megatheorem_corollary]` gap & GOE consequences: `tendsto_bulk_goe_correlation_sub`,
  `bulk_goe_correlation_universality_of_subexp_tail`, `bulk_single_gap_universality_goe`,
  `bulk_single_gap_universality_gue`, `tendsto_bulk_gap_sub_goe`, `tendsto_bulk_gap_sub_gue`,
  `gaussHermite_bulk_gap_universality`.
* Base-case (under standard Lean axioms) witnesses & sharpness counterexamples:
  `goe_self_correlation_sub_zero`,
  `goe_self_bulk_gap_zero`, `gue_self_bulk_gap_zero`, `bulk_gap_fin_two_eq`,
  `goe_two_bulk_gap_rayleigh_cdf`, `gue_two_bulk_gap_cubic_repulsion`,
  `dysonBulkLinearStatistic_zero_matrix`, `empiricalCorrelationSum_zero_matrix`,
  `zero_matrix_fails_bulk_goe_correlation`, `linearSpacingDiagMatrix`,
  `dysonBulkGapTuple_linearSpacingDiagMatrix_odd_mid`,
  `const_zero_and_linear_diag_refute_universal_gap`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff FourierTransform Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, increasing eigenvalues, bulk gap tuples, and classical
midpoints -/

section BulkGapDefs

/-- The `i`-th eigenvalue of an `N × N` Hermitian matrix `A` in nondecreasing order
`λ_0 ≤ λ_1 ≤ … ≤ λ_{N-1}`, reversing the decreasing `hA.eigenvalues₀` indexing. -/
def increasingEigenvalue {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) : ℝ :=
  hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)

/-- Definitional expansion of `ProbabilityTheory.increasingEigenvalue`. -/
theorem increasingEigenvalue_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) :
    increasingEigenvalue A hA i = hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) := (rfl)

/-- `increasingEigenvalue A hA` is nondecreasing on `Fin N`. -/
theorem monotone_increasingEigenvalue {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Monotone (increasingEigenvalue A hA) := fun i j hij ↦ by
  rw [increasingEigenvalue_def, increasingEigenvalue_def]
  exact hA.eigenvalues₀_antitone (show j.rev.cast (Fintype.card_fin N).symm ≤
    i.rev.cast (Fintype.card_fin N).symm from Fin.rev_le_rev.mpr hij)

/-- The smallest eigenvalue (`i = 0`) equals the last entry of `hA.eigenvalues₀`. -/
theorem increasingEigenvalue_zero {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hA : A.IsHermitian) :
    increasingEigenvalue A hA 0 =
      hA.eigenvalues₀ ((Fin.last N).cast (Fintype.card_fin (N + 1)).symm) := by
  rw [increasingEigenvalue_def, Fin.rev_zero]

/-- The largest eigenvalue (`i = Fin.last N`) equals `hA.eigenvalues₀ 0`. -/
theorem increasingEigenvalue_last {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hA : A.IsHermitian) :
    increasingEigenvalue A hA (Fin.last N) =
      hA.eigenvalues₀ ((0 : Fin (N + 1)).cast (Fintype.card_fin (N + 1)).symm) := by
  rw [increasingEigenvalue_def, Fin.rev_last]

private lemma eigenvalues₀_eq_of_roots_charpoly_fin {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {μ : Fin (Fintype.card (Fin N)) → ℝ} (hanti : Antitone μ)
    (hroots : A.charpoly.roots = Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val) :
    hA.eigenvalues₀ = μ := by
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map,
    show (RCLike.re ∘ fun k ↦ (μ k : ℂ)) = μ from funext fun _ ↦ rfl] at h1
  refine List.ofFn_inj.mp (h1.symm.trans ?_)
  rw [Fin.univ_val_map, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

/-- A real diagonal matrix `Matrix.diagonal (fun j ↦ (d j : ℂ))` is Hermitian. -/
theorem isHermitian_diagonal_ofReal {N : ℕ} (d : Fin N → ℝ) :
    (Matrix.diagonal fun j : Fin N ↦ (d j : ℂ)).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- For a nondecreasing real diagonal `d : Fin N → ℝ`, `increasingEigenvalue` recovers `d i`. -/
theorem increasingEigenvalue_diagonal_of_monotone {N : ℕ} {d : Fin N → ℝ} (hd : Monotone d)
    (hA : (Matrix.diagonal fun j : Fin N ↦ (d j : ℂ)).IsHermitian) (i : Fin N) :
    increasingEigenvalue (Matrix.diagonal fun j : Fin N ↦ (d j : ℂ)) hA i = d i := by
  let μ : Fin (Fintype.card (Fin N)) → ℝ := fun k ↦ d (k.cast (Fintype.card_fin N)).rev
  have hanti : Antitone μ := fun _ _ hab ↦ hd (Fin.rev_le_rev.mpr hab)
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  have hroots : (Matrix.diagonal fun j : Fin N ↦ (d j : ℂ)).charpoly.roots =
      Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hmap : Multiset.map (fun j : Fin N ↦ (d j : ℂ)) Finset.univ.val =
        Multiset.map (fun k ↦ (μ k : ℂ)) (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]; congr 1; ext j
      have hje : ((e j).cast (Fintype.card_fin N)).rev = j := by simp [e]
      simp [μ, hje]
    rw [hmap]; exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))
  rw [increasingEigenvalue_def, eigenvalues₀_eq_of_roots_charpoly_fin hA hanti hroots]; simp [μ]

/-- Every increasing eigenvalue of the zero matrix vanishes. -/
@[simp, grind =] theorem increasingEigenvalue_zero_matrix {N : ℕ} (i : Fin N) :
    increasingEigenvalue (0 : Matrix (Fin N) (Fin N) ℂ) Matrix.isHermitian_zero i = 0 := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal fun _ : Fin N ↦ ((0 : ℝ) : ℂ) := by
    ext a b; simp [Matrix.diagonal_apply]
  have h := increasingEigenvalue_diagonal_of_monotone (d := fun _ : Fin N ↦ (0 : ℝ))
    monotone_const (h0 ▸ Matrix.isHermitian_zero) i
  simpa only [← h0] using h

/-- Rescaled `m`-tuple of consecutive bulk eigenvalue gaps
`(N ρ_sc(γ_{N, i.rev}) (λ_{i + r + 1}(A) - λ_i(A)))_{0 ≤ r < m}` above increasing index `i`,
totalized by `0` when `i + r + 1 ≥ N`. -/
def dysonBulkGapTuple {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) (m : ℕ) : Fin m → ℝ :=
  fun r ↦ if h : i.val + (r.val + 1) < N then
    (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      (increasingEigenvalue A hA ⟨i.val + (r.val + 1), h⟩ - increasingEigenvalue A hA i)
  else 0

/-- Definitional expansion of `ProbabilityTheory.dysonBulkGapTuple`. -/
theorem dysonBulkGapTuple_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) (m : ℕ) (r : Fin m) :
    dysonBulkGapTuple A hA i m r =
      if h : i.val + (r.val + 1) < N then
        (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (increasingEigenvalue A hA ⟨i.val + (r.val + 1), h⟩ - increasingEigenvalue A hA i)
      else 0 := (rfl)

/-- In-range evaluation formula for `dysonBulkGapTuple` when `i + (r + 1) < N`. -/
@[simp, grind =] theorem dysonBulkGapTuple_of_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (i : Fin N) (m : ℕ) (r : Fin m) (h : i.val + (r.val + 1) < N) :
    dysonBulkGapTuple A hA i m r =
      (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        (increasingEigenvalue A hA ⟨i.val + (r.val + 1), h⟩ - increasingEigenvalue A hA i) := by
  simp [dysonBulkGapTuple_def, h]

/-- Out-of-range evaluation formula for `dysonBulkGapTuple` when `N ≤ i + (r + 1)`. -/
@[simp, grind =] theorem dysonBulkGapTuple_of_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (i : Fin N) (m : ℕ) (r : Fin m) (h : N ≤ i.val + (r.val + 1)) :
    dysonBulkGapTuple A hA i m r = 0 := by
  simp [dysonBulkGapTuple_def, Nat.not_lt.mpr h]

/-- Every coordinate of `dysonBulkGapTuple` is nonnegative. -/
theorem dysonBulkGapTuple_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) (m : ℕ) (r : Fin m) : 0 ≤ dysonBulkGapTuple A hA i m r := by
  rw [dysonBulkGapTuple_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (stdSemicircleDensity_nonneg _))
      (sub_nonneg.mpr (monotone_increasingEigenvalue A hA (show i ≤ ⟨i.val + (r.val + 1), h⟩ by
        simp [Fin.le_def])))
  · exact le_rfl

/-- All bulk gap tuples of the zero matrix vanish identically. -/
@[simp, grind =] theorem dysonBulkGapTuple_zero_matrix {N : ℕ} (i : Fin N) (m : ℕ) :
    dysonBulkGapTuple (0 : Matrix (Fin N) (Fin N) ℂ) Matrix.isHermitian_zero i m = 0 := by
  ext r; rw [dysonBulkGapTuple_def]; split_ifs <;> simp

/-- For every odd dimension `2 k + 1`, the midpoint classical semicircle location vanishes. -/
@[simp] theorem semicircleClassicalLocation_odd_mid (k : ℕ) :
    semicircleClassicalLocation (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  have h := semicircleClassicalLocation_rev (2 * k + 1) ⟨k, by omega⟩
  have hrev : (⟨k, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [hrev] at h; linarith

end BulkGapDefs

/-! ### Microscopic `H^{1/2}` number-variance law (`@[megatheorem_corollary]`s) -/

private lemma hasCompactSupport_fin_one_comp {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (fun x : Fin 1 → ℝ ↦ φ (x 0)) :=
  hφ_supp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)

private lemma hasCompactSupport_fin_two_mul {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) :=
  (HasCompactSupport.of_support_subset_isCompact (hφ_supp.isCompact.prod hφ_supp.isCompact)
    fun _ hp ↦ ⟨subset_tsupport φ (left_ne_zero_of_mul hp),
      subset_tsupport φ (right_ne_zero_of_mul hp)⟩).comp_homeomorph
    (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)

section NumberVarianceCorollaries
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B E : ℝ}
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
  (hC : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
  (hT : ∀ N, 0 < N → ∀ i j : Fin N,
    HasSubexpTail (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H N s i j) (P N) ϑ B)
  (hE : E ∈ Ioo (-2 : ℝ) 2)
include hC hT hE

/-- **Microscopic bulk linear-statistic expectation law (`β = 2`):** for every `φ ∈ C_c(ℝ)`,
`𝔼[𝒮_{N, E}(φ)] → ∫ φ(x) dx`. -/
theorem tendsto_integral_dysonBulkLinearStatistic
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ ↦ ∫ s, dysonBulkLinearStatistic (H (n + 1) s)
        ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
        E (stdSemicircleDensity E) φ ∂(P (n + 1)))
      atTop (nhds (∫ x : ℝ, φ x)) := by
  have ht := bulk_sine_kernel_universality hW hC hT hE le_rfl
    (O := fun x : Fin 1 → ℝ ↦ φ (x 0))
    (hφ_cont.comp (continuous_apply 0)) (hasCompactSupport_fin_one_comp hφ_supp)
  have hlim : (∫ x : Fin 1 → ℝ, φ (x 0) * sineKernelCorrelation 1 x) = ∫ x : ℝ, φ x := by
    simp_rw [sineKernelCorrelation_one, mul_one]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
      (g := fun x : Fin 1 → ℝ ↦ φ (x 0))).symm
  rw [hlim] at ht
  simpa only [dysonBulkLinearStatistic_eq_empiricalCorrelationSum_one] using ht

/-- **Microscopic bulk pair-repulsion variance law (`β = 2`):** for every `φ ∈ C_c(ℝ)`,
`Var(𝒮_{N, E}(φ)) → (1 / 2) ∫ x, ∫ y, (φ x - φ y)² K_sin(x, y)²`. -/
theorem tendsto_variance_dysonBulkLinearStatistic_pairRepulsion
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ ↦ variance (fun s ↦ dysonBulkLinearStatistic (H (n + 1) s)
        ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
        E (stdSemicircleDensity E) φ) (P (n + 1)))
      atTop (nhds ((1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2)) := by
  have ht1 := tendsto_integral_dysonBulkLinearStatistic hW hC hT hE hφ_cont hφ_supp
  have ht_sq := tendsto_integral_dysonBulkLinearStatistic hW hC hT hE (hφ_cont.pow 2)
    (hφ_supp.comp_left (zero_pow two_ne_zero))
  have ht2 := bulk_sine_kernel_universality hW hC hT hE one_le_two
    (O := fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1))
    ((hφ_cont.comp (continuous_apply 0)).mul (hφ_cont.comp (continuous_apply 1)))
    (hasCompactSupport_fin_two_mul hφ_supp)
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hφ_lp : MemLp φ 2 volume := hφ_cont.memLp_of_hasCompactSupport hφ_supp
  have hprod : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2) (volume.prod volume) :=
    hφ_int.mul_prod hφ_int
  have hbilin : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2)
      (volume.prod volume) :=
    hprod.norm.mono' ((hprod.aestronglyMeasurable).fun_mul
        (continuous_sineKernel.pow 2).aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (sineKernel p.1 p.2))]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((sq_abs (sineKernel p.1 p.2)).symm ▸
            pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one p.1 p.2)))
  have hlim2 : (∫ x : Fin 2 → ℝ, (φ (x 0) * φ (x 1)) * sineKernelCorrelation 2 x) =
      (∫ x : ℝ, φ x) ^ 2 - ∫ x : ℝ, ∫ y : ℝ, φ x * φ y * sineKernel x y ^ 2 := by
    have hmp := ((volume_preserving_finTwoArrow ℝ).symm.integral_comp'
      (g := fun x : Fin 2 → ℝ ↦ (φ (x 0) * φ (x 1)) * sineKernelCorrelation 2 x)).symm
    rw [hmp, Measure.volume_eq_prod]
    have hsplit : (fun p : ℝ × ℝ ↦
        (φ ((MeasurableEquiv.finTwoArrow.symm p) 0) *
          φ ((MeasurableEquiv.finTwoArrow.symm p) 1)) *
          sineKernelCorrelation 2 (MeasurableEquiv.finTwoArrow.symm p)) =
        fun p ↦ φ p.1 * φ p.2 - φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2 := by
      ext p; rw [sineKernelCorrelation_two]; simp; ring
    rw [hsplit, integral_sub hprod hbilin, integral_prod_mul, ← sq, integral_prod _ hbilin]
  rw [hlim2] at ht2
  have hcomb := (ht_sq.add ht2).sub (ht1.pow 2)
  have halg : (∫ x : ℝ, (φ ^ 2) x) +
      ((∫ x : ℝ, φ x) ^ 2 - ∫ x : ℝ, ∫ y : ℝ, φ x * φ y * sineKernel x y ^ 2) -
      (∫ x : ℝ, φ x) ^ 2 =
      (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 := by
    simp only [Pi.pow_apply]; rw [pairRepulsion_eq_diff_sq_sub hφ_int hφ_lp]; ring
  rw [halg] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hWn := hW (n + 1) (Nat.succ_pos n)
  rw [variance_dysonBulkLinearStatistic_eq (P := P (n + 1)) hWn.isHermitian
      ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWn).2.2.2.2.1 E (stdSemicircleDensity E)
      hφ_cont hφ_supp]
  simp only [dysonBulkLinearStatistic_eq_empiricalCorrelationSum_one, Pi.pow_apply]

/-- **Microscopic `H^{1/2}` Plancherel number-variance law (`β = 2`):** for every `φ ∈ C_c(ℝ)`,
`Var(𝒮_{N, E}(φ)) → ∫ ξ, min |ξ| 1 * ‖𝓕 φ ξ‖²`. -/
theorem tendsto_variance_dysonBulkLinearStatistic_plancherel
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ ↦ variance (fun s ↦ dysonBulkLinearStatistic (H (n + 1) s)
        ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
        E (stdSemicircleDensity E) φ) (P (n + 1)))
      atTop (nhds (∫ ξ : ℝ, min |ξ| 1 * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2)) := by
  rw [← pairRepulsion_eq_plancherel_of_hasCompactSupport hφ_cont hφ_supp]
  exact tendsto_variance_dysonBulkLinearStatistic_pairRepulsion hW hC hT hE hφ_cont hφ_supp

end NumberVarianceCorollaries

/-- **GUE `H^{1/2}` number-variance law:** specialization to `GUE(N)`. -/
theorem gue_dysonBulkLinearStatistic_plancherel
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ ↦ variance (fun g ↦ dysonBulkLinearStatistic (gaussianEnsemble 2 (n + 1) g)
        (isHermitian_gaussianEnsemble 2 (n + 1) g)
        E (stdSemicircleDensity E) φ) (gaussianMatrixMeasure (n + 1)))
      atTop (nhds (∫ ξ : ℝ, min |ξ| 1 * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2)) :=
  tendsto_variance_dysonBulkLinearStatistic_plancherel
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    (fun N _ ↦ isComplexHermitianEnsemble_gaussianEnsemble_two N)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_two N hN i j) hE hφ_cont hφ_supp

/-! ### Canonical bulk GOE correlation and Bourgade--Erdős--Yau fixed-index gap megatheorems -/

/-- **Bulk GOE (`β = 1`) microscopic `k`-point correlation universality**
(Bourgade--Erdős--Yau 2014, *Duke Math. J.* 163, 1127--1190; Bourgade--Erdős--Yau--Yin 2016,
*Comm. Pure Appl. Math.* 69, 1815--1881). For any real symmetric asymptotic generalized Wigner
ensemble with uniform finite moments of all orders, `E ∈ (-2, 2)`, `k ≥ 1`, and `O ∈ C_c(ℝ^k)`,
the expected rescaled `k`-point correlation observables of `H_N` and `GOE(N)` converge to a common
finite limit `L`. -/
theorem bulk_goe_correlation_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hR : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hM : HasUniformMoments H P μ)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ ∫ s, empiricalCorrelationSum (H (n + 1) s)
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P (n + 1)))
        atTop (nhds L) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) :=
  bulk_goe_correlation_universality_of_anchor_shift_invariance
    hW hR hM hE hk hO_cont hO_supp
    fun k' hk' _ _ hRη hη _ hCE _ hε ↦
      exists_N0_centeredBlock_anchor_shift_invariance hE k' hk' hRη hη hCE hε

/-- **Bourgade--Erdős--Yau fixed-index bulk gap universality (`β = 1`, real symmetric)**
(Bourgade--Erdős--Yau 2014, *Duke Math. J.* 163, 1127--1190; Bourgade--Erdős--Yau--Yin 2016,
*Comm. Pure Appl. Math.* 69, 1815--1881). Parameter-uniform polynomial rate `C N^{-c}` comparison
of rescaled bulk `m`-gap expectations against `GOE(N)` across all real symmetric asymptotic
generalized Wigner ensembles sharing `(c₁, c₂, c₃, μ)`. -/
theorem bourgade_erdos_yau_bulk_gap_universality_goe.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          i.val + 1 + m ≤ N →
          |(∫ s, O (dysonBulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N)) -
           (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 1 N g)
               (isHermitian_gaussianEnsemble 1 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
            C * (N : ℝ) ^ (-c) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := bourgade_erdos_yau_bulk_gap_observable_goe.{u}
    c₁ c₂ c₃ hc₁ hc₂ hc₃ μ hμ κ' hκ' m hm O hO_smooth hO_supp
  refine ⟨c, hc, C, hC, ?_⟩
  intro Ω _ P _ H hW hReal hMom N hN i hlo hhi him
  have hpt : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
      O (dysonBulkGapTuple A hA i m) = bulkGapObservable O i him ⟨A, hA⟩ := fun A hA ↦ by
    rw [bulkGapObservable_def]
    congr 1; funext r
    rw [dysonBulkGapTuple_of_lt A hA i m r (by omega), increasingEigenvalue_def,
      increasingEigenvalue_def]
  simpa only [hpt] using hbound P H hW hReal hMom N hN i hlo hhi him

private lemma dysonBulkGapTuple_eq_bulkGapTuple {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (i : Fin N) (m : ℕ) :
    dysonBulkGapTuple A hA i m = bulkGapTuple A hA i m := by
  ext r
  rw [dysonBulkGapTuple_def]
  change (if h : i.val + (r.val + 1) < N then _ else _) =
    (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      (if h : i.val + (r.val + 1) < N then
        increasingEigenvalue A hA ⟨i.val + (r.val + 1), h⟩ - increasingEigenvalue A hA i
      else 0)
  split_ifs <;> ring

/-- **Bourgade--Erdős--Yau fixed-index bulk gap universality (`β = 2`, complex Hermitian)**
(Bourgade--Erdős--Yau 2014, *Duke Math. J.* 163, 1127--1190; Bourgade--Erdős--Yau--Yin 2016,
*Comm. Pure Appl. Math.* 69, 1815--1881). Parameter-uniform polynomial rate `C N^{-c}` comparison
of rescaled bulk `m`-gap expectations against `GUE(N)` across all complex Hermitian asymptotic
generalized Wigner ensembles sharing `(c₁, c₂, c₃, μ)`. -/
theorem bourgade_erdos_yau_bulk_gap_universality_gue.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          i.val + 1 + m ≤ N →
          |(∫ s, O (dysonBulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N)) -
           (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 2 N g)
               (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
            C * (N : ℝ) ^ (-c) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_gue_aux.{u}
    c₁ c₂ c₃ hc₁ hc₂ hc₃ μ hμ κ' hκ' m hm O hO_smooth hO_supp
  refine ⟨c, hc, C, hC, fun P _ H hW hC_ens hM N hN i hlo hhi hfit ↦ ?_⟩
  simp_rw [dysonBulkGapTuple_eq_bulkGapTuple]
  exact hbound P H hW hC_ens hM N hN i hlo hhi hfit

/-! ### Standard `@[megatheorem_corollary]` consequences -/

section BulkGapCorollaries

/-- **Two-ensemble bulk correlation matching (`β = 1`):** the `k`-point bulk correlation difference
between any two real symmetric asymptotic Wigner ensembles with uniform moments tends to `0`. -/
theorem tendsto_bulk_goe_correlation_sub
    {Ω₁ Ω₂ : ℕ → Type*} [∀ N, MeasurableSpace (Ω₁ N)] [∀ N, MeasurableSpace (Ω₂ N)]
    {P₁ : ∀ N, Measure (Ω₁ N)} {P₂ : ∀ N, Measure (Ω₂ N)}
    [∀ N, IsProbabilityMeasure (P₁ N)] [∀ N, IsProbabilityMeasure (P₂ N)]
    {H₁ : ∀ N, Ω₁ N → Matrix (Fin N) (Fin N) ℂ} {H₂ : ∀ N, Ω₂ N → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ c₁' c₂' c₃' : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (hW₁ : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H₁ N) (P₁ N) c₁ c₂ c₃)
    (hR₁ : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H₁ N)) (hM₁ : HasUniformMoments H₁ P₁ μ₁)
    (hW₂ : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H₂ N) (P₂ N) c₁' c₂' c₃')
    (hR₂ : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H₂ N)) (hM₂ : HasUniformMoments H₂ P₂ μ₂)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦
        (∫ s, empiricalCorrelationSum (H₁ (n + 1) s)
          ((hW₁ (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P₁ (n + 1))) -
        (∫ s, empiricalCorrelationSum (H₂ (n + 1) s)
          ((hW₂ (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P₂ (n + 1))))
      atTop (nhds 0) := by
  obtain ⟨L₁, h1, hgoe1⟩ := bulk_goe_correlation_universality hW₁ hR₁ hM₁ hE hk hO_cont hO_supp
  obtain ⟨L₂, h2, hgoe2⟩ := bulk_goe_correlation_universality hW₂ hR₂ hM₂ hE hk hO_cont hO_supp
  have hEq : L₁ = L₂ := tendsto_nhds_unique hgoe1 hgoe2
  subst hEq; simpa only [sub_self] using h1.sub h2

/-- **Subexponential-tail transfer for bulk GOE correlation universality.** -/
theorem bulk_goe_correlation_universality_of_subexp_tail
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hR : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hT : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H N s i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ ∫ s, empiricalCorrelationSum (H (n + 1) s)
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P (n + 1)))
        atTop (nhds L) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) :=
  bulk_goe_correlation_universality hW hR
    (hasUniformMoments_of_hasSubexpTail
      (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        (hW N hN)).2.2.2.2.1 i j).aemeasurable) hT)
    hE hk hO_cont hO_supp

/-- **Nearest-neighbor single-gap universality (`m = 1`, `β = 1` real symmetric).** -/
theorem bulk_single_gap_universality_goe.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (O : ℝ → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N) (hnext : i.val + 1 < N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) → (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |(∫ s, O ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
              (increasingEigenvalue (H N s) ((hW N hN).isHermitian s) ⟨i.val + 1, hnext⟩ -
                increasingEigenvalue (H N s) ((hW N hN).isHermitian s) i)) ∂(P N)) -
           (∫ g, O ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
              (increasingEigenvalue (gaussianEnsemble 1 N g)
                  (isHermitian_gaussianEnsemble 1 N g) ⟨i.val + 1, hnext⟩ -
                increasingEigenvalue (gaussianEnsemble 1 N g)
                  (isHermitian_gaussianEnsemble 1 N g) i))
              ∂(gaussianMatrixMeasure N))| ≤ C * (N : ℝ) ^ (-c) := by
  let O₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ O (x 0)
  obtain ⟨c, hc, C, hC, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_goe.{u}
    c₁ c₂ c₃ hc₁ hc₂ hc₃ μ hμ κ' hκ' 1 le_rfl O₁
    (hO_smooth.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    (hasCompactSupport_fin_one_comp hO_supp)
  refine ⟨c, hc, C, hC, ?_⟩
  intro Ω _ P _ H hW hR hM N hN i hnext hlo hhi
  simpa only [O₁, dysonBulkGapTuple_of_lt _ _ i 1 0 (by simpa using hnext), Fin.val_zero,
    zero_add] using hbound P H hW hR hM N hN i hlo hhi (by omega)

/-- **Nearest-neighbor single-gap universality (`m = 1`, `β = 2` complex Hermitian).** -/
theorem bulk_single_gap_universality_gue.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (O : ℝ → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N) (hnext : i.val + 1 < N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) → (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |(∫ s, O ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
              (increasingEigenvalue (H N s) ((hW N hN).isHermitian s) ⟨i.val + 1, hnext⟩ -
                increasingEigenvalue (H N s) ((hW N hN).isHermitian s) i)) ∂(P N)) -
           (∫ g, O ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
              (increasingEigenvalue (gaussianEnsemble 2 N g)
                  (isHermitian_gaussianEnsemble 2 N g) ⟨i.val + 1, hnext⟩ -
                increasingEigenvalue (gaussianEnsemble 2 N g)
                  (isHermitian_gaussianEnsemble 2 N g) i))
              ∂(gaussianMatrixMeasure N))| ≤ C * (N : ℝ) ^ (-c) := by
  let O₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ O (x 0)
  obtain ⟨c, hc, C, hC, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_gue.{u}
    c₁ c₂ c₃ hc₁ hc₂ hc₃ μ hμ κ' hκ' 1 le_rfl O₁
    (hO_smooth.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    (hasCompactSupport_fin_one_comp hO_supp)
  refine ⟨c, hc, C, hC, ?_⟩
  intro Ω _ P _ H hW hC_ens hM N hN i hnext hlo hhi
  simpa only [O₁, dysonBulkGapTuple_of_lt _ _ i 1 0 (by simpa using hnext), Fin.val_zero,
    zero_add] using hbound P H hW hC_ens hM N hN i hlo hhi (by omega)

private lemma tendsto_zero_of_bulk_poly_bound {κ' c C : ℝ} (hκ' : 0 < κ') (hc : 0 < c) (m : ℕ)
    {i : ∀ n : ℕ, Fin (n + 1)} {f : ℕ → ℝ}
    (hi_lo : ∀ᶠ n : ℕ in atTop, κ' * ((n + 1 : ℕ) : ℝ) ≤ ((i n).val + 1 : ℝ))
    (hi_hi : ∀ᶠ n : ℕ in atTop, ((i n).val + 1 : ℝ) ≤ (1 - κ') * ((n + 1 : ℕ) : ℝ))
    (hbound : ∀ n : ℕ, κ' * ((n + 1 : ℕ) : ℝ) ≤ ((i n).val + 1 : ℝ) →
      ((i n).val + 1 : ℝ) ≤ (1 - κ') * ((n + 1 : ℕ) : ℝ) →
      (i n).val + 1 + m ≤ n + 1 → |f n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-c)) :
    Tendsto f atTop (nhds 0) := by
  have hm_ev : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ κ' * ((n + 1 : ℕ) : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop hκ').eventually_ge_atTop (m : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-c)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hc).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hi_lo, hi_hi, hm_ev] with n hlo hhi hm_le
  have hfit : (i n).val + 1 + m ≤ n + 1 := by
    have hreal : (((i n).val + 1 + m : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast at hhi hm_le ⊢; linarith
    exact_mod_cast hreal
  simpa only [Real.norm_eq_abs] using hbound n hlo hhi hfit

/-- **Qualitative bulk gap convergence (`β = 1`):** along any eventually-bulk sequence `i_n`,
the rescaled `m`-gap expectation discrepancy against `GOE(n + 1)` converges to `0`. -/
theorem tendsto_bulk_gap_sub_goe.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hR : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) (hM : HasUniformMoments H P μ)
    {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) {m : ℕ} (hm : 1 ≤ m)
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O)
    {i : ∀ n : ℕ, Fin (n + 1)}
    (hi_lo : ∀ᶠ n : ℕ in atTop, κ' * ((n + 1 : ℕ) : ℝ) ≤ ((i n).val + 1 : ℝ))
    (hi_hi : ∀ᶠ n : ℕ in atTop, ((i n).val + 1 : ℝ) ≤ (1 - κ') * ((n + 1 : ℕ) : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (∫ s, O (dysonBulkGapTuple (H (n + 1) s)
            ((hW (n + 1) (Nat.succ_pos n)).isHermitian s) (i n) m) ∂(P (n + 1))) -
        (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 1 (n + 1) g)
            (isHermitian_gaussianEnsemble 1 (n + 1) g) (i n) m)
            ∂(gaussianMatrixMeasure (n + 1))))
      atTop (nhds 0) := by
  have h1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  obtain ⟨c, hc, C, _, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_goe.{u}
    c₁ c₂ c₃ h1.1 h1.2.1 h1.2.2.1 μ (fun p hp ↦ ((hasUniformMoments_def _ _ _).mp hM p hp).1)
    κ' hκ' m hm O hO_smooth hO_supp
  exact tendsto_zero_of_bulk_poly_bound hκ'.1 hc m hi_lo hi_hi fun n ↦
    hbound P H hW hR hM (n + 1) (Nat.succ_pos n) (i n)

/-- **Qualitative bulk gap convergence (`β = 2`):** along any eventually-bulk sequence `i_n`,
the rescaled `m`-gap expectation discrepancy against `GUE(n + 1)` converges to `0`. -/
theorem tendsto_bulk_gap_sub_gue.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hC : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N)) (hM : HasUniformMoments H P μ)
    {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) {m : ℕ} (hm : 1 ≤ m)
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O)
    {i : ∀ n : ℕ, Fin (n + 1)}
    (hi_lo : ∀ᶠ n : ℕ in atTop, κ' * ((n + 1 : ℕ) : ℝ) ≤ ((i n).val + 1 : ℝ))
    (hi_hi : ∀ᶠ n : ℕ in atTop, ((i n).val + 1 : ℝ) ≤ (1 - κ') * ((n + 1 : ℕ) : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (∫ s, O (dysonBulkGapTuple (H (n + 1) s)
            ((hW (n + 1) (Nat.succ_pos n)).isHermitian s) (i n) m) ∂(P (n + 1))) -
        (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 2 (n + 1) g)
            (isHermitian_gaussianEnsemble 2 (n + 1) g) (i n) m)
            ∂(gaussianMatrixMeasure (n + 1))))
      atTop (nhds 0) := by
  have h1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  obtain ⟨c, hc, C, _, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_gue.{u}
    c₁ c₂ c₃ h1.1 h1.2.1 h1.2.2.1 μ (fun p hp ↦ ((hasUniformMoments_def _ _ _).mp hM p hp).1)
    κ' hκ' m hm O hO_smooth hO_supp
  exact tendsto_zero_of_bulk_poly_bound hκ'.1 hc m hi_lo hi_hi fun n ↦
    hbound P H hW hC hM (n + 1) (Nat.succ_pos n) (i n)

/-- **Discrete Gauss--Hermite bulk gap universality:** quantitative polynomial bulk `m`-gap
comparison between `gaussHermiteWignerMatrix N` and `GOE(N)`. -/
theorem gaussHermite_bulk_gap_universality
    {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) {m : ℕ} (hm : 1 ≤ m)
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N → ∀ (i : Fin N),
        κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) → (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        i.val + 1 + m ≤ N →
        |(∫ x, O (dysonBulkGapTuple (gaussHermiteWignerMatrix N x)
            (isHermitian_gaussHermiteWignerMatrix N x) i m) ∂(gaussHermiteMatrixMeasure N)) -
         (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 1 N g)
            (isHermitian_gaussianEnsemble 1 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
          C * (N : ℝ) ^ (-c) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := bourgade_erdos_yau_bulk_gap_universality_goe.{0}
    1 2 1 zero_lt_one (by norm_num) zero_le_one
    (fun p ↦ Real.exp (Real.sqrt 3) * Real.Gamma ((p : ℝ) + 1))
    (fun p _ ↦ mul_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by positivity)))
    κ' hκ' m hm O hO_smooth hO_supp
  exact ⟨c, hc, C, hC, fun N hN i hlo hhi hfit ↦
    hbound gaussHermiteMatrixMeasure gaussHermiteWignerMatrix
      (fun M hM ↦ isAsymptoticWignerMatrix_gaussHermiteWignerMatrix M hM)
      (fun M _ ↦ isRealSymmetricEnsemble_gaussHermiteWignerMatrix M)
      hasUniformMoments_gaussHermiteWignerMatrix N hN i hlo hhi hfit⟩

end BulkGapCorollaries

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

section BaseCasesAndSharpness

/-- **Base-case witness (GOE self-correlation):** `GOE` against itself has zero correlation
difference. -/
theorem goe_self_correlation_sub_zero (k : ℕ) (E : ℝ) (O : (Fin k → ℝ) → ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1))) -
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1))))
      atTop (nhds 0) := by
  simp only [sub_self]; exact tendsto_const_nhds

/-- **Base-case witness (GOE self-gap):** `GOE(N)` against itself has gap discrepancy
`0 ≤ C N^{-c}`. -/
theorem goe_self_bulk_gap_zero {N : ℕ} (i : Fin N) (m : ℕ) (O : (Fin m → ℝ) → ℝ)
    {c C : ℝ} (hC : 0 ≤ C) :
    |(∫ g, O (dysonBulkGapTuple (gaussianEnsemble 1 N g)
        (isHermitian_gaussianEnsemble 1 N g) i m) ∂(gaussianMatrixMeasure N)) -
     (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 1 N g)
        (isHermitian_gaussianEnsemble 1 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
      C * (N : ℝ) ^ (-c) := by
  rw [sub_self, abs_zero]; exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- **Base-case witness (GUE self-gap):** `GUE(N)` against itself has gap discrepancy
`0 ≤ C N^{-c}`. -/
theorem gue_self_bulk_gap_zero {N : ℕ} (i : Fin N) (m : ℕ) (O : (Fin m → ℝ) → ℝ)
    {c C : ℝ} (hC : 0 ≤ C) :
    |(∫ g, O (dysonBulkGapTuple (gaussianEnsemble 2 N g)
        (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N)) -
     (∫ g, O (dysonBulkGapTuple (gaussianEnsemble 2 N g)
        (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
      C * (N : ℝ) ^ (-c) := by
  rw [sub_self, abs_zero]; exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma semicircleClassicalLocation_two_one :
    semicircleClassicalLocation 2 (1 : Fin 2) = semicircleQuantile (1 / 4) := by
  rw [semicircleClassicalLocation_def]; congr 1; norm_num

private lemma two_mul_density_quantile_quarter_pos :
    0 < 2 * stdSemicircleDensity (semicircleQuantile (1 / 4)) :=
  mul_pos two_pos (stdSemicircleDensity_pos_iff.mpr
    (semicircleQuantile_mem_Ioo ⟨by norm_num, by norm_num⟩))

/-- **Base-case witness (`2 × 2` bulk gap formula):** at `N = 2`, `i = 0`, `m = 1`, the rescaled
bulk gap tuple equals `2 ρ_sc(γ(1/4)) (λ_0 - λ_1)`. -/
theorem bulk_gap_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) :
    dysonBulkGapTuple A hA 0 1 0 =
      2 * stdSemicircleDensity (semicircleQuantile (1 / 4)) *
        (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1) := by
  rw [dysonBulkGapTuple_of_lt A hA 0 1 0 (by decide)]
  have hrev0 : (0 : Fin 2).rev = (1 : Fin 2) := by decide
  have hidx0 : ((⟨(0 : Fin 2).val + ((0 : Fin 1).val + 1), by decide⟩ : Fin 2).rev.cast
      (Fintype.card_fin 2).symm) = (0 : Fin (Fintype.card (Fin 2))) := by apply Fin.ext; simp
  have hidx1 : ((0 : Fin 2).rev.cast (Fintype.card_fin 2).symm) =
      (1 : Fin (Fintype.card (Fin 2))) := by apply Fin.ext; simp
  rw [increasingEigenvalue_def, increasingEigenvalue_def, hidx0, hidx1, hrev0,
    semicircleClassicalLocation_two_one, Nat.cast_ofNat]

/-- **Exact `2 × 2` GOE rescaled bulk gap Rayleigh CDF**, linked to `goe_two_gap_rayleigh_cdf`. -/
theorem goe_two_bulk_gap_rayleigh_cdf {r : ℝ} (hr : 0 ≤ r) :
    (gaussianMatrixMeasure 2).real
      {g | dysonBulkGapTuple (gaussianEnsemble 1 2 g)
          (isHermitian_gaussianEnsemble 1 2 g) 0 1 0 ≤ r} =
      1 - Real.exp (-((r / (2 * stdSemicircleDensity (semicircleQuantile (1 / 4)))) ^ 2 / 4)) := by
  have hc := two_mul_density_quantile_quarter_pos
  have hset : {g | dysonBulkGapTuple (gaussianEnsemble 1 2 g)
      (isHermitian_gaussianEnsemble 1 2 g) 0 1 0 ≤ r} =
      {g | (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1 ≤
          r / (2 * stdSemicircleDensity (semicircleQuantile (1 / 4)))} := by
    ext g; simp only [mem_ofPred_eq, bulk_gap_fin_two_eq, le_div_iff₀' hc]
  rw [hset, goe_two_gap_rayleigh_cdf (div_nonneg hr hc.le)]

/-- **Exact `2 × 2` GUE rescaled bulk gap cubic repulsion**, linked to
`gue_two_gap_cubic_repulsion`. -/
theorem gue_two_bulk_gap_cubic_repulsion {r : ℝ} (hr : 0 ≤ r) :
    let s : ℝ := r / (2 * stdSemicircleDensity (semicircleQuantile (1 / 4)))
    Real.sqrt (2 / Real.pi) * Real.exp (-(s ^ 2 / 2)) * (s ^ 3 / 3) ≤
      (gaussianMatrixMeasure 2).real
        {g | dysonBulkGapTuple (gaussianEnsemble 2 2 g)
            (isHermitian_gaussianEnsemble 2 2 g) 0 1 0 ≤ r} ∧
    (gaussianMatrixMeasure 2).real
      {g | dysonBulkGapTuple (gaussianEnsemble 2 2 g)
          (isHermitian_gaussianEnsemble 2 2 g) 0 1 0 ≤ r} ≤
      Real.sqrt (2 / Real.pi) * (s ^ 3 / 3) := by
  intro s; have hc := two_mul_density_quantile_quarter_pos
  have hset : {g | dysonBulkGapTuple (gaussianEnsemble 2 2 g)
      (isHermitian_gaussianEnsemble 2 2 g) 0 1 0 ≤ r} =
      {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ s} := by
    ext g; simp only [mem_ofPred_eq, bulk_gap_fin_two_eq, s, le_div_iff₀' hc]
  rw [hset]; exact gue_two_gap_cubic_repulsion (div_nonneg hr hc.le)

/-- **Base-case witness (zero matrix linear statistic):** exact evaluation on `0`. -/
theorem dysonBulkLinearStatistic_zero_matrix (N : ℕ) (E ρ : ℝ) (φ : ℝ → ℝ) :
    dysonBulkLinearStatistic (0 : Matrix (Fin N) (Fin N) ℂ) Matrix.isHermitian_zero E ρ φ =
      (N : ℝ) * φ (-((N : ℝ) * ρ * E)) := by
  have heig (j : Fin N) :
      (Matrix.isHermitian_zero (n := Fin N) (α := ℂ)).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm) = 0 := by
    simpa [increasingEigenvalue_def] using increasingEigenvalue_zero_matrix j.rev
  rw [dysonBulkLinearStatistic_def]
  simp_rw [heig, zero_sub, mul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Base-case witness (zero matrix correlation sum):** exact evaluation on `0`. -/
theorem empiricalCorrelationSum_zero_matrix (N k : ℕ) (E ρ : ℝ) (O : (Fin k → ℝ) → ℝ) :
    empiricalCorrelationSum (0 : Matrix (Fin N) (Fin N) ℂ) Matrix.isHermitian_zero k E ρ O =
      (Fintype.card (Fin k ↪ Fin N) : ℝ) * O (fun _ ↦ -((N : ℝ) * ρ * E)) := by
  have heig (j : Fin N) :
      (Matrix.isHermitian_zero (n := Fin N) (α := ℂ)).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm) = 0 := by
    simpa [increasingEigenvalue_def] using increasingEigenvalue_zero_matrix j.rev
  rw [empiricalCorrelationSum_def]
  simp_rw [heig, zero_sub, mul_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Sharpness counterexample for `bulk_goe_correlation_universality`:** the zero matrix ensemble
has `𝔼[𝒮_k(0; 0, ρ_sc(0), O)] = (N)_k O(0) → +∞` whenever `O 0 > 0`, refuting convergence to any
finite limit `L`. -/
theorem zero_matrix_fails_bulk_goe_correlation
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {k : ℕ} (hk : 1 ≤ k) {O : (Fin k → ℝ) → ℝ} (hO0 : 0 < O 0) :
    Tendsto
      (fun n : ℕ ↦ ∫ _s, empiricalCorrelationSum (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        Matrix.isHermitian_zero k 0 (stdSemicircleDensity 0) O ∂(P (n + 1)))
      atTop atTop ∧
    ∀ L : ℝ, ¬ Tendsto
      (fun n : ℕ ↦ ∫ _s, empiricalCorrelationSum (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        Matrix.isHermitian_zero k 0 (stdSemicircleDensity 0) O ∂(P (n + 1)))
      atTop (nhds L) := by
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∫ _s, empiricalCorrelationSum (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        Matrix.isHermitian_zero k 0 (stdSemicircleDensity 0) O ∂(P (n + 1)))
      atTop atTop := by
    refine (Filter.Tendsto.atTop_mul_const hO0 <|
      tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ))
        (f₂ := fun n : ℕ ↦ ((Nat.descFactorial (n + 1) k : ℕ) : ℝ)) ?_
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp only [empiricalCorrelationSum_zero_matrix, mul_zero, neg_zero,
            show (fun _ : Fin k ↦ (0 : ℝ)) = 0 from rfl, integral_const, probReal_univ, one_smul,
            Fintype.card_embedding_eq, Fintype.card_fin]
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact_mod_cast (by
      rw [Nat.succ_descFactorial_succ]
      exact (Nat.le_succ n).trans
        (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr (by omega))) :
      n ≤ Nat.descFactorial (n + 1) (m + 1))
  exact ⟨hdiv, fun L hconv ↦ not_tendsto_nhds_of_tendsto_atTop hdiv L hconv⟩

/-- Deterministic uniformly-spaced diagonal matrix `diag(r / (N ρ_sc(0)))`, whose midpoint bulk
nearest-neighbor gap is identically `1`. -/
def linearSpacingDiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun r : Fin N ↦ ((((r.val : ℝ) / ((N : ℝ) * stdSemicircleDensity 0)) : ℝ) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.linearSpacingDiagMatrix`. -/
theorem linearSpacingDiagMatrix_def (N : ℕ) :
    linearSpacingDiagMatrix N =
      Matrix.diagonal fun r : Fin N ↦
        ((((r.val : ℝ) / ((N : ℝ) * stdSemicircleDensity 0)) : ℝ) : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.linearSpacingDiagMatrix`. -/
@[simp, grind =] theorem linearSpacingDiagMatrix_apply (N : ℕ) (i j : Fin N) :
    linearSpacingDiagMatrix N i j =
      if i = j then ((((i.val : ℝ) / ((N : ℝ) * stdSemicircleDensity 0)) : ℝ) : ℂ) else 0 := by
  simp [linearSpacingDiagMatrix_def, Matrix.diagonal_apply]

/-- `linearSpacingDiagMatrix N` is Hermitian. -/
theorem isHermitian_linearSpacingDiagMatrix (N : ℕ) :
    (linearSpacingDiagMatrix N).IsHermitian := by
  rw [linearSpacingDiagMatrix_def]; exact isHermitian_diagonal_ofReal _

/-- At every odd dimension `N = 2 k + 1` (`1 ≤ k`), the midpoint bulk gap of
`linearSpacingDiagMatrix N` equals `1`. -/
theorem dysonBulkGapTuple_linearSpacingDiagMatrix_odd_mid {k : ℕ} (hk : 1 ≤ k) :
    dysonBulkGapTuple (linearSpacingDiagMatrix (2 * k + 1))
      (isHermitian_linearSpacingDiagMatrix (2 * k + 1)) ⟨k, by omega⟩ 1 = fun _ ↦ 1 := by
  let N : ℕ := 2 * k + 1
  have hNρ : (0 : ℝ) < (N : ℝ) * stdSemicircleDensity 0 := by
    rw [stdSemicircleDensity_zero]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr Real.pi_pos)
  have hmono : Monotone (fun r : Fin N ↦ (r.val : ℝ) / ((N : ℝ) * stdSemicircleDensity 0)) :=
    fun _ _ hab ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hNρ.le
  have heig (j : Fin N) :
      increasingEigenvalue (linearSpacingDiagMatrix N)
        (isHermitian_linearSpacingDiagMatrix N) j =
        (j.val : ℝ) / ((N : ℝ) * stdSemicircleDensity 0) :=
    increasingEigenvalue_diagonal_of_monotone hmono (isHermitian_linearSpacingDiagMatrix N) j
  have hrev : (⟨k, by omega⟩ : Fin N).rev = ⟨k, by omega⟩ := by
    ext; simp [Fin.val_rev, N]; omega
  ext r; fin_cases r
  rw [dysonBulkGapTuple_of_lt _ _ _ _ _ (by dsimp [N]; omega), hrev,
    semicircleClassicalLocation_odd_mid k, heig, heig]
  change (N : ℝ) * stdSemicircleDensity 0 *
      (((k + 1 : ℕ) : ℝ) / ((N : ℝ) * stdSemicircleDensity 0) -
        (k : ℝ) / ((N : ℝ) * stdSemicircleDensity 0)) = 1
  rw [← sub_div, show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring,
    mul_one_div_cancel hNρ.ne']

/-- **Sharpness counterexample for `bourgade_erdos_yau_bulk_gap_universality_goe` and `_gue`:**
contrasting `0` (all gaps `0`) and `linearSpacingDiagMatrix N` (midpoint bulk gap `1`), there
exists `O ∈ C_c^∞(ℝ¹)` such that for every `β : ℕ` (in particular `β = 1` GOE and `β = 2` GUE),
the two deterministic ensembles cannot both satisfy any vanishing polynomial bulk gap discrepancy
against `gaussianEnsemble β`. -/
theorem const_zero_and_linear_diag_refute_universal_gap (β : ℕ) :
    ∃ O : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ O ∧ HasCompactSupport O ∧
      ¬ ((∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
            ∀ (N : ℕ), 1 ≤ N → ∀ (i : Fin N),
              (1 / 4 : ℝ) * (N : ℝ) ≤ (i.val + 1 : ℝ) →
              (i.val + 1 : ℝ) ≤ (1 - 1 / 4 : ℝ) * (N : ℝ) → i.val + 1 + 1 ≤ N →
              |O (dysonBulkGapTuple (0 : Matrix (Fin N) (Fin N) ℂ)
                    Matrix.isHermitian_zero i 1) -
                ∫ g, O (dysonBulkGapTuple (gaussianEnsemble β N g)
                    (isHermitian_gaussianEnsemble β N g) i 1)
                    ∂(gaussianMatrixMeasure N)| ≤ C₀ * (N : ℝ) ^ (-c₀)) ∧
         (∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
            ∀ (N : ℕ), 1 ≤ N → ∀ (i : Fin N),
              (1 / 4 : ℝ) * (N : ℝ) ≤ (i.val + 1 : ℝ) →
              (i.val + 1 : ℝ) ≤ (1 - 1 / 4 : ℝ) * (N : ℝ) → i.val + 1 + 1 ≤ N →
              |O (dysonBulkGapTuple (linearSpacingDiagMatrix N)
                    (isHermitian_linearSpacingDiagMatrix N) i 1) -
                ∫ g, O (dysonBulkGapTuple (gaussianEnsemble β N g)
                    (isHermitian_gaussianEnsemble β N g) i 1)
                    ∂(gaussianMatrixMeasure N)| ≤ C₁ * (N : ℝ) ^ (-c₁))) := by
  let b : ContDiffBump (0 : ℝ) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  let O : (Fin 1 → ℝ) → ℝ := fun x ↦ b (x 0)
  refine ⟨O, b.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0),
    hasCompactSupport_fin_one_comp b.hasCompactSupport, ?_⟩
  rintro ⟨⟨c₀, hc₀, C₀, _, hb₀⟩, ⟨c₁, hc₁, C₁, _, hb₁⟩⟩
  have hsub : Tendsto (fun n : ℕ ↦ ((2 * (2 * n + 2) + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_mul, show (4 : ℝ) * _ + 5 = 2 * (2 * _ + 2) + 1 by ring] using
      tendsto_atTop_add_const_right atTop (5 : ℝ)
        (tendsto_natCast_atTop_atTop.const_mul_atTop' (by norm_num : (0 : ℝ) < 4))
  have herr : Tendsto (fun n : ℕ ↦
      C₀ * ((2 * (2 * n + 2) + 1 : ℕ) : ℝ) ^ (-c₀) +
        C₁ * ((2 * (2 * n + 2) + 1 : ℕ) : ℝ) ^ (-c₁))
      atTop (nhds 0) := by
    simpa using (((tendsto_rpow_neg_atTop hc₀).comp hsub).const_mul C₀).add
      (((tendsto_rpow_neg_atTop hc₁).comp hsub).const_mul C₁)
  obtain ⟨n, hn_err⟩ := (herr.eventually (gt_mem_nhds zero_lt_one)).exists
  let k : ℕ := 2 * n + 2; let N : ℕ := 2 * k + 1; let iN : Fin N := ⟨k, by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he0 := hb₀ N (by omega) iN (by dsimp only [N, k, iN]; push_cast; linarith)
    (by dsimp only [N, k, iN]; push_cast; linarith) (by dsimp only [N, k, iN]; omega)
  have he1 := hb₁ N (by omega) iN (by dsimp only [N, k, iN]; push_cast; linarith)
    (by dsimp only [N, k, iN]; push_cast; linarith) (by dsimp only [N, k, iN]; omega)
  rw [abs_sub_comm] at he1
  have htri := (abs_sub_le _ _ _).trans (add_le_add he0 he1)
  have hb_zero : O (dysonBulkGapTuple (0 : Matrix (Fin N) (Fin N) ℂ)
      Matrix.isHermitian_zero iN 1) = 1 := by
    rw [dysonBulkGapTuple_zero_matrix]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hb_one : O (dysonBulkGapTuple (linearSpacingDiagMatrix N)
      (isHermitian_linearSpacingDiagMatrix N) iN 1) = 0 := by
    rw [dysonBulkGapTuple_linearSpacingDiagMatrix_odd_mid (k := k) (by omega)]
    exact b.zero_of_le_dist (by simp [b])
  rw [hb_zero, hb_one, sub_zero, abs_one] at htri; linarith

end BaseCasesAndSharpness

end ProbabilityTheory
