module

public import PaperLib.Probability.RandomMatrix.FreeMultiplicativeMoments
public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.Asymptotics
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.WeingartenFormula
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Haar-Conjugate Matrix Moments and Weingarten Formula

This module establishes spectral support bounds, permutation traces, alternating matrix traces,
geodesic triple sums, and the exact Weingarten integration formula for Haar-conjugated matrix
moments.

## Main definitions

* `PaperLib.ProbabilityTheory.permTrace`: tensor contraction
  `∑ f, ∏ r, M (f r) (f (σ r))` associated with a permutation `σ : Equiv.Perm α`.
* `PaperLib.ProbabilityTheory.altTrace`: alternating trace
  `∑ a, ∑ b, ∏ r, A (a r) (b r) * B (b r) (a (γ r))`.
* `PaperLib.ProbabilityTheory.geodesicTripleSum`: geodesic Weingarten-Möbius triple sum
  `∑ π₁ π₂ π₃` over minimal transposition factorizations of `γ`.

## Main results

* `PaperLib.ProbabilityTheory.norm_toEuclideanCLM_sqrt_mul_conj_le`,
  `PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef`,
  `PaperLib.ProbabilityTheory.isCompactNonnegProbMeasure_spectralMeasure`,
  `PaperLib.ProbabilityTheory.measure_compl_Icc_eq_zero_of_tendsto`, and
  `PaperLib.ProbabilityTheory.measure_compl_Icc_eq_zero_of_tendstoSpectralMeasureInProb`:
  operator-norm and compact spectral support bounds, including preservation under weak and
  in-probability convergence.
* `PaperLib.ProbabilityTheory.permTrace_one`,
  `PaperLib.ProbabilityTheory.permTrace_finRotate`,
  `PaperLib.ProbabilityTheory.permTrace_permCongr`,
  `PaperLib.ProbabilityTheory.permTrace_sumCongr`,
  `PaperLib.ProbabilityTheory.permTrace_eq_pow_mul_permProdMoment`,
  `PaperLib.ProbabilityTheory.altTrace_one_left`,
  `PaperLib.ProbabilityTheory.altTrace_one_right`,
  `PaperLib.ProbabilityTheory.altTrace_finRotate`,
  `PaperLib.ProbabilityTheory.altTrace_sumCongr`, and
  `PaperLib.ProbabilityTheory.trace_sqrt_mul_conj_pow`: cycle factorization of permutation traces
  and identification of alternating traces with moments of `A^{1/2} U D Uᴴ A^{1/2}`.
* `PaperLib.ProbabilityTheory.integral_altTrace_unitaryHaarMeasure`,
  `PaperLib.ProbabilityTheory.geodesicTripleSum_zero_left`,
  `PaperLib.ProbabilityTheory.geodesicTripleSum_zero_right`,
  `PaperLib.ProbabilityTheory.geodesicTripleSum_finRotate_eq_integral_pow_freeMultConv`, and
  `PaperLib.ProbabilityTheory.geodesicTripleSum_sumCongr`: exact Haar Weingarten expectation
  formula, zero specializations, identification of `geodesicTripleSum (finRotate p)` with moments
  of `freeMultConv`, and block-sum multiplicativity.

## References

* D. Voiculescu, *A strengthened asymptotic freeness result for random matrices with applications to
  free entropy*, Invent. Math. 132 (1998), 189–227.
* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003 (2003), no. 17,
  953–982.
* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Comm. Math. Phys. 264 (2006), no. 3, 773–795.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Inst. Monogr. 35,
  Springer (2017), Chapter 4.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder ENNReal Matrix
  Matrix.Norms.L2Operator MatrixOrder NNReal
open PaperLib.Equiv.Perm (ReflectionLE ReflectionOrder toReflectionOrder)

namespace PaperLib.ProbabilityTheory

/-! ### 1. Spectral support and operator norm bounds -/

section SpectralSupport

/-- Operator-norm bound on the Hermitian conjugate sandwich `A^{1/2} U D Uᴴ A^{1/2}`. -/
theorem norm_toEuclideanCLM_sqrt_mul_conj_le {n : Type*} [Fintype n] [DecidableEq n]
    {A D : Matrix n n ℂ} (hA : A.PosSemidef) {R_A R_D : ℝ} (hRA : 0 ≤ R_A) (_hRD : 0 ≤ R_D)
    (hnA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ R_A)
    (hnD : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ ≤ R_D)
    (U : Matrix.unitaryGroup n ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * CFC.sqrt A)‖ ≤
      R_A * R_D := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hnA hnD
  have hU_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU_sq : ‖(U : Matrix n n ℂ)‖ * ‖(U : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU_mul]
    exact Matrix.l2_opNorm_one_le
  have hU_le : ‖(U : Matrix n n ℂ)‖ ≤ 1 := by
    nlinarith [norm_nonneg (U : Matrix n n ℂ)]
  have hUh_le : ‖(U : Matrix n n ℂ)ᴴ‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hS_herm : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS_sq : ‖CFC.sqrt A‖ * ‖CFC.sqrt A‖ = ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hS_herm, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hmul :
      ‖CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * CFC.sqrt A‖ ≤
        ‖CFC.sqrt A‖ * ‖(U : Matrix n n ℂ)‖ * ‖D‖ * ‖(U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ := by
    calc
      ‖CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * CFC.sqrt A‖
          ≤ ‖CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ ‖CFC.sqrt A * (U : Matrix n n ℂ) * D‖ * ‖(U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖CFC.sqrt A * (U : Matrix n n ℂ)‖ * ‖D‖ * ‖(U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖CFC.sqrt A‖ * ‖(U : Matrix n n ℂ)‖ * ‖D‖ * ‖(U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
  calc
    ‖CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * CFC.sqrt A‖
        ≤ ‖CFC.sqrt A‖ * ‖(U : Matrix n n ℂ)‖ * ‖D‖ * ‖(U : Matrix n n ℂ)ᴴ‖ * ‖CFC.sqrt A‖ := hmul
    _ ≤ ‖CFC.sqrt A‖ * 1 * ‖D‖ * 1 * ‖CFC.sqrt A‖ := by gcongr
    _ = (‖CFC.sqrt A‖ * ‖CFC.sqrt A‖) * ‖D‖ := by ring
    _ = ‖A‖ * ‖D‖ := by rw [hS_sq]
    _ ≤ R_A * R_D := mul_le_mul hnA hnD (norm_nonneg D) hRA

/-- The spectral measure of a positive semidefinite matrix `B` with `‖B‖ ≤ R` assigns zero mass
to `[0, R]ᶜ`. -/
theorem spectralMeasure_compl_Icc_eq_zero_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℂ} (hB : B.PosSemidef) {R : ℝ} (_hR : 0 ≤ R)
    (hnB : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ R) :
    (B.spectralMeasure hB.isHermitian : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 := by
  rw [Matrix.l2_opNorm_toEuclideanCLM, hB.isHermitian.l2_opNorm_eq_norm_eigenvalues] at hnB
  rw [Matrix.spectralMeasure_apply B hB.isHermitian isClosed_Icc.isOpen_compl.measurableSet]
  have hsum : ∑ i : n, (Set.Icc 0 R)ᶜ.indicator (1 : ℝ → ℝ≥0∞)
      (hB.isHermitian.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg i
    have hiR : hB.isHermitian.eigenvalues i ≤ R := by
      have hnorm := (norm_le_pi_norm hB.isHermitian.eigenvalues i).trans hnB
      rwa [Real.norm_of_nonneg hi0] at hnorm
    exact Set.indicator_of_notMem (not_not.mpr ⟨hi0, hiR⟩) 1
  rw [hsum, mul_zero]

/-- The spectral measure of a nonempty positive semidefinite complex matrix is a compactly
supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_spectralMeasure {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    _root_.ProbabilityTheory.IsCompactNonnegProbMeasure
      (B.spectralMeasure hB.isHermitian : Measure ℝ) := by
  let R : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖
  have hcompl : (B.spectralMeasure hB.isHermitian : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 :=
    spectralMeasure_compl_Icc_eq_zero_of_posSemidef hB (norm_nonneg _) le_rfl
  have hsupp : (B.spectralMeasure hB.isHermitian : Measure ℝ).support ⊆ Set.Icc 0 R := by
    refine _root_.ProbabilityTheory.support_subset_Icc_of_measure_Ioo_eq_zero ?_ ?_
    · intro a b _ hb
      exact measure_mono_null
        (show Set.Ioo a b ⊆ (Set.Icc 0 R)ᶜ from fun x hx hmem ↦ by linarith [hx.2, hmem.1])
        hcompl
    · intro a b ha _
      exact measure_mono_null
        (show Set.Ioo a b ⊆ (Set.Icc 0 R)ᶜ from fun x hx hmem ↦ by linarith [hx.1, hmem.2])
        hcompl
  rw [_root_.ProbabilityTheory.isCompactNonnegProbMeasure_iff]
  refine ⟨inferInstance, IsCompact.of_isClosed_subset isCompact_Icc Measure.isClosed_support hsupp,
    hsupp.trans Set.Icc_subset_Ici_self⟩

private def distToIccFun (a b : ℝ) (x : ℝ) : ℝ :=
  min 1 (max (a - x) (max (x - b) 0))

private lemma distToIccFun_nonneg (a b x : ℝ) : 0 ≤ distToIccFun a b x :=
  le_min zero_le_one (le_max_of_le_right (le_max_right _ _))

private lemma distToIccFun_le_one (a b x : ℝ) : distToIccFun a b x ≤ 1 :=
  min_le_left _ _

private lemma distToIccFun_eq_zero_iff (a b x : ℝ) :
    distToIccFun a b x = 0 ↔ x ∈ Set.Icc a b := by
  rw [distToIccFun]
  constructor
  · intro h
    have hmax : max (a - x) (max (x - b) 0) = 0 := by
      have hge := distToIccFun_nonneg a b x
      rcases min_cases (1 : ℝ) (max (a - x) (max (x - b) 0)) with ⟨h1, _⟩ | ⟨h2, _⟩
      · exfalso; rw [h] at h1; norm_num at h1
      · linarith
    have ha : a - x ≤ 0 := (le_max_left _ _).trans_eq hmax
    have hb : x - b ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hmax
    exact ⟨by linarith, by linarith⟩
  · intro ⟨ha, hb⟩
    have hmax : max (a - x) (max (x - b) 0) = 0 :=
      le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
        (le_max_of_le_right (le_max_right _ _))
    rw [hmax, min_eq_right zero_le_one]

private def distToIccBCF (a b : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨distToIccFun a b, by unfold distToIccFun; fun_prop⟩ 2 fun x y ↦ by
      rw [Real.dist_eq]
      change |distToIccFun a b x - distToIccFun a b y| ≤ 2
      have hx0 := distToIccFun_nonneg a b x
      have hx1 := distToIccFun_le_one a b x
      have hy0 := distToIccFun_nonneg a b y
      have hy1 := distToIccFun_le_one a b y
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integral_distToIccBCF_eq_zero_iff {η : Measure ℝ} [IsFiniteMeasure η]
    (a b : ℝ) :
    ∫ x : ℝ, distToIccBCF a b x ∂η = 0 ↔ η (Set.Icc a b)ᶜ = 0 := by
  have hint : Integrable (fun x : ℝ ↦ distToIccBCF a b x) η := (distToIccBCF a b).integrable η
  have hnn : 0 ≤ᵐ[η] fun x : ℝ ↦ distToIccBCF a b x :=
    Filter.Eventually.of_forall fun x ↦ distToIccFun_nonneg a b x
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hint, Filter.EventuallyEq, ae_iff]
  have hset : {x : ℝ | ¬ distToIccBCF a b x = (0 : ℝ → ℝ) x} = (Set.Icc a b)ᶜ := by
    ext x
    simp [distToIccBCF, distToIccFun_eq_zero_iff]
  rw [hset]

/-- Weak convergence preserves vanishing outside a closed interval `[a, b]`. -/
theorem measure_compl_Icc_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc a b)ᶜ = 0)
    (hlim : Filter.Tendsto μs l (nhds ν)) :
    (ν : Measure ℝ) (Set.Icc a b)ᶜ = 0 := by
  let φ := distToIccBCF a b
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) φ
  have hzero : (fun i ↦ ∫ x : ℝ, φ x ∂(μs i : Measure ℝ)) =ᶠ[l] 0 := by
    filter_upwards [hsupp] with i hi
    exact (integral_distToIccBCF_eq_zero_iff a b).mpr hi
  have hlim0 : Filter.Tendsto (fun i ↦ ∫ x : ℝ, φ x ∂(μs i : Measure ℝ)) l (nhds 0) :=
    tendsto_const_nhds.congr' hzero.symm
  exact (integral_distToIccBCF_eq_zero_iff a b).mp (tendsto_nhds_unique ht hlim0)

/-- Convergence in probability of spectral measures preserves eventual almost-sure support inside
a fixed closed interval `[a, b]`. -/
theorem measure_compl_Icc_eq_zero_of_tendstoSpectralMeasureInProb {ι : Type*} {l : Filter ι}
    [l.NeBot] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    (hP : ∀ᶠ i in l, IsProbabilityMeasure (P i))
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hsupp : ∀ᶠ i in l, ∀ᵐ ω ∂P i, (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ = 0)
    (hlim : _root_.ProbabilityTheory.TendstoSpectralMeasureInProb l P Ξ μ) :
    (μ : Measure ℝ) (Set.Icc a b)ᶜ = 0 := by
  let φ := distToIccBCF a b
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  let Φ : LevyProkhorov (ProbabilityMeasure ℝ) → ℝ :=
    fun ν ↦ ∫ x : ℝ, φ x ∂(e.symm ν : Measure ℝ)
  have hcont : Continuous Φ :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp e.symm.continuous
  have hval0 : ∫ x : ℝ, φ x ∂(μ : Measure ℝ) = 0 := by
    have hlt : ∀ ε : ℝ, 0 < ε → |∫ x : ℝ, φ x ∂(μ : Measure ℝ)| < ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
      have hlimδ := (_root_.ProbabilityTheory.tendstoSpectralMeasureInProb_iff.mp hlim) δ hδ
      have hev1 : ∀ᶠ i in l,
          P i {ω | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} < 1 :=
        hlimδ.eventually (Iio_mem_nhds zero_lt_one)
      obtain ⟨i, hiP, hisupp, hi1⟩ := (hP.and (hsupp.and hev1)).exists
      have hnull : P i {ω | (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ ≠ 0} = 0 := ae_iff.mp hisupp
      have hlt_univ :
          P i ({ω | (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ ≠ 0} ∪
              {ω | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)}) <
            P i Set.univ := by
        have hle := measure_union_le (μ := P i)
          {ω | (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ ≠ 0}
          {ω | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)}
        rw [hnull, zero_add] at hle
        rw [@measure_univ _ _ (P i) hiP]
        exact hle.trans_lt hi1
      have hne : (({ω | (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ ≠ 0} ∪
          {ω | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})ᶜ).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        have huniv :
            {ω | (Ξ i ω : Measure ℝ) (Set.Icc a b)ᶜ ≠ 0} ∪
              {ω | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} = Set.univ := by
          rw [← compl_empty, ← hemp, compl_compl]
        rw [huniv] at hlt_univ
        exact lt_irrefl _ hlt_univ
      obtain ⟨ω, hω⟩ := hne
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not,
        not_le] at hω
      have hω0 : ∫ x : ℝ, φ x ∂(Ξ i ω : Measure ℝ) = 0 :=
        (integral_distToIccBCF_eq_zero_iff a b).mpr hω.1
      have hdist : dist (e (Ξ i ω)) (e μ) < δ := by
        rw [LevyProkhorov.dist_probabilityMeasure_def]
        exact hω.2
      have hclose := hball hdist
      simp only [Φ, e.symm_apply_apply, Real.dist_eq, hω0, zero_sub, abs_neg] at hclose
      exact hclose
    by_contra hne
    exact lt_irrefl _ (hlt _ (abs_pos.mpr hne))
  exact (integral_distToIccBCF_eq_zero_iff a b).mp hval0

end SpectralSupport

/-! ### 2. Permutation traces and alternating traces -/

section PermAndAltTrace

/-- Permutation trace `∑_{f : α → ι} ∏_{r : α} M (f r) (f (σ r))` associated with `σ : Perm α`. -/
def permTrace {α ι : Type*} [Fintype α] [Fintype ι] (M : Matrix ι ι ℂ)
    (σ : Equiv.Perm α) : ℂ := by
  classical
  exact ∑ f : α → ι, ∏ r : α, M (f r) (f (σ r))

/-- Definitional unfolding of `permTrace`. -/
theorem permTrace_def {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (M : Matrix ι ι ℂ)
    (σ : Equiv.Perm α) :
    permTrace M σ = ∑ f : α → ι, ∏ r : α, M (f r) (f (σ r)) := by
  classical
  rw [permTrace]
  convert rfl

/-- The permutation trace at the identity permutation equals `(M.trace) ^ Fintype.card α`. -/
@[simp]
theorem permTrace_one {α ι : Type*} [Fintype α] [Fintype ι] (M : Matrix ι ι ℂ) :
    permTrace M (1 : Equiv.Perm α) = M.trace ^ Fintype.card α := by
  classical
  rw [permTrace_def]
  simp_rw [Equiv.Perm.one_apply]
  have hprod :
      (∑ f : α → ι, ∏ r : α, M (f r) (f r)) = ∏ _r : α, ∑ x : ι, M x x :=
    (Fintype.prod_sum (fun _ x ↦ M x x)).symm
  rw [hprod, Finset.prod_const, Finset.card_univ]
  rfl

private lemma matrix_pow_succ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) :
    ∀ m : ℕ, (M ^ (m + 1)) a b =
      ∑ f : Fin m → ι,
        (∏ r : Fin m,
          M (Fin.cons (α := fun _ ↦ ι) a f r.castSucc)
            (Fin.cons (α := fun _ ↦ ι) a f r.succ)) *
          M (Fin.cons (α := fun _ ↦ ι) a f (Fin.last m)) b
  | 0 => by
    simp only [zero_add, pow_one, Fin.prod_univ_zero, one_mul, Fin.last_zero]
    rw [Fintype.sum_unique]
    simp
  | m + 1 => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_succ_apply M a _ m]
    let e : (ι × (Fin m → ι)) ≃ (Fin (m + 1) → ι) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun g ↦ (g (Fin.last m), Fin.init g)
        left_inv := fun ⟨c, f⟩ ↦ by
          ext <;> simp [Fin.init_snoc]
        right_inv := fun g ↦ Fin.snoc_init_self g }
    have hsum :
        (∑ c : ι, (∑ f : Fin m → ι,
            (∏ r : Fin m,
              M (Fin.cons (α := fun _ ↦ ι) a f r.castSucc)
                (Fin.cons (α := fun _ ↦ ι) a f r.succ)) *
              M (Fin.cons (α := fun _ ↦ ι) a f (Fin.last m)) c) * M c b) =
          ∑ p : ι × (Fin m → ι),
            (∏ r : Fin m,
              M (Fin.cons (α := fun _ ↦ ι) a p.2 r.castSucc)
                (Fin.cons (α := fun _ ↦ ι) a p.2 r.succ)) *
              M (Fin.cons (α := fun _ ↦ ι) a p.2 (Fin.last m)) p.1 * M p.1 b := by
      simp_rw [Finset.sum_mul]
      exact (Fintype.sum_prod_type' _).symm
    rw [hsum]
    refine Fintype.sum_equiv e _ _ fun ⟨c, f⟩ ↦ ?_
    change (∏ r : Fin m,
        M (Fin.cons (α := fun _ ↦ ι) a f r.castSucc)
          (Fin.cons (α := fun _ ↦ ι) a f r.succ)) *
        M (Fin.cons (α := fun _ ↦ ι) a f (Fin.last m)) c * M c b =
      (∏ r : Fin (m + 1),
        M (Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) r.castSucc)
          (Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) r.succ)) *
        M (Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) (Fin.last (m + 1))) b
    rw [Fin.prod_univ_castSucc]
    have hcons : ∀ j : Fin (m + 1),
        Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) j.castSucc =
          Fin.cons (α := fun _ ↦ ι) a f j := fun j ↦ by
      cases j using Fin.cases with
      | zero => simp
      | succ k => simp [Fin.snoc_castSucc]
    have hlast : Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) (Fin.last (m + 1)) = c := by
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    have hsucc : ∀ r : Fin m,
        Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) r.castSucc.succ =
          Fin.cons (α := fun _ ↦ ι) a f r.succ := fun r ↦ by
      simp [Fin.snoc_castSucc]
    have hcast : ∀ r : Fin m,
        Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) r.castSucc.castSucc =
          Fin.cons (α := fun _ ↦ ι) a f r.castSucc := fun r ↦ by
      simpa using hcons r.castSucc
    have hlast_r :
        Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) (Fin.last m).castSucc =
          Fin.cons (α := fun _ ↦ ι) a f (Fin.last m) := by
      simpa using hcons (Fin.last m)
    have hlast_s :
        Fin.cons (α := fun _ ↦ ι) a (Fin.snoc f c) (Fin.last m).succ = c := by
      simp [Fin.succ_last, hlast]
    rw [hlast, hlast_r, hlast_s]
    congr 1
    congr 1
    refine Fintype.prod_congr _ _ fun r ↦ ?_
    rw [hcast r, hsucc r]

/-- For `p ≠ 0`, `permTrace M (finRotate p)` equals `(M ^ p).trace`. -/
theorem permTrace_finRotate {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    {p : ℕ} (hp : p ≠ 0) :
    permTrace M (finRotate p) = (M ^ p).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [permTrace_def, Matrix.trace]
  simp only [Matrix.diag, matrix_pow_succ_apply]
  let e : (ι × (Fin m → ι)) ≃ (Fin (m + 1) → ι) :=
    { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ι) p.1 p.2
      invFun := fun g ↦ (g 0, Fin.tail g)
      left_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (by ext i; simp [Fin.tail_cons])
      right_inv := fun g ↦ Fin.cons_self_tail g }
  rw [← Fintype.sum_prod_type' (fun a f ↦
    (∏ r : Fin m,
      M (Fin.cons (α := fun _ ↦ ι) a f r.castSucc)
        (Fin.cons (α := fun _ ↦ ι) a f r.succ)) *
      M (Fin.cons (α := fun _ ↦ ι) a f (Fin.last m)) a)]
  refine (Fintype.sum_equiv e _ (fun g ↦ ∏ r : Fin (m + 1), M (g r) (g (finRotate (m + 1) r)))
    fun ⟨a, f⟩ ↦ ?_).symm
  symm
  change ∏ r : Fin (m + 1),
    M (Fin.cons (α := fun _ ↦ ι) a f r)
      (Fin.cons (α := fun _ ↦ ι) a f (finRotate (m + 1) r)) = _
  rw [Fin.prod_univ_castSucc]
  have hlast : finRotate (m + 1) (Fin.last m) = 0 := by
    rcases m with _ | m
    · simp
    · rw [Fin.last]
      simp [finRotate]
  have hlt : ∀ r : Fin m, finRotate (m + 1) r.castSucc = r.succ :=
    fun r ↦ finRotate_of_lt r.isLt
  rw [hlast, Fin.cons_zero]
  congr 1
  refine Fintype.prod_congr _ _ fun r ↦ ?_
  rw [hlt r]

/-- Conjugating a permutation along an equivalence preserves `permTrace`. -/
theorem permTrace_permCongr {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (M : Matrix ι ι ℂ) (e : α ≃ β) (σ : Equiv.Perm α) :
    permTrace M (e.permCongr σ) = permTrace M σ := by
  classical
  rw [permTrace_def, permTrace_def]
  let efun : (α → ι) ≃ (β → ι) :=
    { toFun := fun f b ↦ f (e.symm b)
      invFun := fun g a ↦ g (e a)
      left_inv := fun f ↦ funext fun a ↦ by simp
      right_inv := fun g ↦ funext fun b ↦ by simp }
  refine (Fintype.sum_equiv efun (fun f ↦ ∏ r : α, M (f r) (f (σ r)))
    (fun g ↦ ∏ r : β, M (g r) (g (e.permCongr σ r))) fun f ↦ ?_).symm
  refine Fintype.prod_equiv e (fun r ↦ M (f r) (f (σ r)))
    (fun r ↦ M (efun f r) (efun f (e.permCongr σ r))) fun r ↦ ?_
  simp [efun, Equiv.permCongr_apply]

/-- `permTrace` is multiplicative under disjoint union `Equiv.sumCongr`. -/
theorem permTrace_sumCongr {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (M : Matrix ι ι ℂ) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    permTrace M (Equiv.sumCongr σ τ) = permTrace M σ * permTrace M τ := by
  classical
  rw [permTrace_def, permTrace_def, permTrace_def]
  let e : (α → ι) × (β → ι) ≃ (α ⊕ β → ι) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun f ↦ (fun a ↦ f (.inl a), fun b ↦ f (.inr b))
      left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
      right_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl }
  have hprod : ∀ p : (α → ι) × (β → ι),
      (∏ a : α, M (p.1 a) (p.1 (σ a))) * (∏ b : β, M (p.2 b) (p.2 (τ b))) =
        ∏ r : α ⊕ β, M (e p r) (e p (Equiv.sumCongr σ τ r)) := fun p ↦ by
    rw [Fintype.prod_sum_type]
    rfl
  rw [← Fintype.sum_equiv e _ _ hprod, Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- Exact spectral factorization of `permTrace M σ` for any Hermitian matrix `M`. -/
theorem permTrace_eq_pow_mul_permProdMoment {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (σ : Equiv.Perm α) :
    permTrace M σ =
      (Fintype.card ι : ℂ) ^ (TauCeti.orbitCount σ) *
        ((permProdMoment (M.spectralMeasure hM : Measure ℝ) σ : ℝ) : ℂ) := by
  classical
  induction hcard : Fintype.card α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have hσ : σ = 1 := Subsingleton.elim σ 1
      subst hσ
      rw [permTrace_one, hcard, pow_zero, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
        hcard, pow_zero, permProdMoment_one, hcard, pow_zero, Complex.ofReal_one, mul_one]
    · by_cases horb : TauCeti.orbitCount σ = 1
      · obtain ⟨e, he⟩ := TauCeti.exists_equiv_permCongr_eq_finRotate horb
        have hncard : Fintype.card α ≠ 0 := hcard ▸ hn_pos.ne'
        rw [← permTrace_permCongr M e σ, ← Equiv.orbitCount_permCongr e σ,
          ← permProdMoment_permCongr _ e σ, he, permTrace_finRotate M hncard,
          TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hncard, pow_one,
          permProdMoment_finRotate _ hncard]
        have hint :
            ∫ x : ℝ, x ^ Fintype.card α ∂(M.spectralMeasure hM : Measure ℝ) =
              ((Fintype.card ι : ℕ) : ℝ)⁻¹ * Complex.re (M ^ Fintype.card α).trace :=
          Matrix.integral_pow_spectralMeasure M hM (Fintype.card α)
        have hre : ((Complex.re (M ^ Fintype.card α).trace : ℝ) : ℂ) =
            (M ^ Fintype.card α).trace := by
          rw [hM.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpow : ((hM.eigenvalues j : ℂ) ^ Fintype.card α) =
              (((hM.eigenvalues j) ^ Fintype.card α : ℝ) : ℂ) := by
            push_cast; rfl
          have hre1 : ((hM.eigenvalues j : ℂ) ^ Fintype.card α).re =
              (hM.eigenvalues j) ^ Fintype.card α := by
            rw [hpow, Complex.ofReal_re]
          exact (congrArg Complex.ofReal hre1).trans hpow.symm
        have hcardι : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [hint, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hre,
          ← mul_assoc, mul_inv_cancel₀ hcardι, one_mul]
      · have hne : Nonempty α := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
        let _ : Nonempty α := hne
        obtain ⟨x₀⟩ := hne
        let P : α → Prop := fun x ↦ σ.SameCycle x₀ x
        have hnotall : ¬ ∀ x y : α, σ.SameCycle x y := fun hall ↦
          horb (TauCeti.orbitCount_eq_one_of_forall_sameCycle hall)
        have hex_not : ∃ y : α, ¬ P y := by
          by_contra hall
          push Not at hall
          exact hnotall fun x y ↦ (hall x).symm.trans (hall y)
        obtain ⟨y₀, hy₀⟩ := hex_not
        have hstab : ∀ x : α, P (σ x) ↔ P x := fun x ↦
          ⟨fun h ↦ h.trans ⟨-1, by simp⟩, fun h ↦ h.trans ⟨1, by simp⟩⟩
        let α₁ := {x : α // P x}
        let α₂ := {x : α // ¬ P x}
        let σ₁ : Equiv.Perm α₁ := σ.subtypePerm hstab
        let σ₂ : Equiv.Perm α₂ := σ.subtypePerm fun x ↦ not_congr (hstab x)
        let e : α₁ ⊕ α₂ ≃ α := Equiv.sumCompl P
        have he_perm : e.symm.permCongr σ = Equiv.sumCongr σ₁ σ₂ := by
          ext (⟨x, hx⟩ | ⟨x, hx⟩)
          · apply e.injective
            rw [Equiv.permCongr_apply, e.apply_symm_apply]
            rfl
          · apply e.injective
            rw [Equiv.permCongr_apply, e.apply_symm_apply]
            rfl
        have hcard1_pos : 0 < Fintype.card α₁ :=
          Fintype.card_pos_iff.mpr ⟨⟨x₀, Equiv.Perm.SameCycle.refl σ x₀⟩⟩
        have hcard2_pos : 0 < Fintype.card α₂ := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
        have hcard_sum : Fintype.card α₁ + Fintype.card α₂ = n := by
          rw [← Fintype.card_sum, Fintype.card_congr e, hcard]
        have h1 : Fintype.card α₁ < n := by omega
        have h2 : Fintype.card α₂ < n := by omega
        have ih₁ := ih (Fintype.card α₁) h1 σ₁ rfl
        have ih₂ := ih (Fintype.card α₂) h2 σ₂ rfl
        rw [← permTrace_permCongr M e.symm σ, ← Equiv.orbitCount_permCongr e.symm σ,
          ← permProdMoment_permCongr _ e.symm σ, he_perm, permTrace_sumCongr, ih₁, ih₂,
          Equiv.Perm.orbitCount_sumCongr, permProdMoment_sumCongr, pow_add, Complex.ofReal_mul]
        ring

/-- Alternating matrix trace `∑_{a, b : α → ι} ∏_{r : α} A (a r) (b r) * B (b r) (a (γ r))`. -/
def altTrace {α ι : Type*} [Fintype α] [Fintype ι] (A B : Matrix ι ι ℂ)
    (γ : Equiv.Perm α) : ℂ := by
  classical
  exact ∑ a : α → ι, ∑ b : α → ι, ∏ r : α, A (a r) (b r) * B (b r) (a (γ r))

/-- Definitional unfolding of `altTrace`. -/
theorem altTrace_def {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (A B : Matrix ι ι ℂ)
    (γ : Equiv.Perm α) :
    altTrace A B γ = ∑ a : α → ι, ∑ b : α → ι, ∏ r : α, A (a r) (b r) * B (b r) (a (γ r)) := by
  classical
  rw [altTrace]
  convert rfl

/-- Alternating matrix trace equals permutation trace of the product:
`altTrace A B γ = permTrace (A * B) γ`. -/
theorem altTrace_eq_permTrace {α ι : Type*} [Fintype α] [Fintype ι]
    (A B : Matrix ι ι ℂ) (γ : Equiv.Perm α) :
    altTrace A B γ = permTrace (A * B) γ := by
  classical
  rw [altTrace_def, permTrace_def]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  have h : (∑ b : α → ι, ∏ r : α, A (a r) (b r) * B (b r) (a (γ r))) =
      ∏ r : α, ∑ c : ι, A (a r) c * B c (a (γ r)) :=
    (Fintype.prod_sum fun r c ↦ A (a r) c * B c (a (γ r))).symm
  rw [h]
  refine Fintype.prod_congr _ _ fun r ↦ ?_
  rw [Matrix.mul_apply]

private lemma altTrace_permCongr {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (A B : Matrix ι ι ℂ) (e : α ≃ β) (γ : Equiv.Perm α) :
    altTrace A B (e.permCongr γ) = altTrace A B γ := by
  rw [altTrace_eq_permTrace, altTrace_eq_permTrace, permTrace_permCongr]

/-- Left identity specialization: `altTrace 1 B γ = permTrace B γ`. -/
@[simp]
theorem altTrace_one_left {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (γ : Equiv.Perm α) :
    altTrace (1 : Matrix ι ι ℂ) B γ = permTrace B γ := by
  rw [altTrace_eq_permTrace, one_mul]

/-- Right identity specialization: `altTrace A 1 γ = permTrace A γ`. -/
@[simp]
theorem altTrace_one_right {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (γ : Equiv.Perm α) :
    altTrace A (1 : Matrix ι ι ℂ) γ = permTrace A γ := by
  rw [altTrace_eq_permTrace, mul_one]

/-- For `p ≠ 0`, `altTrace A B (finRotate p)` equals `((A * B) ^ p).trace`. -/
theorem altTrace_finRotate {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    {p : ℕ} (hp : p ≠ 0) :
    altTrace A B (finRotate p) = ((A * B) ^ p).trace := by
  rw [altTrace_eq_permTrace, permTrace_finRotate (A * B) hp]

/-- `altTrace` is multiplicative under disjoint union `Equiv.sumCongr`. -/
theorem altTrace_sumCongr {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (A B : Matrix ι ι ℂ) (γ₁ : Equiv.Perm α) (γ₂ : Equiv.Perm β) :
    altTrace A B (Equiv.sumCongr γ₁ γ₂) = altTrace A B γ₁ * altTrace A B γ₂ := by
  rw [altTrace_eq_permTrace, permTrace_sumCongr, ← altTrace_eq_permTrace, ← altTrace_eq_permTrace]

/-- Trace power identity equating `((A^{1/2} U D Uᴴ A^{1/2}) ^ p).trace` with
`((A (U D Uᴴ)) ^ p).trace` for `p ≠ 0`. -/
theorem trace_sqrt_mul_conj_pow {n : Type*} [Fintype n] [DecidableEq n] {A D : Matrix n n ℂ}
    (hA : A.PosSemidef) (U : Matrix.unitaryGroup n ℂ) {p : ℕ} (hp : p ≠ 0) :
    ((CFC.sqrt A * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * CFC.sqrt A) ^ p).trace =
      ((A * ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ)) ^ p).trace := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let M : Matrix n n ℂ := (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ
  have hassoc : S * (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ * S = S * (M * S) := by
    simp only [S, M, Matrix.mul_assoc]
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [hassoc, Matrix.trace_mul_pow_comm_of_ne_zero S (M * S) hp, Matrix.mul_assoc, hSS,
    Matrix.trace_mul_pow_comm_of_ne_zero M A hp]

end PermAndAltTrace

/-! ### 3. Haar Weingarten expectation and uniform geodesic/variance bounds -/

section HaarWeingartenBounds

/-- The normalized unitary Haar measure `Matrix.unitaryHaarMeasure (Fin n)` coincides with
`TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)`. -/
private theorem unitaryHaarMeasure_eq_haarProb (n : ℕ) :
    Matrix.unitaryHaarMeasure (Fin n) = TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) :=
  (Matrix.eq_unitaryHaarMeasure_of_isMulLeftInvariant
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))).symm

private lemma continuous_finset_prod_c {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℂ} (hf : ∀ r ∈ s, Continuous (f r)) :
    Continuous fun x : X ↦ ∏ r ∈ s, f r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma integrable_unitaryGroup_entry_prod (n m : ℕ) (i j i' j' : Fin m → Fin n) :
    Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        (∏ r : Fin m, U.1 (i r) (j r)) *
          (∏ r : Fin m, starRingEnd ℂ (U.1 (i' r) (j' r))))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) := by
  have hU : ∀ a b : Fin n, Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦ U.1 a b :=
    fun a b ↦ Continuous.matrix_elem continuous_subtype_val a b
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      (∏ r : Fin m, U.1 (i r) (j r)) *
        (∏ r : Fin m, starRingEnd ℂ (U.1 (i' r) (j' r))) :=
    (continuous_finset_prod_c Finset.univ fun r _ ↦ hU (i r) (j r)).mul
      (continuous_finset_prod_c Finset.univ fun r _ ↦
        Complex.continuous_conj.comp (hU (i' r) (j' r)))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma prod_ite_eq_one_iff_fun_eq {α ι : Type*} [Fintype α] [DecidableEq ι]
    (f g : α → ι) :
    (∏ r : α, if f r = g r then (1 : ℂ) else 0) =
      if f = g then (1 : ℂ) else 0 := by
  by_cases h : f = g
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma sum_prod_ite_left_eq_permTrace {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (γ σ : Equiv.Perm α) :
    (∑ a : α → ι, ∑ b : α → ι,
        (∏ r : α, A (a r) (b r)) *
          (∏ r : α, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) =
      permTrace A (γ * σ⁻¹) := by
  rw [permTrace_def]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  have hcond : ∀ b : α → ι,
      (∏ r : α, if b (σ r) = a (γ r) then (1 : ℂ) else 0) =
        if b = (fun x ↦ a ((γ * σ⁻¹) x)) then (1 : ℂ) else 0 := fun b ↦ by
    rw [prod_ite_eq_one_iff_fun_eq (fun r ↦ b (σ r)) (fun r ↦ a (γ r))]
    have heq : (fun r ↦ b (σ r)) = (fun r ↦ a (γ r)) ↔ b = (fun x ↦ a ((γ * σ⁻¹) x)) := by
      constructor
      · intro h
        ext x
        simpa [Equiv.Perm.mul_apply] using congrFun h (σ⁻¹ x)
      · intro h
        ext r
        have hx := congrFun h (σ r)
        simpa [Equiv.Perm.mul_apply] using hx
    by_cases hb : b = fun x ↦ a ((γ * σ⁻¹) x)
    · have hb' : (fun r ↦ b (σ r)) = fun r ↦ a (γ r) := heq.mpr hb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hb' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    · have hb' : (fun r ↦ b (σ r)) ≠ fun r ↦ a (γ r) := mt heq.mp hb
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb',
        ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  simp_rw [hcond, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_prod_ite_right_eq_permTrace {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) (τ : Equiv.Perm α) :
    (∑ c : α → ι, ∑ d : α → ι,
        (∏ r : α, D (c r) (d r)) *
          (∏ r : α, if c (τ r) = d r then (1 : ℂ) else 0)) =
      permTrace D τ := by
  rw [permTrace_def]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  have hcond : ∀ d : α → ι,
      (∏ r : α, if c (τ r) = d r then (1 : ℂ) else 0) =
        if d = (fun r ↦ c (τ r)) then (1 : ℂ) else 0 := fun d ↦ by
    rw [prod_ite_eq_one_iff_fun_eq (fun r ↦ c (τ r)) d]
    by_cases hd : d = fun r ↦ c (τ r)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd]
  simp_rw [hcond, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact unitary Weingarten expectation formula for the alternating trace of `A` and
`U D Uᴴ`. -/
theorem integral_altTrace_unitaryHaarMeasure (n m : ℕ) (A D : Matrix (Fin n) (Fin n) ℂ)
    (γ : Equiv.Perm (Fin m)) :
    ∫ U, altTrace A (U.1 * D * U.1ᴴ) γ ∂Matrix.unitaryHaarMeasure (Fin n) =
      ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m), ∑ π₃ : Equiv.Perm (Fin m),
        if π₁ * π₂ * π₃ = γ then
          permTrace A π₁ * _root_.Weingarten.weingartenFun (n : ℂ) π₂ * permTrace D π₃
        else 0 := by
  rw [unitaryHaarMeasure_eq_haarProb n]
  let μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  have hexpand : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      altTrace A (U.1 * D * U.1ᴴ) γ =
        ∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ((∏ r : Fin m, U.1 (b r) (c r)) *
              (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r)))) := fun U ↦ by
    rw [altTrace_def]
    refine Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun b ↦ ?_
    have hprod_split :
        (∏ r : Fin m, A (a r) (b r) * (U.1 * D * U.1ᴴ) (b r) (a (γ r))) =
          (∏ r : Fin m, A (a r) (b r)) *
            ∏ r : Fin m, ∑ p : Fin n × Fin n,
              U.1 (b r) p.1 * D p.1 p.2 * starRingEnd ℂ (U.1 (a (γ r)) p.2) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Fintype.prod_congr _ _ fun r ↦ ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun c ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun d ↦ ?_
      simp [Matrix.conjTranspose_apply, RCLike.star_def, mul_assoc]
    rw [hprod_split]
    have hps :
        (∏ r : Fin m, ∑ p : Fin n × Fin n,
            U.1 (b r) p.1 * D p.1 p.2 * starRingEnd ℂ (U.1 (a (γ r)) p.2)) =
          ∑ cd : Fin m → Fin n × Fin n, ∏ r : Fin m,
            U.1 (b r) (cd r).1 * D (cd r).1 (cd r).2 *
              starRingEnd ℂ (U.1 (a (γ r)) (cd r).2) :=
      Fintype.prod_sum fun _ (p : Fin n × Fin n) ↦
        U.1 (b _) p.1 * D p.1 p.2 * starRingEnd ℂ (U.1 (a (γ _)) p.2)
    rw [hps]
    let ecd : ((Fin m → Fin n) × (Fin m → Fin n)) ≃ (Fin m → Fin n × Fin n) :=
      { toFun := fun p r ↦ (p.1 r, p.2 r)
        invFun := fun f ↦ (fun r ↦ (f r).1, fun r ↦ (f r).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_equiv ecd _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c ↦ ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun d ↦ ?_
    change (∏ r : Fin m, A (a r) (b r)) *
        ∏ r : Fin m, U.1 (b r) (c r) * D (c r) (d r) * starRingEnd ℂ (U.1 (a (γ r)) (d r)) = _
    simp_rw [mul_assoc, Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  have hint_d : ∀ a b c d : Fin m → Fin n,
      Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
          ((∏ r : Fin m, U.1 (b r) (c r)) *
            (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r))))) μ := fun a b c d ↦
    (integrable_unitaryGroup_entry_prod n m b c (fun r ↦ a (γ r)) d).const_mul _
  have hint_c : ∀ a b c : Fin m → Fin n,
      Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ((∏ r : Fin m, U.1 (b r) (c r)) *
              (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r))))) μ := fun a b c ↦
    integrable_finsetSum Finset.univ fun d _ ↦ hint_d a b c d
  have hint_b : ∀ a b : Fin m → Fin n,
      Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ((∏ r : Fin m, U.1 (b r) (c r)) *
              (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r))))) μ := fun a b ↦
    integrable_finsetSum Finset.univ fun c _ ↦ hint_c a b c
  have hint_a : ∀ a : Fin m → Fin n,
      Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ((∏ r : Fin m, U.1 (b r) (c r)) *
              (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r))))) μ := fun a ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint_b a b
  have hint_sum :
      (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          ∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
            ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
              ((∏ r : Fin m, U.1 (b r) (c r)) *
                (∏ r : Fin m, starRingEnd ℂ (U.1 (a (γ r)) (d r)))) ∂μ) =
        ∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
              (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
    refine Fintype.sum_congr _ _ fun a ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hint_b a b]
    refine Fintype.sum_congr _ _ fun b ↦ ?_
    rw [integral_finsetSum Finset.univ fun c _ ↦ hint_c a b c]
    refine Fintype.sum_congr _ _ fun c ↦ ?_
    rw [integral_finsetSum Finset.univ fun d _ ↦ hint_d a b c d]
    refine Fintype.sum_congr _ _ fun d ↦ ?_
    rw [integral_const_mul,
      _root_.ProbabilityTheory.integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun]
  rw [hint_sum]
  have hrearrange :
      (∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
          ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
              (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)) =
        ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          permTrace A (γ * σ⁻¹) * _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) *
            permTrace D τ := by
    have hswap1 : ∀ a b c d : Fin m → Fin n,
        ((∏ r : Fin m, A (a r) (b r)) * (∏ r : Fin m, D (c r) (d r))) *
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
              (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) =
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ((∏ r : Fin m, A (a r) (b r)) *
                (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
              ((∏ r : Fin m, D (c r) (d r)) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
              _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := fun a b c d ↦ by
      rw [Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun σ ↦ ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun τ ↦ ?_
      ring
    simp_rw [hswap1]
    have hpull :
        (∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
              ((∏ r : Fin m, A (a r) (b r)) *
                  (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
                ((∏ r : Fin m, D (c r) (d r)) *
                  (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)) =
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            (∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n,
              (∏ r : Fin m, A (a r) (b r)) *
                (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
            (∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
              (∏ r : Fin m, D (c r) (d r)) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
            _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := by
      have swap1 : ∀ {X : Type} [Fintype X]
          (g : X → Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℂ),
          (∑ x : X, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), g x σ τ) =
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), ∑ x : X, g x σ τ := by
        intro X _ g
        rw [Finset.sum_comm]
        refine Fintype.sum_congr _ _ fun _ ↦ Finset.sum_comm
      have s4 : ∀ a b c : Fin m → Fin n,
          (∑ d : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ((∏ r : Fin m, A (a r) (b r)) *
                (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
              ((∏ r : Fin m, D (c r) (d r)) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
              _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)) =
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), ∑ d : Fin m → Fin n,
            ((∏ r : Fin m, A (a r) (b r)) *
                (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
              ((∏ r : Fin m, D (c r) (d r)) *
                (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
              _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := fun a b c ↦ swap1 _
      simp_rw [s4]
      have s3 : ∀ a b : Fin m → Fin n,
          (∑ c : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ∑ d : Fin m → Fin n,
              ((∏ r : Fin m, A (a r) (b r)) *
                  (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
                ((∏ r : Fin m, D (c r) (d r)) *
                  (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)) =
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
              ((∏ r : Fin m, A (a r) (b r)) *
                  (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
                ((∏ r : Fin m, D (c r) (d r)) *
                  (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := fun a b ↦ swap1 _
      simp_rw [s3]
      have s2 : ∀ a : Fin m → Fin n,
          (∑ b : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
              ((∏ r : Fin m, A (a r) (b r)) *
                  (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
                ((∏ r : Fin m, D (c r) (d r)) *
                  (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)) =
          ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ∑ b : Fin m → Fin n, ∑ c : Fin m → Fin n, ∑ d : Fin m → Fin n,
              ((∏ r : Fin m, A (a r) (b r)) *
                  (∏ r : Fin m, if b (σ r) = a (γ r) then (1 : ℂ) else 0)) *
                ((∏ r : Fin m, D (c r) (d r)) *
                  (∏ r : Fin m, if c (τ r) = d r then (1 : ℂ) else 0)) *
                _root_.Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) := fun a ↦ swap1 _
      simp_rw [s2]
      rw [swap1]
      refine Fintype.sum_congr _ _ fun σ ↦ Fintype.sum_congr _ _ fun τ ↦ ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      simp_rw [← Finset.sum_mul]
    rw [hpull]
    refine Fintype.sum_congr _ _ fun σ ↦ Fintype.sum_congr _ _ fun τ ↦ ?_
    rw [sum_prod_ite_left_eq_permTrace A γ σ, sum_prod_ite_right_eq_permTrace D τ]
    ring
  rw [hrearrange]
  let eσ : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun σ ↦ γ * σ⁻¹
      invFun := fun π₁ ↦ π₁⁻¹ * γ
      left_inv := fun σ ↦ by group
      right_inv := fun π₁ ↦ by group }
  rw [Fintype.sum_equiv eσ _
    (fun π₁ ↦ ∑ τ : Equiv.Perm (Fin m),
      permTrace A π₁ * _root_.Weingarten.weingartenFun (n : ℂ) ((π₁⁻¹ * γ) * τ⁻¹) *
        permTrace D τ)
    fun σ ↦ by
      refine Fintype.sum_congr _ _ fun τ ↦ ?_
      have he1 : γ * σ⁻¹ = eσ σ := rfl
      have he2 : σ = (eσ σ)⁻¹ * γ := (eσ.left_inv σ).symm
      have hmain : σ * τ⁻¹ = ((eσ σ)⁻¹ * γ) * τ⁻¹ := by rw [← he2]
      rw [he1, hmain]]
  refine Fintype.sum_congr _ _ fun π₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun π₃ ↦ ?_
  have huniq :
      (∑ π₂ : Equiv.Perm (Fin m),
          if π₁ * π₂ * π₃ = γ then
            permTrace A π₁ * _root_.Weingarten.weingartenFun (n : ℂ) π₂ * permTrace D π₃
          else 0) =
        permTrace A π₁ * _root_.Weingarten.weingartenFun (n : ℂ) (π₁⁻¹ * γ * π₃⁻¹) *
          permTrace D π₃ := by
    have heq : ∀ π₂ : Equiv.Perm (Fin m), π₁ * π₂ * π₃ = γ ↔ π₂ = π₁⁻¹ * γ * π₃⁻¹ := fun π₂ ↦ by
      constructor
      · intro h
        calc π₂ = π₁⁻¹ * (π₁ * π₂ * π₃) * π₃⁻¹ := by group
          _ = π₁⁻¹ * γ * π₃⁻¹ := by rw [h]
      · intro h
        rw [h]
        group
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [huniq]

/-- Geodesic triple sum weighting `permProdMoment μ π₁ * μ(⊥, π₂) * permProdMoment ν π₃` over
minimal transposition factorizations `π₁ * π₂ * π₃ = γ`. -/
def geodesicTripleSum {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α)
    [LocallyFiniteOrder (ReflectionOrder α)] (μ ν : Measure ℝ) : ℂ :=
  ∑ π₁ : Equiv.Perm α, ∑ π₂ : Equiv.Perm α, ∑ π₃ : Equiv.Perm α,
    if π₁ * π₂ * π₃ = γ ∧
        PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
          PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
      ((permProdMoment μ π₁ : ℝ) : ℂ) *
        IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
          (toReflectionOrder π₂) *
        ((permProdMoment ν π₃ : ℝ) : ℂ)
    else 0

/-- Definitional unfolding of `geodesicTripleSum`. -/
theorem geodesicTripleSum_def {α : Type*} [Fintype α] [DecidableEq α] (γ : Equiv.Perm α)
    [LocallyFiniteOrder (ReflectionOrder α)] (μ ν : Measure ℝ) :
    geodesicTripleSum γ μ ν =
      ∑ π₁ : Equiv.Perm α, ∑ π₂ : Equiv.Perm α, ∑ π₃ : Equiv.Perm α,
        if π₁ * π₂ * π₃ = γ ∧
            PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
              PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength γ then
          ((permProdMoment μ π₁ : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
              (toReflectionOrder π₂) *
            ((permProdMoment ν π₃ : ℝ) : ℂ)
        else 0 :=
  (rfl)

/-- On a nonempty finite type, `geodesicTripleSum γ 0 ν = 0`. -/
@[simp]
theorem geodesicTripleSum_zero_left {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (γ : Equiv.Perm α) [LocallyFiniteOrder (ReflectionOrder α)] (ν : Measure ℝ) :
    geodesicTripleSum γ 0 ν = 0 := by
  have h0 : ∀ π : Equiv.Perm α, permProdMoment (0 : Measure ℝ) π = 0 := fun π ↦ by
    rw [permProdMoment_def]
    have hne : π.fullCycleType ≠ 0 := fun h ↦ by
      have hsum := Equiv.Perm.sum_fullCycleType π
      rw [h, Multiset.sum_zero] at hsum
      exact absurd hsum.symm Fintype.card_pos.ne'
    obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨k, hk, by simp⟩)
  rw [geodesicTripleSum_def]
  exact Fintype.sum_eq_zero _ fun π₁ ↦ Fintype.sum_eq_zero _ fun π₂ ↦
    Fintype.sum_eq_zero _ fun π₃ ↦ by split_ifs <;> simp [h0]

/-- On a nonempty finite type, `geodesicTripleSum γ μ 0 = 0`. -/
@[simp]
theorem geodesicTripleSum_zero_right {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (γ : Equiv.Perm α) [LocallyFiniteOrder (ReflectionOrder α)] (μ : Measure ℝ) :
    geodesicTripleSum γ μ 0 = 0 := by
  have h0 : ∀ π : Equiv.Perm α, permProdMoment (0 : Measure ℝ) π = 0 := fun π ↦ by
    rw [permProdMoment_def]
    have hne : π.fullCycleType ≠ 0 := fun h ↦ by
      have hsum := Equiv.Perm.sum_fullCycleType π
      rw [h, Multiset.sum_zero] at hsum
      exact absurd hsum.symm Fintype.card_pos.ne'
    obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨k, hk, by simp⟩)
  rw [geodesicTripleSum_def]
  exact Fintype.sum_eq_zero _ fun π₁ ↦ Fintype.sum_eq_zero _ fun π₂ ↦
    Fintype.sum_eq_zero _ fun π₃ ↦ by split_ifs <;> simp [h0]

/-- At `γ = finRotate p`, `geodesicTripleSum (finRotate p) μ ν` equals the `p`-th moment of
`freeMultConv μ ν`. -/
theorem geodesicTripleSum_finRotate_eq_integral_pow_freeMultConv {μ ν : Measure ℝ}
    (hμ : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure μ)
    (hν : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure ν) (p : ℕ)
    [LocallyFiniteOrder (ReflectionOrder (Fin p))] :
    geodesicTripleSum (finRotate p) μ ν =
      ((∫ x : ℝ, x ^ p ∂(_root_.ProbabilityTheory.freeMultConv μ ν) : ℝ) : ℂ) := by
  rw [geodesicTripleSum_def, integral_pow_freeMultConv_eq_sum_geodesic hμ hν p]
  refine Fintype.sum_congr _ _ fun π₁ ↦ Fintype.sum_congr _ _ fun π₂ ↦
    Fintype.sum_congr _ _ fun π₃ ↦ ?_
  have hcond :
      (π₁ * π₂ * π₃ = finRotate p ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength (finRotate p)) ↔
        (π₁ * π₂ * π₃ = finRotate p ∧
          ReflectionLE π₁ (π₁ * π₂) ∧ ReflectionLE (π₁ * π₂) (finRotate p)) := by
    refine and_congr_right fun hmul ↦ ?_
    have hrem1 : π₁⁻¹ * (π₁ * π₂) = π₂ := by group
    have hrem2 : (π₁ * π₂)⁻¹ * finRotate p = π₃ := by
      rw [← hmul]
      group
    rw [PaperLib.Perm.reflectionLE_iff_cayleyLength, PaperLib.Perm.reflectionLE_iff_cayleyLength,
      hrem1, hrem2]
    have htri1 := PaperLib.Perm.cayleyLength_mul_le π₁ π₂
    have htri2 := PaperLib.Perm.cayleyLength_mul_le (π₁ * π₂) π₃
    rw [hmul] at htri2
    omega
  simp only [hcond]

private lemma sum_eq_sum_of_injective_of_vanish {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (hg : Function.Injective g) (f : β → ℂ)
    (hf : ∀ b : β, (∀ a : α, g a ≠ b) → f b = 0) :
    ∑ b : β, f b = ∑ a : α, f (g a) := by
  classical
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := g) fun a₁ _ a₂ _ h ↦ hg h]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
  apply hf b
  intro a ha
  exact hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)

private lemma sumCongr_perm_injective {α β : Type*} :
    Function.Injective (fun p : Equiv.Perm α × Equiv.Perm β ↦ Equiv.sumCongr p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  refine Prod.ext (Equiv.Perm.ext fun a ↦ ?_) (Equiv.Perm.ext fun b ↦ ?_)
  · exact Sum.inl.inj (congrFun (congrArg DFunLike.coe h) (.inl a))
  · exact Sum.inr.inj (congrFun (congrArg DFunLike.coe h) (.inr b))

/-- `geodesicTripleSum` is multiplicative under disjoint union `Equiv.sumCongr`. -/
theorem geodesicTripleSum_sumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (γ₁ : Equiv.Perm α) (γ₂ : Equiv.Perm β)
    [LocallyFiniteOrder (ReflectionOrder α)]
    [LocallyFiniteOrder (ReflectionOrder β)]
    [LocallyFiniteOrder (ReflectionOrder (α ⊕ β))]
    (μ ν : Measure ℝ) :
    geodesicTripleSum (Equiv.sumCongr γ₁ γ₂) μ ν =
      geodesicTripleSum γ₁ μ ν * geodesicTripleSum γ₂ μ ν := by
  classical
  rw [geodesicTripleSum_def, geodesicTripleSum_def, geodesicTripleSum_def]
  let S : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) :=
    fun p ↦ Equiv.sumCongr p.1 p.2
  have hS_inj : Function.Injective S := sumCongr_perm_injective
  let F : Equiv.Perm (α ⊕ β) → Equiv.Perm (α ⊕ β) → Equiv.Perm (α ⊕ β) → ℂ :=
    fun π₁ π₂ π₃ ↦
      if π₁ * π₂ * π₃ = Equiv.sumCongr γ₁ γ₂ ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ =
              PaperLib.Perm.cayleyLength (Equiv.sumCongr γ₁ γ₂) then
        ((permProdMoment μ π₁ : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (α ⊕ β))
            (toReflectionOrder π₂) *
          ((permProdMoment ν π₃ : ℝ) : ℂ)
      else 0
  have hvanish : ∀ π₁ π₂ π₃ : Equiv.Perm (α ⊕ β),
      (¬ ∃ p₁ : Equiv.Perm α × Equiv.Perm β, S p₁ = π₁) ∨
      (¬ ∃ p₂ : Equiv.Perm α × Equiv.Perm β, S p₂ = π₂) ∨
      (¬ ∃ p₃ : Equiv.Perm α × Equiv.Perm β, S p₃ = π₃) →
      F π₁ π₂ π₃ = 0 := fun π₁ π₂ π₃ hnot ↦ by
    dsimp only [F]
    rw [ite_eq_right_iff]
    rintro ⟨hmul, hlen⟩
    exfalso
    have hsc := PaperLib.Perm.sameCycle_of_cayleyLength_triple_eq hmul hlen
    rcases hnot with h1 | h2 | h3
    · obtain ⟨a, b, hab⟩ := PaperLib.Perm.exists_eq_sumCongr_of_sameCycle_sumCongr hsc.2.2.2.1
      exact h1 ⟨(a, b), hab.symm⟩
    · obtain ⟨a, b, hab⟩ := PaperLib.Perm.exists_eq_sumCongr_of_sameCycle_sumCongr hsc.2.2.2.2.1
      exact h2 ⟨(a, b), hab.symm⟩
    · obtain ⟨a, b, hab⟩ := PaperLib.Perm.exists_eq_sumCongr_of_sameCycle_sumCongr hsc.2.2.2.2.2
      exact h3 ⟨(a, b), hab.symm⟩
  change (∑ π₁, ∑ π₂, ∑ π₃, F π₁ π₂ π₃) = _
  rw [sum_eq_sum_of_injective_of_vanish S hS_inj _ fun π₁ h1 ↦
    Fintype.sum_eq_zero _ fun π₂ ↦ Fintype.sum_eq_zero _ fun π₃ ↦
      hvanish π₁ π₂ π₃ (Or.inl fun ⟨p, hp⟩ ↦ h1 p hp)]
  have h2 : ∀ p₁ : Equiv.Perm α × Equiv.Perm β,
      (∑ π₂, ∑ π₃, F (S p₁) π₂ π₃) = ∑ p₂, ∑ p₃, F (S p₁) (S p₂) (S p₃) := fun p₁ ↦ by
    rw [sum_eq_sum_of_injective_of_vanish S hS_inj _ fun π₂ h2' ↦
      Fintype.sum_eq_zero _ fun π₃ ↦
        hvanish (S p₁) π₂ π₃ (Or.inr (Or.inl fun ⟨p, hp⟩ ↦ h2' p hp))]
    refine Fintype.sum_congr _ _ fun p₂ ↦ ?_
    exact sum_eq_sum_of_injective_of_vanish S hS_inj _ fun π₃ h3' ↦
      hvanish (S p₁) (S p₂) π₃ (Or.inr (Or.inr fun ⟨p, hp⟩ ↦ h3' p hp))
  simp_rw [h2]
  have hfactor : ∀ p₁ p₂ p₃ : Equiv.Perm α × Equiv.Perm β,
      F (S p₁) (S p₂) (S p₃) =
        (if p₁.1 * p₂.1 * p₃.1 = γ₁ ∧
            PaperLib.Perm.cayleyLength p₁.1 + PaperLib.Perm.cayleyLength p₂.1 +
              PaperLib.Perm.cayleyLength p₃.1 = PaperLib.Perm.cayleyLength γ₁ then
          ((permProdMoment μ p₁.1 : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder α)
              (toReflectionOrder p₂.1) *
            ((permProdMoment ν p₃.1 : ℝ) : ℂ)
        else 0) *
        (if p₁.2 * p₂.2 * p₃.2 = γ₂ ∧
            PaperLib.Perm.cayleyLength p₁.2 + PaperLib.Perm.cayleyLength p₂.2 +
              PaperLib.Perm.cayleyLength p₃.2 = PaperLib.Perm.cayleyLength γ₂ then
          ((permProdMoment μ p₁.2 : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder β)
              (toReflectionOrder p₂.2) *
            ((permProdMoment ν p₃.2 : ℝ) : ℂ)
        else 0) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ ↦ by
    dsimp only [F, S]
    have hmul_eq :
        Equiv.sumCongr a₁ b₁ * Equiv.sumCongr a₂ b₂ * Equiv.sumCongr a₃ b₃ =
          Equiv.sumCongr (a₁ * a₂ * a₃) (b₁ * b₂ * b₃) := by
      ext (x | y) <;> rfl
    have hmul_iff :
        Equiv.sumCongr a₁ b₁ * Equiv.sumCongr a₂ b₂ * Equiv.sumCongr a₃ b₃ =
            Equiv.sumCongr γ₁ γ₂ ↔
          a₁ * a₂ * a₃ = γ₁ ∧ b₁ * b₂ * b₃ = γ₂ := by
      rw [hmul_eq]
      exact ⟨fun h ↦ Prod.ext_iff.mp (@sumCongr_perm_injective α β (a₁ * a₂ * a₃, b₁ * b₂ * b₃)
          (γ₁, γ₂) h),
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    have hlen_iff :
        (Equiv.sumCongr a₁ b₁ * Equiv.sumCongr a₂ b₂ * Equiv.sumCongr a₃ b₃ =
              Equiv.sumCongr γ₁ γ₂ ∧
            PaperLib.Perm.cayleyLength (Equiv.sumCongr a₁ b₁) +
                PaperLib.Perm.cayleyLength (Equiv.sumCongr a₂ b₂) +
                PaperLib.Perm.cayleyLength (Equiv.sumCongr a₃ b₃) =
              PaperLib.Perm.cayleyLength (Equiv.sumCongr γ₁ γ₂)) ↔
          (a₁ * a₂ * a₃ = γ₁ ∧
              PaperLib.Perm.cayleyLength a₁ + PaperLib.Perm.cayleyLength a₂ +
                PaperLib.Perm.cayleyLength a₃ = PaperLib.Perm.cayleyLength γ₁) ∧
            (b₁ * b₂ * b₃ = γ₂ ∧
              PaperLib.Perm.cayleyLength b₁ + PaperLib.Perm.cayleyLength b₂ +
                PaperLib.Perm.cayleyLength b₃ = PaperLib.Perm.cayleyLength γ₂) := by
      rw [hmul_iff, PaperLib.Perm.cayleyLength_sumCongr, PaperLib.Perm.cayleyLength_sumCongr,
        PaperLib.Perm.cayleyLength_sumCongr, PaperLib.Perm.cayleyLength_sumCongr]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hl⟩
        have ht1 : PaperLib.Perm.cayleyLength γ₁ ≤
            PaperLib.Perm.cayleyLength a₁ + PaperLib.Perm.cayleyLength a₂ +
              PaperLib.Perm.cayleyLength a₃ := by
          rw [← hm1]
          calc PaperLib.Perm.cayleyLength (a₁ * a₂ * a₃)
              ≤ PaperLib.Perm.cayleyLength (a₁ * a₂) + PaperLib.Perm.cayleyLength a₃ :=
                PaperLib.Perm.cayleyLength_mul_le (a₁ * a₂) a₃
            _ ≤ PaperLib.Perm.cayleyLength a₁ + PaperLib.Perm.cayleyLength a₂ +
                  PaperLib.Perm.cayleyLength a₃ := by
                gcongr; exact PaperLib.Perm.cayleyLength_mul_le a₁ a₂
        have ht2 : PaperLib.Perm.cayleyLength γ₂ ≤
            PaperLib.Perm.cayleyLength b₁ + PaperLib.Perm.cayleyLength b₂ +
              PaperLib.Perm.cayleyLength b₃ := by
          rw [← hm2]
          calc PaperLib.Perm.cayleyLength (b₁ * b₂ * b₃)
              ≤ PaperLib.Perm.cayleyLength (b₁ * b₂) + PaperLib.Perm.cayleyLength b₃ :=
                PaperLib.Perm.cayleyLength_mul_le (b₁ * b₂) b₃
            _ ≤ PaperLib.Perm.cayleyLength b₁ + PaperLib.Perm.cayleyLength b₂ +
                  PaperLib.Perm.cayleyLength b₃ := by
                gcongr; exact PaperLib.Perm.cayleyLength_mul_le b₁ b₂
        exact ⟨⟨hm1, by omega⟩, ⟨hm2, by omega⟩⟩
      · rintro ⟨⟨hm1, hl1⟩, ⟨hm2, hl2⟩⟩
        exact ⟨⟨hm1, hm2⟩, by omega⟩
    by_cases h1 : a₁ * a₂ * a₃ = γ₁ ∧
        PaperLib.Perm.cayleyLength a₁ + PaperLib.Perm.cayleyLength a₂ +
          PaperLib.Perm.cayleyLength a₃ = PaperLib.Perm.cayleyLength γ₁
    · by_cases h2 : b₁ * b₂ * b₃ = γ₂ ∧
          PaperLib.Perm.cayleyLength b₁ + PaperLib.Perm.cayleyLength b₂ +
            PaperLib.Perm.cayleyLength b₃ = PaperLib.Perm.cayleyLength γ₂
      · have hbig := hlen_iff.mpr ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hbig h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          permProdMoment_sumCongr, permProdMoment_sumCongr,
          PaperLib.Perm.reflectionOrder_mu_bot_sumCongr, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      · have hbig : ¬ (Equiv.sumCongr a₁ b₁ * Equiv.sumCongr a₂ b₂ * Equiv.sumCongr a₃ b₃ =
            Equiv.sumCongr γ₁ γ₂ ∧
              PaperLib.Perm.cayleyLength (Equiv.sumCongr a₁ b₁) +
                PaperLib.Perm.cayleyLength (Equiv.sumCongr a₂ b₂) +
                PaperLib.Perm.cayleyLength (Equiv.sumCongr a₃ b₃) =
              PaperLib.Perm.cayleyLength (Equiv.sumCongr γ₁ γ₂)) := fun hb ↦
          h2 (hlen_iff.mp hb).2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbig,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
    · have hbig : ¬ (Equiv.sumCongr a₁ b₁ * Equiv.sumCongr a₂ b₂ * Equiv.sumCongr a₃ b₃ =
          Equiv.sumCongr γ₁ γ₂ ∧
            PaperLib.Perm.cayleyLength (Equiv.sumCongr a₁ b₁) +
              PaperLib.Perm.cayleyLength (Equiv.sumCongr a₂ b₂) +
              PaperLib.Perm.cayleyLength (Equiv.sumCongr a₃ b₃) =
            PaperLib.Perm.cayleyLength (Equiv.sumCongr γ₁ γ₂)) := fun hb ↦
        h1 (hlen_iff.mp hb).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbig,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
  simp_rw [hfactor]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun a₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun b₁ ↦ ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun a₂ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun b₂ ↦ ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun a₃ ↦ ?_
  rw [Finset.mul_sum]

end HaarWeingartenBounds

end PaperLib.ProbabilityTheory
