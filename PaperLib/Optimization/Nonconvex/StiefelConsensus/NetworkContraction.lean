module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Elliptope.BlockIrreducible
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import PaperLib.LinearAlgebra.Matrix.MarcusRee
import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic

/-!
# Doubly Stochastic Mixing Matrices, Spectral Contraction, and Discrete Recurrences

Spectral contraction theory for symmetric doubly stochastic mixing matrices with positive
self-weights on connected graphs, multi-step consensus threshold bounds, Kronecker block action
on matrix tuples, discrete contractive scalar recurrences, and concrete finite-network witnesses.

## Main declarations

`Matrix.mixingSigma2`, `Matrix.IsConnectedMixingMatrix`,
`Matrix.minConsensusSteps`, `Matrix.two_le_card_of_isConnectedMixingMatrix`,
`Matrix.pow_mem_doublyStochastic`, `Matrix.sum_mul_sub_sq_eq`, `Matrix.sum_mul_add_sq_eq`,
`Matrix.eigenvalues_mem_Ioc_of_isConnectedMixingMatrix`, `Matrix.mixingSigma2_lt_one`,
`Matrix.spectralNorm_pow_sub_completeConsensus_le`, `Matrix.consensusLipConst`,
`Matrix.sum_norm_sum_sub_completeConsensus_smul_sq_le`,
`Matrix.sum_norm_sum_sub_completeConsensus_smul_sq_le_sub_mean`,
`Matrix.norm_sum_sub_completeConsensus_smul_le_half`, `Matrix.consensusSpectralGap`,
`Matrix.consensusLipConst_eq_one_sub_min_eigenvalue`,
`Matrix.consensusSpectralGap_eq_one_sub_second_eigenvalue`,
`Matrix.consensusSpectralGap_eq_secondSmallestEigenvalue`, `Matrix.sum_sq_le_of_contractive_rec`,
`Matrix.sum_sq_succ_le_of_contractive_rec`, `Matrix.sum_sq_le_two_div_of_contractive_rec`,
`Matrix.unroll_contractive_rec`, `Matrix.exists_sq_le_mul_sq_of_ratio_tendsto_one`,
`Matrix.exists_sq_le_mul_sq_of_rpow_stepsize`, `Matrix.cycleThreeUniformMatrix`,
`Matrix.ringThreeNonUniformMatrix`, `Matrix.blockDiagFourMatrix`.
-/

@[expose] public section

open scoped InnerProductSpace
open Filter

namespace Matrix

/-! ### 1. Doubly Stochastic Mixing Matrices, Support Graph, and Step Threshold -/

section NetworkDefs

theorem offDiagSupportGraph_adj_of_isSymm_of_nonneg {ι : Type*} {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (hnn : ∀ i j, 0 ≤ W i j) (i j : ι) :
    (offDiagSupportGraph W).Adj i j ↔ i ≠ j ∧ 0 < W i j := by
  rw [hW.offDiagSupportGraph_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ lt_of_le_of_ne (hnn i j) h.symm, ne_of_gt⟩

/-- Second-largest singular value `σ₂(W) = spectralNorm (W - completeConsensus ι)`. -/
noncomputable def mixingSigma2 {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  spectralNorm (W - completeConsensus ι)

theorem mixingSigma2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    mixingSigma2 W = spectralNorm (W - completeConsensus ι) := rfl

theorem mixingSigma2_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    0 ≤ mixingSigma2 W := spectralNorm_nonneg _

/-- Connected symmetric doubly stochastic mixing matrix with diagonal entries in `(0, 1)`. -/
def IsConnectedMixingMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : Prop :=
  W.IsSymm ∧ W ∈ doublyStochastic ℝ ι ∧ (∀ i, 0 < W i i ∧ W i i < 1) ∧
    (offDiagSupportGraph W).Connected

theorem isConnectedMixingMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    IsConnectedMixingMatrix W ↔ W.IsSymm ∧ W ∈ doublyStochastic ℝ ι ∧
      (∀ i, 0 < W i i ∧ W i i < 1) ∧ (offDiagSupportGraph W).Connected := Iff.rfl

@[simp, grind =]
theorem isConnectedMixingMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    IsConnectedMixingMatrix W ↔ W.IsSymm ∧ W ∈ doublyStochastic ℝ ι ∧
      (∀ i, 0 < W i i ∧ W i i < 1) ∧ (offDiagSupportGraph W).Connected := Iff.rfl

namespace IsConnectedMixingMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
theorem isSymm (hW : IsConnectedMixingMatrix W) : W.IsSymm := hW.1

theorem isHermitian (hW : IsConnectedMixingMatrix W) : W.IsHermitian :=
  isHermitian_iff_isSymm.mpr hW.1

theorem mem_doublyStochastic (hW : IsConnectedMixingMatrix W) : W ∈ doublyStochastic ℝ ι := hW.2.1

theorem nonneg (hW : IsConnectedMixingMatrix W) (i j : ι) : 0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic hW.2.1

theorem diag_pos (hW : IsConnectedMixingMatrix W) (i : ι) : 0 < W i i := (hW.2.2.1 i).1

theorem diag_lt_one (hW : IsConnectedMixingMatrix W) (i : ι) : W i i < 1 := (hW.2.2.1 i).2

theorem connected (hW : IsConnectedMixingMatrix W) : (offDiagSupportGraph W).Connected := hW.2.2.2

theorem nonempty (hW : IsConnectedMixingMatrix W) : Nonempty ι := hW.2.2.2.nonempty
end IsConnectedMixingMatrix

/-- Minimum consensus rounds `max 1 ⌈log ((2 √n)⁻¹) / log σ₂⌉₊`. -/
noncomputable def minConsensusSteps (n : ℕ) (σ₂ : ℝ) : ℕ :=
  max 1 ⌈Real.log ((2 * Real.sqrt n)⁻¹) / Real.log σ₂⌉₊

theorem minConsensusSteps_def (n : ℕ) (σ₂ : ℝ) :
    minConsensusSteps n σ₂ = max 1 ⌈Real.log ((2 * Real.sqrt n)⁻¹) / Real.log σ₂⌉₊ := rfl

theorem one_le_minConsensusSteps (n : ℕ) (σ₂ : ℝ) : 1 ≤ minConsensusSteps n σ₂ := le_max_left _ _

private lemma inv_two_sqrt_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < (2 * Real.sqrt n)⁻¹ ∧ (2 * Real.sqrt n)⁻¹ < 1 := by
  have hsq : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Equality `minConsensusSteps n σ₂ = ⌈log ((2 √n)⁻¹) / log σ₂⌉₊` for `0 < σ₂ < 1`, `1 ≤ n`. -/
theorem minConsensusSteps_eq_ceil {n : ℕ} {σ₂ : ℝ} (hσ₀ : 0 < σ₂) (hσ₁ : σ₂ < 1) (hn : 1 ≤ n) :
    minConsensusSteps n σ₂ = ⌈Real.log ((2 * Real.sqrt n)⁻¹) / Real.log σ₂⌉₊ := by
  obtain ⟨hpos, hlt⟩ := inv_two_sqrt_bounds hn
  exact max_eq_right (Nat.ceil_pos.mpr (div_pos_of_neg_of_neg
    (Real.log_neg hpos hlt) (Real.log_neg hσ₀ hσ₁)))

/-- Equivalence `minConsensusSteps n σ₂ ≤ t ↔ σ₂ ^ t ≤ (2 √n)⁻¹` (`0 < σ₂ < 1`, `1 ≤ n`). -/
theorem minConsensusSteps_le_iff {n t : ℕ} {σ₂ : ℝ} (hσ₀ : 0 < σ₂) (hσ₁ : σ₂ < 1)
    (hn : 1 ≤ n) : minConsensusSteps n σ₂ ≤ t ↔ σ₂ ^ t ≤ (2 * Real.sqrt n)⁻¹ := by
  obtain ⟨hpos, _⟩ := inv_two_sqrt_bounds hn
  rw [minConsensusSteps_eq_ceil hσ₀ hσ₁ hn, Nat.ceil_le,
    div_le_iff_of_neg (Real.log_neg hσ₀ hσ₁), ← Real.log_pow,
    Real.log_le_log_iff (pow_pos hσ₀ t) hpos]

/-- Contraction guarantee for all `0 ≤ σ₂ < 1` and `1 ≤ n` (including `σ₂ = 0`). -/
theorem one_le_and_pow_le_of_minConsensusSteps_le {n t : ℕ} {σ₂ : ℝ} (hσ₀ : 0 ≤ σ₂)
    (hσ₁ : σ₂ < 1) (hn : 1 ≤ n) (ht : minConsensusSteps n σ₂ ≤ t) :
    1 ≤ t ∧ σ₂ ^ t ≤ (2 * Real.sqrt n)⁻¹ := by
  refine ⟨(one_le_minConsensusSteps n σ₂).trans ht, ?_⟩
  rcases eq_or_lt_of_le hσ₀ with rfl | hσpos
  · rw [zero_pow (by have : 1 ≤ t := (one_le_minConsensusSteps n 0).trans ht; omega)]
    exact (inv_two_sqrt_bounds hn).1.le
  · exact (minConsensusSteps_le_iff hσpos hσ₁ hn).mp ht

end NetworkDefs

/-! ### 2. Spectral Theory and Multi-Step Contraction -/

private lemma eq_of_reachable_offDiagSupportGraph {ι : Type*} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j, 0 ≤ W i j) {x : ι → ℝ} (hx : ∀ i j, 0 < W i j → x i = x j) {u v : ι}
    (hr : (offDiagSupportGraph W).Reachable u v) : x u = x v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    exact (hx a b ((offDiagSupportGraph_adj_of_isSymm_of_nonneg hW hnn a b).mp hab).2).trans ih

section SpectralTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any connected mixing matrix has at least `2` vertices. -/
theorem two_le_card_of_isConnectedMixingMatrix {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) : 2 ≤ Fintype.card ι := by
  obtain ⟨i₀⟩ := hW.nonempty; by_contra hlt
  have hcard : Fintype.card ι = 1 := le_antisymm (by omega) (@Fintype.card_pos ι _ hW.nonempty)
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hsum := sum_row_of_mem_doublyStochastic hW.mem_doublyStochastic i₀
  rw [Fintype.sum_subsingleton _ i₀] at hsum; exact (hW.diag_lt_one i₀).ne hsum

/-- Natural powers of a symmetric real matrix remain symmetric. -/
theorem isSymm_pow {W : Matrix ι ι ℝ} (hW : W.IsSymm) (t : ℕ) : (W ^ t).IsSymm := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Matrix.IsSymm, pow_succ, transpose_mul, hW.eq, ih.eq]
    exact (Commute.pow_self W t).symm.eq

theorem isHermitian_pow {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (t : ℕ) : (W ^ t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_pow (isHermitian_iff_isSymm.mp hW) t)

theorem isHermitian_one_sub_pow {W : Matrix ι ι ℝ} (hW : W.IsSymm) (t : ℕ) :
    (1 - W ^ t).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_one.sub (isSymm_pow hW t))

/-- Natural powers of a doubly stochastic matrix remain doubly stochastic. -/
theorem pow_mem_doublyStochastic {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) :
    W ^ t ∈ doublyStochastic ℝ ι := Submonoid.pow_mem (doublyStochastic ℝ ι) hW t

/-- For doubly stochastic `W` and `1 ≤ t`, `(W - J) ^ t = W ^ t - J`. -/
theorem sub_completeConsensus_pow {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) {t : ℕ}
    (ht : 1 ≤ t) : (W - completeConsensus ι) ^ t = W ^ t - completeConsensus ι := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · ext i; exact isEmptyElim i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih (by omega), sub_mul, mul_sub, mul_sub, ← pow_succ,
      mul_completeConsensus_of_mem_doublyStochastic (pow_mem_doublyStochastic hW _),
      completeConsensus_mul_of_mem_doublyStochastic hW, completeConsensus_mul_self]; abel

private lemma toEuclideanLin_eigenvectorBasis_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis k) = hA.eigenvalues k • hA.eigenvectorBasis k := by
  ext i; rw [toLpLin_apply]; simpa using congrFun (hA.mulVec_eigenvectorBasis k) i

private lemma eigenvalues_equiv_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) =
      hA.eigenvalues₀ k := by
  change hA.eigenvalues₀ ((Fintype.equivOfCardEq _).symm (Fintype.equivOfCardEq _ k)) = _; simp

private lemma inner_toEuclideanLin_eigenvector_comm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : ι) (x : EuclideanSpace ℝ ι) :
    ⟪hA.eigenvectorBasis k, A.toEuclideanLin x⟫_ℝ =
      hA.eigenvalues k * ⟪hA.eigenvectorBasis k, x⟫_ℝ := by
  have htr : ⟪A.toEuclideanLin (hA.eigenvectorBasis k), x⟫_ℝ =
      ⟪hA.eigenvectorBasis k, Aᵀ.toEuclideanLin x⟫_ℝ := by
    have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hA.isSymm] at htr
  rw [← htr, toEuclideanLin_eigenvectorBasis_apply hA k, inner_smul_left, conj_trivial]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k *
      ⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k), x⟫_ℝ ^ 2 := by
  have hsum : ⟪x, A.toEuclideanLin x⟫_ℝ =
      ∑ k : ι, hA.eigenvalues k * ⟪hA.eigenvectorBasis k, x⟫_ℝ ^ 2 := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_inner_mul_inner x (A.toEuclideanLin x)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_toEuclideanLin_eigenvector_comm hA k x, real_inner_comm x]; ring
  rw [hsum, ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).sum_comp
    fun k ↦ hA.eigenvalues k * ⟪hA.eigenvectorBasis k, x⟫_ℝ ^ 2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eigenvalues_equiv_apply]

private lemma sum_sq_inner_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ∑ k : Fin (Fintype.card ι),
        ⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k), x⟫_ℝ ^ 2 =
      ‖x‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_sq_inner_right x,
    ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).sum_comp
      fun k ↦ ⟪hA.eigenvectorBasis k, x⟫_ℝ ^ 2]

private lemma toEuclideanLin_norm_sq_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ k, hA.eigenvalues k ^ 2 * ⟪hA.eigenvectorBasis k, x⟫_ℝ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_sq_inner_right (A.toEuclideanLin x)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_toEuclideanLin_eigenvector_comm hA k x, mul_pow]

private lemma sum_mul_sq_sign {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    ∑ i, ∑ j, W i j * (x i + s * x j) ^ 2 =
      (1 + s ^ 2) * ‖x‖ ^ 2 + 2 * s * ⟪x, W.toEuclideanLin x⟫_ℝ := by
  have hinner : ⟪x, W.toEuclideanLin x⟫_ℝ = ∑ i, ∑ j, W i j * (x i * x j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow (i : ι) : ∑ j, W i j * x i ^ 2 = x i ^ 2 := by
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]
  have hcol : ∑ i, ∑ j, W i j * (s ^ 2 * x j ^ 2) = s ^ 2 * ‖x‖ ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW, one_mul,
      ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hnorm : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  calc ∑ i, ∑ j, W i j * (x i + s * x j) ^ 2
      = ∑ i, ∑ j, (W i j * x i ^ 2 + 2 * s * (W i j * (x i * x j)) +
          W i j * (s ^ 2 * x j ^ 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i, ∑ j, W i j * x i ^ 2) + 2 * s * (∑ i, ∑ j, W i j * (x i * x j)) +
          (∑ i, ∑ j, W i j * (s ^ 2 * x j ^ 2)) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 + s ^ 2) * ‖x‖ ^ 2 + 2 * s * ⟪x, W.toEuclideanLin x⟫_ℝ := by
          simp_rw [hrow, hnorm, hcol, ← hinner]; ring

/-- Quadratic difference identity `∑ i, ∑ j, W i j * (x i - x j) ^ 2 = 2 * (‖x‖ ^ 2 - ⟪x, W x⟫)`. -/
theorem sum_mul_sub_sq_eq {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, W i j * (x i - x j) ^ 2 = 2 * (‖x‖ ^ 2 - ⟪x, W.toEuclideanLin x⟫_ℝ) := by
  simpa [sub_eq_add_neg] using (sum_mul_sq_sign hW x (-1)).trans (by ring)

/-- Quadratic sum identity `∑ i, ∑ j, W i j * (x i + x j) ^ 2 = 2 * (‖x‖ ^ 2 + ⟪x, W x⟫)`. -/
theorem sum_mul_add_sq_eq {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, W i j * (x i + x j) ^ 2 = 2 * (‖x‖ ^ 2 + ⟪x, W.toEuclideanLin x⟫_ℝ) := by
  simpa using (sum_mul_sq_sign hW x 1).trans (by ring)

/-- Upper Rayleigh bound `⟪x, W x⟫ ≤ ‖x‖ ^ 2` for doubly stochastic `W`. -/
theorem inner_toEuclideanLin_le_norm_sq {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) : ⟪x, W.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)
  linarith [sum_mul_sub_sq_eq hW x]

/-- Lower Rayleigh bound `-‖x‖ ^ 2 ≤ ⟪x, W x⟫` for doubly stochastic `W`. -/
theorem neg_norm_sq_le_inner_toEuclideanLin {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (x : EuclideanSpace ℝ ι) : -‖x‖ ^ 2 ≤ ⟪x, W.toEuclideanLin x⟫_ℝ := by
  have hnn : 0 ≤ ∑ i, ∑ j, W i j * (x i + x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)
  linarith [sum_mul_add_sq_eq hW x]

private lemma eq_zero_of_sum_mul_sq_eq_zero {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → ι → ℝ} (h0 : ∑ i, ∑ j, W i j * f i j ^ 2 = 0) {i j : ι} (hij : 0 < W i j) :
    f i j = 0 := by
  have hrow : ∑ b, W i b * f i b ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)).mp
      h0 i (Finset.mem_univ i)
  have hterm : W i j * f i j ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)).mp hrow j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hij.ne')

/-- Strict lower Rayleigh bound `-‖x‖ ^ 2 < ⟪x, W x⟫` for nonzero `x` and positive diagonal `W`. -/
theorem neg_norm_sq_lt_inner_toEuclideanLin {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (hdiag : ∀ i, 0 < W i i) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    -‖x‖ ^ 2 < ⟪x, W.toEuclideanLin x⟫_ℝ := by
  refine lt_of_le_of_ne (neg_norm_sq_le_inner_toEuclideanLin hW x) fun heq ↦ hx ?_
  have hsum0 : ∑ i, ∑ j, W i j * (x i + x j) ^ 2 = 0 := by linarith [sum_mul_add_sq_eq hW x]
  ext i; have h2x := eq_zero_of_sum_mul_sq_eq_zero hW hsum0 (hdiag i); change x i = 0; linarith

/-- Strict consensus gap on mean-zero vectors `{x | ∑ i, x i = 0}` for connected mixing `W`. -/
theorem inner_toEuclideanLin_lt_norm_sq_of_sum_eq_zero {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0)
    (hsum : ∑ i, x i = 0) : ⟪x, W.toEuclideanLin x⟫_ℝ < ‖x‖ ^ 2 := by
  refine lt_of_le_of_ne (inner_toEuclideanLin_le_norm_sq hW.mem_doublyStochastic x) fun heq ↦ ?_
  have hsum0 : ∑ i, ∑ j, W i j * (x i - x j) ^ 2 = 0 := by
    linarith [sum_mul_sub_sq_eq hW.mem_doublyStochastic x]
  have hedge : ∀ i j, 0 < W i j → x i = x j := fun i j hij ↦
    sub_eq_zero.mp (eq_zero_of_sum_mul_sq_eq_zero hW.mem_doublyStochastic hsum0 hij)
  obtain ⟨i₀⟩ := hW.nonempty
  have hconst : ∀ i, x i = x i₀ :=
    fun i ↦ eq_of_reachable_offDiagSupportGraph hW.isSymm hW.nonneg hedge (hW.connected i i₀)
  have hcard0 : (Fintype.card ι : ℝ) * x i₀ = 0 := by
    calc (Fintype.card ι : ℝ) * x i₀ = ∑ _ : ι, x i₀ := by simp
      _ = ∑ i, x i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
      _ = 0 := hsum
  have hxi0 : x i₀ = 0 := (mul_eq_zero.mp hcard0).resolve_left
    (Nat.cast_ne_zero.mpr (@Fintype.card_pos ι _ hW.nonempty).ne')
  exact hx (by ext i; exact (hconst i).trans hxi0)

/-- All eigenvalues of a connected mixing matrix `W` lie in `(-1, 1]`. -/
theorem eigenvalues_mem_Ioc_of_isConnectedMixingMatrix {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) (k : ι) :
    hW.isHermitian.eigenvalues k ∈ Set.Ioc (-1 : ℝ) 1 := by
  let v := hW.isHermitian.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hW.isHermitian.eigenvectorBasis.orthonormal.1 k
  have hv_ne : v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hv_norm; exact hv_norm)
  have hinner : ⟪v, W.toEuclideanLin v⟫_ℝ = hW.isHermitian.eigenvalues k := by
    rw [toEuclideanLin_eigenvectorBasis_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one]
  exact ⟨by have := neg_norm_sq_lt_inner_toEuclideanLin hW.mem_doublyStochastic hW.diag_pos hv_ne
            rwa [hinner, hv_norm, one_pow] at this,
    by have := inner_toEuclideanLin_le_norm_sq hW.mem_doublyStochastic v
       rwa [hinner, hv_norm, one_pow] at this⟩

/-- Spectral norm characterization for Hermitian matrices: `spectralNorm A ≤ c ↔ ∀ k, |λ_k| ≤ c`. -/
theorem spectralNorm_le_iff_abs_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) : spectralNorm A ≤ c ↔ ∀ k, |hA.eigenvalues k| ≤ c := by
  constructor
  · intro hspec k
    have hv_norm : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hle := norm_toEuclideanLin_le_spectralNorm A (hA.eigenvectorBasis k)
    rw [toEuclideanLin_eigenvectorBasis_apply, norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at hle
    exact hle.trans (by simpa [hv_norm] using hspec)
  · intro habs
    refine (spectralNorm_le_iff hc).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
    rw [mul_pow, toEuclideanLin_norm_sq_eq_sum_eigenvalues hA x,
      ← hA.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      ((sq_abs (hA.eigenvalues k)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (habs k) 2))
      (sq_nonneg _)

/-- For a connected mixing matrix `W`, `mixingSigma2 W < 1`. -/
theorem mixingSigma2_lt_one {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) :
    mixingSigma2 W < 1 := by
  let A := W - completeConsensus ι
  have hAJ : A.IsHermitian :=
    isHermitian_iff_isSymm.mpr (hW.isSymm.sub (isSymm_completeConsensus ι))
  have _ : Nonempty ι := hW.nonempty
  have hmulJ : completeConsensus ι * A = 0 := by
    simp [A, mul_sub, completeConsensus_mul_of_mem_doublyStochastic hW.mem_doublyStochastic,
      completeConsensus_mul_self]
  have heig_lt : ∀ k : ι, |hAJ.eigenvalues k| < 1 := fun k ↦ by
    rcases eq_or_ne (hAJ.eigenvalues k) 0 with h0 | hne
    · simp [h0]
    · let v := hAJ.eigenvectorBasis k
      have hv_norm : ‖v‖ = 1 := hAJ.eigenvectorBasis.orthonormal.1 k
      have hv_ne : v ≠ 0 := fun h0' ↦ zero_ne_one (by rw [h0', norm_zero] at hv_norm; exact hv_norm)
      have hAv : A.toEuclideanLin v = hAJ.eigenvalues k • v :=
        toEuclideanLin_eigenvectorBasis_apply hAJ k
      have hJv0 : (completeConsensus ι).toEuclideanLin v = 0 := by
        have hcomp : (completeConsensus ι).toEuclideanLin (A.toEuclideanLin v) = 0 := by
          have hlin : (completeConsensus ι * A).toEuclideanLin v =
              (completeConsensus ι).toEuclideanLin (A.toEuclideanLin v) := by
            ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp _ _) i).symm
          rw [← hlin, hmulJ, map_zero, LinearMap.zero_apply]
        rw [hAv, map_smul] at hcomp; exact (smul_eq_zero.mp hcomp).resolve_left hne
      have hsum0 : ∑ i, v i = 0 := by
        obtain ⟨i₀⟩ := hW.nonempty
        have hi0 : ((completeConsensus ι).toEuclideanLin v) i₀ = 0 := by rw [hJv0]; rfl
        simp only [toLpLin_apply, Matrix.mulVec, dotProduct, completeConsensus_apply,
          ← Finset.mul_sum] at hi0
        exact (mul_eq_zero.mp hi0).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      have hWv : W.toEuclideanLin v = hAJ.eigenvalues k • v := by
        have hsub : A.toEuclideanLin v =
            W.toEuclideanLin v - (completeConsensus ι).toEuclideanLin v := by
          ext i; simp [A, toLpLin_apply]
        rw [hAv, hJv0, sub_zero] at hsub; exact hsub.symm
      have hinner : ⟪v, W.toEuclideanLin v⟫_ℝ = hAJ.eigenvalues k := by
        rw [hWv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      have hlo := neg_norm_sq_lt_inner_toEuclideanLin hW.mem_doublyStochastic hW.diag_pos hv_ne
      have hhi := inner_toEuclideanLin_lt_norm_sq_of_sum_eq_zero hW hv_ne hsum0
      rw [hinner, hv_norm, one_pow] at hlo hhi; exact abs_lt.mpr ⟨hlo, hhi⟩
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |hAJ.eigenvalues k|
  have hm_nn : 0 ≤ m := (abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |hAJ.eigenvalues k|) (Finset.mem_univ (Classical.arbitrary ι)))
  exact ((spectralNorm_le_iff_abs_eigenvalues_le hAJ hm_nn).mpr fun k ↦
    Finset.le_sup' (fun j ↦ |hAJ.eigenvalues j|) (Finset.mem_univ k)).trans_lt
      ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ heig_lt k)

/-- The spectral contraction factor `mixingSigma2 W` lies in `[0, 1)` for connected mixing `W`. -/
theorem mixingSigma2_mem_Ico {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) :
    mixingSigma2 W ∈ Set.Ico 0 1 := ⟨mixingSigma2_nonneg W, mixingSigma2_lt_one hW⟩

/-- Submultiplicativity of `Matrix.spectralNorm` on natural powers. -/
theorem spectralNorm_pow_le (A : Matrix ι ι ℝ) (t : ℕ) :
    spectralNorm (A ^ t) ≤ spectralNorm A ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
      have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
        ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
      rw [h1, one_mul]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact (spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (spectralNorm_nonneg _))

/-- Multi-step contraction of `W ^ t - completeConsensus ι` in spectral norm for `1 ≤ t`. -/
theorem spectralNorm_pow_sub_completeConsensus_le {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) {t : ℕ} (ht : 1 ≤ t) :
    spectralNorm (W ^ t - completeConsensus ι) ≤ mixingSigma2 W ^ t := by
  rw [← sub_completeConsensus_pow hW ht]; exact spectralNorm_pow_le (W - completeConsensus ι) t

private lemma sum_entry_sq_sub_completeConsensus_le {d r : Type*} [Fintype d] [Fintype r]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) [Nonempty ι] {t : ℕ} (ht : 1 ≤ t)
    (X : ι → d → r → ℝ) (Z : d → r → ℝ) :
    ∑ i, ∑ a, ∑ b, (∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) * X j a b) ^ 2 ≤
      mixingSigma2 W ^ (2 * t) * ∑ i, ∑ a, ∑ b, (X i a b - Z a b) ^ 2 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow_zero (i : ι) : ∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) = 0 := by
    simp [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic
      (pow_mem_doublyStochastic hW t) i, hne]
  have hshift (i : ι) (a : d) (b : r) :
      ∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) * X j a b =
        ∑ j, (W ^ t - completeConsensus ι) i j * (X j a b - Z a b) := by
    simp_rw [Matrix.sub_apply, completeConsensus_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hrow_zero i, zero_mul, sub_zero]
  simp_rw [hshift]
  let A := W ^ t - completeConsensus ι
  have hcol_bound (a : d) (b : r) : ∑ i, (∑ j, A i j * (X j a b - Z a b)) ^ 2 ≤
      spectralNorm A ^ 2 * ∑ j, (X j a b - Z a b) ^ 2 := by
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ X j a b - Z a b
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm A v) 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hle
    simpa [v, toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using hle
  have hswap : ∑ a : d, ∑ b : r, ∑ j : ι, (X j a b - Z a b) ^ 2 =
      ∑ i : ι, ∑ a : d, ∑ b : r, (X i a b - Z a b) ^ 2 := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset r)) (t := (Finset.univ : Finset ι))]
    rw [Finset.sum_comm]
  calc ∑ i, ∑ a, ∑ b, (∑ j, A i j * (X j a b - Z a b)) ^ 2
      = ∑ a, ∑ b, ∑ i, (∑ j, A i j * (X j a b - Z a b)) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ a, ∑ b, spectralNorm A ^ 2 * ∑ j, (X j a b - Z a b) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcol_bound a b
    _ = spectralNorm A ^ 2 * ∑ i, ∑ a, ∑ b, (X i a b - Z a b) ^ 2 := by
          simp_rw [← Finset.mul_sum, hswap]
    _ ≤ mixingSigma2 W ^ (2 * t) * ∑ i, ∑ a, ∑ b, (X i a b - Z a b) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [mul_comm 2 t, pow_mul]
          exact pow_le_pow_left₀ (spectralNorm_nonneg _)
            (spectralNorm_pow_sub_completeConsensus_le hW ht) 2

private lemma minConsensusSteps_sq_arith {n t : ℕ} {σ₂ : ℝ} (B : ℝ) (hσ₀ : 0 ≤ σ₂) (hσ₁ : σ₂ < 1)
    (hn : 1 ≤ n) (ht : minConsensusSteps n σ₂ ≤ t) :
    1 ≤ t ∧ σ₂ ^ (2 * t) * ((n : ℝ) * B ^ 2) ≤ (B / 2) ^ 2 := by
  obtain ⟨ht1, hpow_le⟩ := one_le_and_pow_le_of_minConsensusSteps_le hσ₀ hσ₁ hn ht
  refine ⟨ht1, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow2 : (σ₂ ^ t) ^ 2 ≤ ((2 * Real.sqrt n)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hσ₀ t) hpow_le 2
  rw [inv_pow, mul_pow, Real.sq_sqrt hn_pos.le, show (2 : ℝ) ^ 2 = 4 from by norm_num] at hpow2
  have hσ_sq : σ₂ ^ (2 * t) ≤ (4 * (n : ℝ))⁻¹ := by rw [mul_comm 2 t, pow_mul]; exact hpow2
  have hmul : σ₂ ^ (2 * t) * ((n : ℝ) * B ^ 2) ≤ (4 * (n : ℝ))⁻¹ * ((n : ℝ) * B ^ 2) :=
    mul_le_mul_of_nonneg_right hσ_sq (mul_nonneg hn_pos.le (sq_nonneg B))
  have hprod : (4 * (n : ℝ))⁻¹ * ((n : ℝ) * B ^ 2) = (B / 2) ^ 2 := by
    field_simp [hn_pos.ne']; ring
  exact hmul.trans_eq hprod

section MatrixBlockAction

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (M : Matrix d r ℝ) : ‖M‖ ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma frobenius_norm_le_iff_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (M : Matrix d r ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ∑ a, ∑ b, M a b ^ 2 ≤ c ^ 2 := by
  rw [← frobenius_norm_sq_eq_sum_sum_sq M]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg M) h 2, fun h ↦ (sq_le_sq₀ (norm_nonneg M) hc).mp h⟩

/-- Kronecker block contraction on matrix tuples `X : ι → Matrix d r ℝ` against any `Z`. -/
theorem sum_norm_sum_sub_completeConsensus_smul_sq_le {d r : Type*} [Fintype d] [Fintype r]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) [Nonempty ι] {t : ℕ} (ht : 1 ≤ t)
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    ∑ i, ‖∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) • X j‖ ^ 2 ≤
      mixingSigma2 W ^ (2 * t) * ∑ i, ‖X i - Z‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_sum_sq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply]
  exact sum_entry_sq_sub_completeConsensus_le hW ht (fun j a b ↦ X j a b) (fun a b ↦ Z a b)

/-- Kronecker block contraction centered at `xMean = (card ι)⁻¹ • ∑ j, X j`. -/
theorem sum_norm_sum_sub_completeConsensus_smul_sq_le_sub_mean {d r : Type*} [Fintype d]
    [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) [Nonempty ι] {t : ℕ}
    (ht : 1 ≤ t) (X : ι → Matrix d r ℝ) :
    ∑ i, ‖∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) • X j‖ ^ 2 ≤
      mixingSigma2 W ^ (2 * t) * ∑ i, ‖X i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, X j‖ ^ 2 :=
  sum_norm_sum_sub_completeConsensus_smul_sq_le hW ht X ((Fintype.card ι : ℝ)⁻¹ • ∑ j, X j)

/-- Uniform `ℓ_{F,∞}` half-radius bound after `minConsensusSteps (card ι) (mixingSigma2 W)`
rounds. -/
theorem norm_sum_sub_completeConsensus_smul_le_half {d r : Type*} [Fintype d] [Fintype r]
    {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) {t : ℕ}
    (ht : minConsensusSteps (Fintype.card ι) (mixingSigma2 W) ≤ t)
    {X : ι → Matrix d r ℝ} {Z : Matrix d r ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ j, ‖X j - Z‖ ≤ B) (i : ι) :
    ‖∑ j, ((W ^ t) i j - (Fintype.card ι : ℝ)⁻¹) • X j‖ ≤ B / 2 := by
  have hne : Nonempty ι := hW.nonempty
  obtain ⟨ht1, harith⟩ := minConsensusSteps_sq_arith B (mixingSigma2_nonneg W)
    (mixingSigma2_lt_one hW) (@Fintype.card_pos ι _ hne) ht
  let f : ι → ℝ := fun k ↦ ∑ a, ∑ b, (∑ j, ((W ^ t) k j - (Fintype.card ι : ℝ)⁻¹) * X j a b) ^ 2
  have hkron : ∑ k, f k ≤ mixingSigma2 W ^ (2 * t) * ∑ j, ∑ a, ∑ b, (X j a b - Z a b) ^ 2 :=
    sum_entry_sq_sub_completeConsensus_le (W := W) hW.mem_doublyStochastic ht1
      (fun j a b ↦ X j a b) (fun a b ↦ Z a b)
  have hsingle : f i ≤ ∑ k, f k :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsumB : ∑ j : ι, ∑ a : d, ∑ b : r, (X j a b - Z a b) ^ 2 ≤
      (Fintype.card ι : ℝ) * B ^ 2 := by
    have hpt (j : ι) : ∑ a : d, ∑ b : r, (X j a b - Z a b) ^ 2 ≤ B ^ 2 := by
      have hsq := (frobenius_norm_le_iff_sum_sq (X j - Z) hB).mp (hX j)
      simpa only [Matrix.sub_apply] using hsq
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ hpt j
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hmulB : mixingSigma2 W ^ (2 * t) * ∑ j, ∑ a, ∑ b, (X j a b - Z a b) ^ 2 ≤
      mixingSigma2 W ^ (2 * t) * ((Fintype.card ι : ℝ) * B ^ 2) :=
    mul_le_mul_of_nonneg_left hsumB (pow_nonneg (mixingSigma2_nonneg W) _)
  rw [frobenius_norm_le_iff_sum_sq _ (div_nonneg hB zero_le_two)]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hsingle.trans hkron).trans hmulB).trans harith

end MatrixBlockAction

/-! ### 3. Consensus Lipschitz Constant and Spectral Gap -/

/-- Consensus Lipschitz constant `L_t = spectralNorm (1 - W ^ t)`. -/
noncomputable def consensusLipConst (W : Matrix ι ι ℝ) (t : ℕ) : ℝ := spectralNorm (1 - W ^ t)

theorem consensusLipConst_def (W : Matrix ι ι ℝ) (t : ℕ) :
    consensusLipConst W t = spectralNorm (1 - W ^ t) := rfl

theorem consensusLipConst_nonneg (W : Matrix ι ι ℝ) (t : ℕ) : 0 ≤ consensusLipConst W t :=
  spectralNorm_nonneg _

/-- Consensus spectral gap `μ_t` of `W ^ t`, minimal Rayleigh quotient on `{x | ∑ i, x i = 0}`. -/
noncomputable def consensusSpectralGap (W : Matrix ι ι ℝ) (t : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
    ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ }

theorem consensusSpectralGap_def (W : Matrix ι ι ℝ) (t : ℕ) :
    consensusSpectralGap W t = sInf { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
      ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ } := rfl

/-- For symmetric doubly stochastic `W`, `1 - W ^ t` is positive semidefinite. -/
theorem posSemidef_one_sub_pow_of_mem_doublyStochastic {W : Matrix ι ι ℝ} (hWs : W.IsSymm)
    (hWds : W ∈ doublyStochastic ℝ ι) (t : ℕ) : (1 - W ^ t).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one_sub_pow hWs t) fun x ↦ ?_
  let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ x = ‖vx‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vx, dotProduct, Real.norm_eq_abs, sq]
  have h2 : star x ⬝ᵥ ((W ^ t) *ᵥ x) = ⟪vx, (W ^ t).toEuclideanLin vx⟫_ℝ := by
    simp only [dotProduct, star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * ((W ^ t) *ᵥ x) i = ((W ^ t) *ᵥ x) i * x i; ring
  rw [sub_mulVec, one_mulVec, dotProduct_sub, h1, h2, sub_nonneg]
  exact inner_toEuclideanLin_le_norm_sq (pow_mem_doublyStochastic hWds t) vx

/-- `consensusLipConst W t` equals `largestEigenvalue` of `1 - W ^ t`. -/
theorem consensusLipConst_eq_largestEigenvalue {W : Matrix ι ι ℝ} (hWs : W.IsSymm)
    (hWds : W ∈ doublyStochastic ℝ ι) [Nonempty ι] (t : ℕ) :
    consensusLipConst W t = largestEigenvalue (isHermitian_one_sub_pow hWs t) := by
  let hSh := isHermitian_one_sub_pow hWs t
  have hpsd := posSemidef_one_sub_pow_of_mem_doublyStochastic hWs hWds t
  have hnn : 0 ≤ largestEigenvalue hSh := (hpsd.eigenvalues_nonneg (Classical.arbitrary ι)).trans
    (hSh.eigenvalues₀_antitone (Fin.zero_le _))
  refine le_antisymm ?_ ?_
  · rw [consensusLipConst_def, spectralNorm_le_iff_abs_eigenvalues_le hSh hnn]
    intro k; rw [abs_of_nonneg (hpsd.eigenvalues_nonneg k)]
    exact hSh.eigenvalues₀_antitone (Fin.zero_le _)
  · rw [largestEigenvalue_def, ← eigenvalues_equiv_apply hSh ⟨0, Fintype.card_pos⟩,
      ← abs_of_nonneg (hpsd.eigenvalues_nonneg _)]
    exact ((spectralNorm_le_iff_abs_eigenvalues_le hSh (consensusLipConst_nonneg W t)).mp le_rfl) _

/-- `consensusLipConst W t = 1 - λ_min(W ^ t)` for symmetric doubly stochastic `W`. -/
theorem consensusLipConst_eq_one_sub_min_eigenvalue {W : Matrix ι ι ℝ} (hWs : W.IsSymm)
    (hWds : W ∈ doublyStochastic ℝ ι) [Nonempty ι] (t : ℕ) :
    consensusLipConst W t =
      1 - (isHermitian_pow (isHermitian_iff_isSymm.mpr hWs) t).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  rw [consensusLipConst_eq_largestEigenvalue hWs hWds t]
  let hPh := isHermitian_pow (isHermitian_iff_isSymm.mpr hWs) t
  let hSh := isHermitian_one_sub_pow hWs t
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hS_eq (x : EuclideanSpace ℝ ι) :
      ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 - ⟪x, (W ^ t).toEuclideanLin x⟫_ℝ := by
    have hsub : (1 - W ^ t).toEuclideanLin x = x - (W ^ t).toEuclideanLin x := by ext i; simp
    rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
  refine le_antisymm ?_ ?_
  · let v₀ := hSh.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
    have hv₀ : ‖v₀‖ = 1 := hSh.eigenvectorBasis.orthonormal.1 _
    have hSv₀ : (1 - W ^ t).toEuclideanLin v₀ = largestEigenvalue hSh • v₀ := by
      rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply, largestEigenvalue_def]
    have hP_ge : hPh.eigenvalues₀ last * ‖v₀‖ ^ 2 ≤ ⟪v₀, (W ^ t).toEuclideanLin v₀⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_sum_eigenvalues hPh v₀, ← sum_sq_inner_eigenvectorBasis hPh v₀,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (hPh.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt)) (sq_nonneg _)
    have hq := hS_eq v₀
    rw [hSv₀, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one] at hq
    rw [hv₀, one_pow, mul_one] at hP_ge; linarith
  · let vL := hPh.eigenvectorBasis (e last)
    have hvL : ‖vL‖ = 1 := hPh.eigenvectorBasis.orthonormal.1 _
    have hPvL : (W ^ t).toEuclideanLin vL = hPh.eigenvalues₀ last • vL := by
      rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply]
    have hq : ⟪vL, (1 - W ^ t).toEuclideanLin vL⟫_ℝ = 1 - hPh.eigenvalues₀ last := by
      rw [hS_eq, hPvL, inner_smul_right, real_inner_self_eq_norm_sq, hvL, one_pow, mul_one]
    have hspec := norm_toEuclideanLin_le_spectralNorm (1 - W ^ t) vL
    have hcs := real_inner_le_norm vL ((1 - W ^ t).toEuclideanLin vL)
    rw [hvL, mul_one] at hspec; rw [hvL, one_mul] at hcs
    rw [← consensusLipConst_def, consensusLipConst_eq_largestEigenvalue hWs hWds t] at hspec
    linarith

/-- Every doubly stochastic matrix has spectral norm at most `1`. -/
theorem spectralNorm_le_one_of_mem_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) : spectralNorm W ≤ 1 := by
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by simp)).mp ?_
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hterm (i : ι) : ‖(W.toEuclideanLin x) i‖ ^ 2 ≤ ∑ j, W i j * ‖x j‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun j ↦ Real.sqrt (W i j)) (fun j ↦ Real.sqrt (W i j) * x j)
    have hleft : (∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * x j)) =
        (W.toEuclideanLin x) i := by
      simp only [toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic hW)]
    have hsum1 : ∑ j, Real.sqrt (W i j) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW)]
      exact sum_row_of_mem_doublyStochastic hW i
    have hsum2 : ∑ j, (Real.sqrt (W i j) * x j) ^ 2 = ∑ j, W i j * ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW), Real.norm_eq_abs, sq_abs]
    rw [hleft, hsum1, one_mul, hsum2] at hcs; simpa [Real.norm_eq_abs, sq_abs] using hcs
  calc ∑ i, ‖(W.toEuclideanLin x) i‖ ^ 2
      ≤ ∑ i, ∑ j, W i j * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ j, (∑ i, W i j) * ‖x j‖ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j, ‖x j‖ ^ 2 := by simp [sum_col_of_mem_doublyStochastic hW]

/-- Upper bound `consensusLipConst W t ≤ 2` for every doubly stochastic matrix `W`. -/
theorem consensusLipConst_le_two {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) :
    consensusLipConst W t ≤ 2 := by
  have h1 : spectralNorm (1 : Matrix ι ι ℝ) ≤ 1 := (spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
    have hx : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
      ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
    rw [hx, one_mul]
  have hWt := spectralNorm_le_one_of_mem_doublyStochastic (pow_mem_doublyStochastic hW t)
  rw [consensusLipConst_def]; linarith [spectralNorm_sub_le (1 : Matrix ι ι ℝ) (W ^ t)]

private lemma pow_nonneg_entry {W : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ W i j) :
    ∀ t i j, 0 ≤ (W ^ t) i j
  | 0, i, j => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | t + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg_entry hnn t i m) (hnn m j)

private lemma pow_diag_pos {W : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ W i j)
    (hdiag : ∀ i, 0 < W i i) (t : ℕ) (i : ι) : 0 < (W ^ t) i i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (W ^ t) i j * W j i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg_entry hnn t i j) (hnn j i)
    linarith [mul_pos ih (hdiag i)]

/-- Strict upper bound `consensusLipConst W t < 2` for every connected mixing matrix `W`. -/
theorem consensusLipConst_lt_two {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W) (t : ℕ) :
    consensusLipConst W t < 2 := by
  have _ : Nonempty ι := hW.nonempty
  rw [consensusLipConst_eq_one_sub_min_eigenvalue hW.isSymm hW.mem_doublyStochastic t]
  let hPh := isHermitian_pow hW.isHermitian t
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  set last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let v := hPh.eigenvectorBasis (e last)
  have hv_norm : ‖v‖ = 1 := hPh.eigenvectorBasis.orthonormal.1 _
  have hv_ne : v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hv_norm; exact hv_norm)
  have hinner : ⟪v, (W ^ t).toEuclideanLin v⟫_ℝ = hPh.eigenvalues₀ last := by
    rw [show (W ^ t).toEuclideanLin v = hPh.eigenvalues₀ last • v by
        rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply],
      inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hlo := neg_norm_sq_lt_inner_toEuclideanLin
    (pow_mem_doublyStochastic hW.mem_doublyStochastic t)
    (pow_diag_pos (fun i j ↦ hW.nonneg i j) hW.diag_pos t) hv_ne
  rw [hinner, hv_norm, one_pow] at hlo; linarith

omit [DecidableEq ι] in
private lemma exists_unit_sum_zero (hcard : 2 ≤ Fintype.card ι) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ = 1 ∧ ∑ i, x i = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let x : EuclideanSpace ℝ ι :=
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1)
  refine ⟨x, ?_, by simp [x, ← Finset.mul_sum, Finset.sum_sub_distrib]⟩
  have h0 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left, hij]
  have hnorm_sq : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, h0]; simp; norm_num
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    simp only [x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two, hnorm_sq]; norm_num
  exact (sq_eq_one_iff.mp hx_norm).resolve_right (by linarith [norm_nonneg x])

/-- Spectral gap lower bound `1 - mixingSigma2 W ^ t ≤ consensusSpectralGap W t`. -/
theorem one_sub_mixingSigma2_pow_le_consensusSpectralGap {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (hcard : 2 ≤ Fintype.card ι) (t : ℕ) :
    1 - mixingSigma2 W ^ t ≤ consensusSpectralGap W t := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀, hx₀_norm, hx₀_sum⟩ := exists_unit_sum_zero hcard
  refine le_csInf ⟨⟪x₀, (1 - W ^ t).toEuclideanLin x₀⟫_ℝ, x₀, hx₀_norm, hx₀_sum, rfl⟩ ?_
  rintro r ⟨x, hx_norm, hx_sum, rfl⟩
  have h1x : (1 - W ^ t).toEuclideanLin x = x - (W ^ t).toEuclideanLin x := by ext i; simp
  rw [h1x, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm, one_pow]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero]
    have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
      ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
    rw [h1, real_inner_self_eq_norm_sq, hx_norm]; norm_num
  · have hJx : (completeConsensus ι).toEuclideanLin x = 0 := by
      ext i; simp [toLpLin_apply, completeConsensus_mulVec_apply, hx_sum]
    have hWJx : (W ^ t - completeConsensus ι).toEuclideanLin x = (W ^ t).toEuclideanLin x := by
      ext i; have hJxi : ((completeConsensus ι).toEuclideanLin x) i = 0 := by rw [hJx]; rfl
      simp only [toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply] at hJxi ⊢; linarith
    have hcs : ⟪x, (W ^ t).toEuclideanLin x⟫_ℝ ≤ mixingSigma2 W ^ t := by
      rw [← hWJx]
      calc ⟪x, (W ^ t - completeConsensus ι).toEuclideanLin x⟫_ℝ
          ≤ ‖x‖ * ‖(W ^ t - completeConsensus ι).toEuclideanLin x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (spectralNorm (W ^ t - completeConsensus ι) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ x) (norm_nonneg x)
        _ = spectralNorm (W ^ t - completeConsensus ι) := by rw [hx_norm]; ring
        _ ≤ mixingSigma2 W ^ t := spectralNorm_pow_sub_completeConsensus_le hW ht
    linarith

/-- The consensus spectral gap `μ_t` is at most the Lipschitz constant `L_t`. -/
theorem consensusSpectralGap_le_consensusLipConst (W : Matrix ι ι ℝ)
    (hcard : 2 ≤ Fintype.card ι) (t : ℕ) :
    consensusSpectralGap W t ≤ consensusLipConst W t := by
  obtain ⟨x₀, hx₀_norm, hx₀_sum⟩ := exists_unit_sum_zero hcard
  have hcs (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      |⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ| ≤ consensusLipConst W t := by
    calc |⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ|
        ≤ ‖x‖ * ‖(1 - W ^ t).toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (consensusLipConst W t * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ x) (norm_nonneg x)
      _ = consensusLipConst W t := by rw [hx]; ring
  have hbdd : BddBelow { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
      ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ } :=
    ⟨-consensusLipConst W t, by rintro r ⟨x, hx, _, rfl⟩; exact (abs_le.mp (hcs x hx)).1⟩
  exact (csInf_le hbdd ⟨x₀, hx₀_norm, hx₀_sum, rfl⟩).trans
    ((le_abs_self _).trans (hcs x₀ hx₀_norm))

/-- Positivity `0 < consensusSpectralGap W t` for connected mixing `W` and `1 ≤ t`. -/
theorem consensusSpectralGap_pos {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : 1 ≤ t) : 0 < consensusSpectralGap W t := by
  have hpow : mixingSigma2 W ^ t < 1 :=
    pow_lt_one₀ (mixingSigma2_nonneg W) (mixingSigma2_lt_one hW) (by omega)
  linarith [one_sub_mixingSigma2_pow_le_consensusSpectralGap hW.mem_doublyStochastic
    (two_le_card_of_isConnectedMixingMatrix hW) t]

/-- Positivity `0 < consensusLipConst W t` for connected mixing `W` and `1 ≤ t`. -/
theorem consensusLipConst_pos {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : 1 ≤ t) : 0 < consensusLipConst W t :=
  (consensusSpectralGap_pos hW ht).trans_le
    (consensusSpectralGap_le_consensusLipConst W (two_le_card_of_isConnectedMixingMatrix hW) t)

omit [DecidableEq ι] in
private lemma consensusUnitVec_norm_sq [Nonempty ι] :
    ‖WithLp.toLp 2 (consensusUnitVec ι)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  simpa [dotProduct, sq] using consensusUnitVec_dotProduct_self (ι := ι)

private lemma pow_toEuclideanLin_consensusUnitVec {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) :
    (W ^ t).toEuclideanLin (WithLp.toLp 2 (consensusUnitVec ι)) =
      WithLp.toLp 2 (consensusUnitVec ι) := by
  ext i; simp only [toLpLin_apply, Matrix.mulVec, dotProduct, consensusUnitVec_apply,
    ← Finset.sum_mul, sum_row_of_mem_doublyStochastic (pow_mem_doublyStochastic hW t) i, one_mul]

private lemma eq_const_of_pow_toEuclideanLin_eq {W : Matrix ι ι ℝ} (hW : IsConnectedMixingMatrix W)
    {t : ℕ} (ht : 1 ≤ t) {x : EuclideanSpace ℝ ι} (hx : (W ^ t).toEuclideanLin x = x) :
    ∃ c : ℝ, x = c • WithLp.toLp 2 (consensusUnitVec ι) := by
  have _ : Nonempty ι := hW.nonempty
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (consensusUnitVec ι)
  have hu_eig := pow_toEuclideanLin_consensusUnitVec hW.mem_doublyStochastic t
  let d := x - ⟪u, x⟫_ℝ • u
  have hd_sum : ∑ i, d i = 0 := by
    have hdu : ⟪u, d⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        consensusUnitVec_norm_sq, mul_one, sub_self]
    have hne : (Real.sqrt (Fintype.card ι))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u, consensusUnitVec_apply,
      ← Finset.sum_mul] at hdu
    exact (mul_eq_zero.mp hdu).resolve_right hne
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hJ : (completeConsensus ι).toEuclideanLin d = 0 := by
      ext i; simp [toLpLin_apply, completeConsensus_mulVec_apply, hd_sum]
    have hWJ : (W ^ t - completeConsensus ι).toEuclideanLin d = d := by
      ext i; have hJi : ((completeConsensus ι).toEuclideanLin d) i = 0 := by rw [hJ]; rfl
      have hdi : ((W ^ t).toEuclideanLin d) i = d i := by
        have hu' : (W ^ t).toEuclideanLin u = u := hu_eig
        simp only [d, map_sub, map_smul, hx, hu']
      simp only [toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply] at hJi hdi ⊢; linarith
    have hnorm_le := norm_toEuclideanLin_le_spectralNorm (W ^ t - completeConsensus ι) d
    rw [hWJ] at hnorm_le
    have hpow_lt : spectralNorm (W ^ t - completeConsensus ι) < 1 :=
      (spectralNorm_pow_sub_completeConsensus_le hW.mem_doublyStochastic ht).trans_lt
        (pow_lt_one₀ (mixingSigma2_nonneg W) (mixingSigma2_lt_one hW) (by omega))
    linarith [mul_lt_of_lt_one_left (norm_pos_iff.mpr hd_ne) hpow_lt]
  exact ⟨⟪u, x⟫_ℝ, sub_eq_zero.mp hd_zero⟩

private lemma orth_const_eigenvector_props {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    [Nonempty ι] {k₀ : Fin (Fintype.card ι)}
    (hk₀ : ∃ c : ℝ, hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k₀) =
      c • WithLp.toLp 2 (consensusUnitVec ι)) :
    (∀ k ≠ k₀, ∑ i, (hA.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin _) k)) i = 0) ∧
    (∀ x : EuclideanSpace ℝ ι, ∑ i, x i = 0 →
      ⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k₀), x⟫_ℝ = 0) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  obtain ⟨c, hc⟩ := hk₀
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hn := hA.eigenvectorBasis.orthonormal.1 (e k₀)
    rw [hc, h0, zero_smul, norm_zero] at hn; exact zero_ne_one hn
  have hne : (Real.sqrt (Fintype.card ι))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  refine ⟨fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · have horth : ⟪hA.eigenvectorBasis (e k₀), hA.eigenvectorBasis (e k)⟫_ℝ = 0 :=
      hA.eigenvectorBasis.orthonormal.2 (e.injective.ne hk.symm)
    rw [hc, inner_smul_left, conj_trivial] at horth
    have huk := (mul_eq_zero.mp horth).resolve_left hc0
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, consensusUnitVec_apply,
      ← Finset.sum_mul] at huk
    exact (mul_eq_zero.mp huk).resolve_right hne
  · rw [hc, inner_smul_left, conj_trivial]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, consensusUnitVec_apply,
      ← Finset.sum_mul, hx]

private lemma consensusSpectralGap_zero (W : Matrix ι ι ℝ) (hcard : 2 ≤ Fintype.card ι) :
    consensusSpectralGap W 0 = 0 := by
  obtain ⟨x₀, hx₀_norm, hx₀_sum⟩ := exists_unit_sum_zero hcard
  exact le_antisymm
    (csInf_le ⟨0, fun r ⟨_, _, _, hr⟩ ↦ by simp [hr]⟩ ⟨x₀, hx₀_norm, hx₀_sum, by simp⟩)
    (le_csInf ⟨0, x₀, hx₀_norm, hx₀_sum, by simp⟩ fun r ⟨_, _, _, hr⟩ ↦ by simp [hr])

private lemma rayleigh_aff_min_of_const_eigenvector {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    [Nonempty ι] {k₀ k₁ : Fin (Fintype.card ι)} (hk_ne : k₁ ≠ k₀) (c s : ℝ)
    (hk₀ : ∃ c₀ : ℝ, hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k₀) =
      c₀ • WithLp.toLp 2 (consensusUnitVec ι))
    (hmin : ∀ k ≠ k₀, s * hA.eigenvalues₀ k₁ ≤ s * hA.eigenvalues₀ k) :
    sInf { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
      ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = c + s * ⟪x, A.toEuclideanLin x⟫_ℝ } =
      c + s * hA.eigenvalues₀ k₁ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let v := fun k ↦ hA.eigenvectorBasis (e k)
  obtain ⟨hv_sum0, hk₀_orth⟩ := orth_const_eigenvector_props hA hk₀
  have hk1_norm : ‖v k₁‖ = 1 := hA.eigenvectorBasis.orthonormal.1 _
  have hk1_val : c + s * ⟪v k₁, A.toEuclideanLin (v k₁)⟫_ℝ = c + s * hA.eigenvalues₀ k₁ := by
    have hAv : A.toEuclideanLin (v k₁) = hA.eigenvalues₀ k₁ • v k₁ := by
      rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply]
    rw [hAv, inner_smul_right, real_inner_self_eq_norm_sq, hk1_norm, one_pow, mul_one]
  have hlo : ∀ r ∈ { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
      ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = c + s * ⟪x, A.toEuclideanLin x⟫_ℝ },
      c + s * hA.eigenvalues₀ k₁ ≤ r := by
    rintro r ⟨x, hx_norm, hx_sum, rfl⟩
    have hdrop : ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k * ⟪v k, x⟫_ℝ ^ 2 =
        ∑ k ∈ Finset.univ.erase k₀, hA.eigenvalues₀ k * ⟪v k, x⟫_ℝ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_orth x hx_sum]; simp
    have hsum_drop : ∑ k ∈ Finset.univ.erase k₀, ⟪v k, x⟫_ℝ ^ 2 = 1 := by
      have hfull := sum_sq_inner_eigenvectorBasis hA x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_orth x hx_sum,
        hx_norm] at hfull
      simpa using hfull
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hA x, hdrop, Finset.mul_sum]
    have hle : ∑ k ∈ Finset.univ.erase k₀, s * hA.eigenvalues₀ k₁ * ⟪v k, x⟫_ℝ ^ 2 ≤
        ∑ k ∈ Finset.univ.erase k₀, s * (hA.eigenvalues₀ k * ⟪v k, x⟫_ℝ ^ 2) :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmin k (Finset.ne_of_mem_erase hk)) (sq_nonneg _)
    rw [← Finset.mul_sum, hsum_drop, mul_one] at hle; linarith
  exact le_antisymm
    (csInf_le ⟨c + s * hA.eigenvalues₀ k₁, hlo⟩ ⟨v k₁, hk1_norm, hv_sum0 k₁ hk_ne, hk1_val.symm⟩)
    (le_csInf ⟨c + s * hA.eigenvalues₀ k₁, v k₁, hk1_norm, hv_sum0 k₁ hk_ne, hk1_val.symm⟩ hlo)

/-- For a connected mixing matrix `W`, `consensusSpectralGap W t = 1 - λ_2(W ^ t)`. -/
theorem consensusSpectralGap_eq_one_sub_second_eigenvalue {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) (t : ℕ) :
    consensusSpectralGap W t =
      1 - (isHermitian_pow hW.isHermitian t).eigenvalues₀
        ⟨1, two_le_card_of_isConnectedMixingMatrix hW⟩ := by
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_isConnectedMixingMatrix hW
  have _ : Nonempty ι := hW.nonempty
  let hPh := isHermitian_pow hW.isHermitian t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have heig1 : hPh.eigenvalues₀ ⟨1, hcard⟩ = 1 := by
      let h1 := isHermitian_one (n := ι) (α := ℝ)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      have hm := h1.mulVec_eigenvectorBasis (e ⟨1, hcard⟩)
      rw [one_mulVec, eigenvalues_equiv_apply] at hm
      have hne : h1.eigenvectorBasis (e ⟨1, hcard⟩) ≠ 0 := fun h0 ↦ by
        have hn := h1.eigenvectorBasis.orthonormal.1 (e ⟨1, hcard⟩)
        rw [h0, norm_zero] at hn; exact zero_ne_one hn
      obtain ⟨i, hi⟩ : ∃ i, (h1.eigenvectorBasis (e ⟨1, hcard⟩)) i ≠ 0 := by
        by_contra h; push Not at h; exact hne (by ext i; exact h i)
      simpa [hPh, pow_zero] using mul_right_cancel₀ hi (by simpa using (congrFun hm i).symm)
    rw [consensusSpectralGap_zero W hcard, heig1, sub_self]
  · have hWt_ds := pow_mem_doublyStochastic hW.mem_doublyStochastic t
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let v := fun k ↦ hPh.eigenvectorBasis (e k)
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (consensusUnitVec ι)
    have hu_eig := pow_toEuclideanLin_consensusUnitVec hW.mem_doublyStochastic t
    have heig0 : hPh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
      refine le_antisymm ?_ ?_
      · have hv₀ : ‖v ⟨0, Fintype.card_pos⟩‖ = 1 := hPh.eigenvectorBasis.orthonormal.1 _
        have hPv₀ : (W ^ t).toEuclideanLin (v ⟨0, Fintype.card_pos⟩) =
            hPh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v ⟨0, Fintype.card_pos⟩ := by
          rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply]
        have hle := inner_toEuclideanLin_le_norm_sq hWt_ds (v ⟨0, Fintype.card_pos⟩)
        rwa [hPv₀, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one] at hle
      · have hq := inner_toEuclideanLin_eq_sum_eigenvalues hPh u
        rw [hu_eig, real_inner_self_eq_norm_sq, consensusUnitVec_norm_sq] at hq
        have hle : ∑ k, hPh.eigenvalues₀ k * ⟪v k, u⟫_ℝ ^ 2 ≤
            hPh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ∑ k, ⟪v k, u⟫_ℝ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hPh.eigenvalues₀_antitone (Fin.zero_le k)) (sq_nonneg _)
        rw [sum_sq_inner_eigenvectorBasis hPh u, consensusUnitVec_norm_sq, mul_one] at hle; linarith
    have hv0_const : ∃ c : ℝ, v ⟨0, Fintype.card_pos⟩ = c • u :=
      eq_const_of_pow_toEuclideanLin_eq hW ht (by
        rw [show v ⟨0, Fintype.card_pos⟩ = hPh.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩) from rfl,
          toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply, heig0, one_smul])
    have hset : { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
        ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ } =
        { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
          ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = 1 + (-1) * ⟪x, (W ^ t).toEuclideanLin x⟫_ℝ } := by
      ext r; refine exists_congr fun x ↦ and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
      have hsub : (1 - W ^ t).toEuclideanLin x = x - (W ^ t).toEuclideanLin x := by ext i; simp
      rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq, hx]; ring_nf
    rw [consensusSpectralGap_def, hset]
    refine (rayleigh_aff_min_of_const_eigenvector hPh (k₀ := ⟨0, Fintype.card_pos⟩)
      (k₁ := ⟨1, hcard⟩) (by simp [Fin.ext_iff]) 1 (-1) hv0_const fun k hk ↦ ?_).trans (by ring)
    have hle : (⟨1, hcard⟩ : Fin (Fintype.card ι)) ≤ k := Fin.le_def.mpr
      (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0))
    linarith [hPh.eigenvalues₀_antitone hle]

/-- For connected mixing `W`, `consensusSpectralGap W t = secondSmallestEigenvalue (1 - W ^ t)`. -/
theorem consensusSpectralGap_eq_secondSmallestEigenvalue {W : Matrix ι ι ℝ}
    (hW : IsConnectedMixingMatrix W) (t : ℕ) :
    consensusSpectralGap W t =
      secondSmallestEigenvalue (isHermitian_one_sub_pow hW.isSymm t)
        (two_le_card_of_isConnectedMixingMatrix hW) := by
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_isConnectedMixingMatrix hW
  have _ : Nonempty ι := hW.nonempty
  let hSh := isHermitian_one_sub_pow hW.isSymm t
  let hS := posSemidef_one_sub_pow_of_mem_doublyStochastic hW.isSymm hW.mem_doublyStochastic t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [consensusSpectralGap_zero W hcard, secondSmallestEigenvalue_def]
    have hzero := (IsHermitian.eigenvalues_eq_zero_iff hSh).mpr
      (by simp : (1 - W ^ 0 : Matrix ι ι ℝ) = 0)
    have he := congrFun hzero
      (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨Fintype.card ι - 2, by omega⟩)
    rw [eigenvalues_equiv_apply] at he; exact he.symm
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    let prev : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (consensusUnitVec ι)
    have hSu : (1 - W ^ t).toEuclideanLin u = 0 := by
      have hu := pow_toEuclideanLin_consensusUnitVec hW.mem_doublyStochastic t
      ext i; have hui : ((W ^ t).toEuclideanLin u) i = u i := by rw [hu]
      simp only [toLpLin_apply, sub_mulVec, one_mulVec, Pi.sub_apply] at hui ⊢
      simp [u, hui]
    have hlast_eq : hSh.eigenvalues₀ last = 0 := by
      by_contra hnz
      have hpos : ∀ k, 0 < hSh.eigenvalues₀ k := fun k ↦
        lt_of_le_of_ne (by rw [← eigenvalues_equiv_apply hSh k]; exact hS.eigenvalues_nonneg _)
          (fun h0 ↦ hnz (le_antisymm (h0 ▸ hSh.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt))
            (by rw [← eigenvalues_equiv_apply hSh last]; exact hS.eigenvalues_nonneg _)))
      have hq := inner_toEuclideanLin_eq_sum_eigenvalues hSh u; rw [hSu, inner_zero_right] at hq
      have hterm0 : ∀ k, ⟪hSh.eigenvectorBasis (e k), u⟫_ℝ = 0 := fun k ↦
        sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hpos j).le (sq_nonneg _)).mp hq.symm k (Finset.mem_univ k))).resolve_left
            (hpos k).ne')
      have hu0 : ‖u‖ ^ 2 = 0 := by
        rw [← sum_sq_inner_eigenvectorBasis hSh u]
        simp_rw [show ∀ k, ⟪hSh.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) k),
          u⟫_ℝ = 0 from hterm0, zero_pow two_ne_zero, Finset.sum_const_zero]
      linarith [consensusUnitVec_norm_sq (ι := ι)]
    have hv_last_const : ∃ c : ℝ, hSh.eigenvectorBasis (e last) = c • u := by
      refine eq_const_of_pow_toEuclideanLin_eq hW ht ?_
      have hSv : (1 - W ^ t).toEuclideanLin (hSh.eigenvectorBasis (e last)) = 0 := by
        rw [toEuclideanLin_eigenvectorBasis_apply, eigenvalues_equiv_apply, hlast_eq, zero_smul]
      ext i; have hSvi : ((1 - W ^ t).toEuclideanLin (hSh.eigenvectorBasis (e last))) i = 0 := by
        rw [hSv]; rfl
      simp only [toLpLin_apply, sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at hSvi
      exact hSvi.symm
    have hset : { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
        ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ } =
        { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
          ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = 0 + 1 * ⟪x, (1 - W ^ t).toEuclideanLin x⟫_ℝ } := by simp
    rw [consensusSpectralGap_def, hset, secondSmallestEigenvalue_def]
    refine (rayleigh_aff_min_of_const_eigenvector hSh (k₀ := last) (k₁ := prev)
      (by simp [prev, last, Fin.ext_iff]; omega) 0 1 hv_last_const fun k hk ↦ ?_).trans (by ring)
    have hklt := k.isLt; have hne_val : k.val ≠ Fintype.card ι - 1 := fun h0 ↦ hk (Fin.ext h0)
    simpa only [one_mul] using hSh.eigenvalues₀_antitone
      (Fin.le_def.mpr (by change k.val ≤ Fintype.card ι - 2; omega))

end SpectralTheory

/-! ### 4. Discrete Contractive Recurrences -/

section ContractiveRecurrence

private lemma sq_contractive_step {η a b : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) :
    (η * a + b) ^ 2 ≤ η * a ^ 2 + (1 - η)⁻¹ * b ^ 2 := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη₁
  have hid : (1 - η) * (η * a ^ 2 + (1 - η)⁻¹ * b ^ 2 - (η * a + b) ^ 2) =
      η * ((1 - η) * a - b) ^ 2 := by field_simp [h1η.ne']; ring
  linarith [nonneg_of_mul_nonneg_right
    (by rw [hid]; exact mul_nonneg hη₀ (sq_nonneg _)) h1η]

/-- Shifted sharp `ℓ²` bound for `u (k + 1) ≤ η * u k + w k` (`0 ≤ η < 1`). -/
theorem sum_sq_succ_le_of_contractive_rec {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) {u w : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hrec : ∀ k, u (k + 1) ≤ η * u k + w k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), u (k + 1) ^ 2 ≤
      (η / (1 - η)) * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * ∑ k ∈ Finset.range (K + 1), w k ^ 2 := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη₁
  set S : ℝ := ∑ k ∈ Finset.range (K + 1), u k ^ 2
  set S' : ℝ := ∑ k ∈ Finset.range (K + 1), u (k + 1) ^ 2
  set W : ℝ := ∑ k ∈ Finset.range (K + 1), w k ^ 2
  have hsum : S' ≤ η * S + (1 - η)⁻¹ * W :=
    (Finset.sum_le_sum fun k _ ↦
      (pow_le_pow_left₀ (hu (k + 1)) (hrec k) 2).trans (sq_contractive_step hη₀ hη₁)).trans_eq
      (by simp only [S, W, Finset.sum_add_distrib, ← Finset.mul_sum])
  have hshift : S' + u 0 ^ 2 = S + u (K + 1) ^ 2 := by
    rw [show S + u (K + 1) ^ 2 = ∑ k ∈ Finset.range (K + 1 + 1), u k ^ 2 from
      (Finset.sum_range_succ (fun k ↦ u k ^ 2) (K + 1)).symm, Finset.sum_range_succ']
  have hS_bound : S ≤ (1 - η)⁻¹ * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * W := by
    have hdiv := div_le_div_of_nonneg_right
      (by linarith [sq_nonneg (u (K + 1))] : (1 - η) * S ≤ u 0 ^ 2 + (1 - η)⁻¹ * W) h1η.le
    rw [mul_comm (1 - η), mul_div_cancel_right₀ _ h1η.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [h1η.ne'])
  calc S' ≤ η * S + (1 - η)⁻¹ * W := hsum
    _ ≤ η * ((1 - η)⁻¹ * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * W) + (1 - η)⁻¹ * W := by gcongr
    _ = (η / (1 - η)) * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * W := by field_simp [h1η.ne']; ring

/-- Sharp `ℓ²` bound for `u (k + 1) ≤ η * u k + w k` (`0 ≤ η < 1`). -/
theorem sum_sq_le_of_contractive_rec {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) {u w : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hrec : ∀ k, u (k + 1) ≤ η * u k + w k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), u k ^ 2 ≤
      (1 - η)⁻¹ * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * ∑ k ∈ Finset.range (K + 1), w k ^ 2 := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη₁
  have hsplit : ∑ k ∈ Finset.range (K + 1), u k ^ 2 =
      u 0 ^ 2 + ∑ k ∈ Finset.range K, u (k + 1) ^ 2 := by
    rw [Finset.sum_range_succ' (fun k ↦ u k ^ 2) K]; ring
  have hsub : ∑ k ∈ Finset.range K, u (k + 1) ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1), u (k + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
      fun _ _ _ ↦ sq_nonneg _
  calc ∑ k ∈ Finset.range (K + 1), u k ^ 2
      ≤ u 0 ^ 2 + ((η / (1 - η)) * u 0 ^ 2 +
          ((1 - η) ^ 2)⁻¹ * ∑ k ∈ Finset.range (K + 1), w k ^ 2) := by
        linarith [sum_sq_succ_le_of_contractive_rec hη₀ hη₁ hu hrec K]
    _ = (1 - η)⁻¹ * u 0 ^ 2 + ((1 - η) ^ 2)⁻¹ * ∑ k ∈ Finset.range (K + 1), w k ^ 2 := by
          field_simp [h1η.ne']; ring

/-- Xu et al. `ℓ²` bound for `u (k + 1) ≤ η * u k + w k` (`0 ≤ η < 1`). -/
theorem sum_sq_le_two_div_of_contractive_rec {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) {u w : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hrec : ∀ k, u (k + 1) ≤ η * u k + w k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), u k ^ 2 ≤ (2 / (1 - η ^ 2)) * u 0 ^ 2 +
      (2 / (1 - η) ^ 2) * ∑ k ∈ Finset.range (K + 1), w k ^ 2 := by
  have hc1 : (1 - η)⁻¹ ≤ 2 / (1 - η ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hη₁) (by nlinarith)]; nlinarith
  have hc2 : ((1 - η) ^ 2)⁻¹ ≤ 2 / (1 - η) ^ 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right one_le_two (sq_nonneg _)
  exact (sum_sq_le_of_contractive_rec hη₀ hη₁ hu hrec K).trans (add_le_add
    (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hc2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Unrolling `u (k + 1) ≤ η * u k + w k` (`0 ≤ η`). -/
theorem unroll_contractive_rec {η : ℝ} (hη₀ : 0 ≤ η) {u w : ℕ → ℝ}
    (hrec : ∀ k, u (k + 1) ≤ η * u k + w k) (k : ℕ) :
    u k ≤ η ^ k * u 0 + ∑ l ∈ Finset.range k, η ^ (k - 1 - l) * w l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ l ∈ Finset.range (k + 1), η ^ ((k + 1) - 1 - l) * w l =
        η * (∑ l ∈ Finset.range k, η ^ (k - 1 - l) * w l) + w k := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
        have hlk : l < k := Finset.mem_range.mp hl
        rw [show k - l = (k - 1 - l) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum]; have hpow : η ^ (k + 1) * u 0 = η * (η ^ k * u 0) := by rw [pow_succ']; ring
    linarith [mul_le_mul_of_nonneg_left ih hη₀, hrec k]

private lemma tail_bound_of_contractive_rec {η : ℝ} (C : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hC : 0 ≤ C) (b : ℕ → ℝ) (hb₀ : 0 ≤ b 0) (hrec : ∀ m, b (m + 1) ≤ η * b m + C) (m : ℕ) :
    b m ≤ b 0 + C * (1 - η)⁻¹ := by
  have hgeom : ∑ l ∈ Finset.range m, η ^ (m - 1 - l) ≤ (1 - η)⁻¹ := by
    rw [Finset.sum_range_reflect (fun l ↦ η ^ l) m, ← one_div, le_div_iff₀ (sub_pos.mpr hη₁)]
    have hmul : (∑ l ∈ Finset.range m, η ^ l) * (1 - η) = 1 - η ^ m := by
      have := geom_sum_mul_neg η m; linarith
    linarith [pow_nonneg hη₀ m]
  have hun := unroll_contractive_rec hη₀ (w := fun _ ↦ C) hrec m
  have hsum : ∑ l ∈ Finset.range m, η ^ (m - 1 - l) * C ≤ C * (1 - η)⁻¹ := by
    rw [← Finset.sum_mul, mul_comm C]; exact mul_le_mul_of_nonneg_right hgeom hC
  calc b m ≤ η ^ m * b 0 + ∑ l ∈ Finset.range m, η ^ (m - 1 - l) * C := hun
    _ ≤ 1 * b 0 + C * (1 - η)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right (pow_le_one₀ hη₀ hη₁.le) hb₀) hsum
    _ = b 0 + C * (1 - η)⁻¹ := by rw [one_mul]

private lemma ratio_div_step_le {ρ D c : ℝ} (hD : 0 ≤ D) {β e : ℕ → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (he_nn : ∀ j, 0 ≤ e j)
    (hrec : ∀ j, e (j + 1) ≤ ρ * e j + D * β j) (j : ℕ)
    (hr1 : ρ * (β j / β (j + 1)) ≤ c) (hr2 : β j / β (j + 1) ≤ 2) :
    e (j + 1) / β (j + 1) ≤ c * (e j / β j) + 2 * D := by
  calc e (j + 1) / β (j + 1) ≤ (ρ * e j + D * β j) / β (j + 1) :=
        div_le_div_of_nonneg_right (hrec j) (hβ_pos _).le
    _ = (ρ * (β j / β (j + 1))) * (e j / β j) + D * (β j / β (j + 1)) := by
        field_simp [(hβ_pos j).ne', (hβ_pos (j + 1)).ne']
    _ ≤ c * (e j / β j) + 2 * D := add_le_add
        (mul_le_mul_of_nonneg_right hr1 (div_nonneg (he_nn j) (hβ_pos j).le))
        (by rw [mul_comm (2 : ℝ) D]; exact mul_le_mul_of_nonneg_left hr2 hD)

private lemma ratio_tail_sq_bound {η D A : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hD : 0 ≤ D)
    {β e : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (he_nn : ∀ k, 0 ≤ e k) (K : ℕ)
    (hhead : ∀ j ≤ K, e j / β j ≤ A)
    (htail_step : ∀ m, e (K + m + 1) / β (K + m + 1) ≤ η * (e (K + m) / β (K + m)) + 2 * D)
    (k : ℕ) : e k ^ 2 ≤ (A + 2 * D * (1 - η)⁻¹) ^ 2 * (β k) ^ 2 := by
  have ha_nn (j : ℕ) : 0 ≤ e j / β j := div_nonneg (he_nn j) (hβ_pos j).le
  have hle : e k / β k ≤ A + 2 * D * (1 - η)⁻¹ := by
    rcases le_or_gt k K with hle | hgt
    · exact (hhead k hle).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt.le; rw [hm]
      have htail := tail_bound_of_contractive_rec (2 * D) hη₀ hη₁ (by linarith)
        (fun j ↦ e (K + j) / β (K + j)) (ha_nn K)
        (fun j ↦ by simpa [add_assoc] using htail_step j) m
      have hK0 : e (K + 0) / β (K + 0) = e K / β K := by simp
      linarith [hhead K le_rfl]
  have hsq := pow_le_pow_left₀ (ha_nn k) hle 2
  rwa [div_pow, div_le_iff₀ (sq_pos_of_pos (hβ_pos k))] at hsq

/-- Asymptotic step-ratio dominance: if `0 ≤ ρ < 1`, `0 ≤ D`, `0 < β k`, `β (k + 1) / β k → 1`,
and `0 ≤ e k` satisfies `e (k + 1) ≤ ρ * e k + D * β k`, then
`∃ C > 0, ∀ k, e k ^ 2 ≤ C * β k ^ 2`. -/
theorem exists_sq_le_mul_sq_of_ratio_tendsto_one {ρ D : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hD : 0 ≤ D) {β e : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    (hβ_ratio : Tendsto (fun k ↦ β (k + 1) / β k) atTop (nhds 1))
    (he_nn : ∀ k, 0 ≤ e k) (hrec : ∀ k, e (k + 1) ≤ ρ * e k + D * β k) :
    ∃ C > 0, ∀ k, e k ^ 2 ≤ C * (β k) ^ 2 := by
  have hinv_tend : Tendsto (fun k ↦ β k / β (k + 1)) atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hβ_ratio.inv₀ one_ne_zero
  let η : ℝ := (1 + ρ) / 2
  have hη₀ : 0 ≤ η := by dsimp [η]; linarith
  have hη₁ : η < 1 := by dsimp [η]; linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((hinv_tend.const_mul ρ).eventually
    (gt_mem_nhds (by simpa [mul_one] using (by dsimp [η]; linarith : ρ < η))))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hinv_tend.eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let K : ℕ := max K₁ K₂
  let A : ℝ := (Finset.range (K + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ fun k ↦ e k / β k
  let B : ℝ := A + 2 * D * (1 - η)⁻¹
  have hhead : ∀ j ≤ K, e j / β j ≤ A := fun j hj ↦
    Finset.le_sup' (fun m ↦ e m / β m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨max 1 (B ^ 2), by positivity, fun k ↦ ?_⟩
  have hbd := ratio_tail_sq_bound hη₀ hη₁ hD hβ_pos he_nn K hhead
    (fun m ↦ ratio_div_step_le hD hβ_pos he_nn hrec (K + m)
      (hK₁ (K + m) ((le_max_left K₁ K₂).trans (Nat.le_add_right K m))).le
      (hK₂ (K + m) ((le_max_right K₁ K₂).trans (Nat.le_add_right K m))).le) k
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Uniform explicit-constant step bound for `β k = β₀ / (k + 1 : ℝ) ^ p` (`p ≤ 1`, `0 < β₀`),
with `C > 0` depending only on `(ρ, p, M₀)` (independent of `D`, `β₀`, and network size). -/
theorem exists_sq_le_mul_sq_of_rpow_stepsize {ρ p M₀ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₁ : p ≤ 1) (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ {D β₀ : ℝ} {e : ℕ → ℝ}, 0 ≤ D → 0 < β₀ → (∀ k, 0 ≤ e k) →
      e 0 ≤ M₀ * D * β₀ →
      (∀ k, e (k + 1) ≤ ρ * e k + D * (β₀ / ((k : ℝ) + 1) ^ p)) →
      ∀ k, e k ^ 2 ≤ C * D ^ 2 * (β₀ / ((k : ℝ) + 1) ^ p) ^ 2 := by
  let K : ℕ := ⌈(2 * ρ) / (1 - ρ)⌉₊
  let C₀ : ℝ := (2 : ℝ) ^ K * (M₀ + 2) + 4 / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, fun {D β₀ e} hD hβ₀ he_nn he0 hrec k ↦ ?_⟩
  let β : ℕ → ℝ := fun j ↦ β₀ / ((j : ℝ) + 1) ^ p
  let a : ℕ → ℝ := fun j ↦ e j / β j
  have hβ_pos (j : ℕ) : 0 < β j := div_pos hβ₀ (Real.rpow_pos_of_pos (by positivity) p)
  have ha_nn (j : ℕ) : 0 ≤ a j := div_nonneg (he_nn j) (hβ_pos j).le
  have hratio (j : ℕ) : β j / β (j + 1) ≤ 1 + 1 / ((j : ℝ) + 1) := by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hratio_eq : β j / β (j + 1) = (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ p := by
      simp only [β]; push_cast
      have hdiv : (β₀ / ((j : ℝ) + 1) ^ p) / (β₀ / ((j : ℝ) + 1 + 1) ^ p) =
          ((j : ℝ) + 2) ^ p / ((j : ℝ) + 1) ^ p := by
        rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]; field_simp [hβ₀.ne']
      rw [hdiv, ← Real.div_rpow (by positivity) hj1.le p]
    have hbase : 1 ≤ ((j : ℝ) + 2) / ((j : ℝ) + 1) := by rw [one_le_div hj1]; linarith
    rw [hratio_eq]
    exact (Real.rpow_le_self_of_one_le hbase hp₁).trans_eq (by field_simp [hj1.ne']; ring)
  have hratio_le_two (j : ℕ) : β j / β (j + 1) ≤ 2 := by
    have h1j : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ j by positivity]
    linarith [hratio j]
  have hstep_all (j : ℕ) : a (j + 1) ≤ 2 * a j + 2 * D :=
    ratio_div_step_le hD hβ_pos he_nn hrec j
      ((mul_le_mul_of_nonneg_left (hratio_le_two j) hρ₀).trans (by linarith)) (hratio_le_two j)
  have ha0 : a 0 ≤ M₀ * D := by
    have hβ0_eq : β 0 = β₀ := by simp [β]
    rw [show a 0 = e 0 / β 0 from rfl, hβ0_eq, div_le_iff₀ hβ₀]; exact he0
  have ha_head (j : ℕ) (hj : j ≤ K) : a j ≤ (2 : ℝ) ^ K * (M₀ + 2) * D := by
    have hsum2 : ∑ l ∈ Finset.range j, (2 : ℝ) ^ (j - 1 - l) ≤ (2 : ℝ) ^ j := by
      rw [Finset.sum_range_reflect (fun l ↦ (2 : ℝ) ^ l) j, geom_sum_eq (by norm_num)]
      norm_num
    have hsum_w :
        ∑ l ∈ Finset.range j, (2 : ℝ) ^ (j - 1 - l) * (2 * D) ≤ (2 : ℝ) ^ j * (2 * D) := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum2 (by positivity)
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj
    calc a j ≤ (2 : ℝ) ^ j * a 0 + ∑ l ∈ Finset.range j, (2 : ℝ) ^ (j - 1 - l) * (2 * D) :=
          unroll_contractive_rec (by norm_num) (w := fun _ ↦ 2 * D) hstep_all j
      _ ≤ (2 : ℝ) ^ j * (M₀ * D) + (2 : ℝ) ^ j * (2 * D) :=
            add_le_add (mul_le_mul_of_nonneg_left ha0 (by positivity)) hsum_w
      _ = (2 : ℝ) ^ j * (M₀ + 2) * D := by ring
      _ ≤ (2 : ℝ) ^ K * (M₀ + 2) * D :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hD
  let η : ℝ := (1 + ρ) / 2
  have hη₀ : 0 ≤ η := by dsimp [η]; linarith
  have hη₁ : η < 1 := by dsimp [η]; linarith
  have hstep_tail (m : ℕ) : a (K + m + 1) ≤ η * a (K + m) + 2 * D := by
    have hK_ceil : (2 * ρ) / (1 - ρ) ≤ ((K + m : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right K m)
    have hmul : 2 * ρ ≤ ((K + m : ℕ) : ℝ) * (1 - ρ) := (div_le_iff₀ h1ρ).mp hK_ceil
    have hdiv : ρ / (((K + m : ℕ) : ℝ) + 1) ≤ (1 - ρ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hr1 : ρ * (β (K + m) / β (K + m + 1)) ≤ η :=
      (mul_le_mul_of_nonneg_left (hratio (K + m)) hρ₀).trans (by
        have h' : ρ * (1 + 1 / (((K + m : ℕ) : ℝ) + 1)) ≤ η := by
          calc ρ * (1 + 1 / (((K + m : ℕ) : ℝ) + 1)) =
                ρ + ρ / (((K + m : ℕ) : ℝ) + 1) := by ring
            _ ≤ ρ + (1 - ρ) / 2 := by linarith
            _ = η := by dsimp [η]; ring
        simpa [Nat.cast_add] using h')
    exact ratio_div_step_le hD hβ_pos he_nn hrec (K + m) hr1 (hratio_le_two (K + m))
  have hbd := ratio_tail_sq_bound hη₀ hη₁ hD hβ_pos he_nn K ha_head hstep_tail k
  have h1η_inv : (1 - η)⁻¹ = 2 / (1 - ρ) := by
    rw [show 1 - η = (1 - ρ) / 2 from by dsimp [η]; ring, inv_div]
  have hC0 : (2 : ℝ) ^ K * (M₀ + 2) * D + 2 * D * (1 - η)⁻¹ = C₀ * D := by
    rw [h1η_inv]; simp only [C₀]; ring
  rw [hC0, mul_pow] at hbd; simpa [β] using hbd

end ContractiveRecurrence

/-! ### 5. Concrete Network Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Uniform `3`-agent complete-graph mixing matrix `W₃` with entries `1 / 3`. -/
noncomputable def cycleThreeUniformMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 3

theorem cycleThreeUniformMatrix_eq_completeConsensus :
    cycleThreeUniformMatrix = completeConsensus (Fin 3) := by
  ext i j; simp [cycleThreeUniformMatrix, completeConsensus_apply]

/-- `Matrix.cycleThreeUniformMatrix` is a connected mixing matrix. -/
theorem isConnectedMixingMatrix_cycleThreeUniformMatrix :
    IsConnectedMixingMatrix cycleThreeUniformMatrix := by
  refine ⟨by ext i j; simp [cycleThreeUniformMatrix], ?_,
    fun i ↦ by simp [cycleThreeUniformMatrix]; norm_num, ⟨fun i j ↦ ?_⟩⟩
  · rw [cycleThreeUniformMatrix_eq_completeConsensus]
    exact PaperLib.Matrix.completeConsensus_mem_doublyStochastic
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact SimpleGraph.Adj.reachable
        (offDiagSupportGraph_adj.mpr ⟨hij, Or.inl (by simp [cycleThreeUniformMatrix])⟩)

/-- The uniform `3`-agent mixing matrix has zero second singular value (`mixingSigma2 = 0`). -/
theorem mixingSigma2_cycleThreeUniformMatrix : mixingSigma2 cycleThreeUniformMatrix = 0 := by
  rw [mixingSigma2_def, cycleThreeUniformMatrix_eq_completeConsensus, sub_self, spectralNorm_zero]

/-- Non-uniform `3`-agent ring mixing matrix `W₃'` (diagonal `1 / 2`, off-diagonal `1 / 4`). -/
noncomputable def ringThreeNonUniformMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4

/-- `Matrix.ringThreeNonUniformMatrix` is a connected mixing matrix. -/
theorem isConnectedMixingMatrix_ringThreeNonUniformMatrix :
    IsConnectedMixingMatrix ringThreeNonUniformMatrix := by
  refine ⟨by ext i j; simp [ringThreeNonUniformMatrix, eq_comm], ?_,
    fun i ↦ by simp [ringThreeNonUniformMatrix]; norm_num, ⟨fun i j ↦ ?_⟩⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by dsimp [ringThreeNonUniformMatrix]; split_ifs <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [ringThreeNonUniformMatrix, Fin.sum_univ_three] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [ringThreeNonUniformMatrix, Fin.sum_univ_three] <;> norm_num⟩
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact SimpleGraph.Adj.reachable
        (offDiagSupportGraph_adj.mpr ⟨hij, Or.inl (by simp [ringThreeNonUniformMatrix, hij])⟩)

/-- For any nontrivial finite index type `ι`, `spectralNorm (consensusProjMatrix ι) = 1`. -/
theorem spectralNorm_consensusProjMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    spectralNorm (consensusProjMatrix ι) = 1 := by
  let P := consensusProjMatrix ι
  have hsq : spectralNorm P = spectralNorm P ^ 2 := by
    rw [← spectralNorm_transpose_mul_self P, transpose_consensusProjMatrix,
      consensusProjMatrix_mul_self]
  exact mul_left_cancel₀ (mt (spectralNorm_eq_zero_iff P).mp (consensusProjMatrix_ne_zero ι))
    (by linarith [sq (spectralNorm P)])

/-- `Matrix.ringThreeNonUniformMatrix` has exact contraction rate `mixingSigma2 = 1 / 4 < 1`. -/
theorem mixingSigma2_ringThreeNonUniformMatrix :
    mixingSigma2 ringThreeNonUniformMatrix = 1 / 4 ∧
      mixingSigma2 ringThreeNonUniformMatrix < 1 := by
  have hdiff : ringThreeNonUniformMatrix - completeConsensus (Fin 3) =
      (1 / 4 : ℝ) • consensusProjMatrix (Fin 3) := by
    ext i j; simp only [Matrix.sub_apply, ringThreeNonUniformMatrix, of_apply,
      completeConsensus_apply, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
      consensusProjMatrix_apply]; split_ifs <;> norm_num
  have hval : mixingSigma2 ringThreeNonUniformMatrix = 1 / 4 := by
    rw [mixingSigma2_def, hdiff, spectralNorm_smul, spectralNorm_consensusProjMatrix]; norm_num
  exact ⟨hval, by linarith⟩

/-- Disconnected `4 × 4` block-diagonal symmetric doubly stochastic matrix with diagonal `1 / 2`. -/
noncomputable def blockDiagFourMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.1 < 2 ↔ j.1 < 2) then 1 / 2 else 0

private lemma lt_two_of_reachable_blockDiagFourMatrix {u v : Fin 4}
    (hr : (offDiagSupportGraph blockDiagFourMatrix).Reachable u v) : u.1 < 2 → v.1 < 2 := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => exact id
  | @cons a b c hab _ ih =>
    intro ha; apply ih
    rcases (offDiagSupportGraph_adj.mp hab).2 with hne | hne <;>
      (dsimp [blockDiagFourMatrix] at hne; split_ifs at hne with h)
    · exact h.mp ha
    · exact absurd rfl hne
    · exact h.mpr ha
    · exact absurd rfl hne

/-- Disconnection sharpness: `Matrix.blockDiagFourMatrix` fails connectedness. -/
theorem not_isConnectedMixingMatrix_blockDiagFourMatrix :
    blockDiagFourMatrix.IsSymm ∧ blockDiagFourMatrix ∈ doublyStochastic ℝ (Fin 4) ∧
      (∀ i, 0 < blockDiagFourMatrix i i ∧ blockDiagFourMatrix i i < 1) ∧
      ¬ IsConnectedMixingMatrix blockDiagFourMatrix := by
  refine ⟨by ext i j; simp [blockDiagFourMatrix, iff_comm], ?_,
    fun i ↦ by simp [blockDiagFourMatrix]; norm_num, fun hW ↦
    absurd (lt_two_of_reachable_blockDiagFourMatrix (hW.connected 0 2) (by norm_num)) (by norm_num)⟩
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by dsimp [blockDiagFourMatrix]; split_ifs <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [blockDiagFourMatrix, Fin.sum_univ_four] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [blockDiagFourMatrix, Fin.sum_univ_four] <;> norm_num⟩

/-- For any doubly stochastic matrix `W` on a finite type, `mixingSigma2 W ≤ 1`. -/
theorem mixingSigma2_le_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) : mixingSigma2 W ≤ 1 := by
  have hP : consensusProjMatrix ι = 1 - completeConsensus ι := by
    rw [completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]
  have hmul : W * consensusProjMatrix ι = W - completeConsensus ι := by
    rw [hP, mul_sub, Matrix.mul_one, mul_completeConsensus_of_mem_doublyStochastic hW]
  have hP_le : spectralNorm (consensusProjMatrix ι) ≤ 1 := by
    have hsq : spectralNorm (consensusProjMatrix ι) = spectralNorm (consensusProjMatrix ι) ^ 2 := by
      rw [← spectralNorm_transpose_mul_self, transpose_consensusProjMatrix,
        consensusProjMatrix_mul_self]
    by_cases h0 : spectralNorm (consensusProjMatrix ι) = 0
    · linarith
    · exact (mul_left_cancel₀ h0 (by linarith [sq (spectralNorm (consensusProjMatrix ι))])).symm.le
  rw [mixingSigma2_def, ← hmul]
  exact (spectralNorm_mul_le _ _).trans (by
    calc spectralNorm W * spectralNorm (consensusProjMatrix ι) ≤ 1 * 1 :=
          mul_le_mul (spectralNorm_le_one_of_mem_doublyStochastic hW) hP_le
            (spectralNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1)

/-- Disconnection sharpness: `Matrix.blockDiagFourMatrix` satisfies `mixingSigma2 = 1`. -/
theorem mixingSigma2_blockDiagFourMatrix : mixingSigma2 blockDiagFourMatrix = 1 := by
  refine le_antisymm (mixingSigma2_le_one_of_mem_doublyStochastic
    not_isConnectedMixingMatrix_blockDiagFourMatrix.2.1) ?_
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ if i.1 < 2 then 1 else -1
  have hx_norm_sq : ‖x‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
  have hx_norm : ‖x‖ = 2 := by nlinarith [norm_nonneg x]
  have hJx : (completeConsensus (Fin 4)).toEuclideanLin x = 0 := by
    ext i; simp [toLpLin_apply, completeConsensus_mulVec_apply,
      show ∑ i, x i = 0 from by simp [x, Fin.sum_univ_four]]
  have hWx : blockDiagFourMatrix.toEuclideanLin x = x := by
    ext i; fin_cases i <;>
      (simp [x, blockDiagFourMatrix, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
       norm_num)
  have hAx : (blockDiagFourMatrix - completeConsensus (Fin 4)).toEuclideanLin x = x := by
    ext i; have hJi : ((completeConsensus (Fin 4)).toEuclideanLin x) i = 0 := by rw [hJx]; rfl
    have hWi : (blockDiagFourMatrix.toEuclideanLin x) i = x i := by rw [hWx]
    simp only [toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply] at hJi hWi ⊢; linarith
  have hle :=
    norm_toEuclideanLin_le_spectralNorm (blockDiagFourMatrix - completeConsensus (Fin 4)) x
  rw [hAx, ← mixingSigma2_def, hx_norm] at hle; linarith
end Witnesses
end Matrix
