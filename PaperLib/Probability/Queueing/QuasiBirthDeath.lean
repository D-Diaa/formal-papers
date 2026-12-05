module

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Quasi-Birth-and-Death Processes, Duality, Resolvent Calculus, and Logarithmic Reduction

Algebraic and analytic theory of homogeneous continuous-time quasi-birth-and-death (QBD) processes
on $\mathbb{N} \times \Phi$ (Latouche--Ramaswami 1999): block-tridiagonal generators, two-region
block-diagonal decompositions, Neuts' rate matrix $R$, auxiliary matrix $U$, first-passage matrix
$G$, exact matrix-geometric global balance, $R$--$U$--$G$ duality, sub-block ratios, rank-one
projection resolvents, matrix resolvent differentiation, and the logarithmic reduction (LR)
algorithm with explicit partial sums $G_n$.

## Main declarations

* `qbdGen`, `qbdGen_nonneg_of_ne`, `hasSum_qbdGen_right_of_conservative`, `fromBlocks_zero_pow`,
  `fromBlocks_zero_inv`, `twoRegionB`, `twoRegionBlockDiag`, `twoRegionPosInd`, `twoRegionNegInd`.
* `IsRateMatrix`, `IsDualMatrixG`, `qbdAuxUOfR`, `qbdAuxUOfG`, `qbdMatrixGeomVec`,
  `isRateMatrix_fromBlocks_zero_iff`, `isDualMatrixG_fromBlocks_zero_iff`,
  `hasSum_qbdMatrixGeomVec_mul_qbdGen`, `hasSum_qbdMatrixGeomVec_dotProduct`,
  `isRateMatrix_of_isDualMatrixG`, `isDualMatrixG_of_isRateMatrix`.
* `subBlockMass`, `subBlockRatio`, `fromBlocks_zero_totalMass_eq`,
  `twoRegion_posMass_eq_subBlockRatio`, `rankOneProj`, `inv_one_sub_smul_rankOneProj`.
* `hasDerivAt_matrix_iff_entrywise`, `hasDerivAt_matrix_inv`, `hasDerivAt_inv_one_sub`,
  `hasDerivAt_vecMul_inv_one_sub_dotProduct`, `vecMul_inv_one_sub_dotProduct_deriv_eq_zero`.
* `lrInit`, `lrMid`, `lrStep`, `lrSeq`, `lrH`, `lrL`, `lrM`, `lrProdT`, `lrPartialSumG`,
  `lrSeq_quadratic_invariant`, `sub_lrPartialSumG_eq`, `lrPartialSumG_le_of_nonneg`.
-/

public section

namespace ProbabilityTheory
open Filter Finset Matrix Topology

section QbdGenerator
variable {Φ : Type*} (B A₀ A₁ A₂ : Matrix Φ Φ ℝ)

/-- Block-tridiagonal continuous-time QBD generator kernel $Q$ on $\mathbb{N} \times \Phi$. -/
@[expose] def qbdGen (x y : ℕ × Φ) : ℝ :=
  if x.1 = 0 ∧ y.1 = 0 then B x.2 y.2 else if y.1 = x.1 + 1 then A₀ x.2 y.2
  else if x.1 = y.1 then A₁ x.2 y.2 else if x.1 = y.1 + 1 then A₂ x.2 y.2 else 0

lemma qbdGen_def (x y : ℕ × Φ) : qbdGen B A₀ A₁ A₂ x y =
    if x.1 = 0 ∧ y.1 = 0 then B x.2 y.2 else if y.1 = x.1 + 1 then A₀ x.2 y.2
    else if x.1 = y.1 then A₁ x.2 y.2 else if x.1 = y.1 + 1 then A₂ x.2 y.2 else 0 := rfl

@[simp, grind =] lemma qbdGen_zero_zero (i j : Φ) : qbdGen B A₀ A₁ A₂ (0, i) (0, j) = B i j := by
  simp only [qbdGen_def, and_self, ↓reduceIte]

@[simp, grind =] lemma qbdGen_succ_succ (n : ℕ) (i j : Φ) :
    qbdGen B A₀ A₁ A₂ (n + 1, i) (n + 1, j) = A₁ i j := by
  simp only [qbdGen_def, Nat.succ_ne_zero, false_and, ↓reduceIte, show n + 1 ≠ n + 1 + 1 by omega]

@[simp, grind =] lemma qbdGen_up (n : ℕ) (i j : Φ) :
    qbdGen B A₀ A₁ A₂ (n, i) (n + 1, j) = A₀ i j := by
  simp only [qbdGen_def, Nat.succ_ne_zero, and_false, ↓reduceIte]

@[simp, grind =] lemma qbdGen_down (n : ℕ) (i j : Φ) :
    qbdGen B A₀ A₁ A₂ (n + 1, i) (n, j) = A₂ i j := by
  simp only [qbdGen_def, Nat.succ_ne_zero, false_and, ↓reduceIte,
    show n ≠ n + 1 + 1 by omega, show n + 1 ≠ n by omega]

/-- Entries of `ProbabilityTheory.qbdGen` vanish whenever $|n - m| > 1$. -/
@[grind =] lemma qbdGen_zero_of_abs_gt_one {n m : ℕ} (hnm : 1 < |(n : ℤ) - (m : ℤ)|) (i j : Φ) :
    qbdGen B A₀ A₁ A₂ (n, i) (m, j) = 0 := by
  rw [lt_abs] at hnm
  simp only [qbdGen_def, show ¬ (n = 0 ∧ m = 0) by omega, show m ≠ n + 1 by omega,
    show n ≠ m by omega, show n ≠ m + 1 by omega, ↓reduceIte]

/-- Off-diagonal nonnegativity of `ProbabilityTheory.qbdGen`. -/
theorem qbdGen_nonneg_of_ne {B A₀ A₁ A₂ : Matrix Φ Φ ℝ} (hB : ∀ i j, i ≠ j → 0 ≤ B i j)
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : ∀ i j, i ≠ j → 0 ≤ A₁ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    {x y : ℕ × Φ} (hxy : x ≠ y) : 0 ≤ qbdGen B A₀ A₁ A₂ x y := by
  rcases x with ⟨n, i⟩; rcases y with ⟨m, j⟩; rw [qbdGen_def]
  split_ifs with h1 h2 h3 h4
  · exact hB i j fun hij ↦ hxy (by cases h1.1; cases h1.2; cases hij; rfl)
  · exact hA₀ i j
  · exact hA₁ i j fun hij ↦ hxy (by cases h3; cases hij; rfl)
  · exact hA₂ i j
  · exact le_rfl

private lemma hasSum_prod_levels [Fintype Φ] (f : ℕ × Φ → ℝ) (ls : Finset ℕ)
    (hf : ∀ x : ℕ × Φ, x.1 ∉ ls → f x = 0) : HasSum f (∑ m ∈ ls, ∑ j : Φ, f (m, j)) := by
  classical
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
    (s := ls ×ˢ (univ : Finset Φ)) fun x hx ↦ hf x fun hm ↦ hx (mem_product.mpr ⟨hm, mem_univ _⟩)
  rwa [sum_product] at hs

/-- Row sum of `ProbabilityTheory.qbdGen` from boundary level `0`. -/
theorem hasSum_qbdGen_right_zero [Fintype Φ] (B A₀ A₁ A₂ : Matrix Φ Φ ℝ) (i : Φ) :
    HasSum (qbdGen B A₀ A₁ A₂ (0, i)) (((B + A₀) *ᵥ (1 : Φ → ℝ)) i) := by
  have hs := hasSum_prod_levels (qbdGen B A₀ A₁ A₂ (0, i)) {0, 1} fun y hy ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hy
    exact qbdGen_zero_of_abs_gt_one B A₀ A₁ A₂ (n := 0) (m := y.1)
      (lt_abs.mpr (Or.inr (by omega))) i y.2
  rw [sum_pair (by omega)] at hs
  simpa only [qbdGen_zero_zero, qbdGen_up, mulVec, dotProduct, Matrix.add_apply, Pi.one_apply,
    mul_one, sum_add_distrib] using hs

/-- Row sum of `ProbabilityTheory.qbdGen` from an interior level `n + 1`. -/
theorem hasSum_qbdGen_right_succ [Fintype Φ] (B A₀ A₁ A₂ : Matrix Φ Φ ℝ) (n : ℕ) (i : Φ) :
    HasSum (qbdGen B A₀ A₁ A₂ (n + 1, i)) (((A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ)) i) := by
  have hs := hasSum_prod_levels (qbdGen B A₀ A₁ A₂ (n + 1, i)) {n + 2, n + 1, n} fun y hy ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hy
    exact qbdGen_zero_of_abs_gt_one B A₀ A₁ A₂ (n := n + 1) (m := y.1)
      (lt_abs.mpr (by omega)) i y.2
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; omega),
    sum_pair (by omega), ← add_assoc] at hs
  simpa only [qbdGen_up, qbdGen_succ_succ, qbdGen_down, mulVec, dotProduct, Matrix.add_apply,
    Pi.one_apply, mul_one, sum_add_distrib] using hs

/-- **Row-Sum Conservativity**: $(B + A_0)\mathbf{1} = 0$ and $(A_0 + A_1 + A_2)\mathbf{1} = 0$
imply every row of `qbdGen` sums to $0$. -/
theorem hasSum_qbdGen_right_of_conservative [Fintype Φ] {B A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hB : (B + A₀) *ᵥ (1 : Φ → ℝ) = 0) (hA : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0) (x : ℕ × Φ) :
    HasSum (qbdGen B A₀ A₁ A₂ x) 0 := by
  rcases x with ⟨_ | n, i⟩
  · simpa only [hB, Pi.zero_apply] using hasSum_qbdGen_right_zero B A₀ A₁ A₂ i
  · simpa only [hA, Pi.zero_apply] using hasSum_qbdGen_right_succ B A₀ A₁ A₂ n i
end QbdGenerator

section BlockDiagonal
/-- Powers of a heterogeneous block-diagonal matrix on `ι₁ ⊕ ι₂`. -/
theorem fromBlocks_zero_pow {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) (k : ℕ) :
    (Matrix.fromBlocks M₁ 0 0 M₂) ^ k = Matrix.fromBlocks (M₁ ^ k) 0 0 (M₂ ^ k) := by
  induction k with
  | zero => exact fromBlocks_one.symm
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Blockwise inverse of an invertible heterogeneous block-diagonal matrix on `ι₁ ⊕ ι₂`. -/
theorem fromBlocks_zero_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsUnit M₁) (h₂ : IsUnit M₂) :
    (Matrix.fromBlocks M₁ 0 0 M₂)⁻¹ = Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M₁).mp h₁),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det M₂).mp h₂)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
end BlockDiagonal

section TwoRegionBlocks
variable {ι : Type*} (A₁P BMu BLam A₁N MP MN : Matrix ι ι ℝ)

/-- Boundary block $\begin{pmatrix} A_1^+ & B_\mu \\ B_\lambda & A_1^- \end{pmatrix}$ on
$\iota \oplus \iota$, specializing `Matrix.fromBlocks` to symmetric two-region phase spaces. -/
@[expose] def twoRegionB : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks A₁P BMu BLam A₁N

lemma twoRegionB_def : twoRegionB A₁P BMu BLam A₁N = Matrix.fromBlocks A₁P BMu BLam A₁N := rfl

@[simp, grind =] lemma twoRegionB_inl_inl (i j : ι) :
    twoRegionB A₁P BMu BLam A₁N (Sum.inl i) (Sum.inl j) = A₁P i j := rfl

@[simp, grind =] lemma twoRegionB_inl_inr (i j : ι) :
    twoRegionB A₁P BMu BLam A₁N (Sum.inl i) (Sum.inr j) = BMu i j := rfl

@[simp, grind =] lemma twoRegionB_inr_inl (i j : ι) :
    twoRegionB A₁P BMu BLam A₁N (Sum.inr i) (Sum.inl j) = BLam i j := rfl

@[simp, grind =] lemma twoRegionB_inr_inr (i j : ι) :
    twoRegionB A₁P BMu BLam A₁N (Sum.inr i) (Sum.inr j) = A₁N i j := rfl

@[simp, grind =] lemma twoRegionB_vecMul [Fintype ι] (vP vN : ι → ℝ) :
    Sum.elim vP vN ᵥ* twoRegionB A₁P BMu BLam A₁N =
      Sum.elim (vP ᵥ* A₁P + vN ᵥ* BLam) (vP ᵥ* BMu + vN ᵥ* A₁N) := by
  ext x; rcases x with j | j <;> simp [twoRegionB_def, vecMul, dotProduct]

@[simp, grind =] lemma twoRegionB_mulVec [Fintype ι] (vP vN : ι → ℝ) :
    twoRegionB A₁P BMu BLam A₁N *ᵥ Sum.elim vP vN =
      Sum.elim (A₁P *ᵥ vP + BMu *ᵥ vN) (BLam *ᵥ vP + A₁N *ᵥ vN) := by
  ext x; rcases x with i | i <;> simp [twoRegionB_def, mulVec, dotProduct]

/-- Block-diagonal matrix $\mathrm{diag}(M^+, M^-)$ on $\iota \oplus \iota$, specializing
`Matrix.fromBlocks` to symmetric two-region phase spaces. -/
@[expose] def twoRegionBlockDiag : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks MP 0 0 MN

lemma twoRegionBlockDiag_def : twoRegionBlockDiag MP MN = Matrix.fromBlocks MP 0 0 MN := rfl

@[simp, grind =] lemma twoRegionBlockDiag_inl_inl (i j : ι) :
    twoRegionBlockDiag MP MN (Sum.inl i) (Sum.inl j) = MP i j := rfl

@[simp, grind =] lemma twoRegionBlockDiag_inl_inr (i j : ι) :
    twoRegionBlockDiag MP MN (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =] lemma twoRegionBlockDiag_inr_inl (i j : ι) :
    twoRegionBlockDiag MP MN (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =] lemma twoRegionBlockDiag_inr_inr (i j : ι) :
    twoRegionBlockDiag MP MN (Sum.inr i) (Sum.inr j) = MN i j := rfl

@[simp, grind =] lemma twoRegionBlockDiag_inj {M₁ M₂ N₁ N₂ : Matrix ι ι ℝ} :
    twoRegionBlockDiag M₁ N₁ = twoRegionBlockDiag M₂ N₂ ↔ M₁ = M₂ ∧ N₁ = N₂ := by
  simp only [twoRegionBlockDiag_def, fromBlocks_inj, true_and]

@[simp, grind =] lemma twoRegionBlockDiag_zero :
    twoRegionBlockDiag (0 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ) = 0 := fromBlocks_zero

@[simp, grind =] lemma twoRegionBlockDiag_one [DecidableEq ι] :
    twoRegionBlockDiag (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) = 1 := fromBlocks_one

@[simp, grind =] lemma twoRegionBlockDiag_add (M₁ M₂ N₁ N₂ : Matrix ι ι ℝ) :
    twoRegionBlockDiag M₁ N₁ + twoRegionBlockDiag M₂ N₂ =
      twoRegionBlockDiag (M₁ + M₂) (N₁ + N₂) := by simp [twoRegionBlockDiag_def, fromBlocks_add]

@[simp, grind =] lemma twoRegionBlockDiag_sub (M₁ M₂ N₁ N₂ : Matrix ι ι ℝ) :
    twoRegionBlockDiag M₁ N₁ - twoRegionBlockDiag M₂ N₂ =
      twoRegionBlockDiag (M₁ - M₂) (N₁ - N₂) := by
  simp [sub_eq_add_neg, twoRegionBlockDiag_def, fromBlocks_neg, fromBlocks_add]

@[simp, grind =] lemma twoRegionBlockDiag_mul [Fintype ι] (M₁ M₂ N₁ N₂ : Matrix ι ι ℝ) :
    twoRegionBlockDiag M₁ N₁ * twoRegionBlockDiag M₂ N₂ =
      twoRegionBlockDiag (M₁ * M₂) (N₁ * N₂) := by
  simp [twoRegionBlockDiag_def, fromBlocks_multiply]

@[simp, grind =] lemma twoRegionBlockDiag_pow [Fintype ι] [DecidableEq ι] (k : ℕ) :
    twoRegionBlockDiag MP MN ^ k = twoRegionBlockDiag (MP ^ k) (MN ^ k) :=
  fromBlocks_zero_pow MP MN k

/-- A two-region block-diagonal matrix is invertible iff both diagonal blocks are. -/
@[simp, grind =] theorem twoRegionBlockDiag_isUnit_iff [Fintype ι] [DecidableEq ι] :
    IsUnit (twoRegionBlockDiag MP MN) ↔ IsUnit MP ∧ IsUnit MN := Matrix.isUnit_fromBlocks_zero₁₂

/-- Blockwise inverse of an invertible two-region block-diagonal matrix. -/
theorem twoRegionBlockDiag_inv [Fintype ι] [DecidableEq ι] {MP MN : Matrix ι ι ℝ}
    (hP : IsUnit MP) (hN : IsUnit MN) :
    (twoRegionBlockDiag MP MN)⁻¹ = twoRegionBlockDiag MP⁻¹ MN⁻¹ :=
  fromBlocks_zero_inv hP hN

@[simp, grind =] lemma twoRegionBlockDiag_vecMul [Fintype ι] (vP vN : ι → ℝ) :
    Sum.elim vP vN ᵥ* twoRegionBlockDiag MP MN = Sum.elim (vP ᵥ* MP) (vN ᵥ* MN) := by
  ext x; rcases x with j | j <;> simp [twoRegionBlockDiag_def, vecMul, dotProduct]

@[simp, grind =] lemma twoRegionBlockDiag_mulVec [Fintype ι] (vP vN : ι → ℝ) :
    twoRegionBlockDiag MP MN *ᵥ Sum.elim vP vN = Sum.elim (MP *ᵥ vP) (MN *ᵥ vN) := by
  ext x; rcases x with i | i <;> simp [twoRegionBlockDiag_def, mulVec, dotProduct]

/-- Indicator vector $\mathbf{1}_+$ of the positive region on $\iota \oplus \iota$. -/
@[expose] def twoRegionPosInd (ι : Type*) : ι ⊕ ι → ℝ := Sum.elim (1 : ι → ℝ) (0 : ι → ℝ)

/-- Indicator vector $\mathbf{1}_-$ of the negative region on $\iota \oplus \iota$. -/
@[expose] def twoRegionNegInd (ι : Type*) : ι ⊕ ι → ℝ := Sum.elim (0 : ι → ℝ) (1 : ι → ℝ)

@[simp, grind =] lemma twoRegionPosInd_inl (i : ι) : twoRegionPosInd ι (Sum.inl i) = 1 := rfl

@[simp, grind =] lemma twoRegionPosInd_inr (i : ι) : twoRegionPosInd ι (Sum.inr i) = 0 := rfl

@[simp, grind =] lemma twoRegionNegInd_inl (i : ι) : twoRegionNegInd ι (Sum.inl i) = 0 := rfl

@[simp, grind =] lemma twoRegionNegInd_inr (i : ι) : twoRegionNegInd ι (Sum.inr i) = 1 := rfl

@[simp, grind =] lemma twoRegionPosInd_add_twoRegionNegInd :
    twoRegionPosInd ι + twoRegionNegInd ι = (1 : ι ⊕ ι → ℝ) := by
  ext x; rcases x with i | i <;> simp

@[simp, grind =] lemma dotProduct_twoRegionPosInd [Fintype ι] (vP vN : ι → ℝ) :
    Sum.elim vP vN ⬝ᵥ twoRegionPosInd ι = vP ⬝ᵥ (1 : ι → ℝ) := by simp [dotProduct]

@[simp, grind =] lemma dotProduct_twoRegionNegInd [Fintype ι] (vP vN : ι → ℝ) :
    Sum.elim vP vN ⬝ᵥ twoRegionNegInd ι = vN ⬝ᵥ (1 : ι → ℝ) := by simp [dotProduct]
end TwoRegionBlocks

section AuxUDefs
variable {Φ : Type*} [Fintype Φ]
/-- Auxiliary censored generator $U_R = A_1 + R A_2$ determined by the rate matrix $R$. -/
@[expose] def qbdAuxUOfR (A₁ A₂ R : Matrix Φ Φ ℝ) : Matrix Φ Φ ℝ := A₁ + R * A₂

lemma qbdAuxUOfR_def (A₁ A₂ R : Matrix Φ Φ ℝ) : qbdAuxUOfR A₁ A₂ R = A₁ + R * A₂ := rfl

/-- Auxiliary censored generator $U_G = A_1 + A_0 G$ determined by the first-passage matrix $G$. -/
@[expose] def qbdAuxUOfG (A₀ A₁ G : Matrix Φ Φ ℝ) : Matrix Φ Φ ℝ := A₁ + A₀ * G

lemma qbdAuxUOfG_def (A₀ A₁ G : Matrix Φ Φ ℝ) : qbdAuxUOfG A₀ A₁ G = A₁ + A₀ * G := rfl
end AuxUDefs

section RateMatrixAndDuality
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- Neuts' algebraic continuous-time QBD quadratic rate-matrix equation $A_0 + R A_1 + R^2 A_2 = 0$.
This predicate asserts only the quadratic matrix equation itself, not entrywise nonnegativity or
minimality of $R$. -/
@[expose] def IsRateMatrix (A₀ A₁ A₂ R : Matrix Φ Φ ℝ) : Prop := A₀ + R * A₁ + R ^ 2 * A₂ = 0

@[simp, grind =] lemma isRateMatrix_iff {A₀ A₁ A₂ R : Matrix Φ Φ ℝ} :
    IsRateMatrix A₀ A₁ A₂ R ↔ A₀ + R * A₁ + R ^ 2 * A₂ = 0 := Iff.rfl

/-- Algebraic dual quadratic equation $A_2 + A_1 G + A_0 G^2 = 0$ for the first-passage matrix $G$.
This predicate asserts only the quadratic matrix equation itself, not entrywise nonnegativity,
stochasticity, or minimality of $G$. -/
@[expose] def IsDualMatrixG (A₀ A₁ A₂ G : Matrix Φ Φ ℝ) : Prop := A₂ + A₁ * G + A₀ * G ^ 2 = 0

@[simp, grind =] lemma isDualMatrixG_iff {A₀ A₁ A₂ G : Matrix Φ Φ ℝ} :
    IsDualMatrixG A₀ A₁ A₂ G ↔ A₂ + A₁ * G + A₀ * G ^ 2 = 0 := Iff.rfl

/-- Transpose duality between `IsRateMatrix` and `IsDualMatrixG`. -/
theorem isRateMatrix_iff_isDualMatrixG_transpose (A₀ A₁ A₂ R : Matrix Φ Φ ℝ) :
    IsRateMatrix A₀ A₁ A₂ R ↔ IsDualMatrixG A₂ᵀ A₁ᵀ A₀ᵀ Rᵀ := by
  rw [isRateMatrix_iff, isDualMatrixG_iff]; constructor <;> intro h
  · simpa only [transpose_add, transpose_mul, transpose_pow, transpose_zero] using
      congr_arg Matrix.transpose h
  · simpa only [transpose_add, transpose_mul, transpose_pow, transpose_transpose,
      transpose_zero] using congr_arg Matrix.transpose h

/-- Heterogeneous block-diagonal characterization of `IsRateMatrix` on `ι₁ ⊕ ι₂`. -/
theorem isRateMatrix_fromBlocks_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (A₀₁ A₁₁ A₂₁ R₁ : Matrix ι₁ ι₁ ℝ) (A₀₂ A₁₂ A₂₂ R₂ : Matrix ι₂ ι₂ ℝ) :
    IsRateMatrix (Matrix.fromBlocks A₀₁ 0 0 A₀₂) (Matrix.fromBlocks A₁₁ 0 0 A₁₂)
      (Matrix.fromBlocks A₂₁ 0 0 A₂₂) (Matrix.fromBlocks R₁ 0 0 R₂) ↔
      IsRateMatrix A₀₁ A₁₁ A₂₁ R₁ ∧ IsRateMatrix A₀₂ A₁₂ A₂₂ R₂ := by
  simp only [isRateMatrix_iff, fromBlocks_zero_pow, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_add, ← fromBlocks_zero, fromBlocks_inj,
    true_and]

/-- Heterogeneous block-diagonal characterization of `IsDualMatrixG` on `ι₁ ⊕ ι₂`. -/
theorem isDualMatrixG_fromBlocks_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (A₀₁ A₁₁ A₂₁ G₁ : Matrix ι₁ ι₁ ℝ) (A₀₂ A₁₂ A₂₂ G₂ : Matrix ι₂ ι₂ ℝ) :
    IsDualMatrixG (Matrix.fromBlocks A₀₁ 0 0 A₀₂) (Matrix.fromBlocks A₁₁ 0 0 A₁₂)
      (Matrix.fromBlocks A₂₁ 0 0 A₂₂) (Matrix.fromBlocks G₁ 0 0 G₂) ↔
      IsDualMatrixG A₀₁ A₁₁ A₂₁ G₁ ∧ IsDualMatrixG A₀₂ A₁₂ A₂₂ G₂ := by
  simp only [isDualMatrixG_iff, fromBlocks_zero_pow, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_add, ← fromBlocks_zero, fromBlocks_inj,
    true_and]

/-- Two-region block-diagonal characterization of `IsRateMatrix`. -/
theorem isRateMatrix_twoRegionBlockDiag_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀P A₁P A₂P RP A₀N A₁N A₂N RN : Matrix ι ι ℝ) :
    IsRateMatrix (twoRegionBlockDiag A₀P A₀N) (twoRegionBlockDiag A₁P A₁N)
      (twoRegionBlockDiag A₂P A₂N) (twoRegionBlockDiag RP RN) ↔
      IsRateMatrix A₀P A₁P A₂P RP ∧ IsRateMatrix A₀N A₁N A₂N RN :=
  isRateMatrix_fromBlocks_zero_iff A₀P A₁P A₂P RP A₀N A₁N A₂N RN

/-- Two-region block-diagonal characterization of `IsDualMatrixG`. -/
theorem isDualMatrixG_twoRegionBlockDiag_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀P A₁P A₂P GP A₀N A₁N A₂N GN : Matrix ι ι ℝ) :
    IsDualMatrixG (twoRegionBlockDiag A₀P A₀N) (twoRegionBlockDiag A₁P A₁N)
      (twoRegionBlockDiag A₂P A₂N) (twoRegionBlockDiag GP GN) ↔
      IsDualMatrixG A₀P A₁P A₂P GP ∧ IsDualMatrixG A₀N A₁N A₂N GN :=
  isDualMatrixG_fromBlocks_zero_iff A₀P A₁P A₂P GP A₀N A₁N A₂N GN

/-- Bridge to $M/\mathrm{Hypo}/1/\infty$: transpose of `hypoRateMatrix` satisfies `IsRateMatrix`. -/
theorem isRateMatrix_hypoRateMatrix_transpose {J : ℕ} [NeZero J] {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    IsRateMatrix (hypoQBDUpward J lam) (hypoQBDIntra lam μ) (hypoQBDDownward J μ)
      (hypoRateMatrix lam μ)ᵀ :=
  qbd_quadratic_hypoRateMatrix h.lam_pos h.mu_pos

/-- Matrix-geometric level vector $\alpha(n, j) = (\alpha_0 R^n)_j$ on $\mathbb{N} \times \Phi$. -/
@[expose] def qbdMatrixGeomVec (α₀ : Φ → ℝ) (R : Matrix Φ Φ ℝ) (x : ℕ × Φ) : ℝ :=
  (α₀ ᵥ* R ^ x.1) x.2

lemma qbdMatrixGeomVec_def (α₀ : Φ → ℝ) (R : Matrix Φ Φ ℝ) (x : ℕ × Φ) :
    qbdMatrixGeomVec α₀ R x = (α₀ ᵥ* R ^ x.1) x.2 := rfl

@[simp, grind =] lemma qbdMatrixGeomVec_zero (α₀ : Φ → ℝ) (R : Matrix Φ Φ ℝ) (j : Φ) :
    qbdMatrixGeomVec α₀ R (0, j) = α₀ j := by simp only [qbdMatrixGeomVec_def, pow_zero, vecMul_one]

@[simp, grind =] lemma qbdMatrixGeomVec_succ (α₀ : Φ → ℝ) (R : Matrix Φ Φ ℝ) (n : ℕ) (j : Φ) :
    qbdMatrixGeomVec α₀ R (n + 1, j) = (α₀ ᵥ* R ^ (n + 1)) j := rfl

/-- Boundary-level balance $\alpha_0 B + (\alpha_0 R) A_2 = 0$ in terms of `qbdMatrixGeomVec`. -/
theorem qbdMatrixGeomVec_balance_zero {B A₂ R : Matrix Φ Φ ℝ} {α₀ : Φ → ℝ}
    (hbound : α₀ ᵥ* (B + R * A₂) = 0) :
    (fun i ↦ qbdMatrixGeomVec α₀ R (0, i)) ᵥ* B +
      (fun i ↦ qbdMatrixGeomVec α₀ R (1, i)) ᵥ* A₂ = 0 := by
  have h0 : (fun i ↦ qbdMatrixGeomVec α₀ R (0, i)) = α₀ := by
    ext i; exact qbdMatrixGeomVec_zero α₀ R i
  have h1 : (fun i ↦ qbdMatrixGeomVec α₀ R (1, i)) = α₀ ᵥ* R := by
    ext i; simp only [qbdMatrixGeomVec_def, pow_one]
  rw [h0, h1, vecMul_vecMul, ← vecMul_add]; exact hbound

/-- Interior-level balance $(\alpha_0 R^n) A_0 + (\alpha_0 R^{n+1}) A_1 + (\alpha_0 R^{n+2}) A_2
= 0$. -/
theorem qbdMatrixGeomVec_balance_succ {A₀ A₁ A₂ R : Matrix Φ Φ ℝ} (hR : IsRateMatrix A₀ A₁ A₂ R)
    (α₀ : Φ → ℝ) (n : ℕ) :
    (α₀ ᵥ* R ^ n) ᵥ* A₀ + (α₀ ᵥ* R ^ (n + 1)) ᵥ* A₁ + (α₀ ᵥ* R ^ (n + 2)) ᵥ* A₂ = 0 := by
  calc (α₀ ᵥ* R ^ n) ᵥ* A₀ + (α₀ ᵥ* R ^ (n + 1)) ᵥ* A₁ + (α₀ ᵥ* R ^ (n + 2)) ᵥ* A₂
      = α₀ ᵥ* (R ^ n * (A₀ + R * A₁ + R ^ 2 * A₂)) := by
        simp only [vecMul_add, vecMul_vecMul, pow_succ R n, pow_add R n 2, Matrix.mul_add,
          Matrix.mul_assoc]
    _ = 0 := by rw [isRateMatrix_iff.mp hR, Matrix.mul_zero, vecMul_zero]

/-- **Exact Matrix-Geometric Global Balance**: $\sum_{x \in \mathbb{N} \times \Phi} \alpha(x)
Q(x, y) = 0$ entrywise for every $y \in \mathbb{N} \times \Phi$. -/
theorem hasSum_qbdMatrixGeomVec_mul_qbdGen {B A₀ A₁ A₂ R : Matrix Φ Φ ℝ}
    (hR : IsRateMatrix A₀ A₁ A₂ R) {α₀ : Φ → ℝ} (hbound : α₀ ᵥ* (B + R * A₂) = 0) (y : ℕ × Φ) :
    HasSum (fun x : ℕ × Φ ↦ qbdMatrixGeomVec α₀ R x * qbdGen B A₀ A₁ A₂ x y) 0 := by
  rcases y with ⟨_ | m, j⟩
  · have hs := hasSum_prod_levels
      (fun x : ℕ × Φ ↦ qbdMatrixGeomVec α₀ R x * qbdGen B A₀ A₁ A₂ x (0, j)) {0, 1} fun x hx ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [qbdGen_zero_of_abs_gt_one B A₀ A₁ A₂ (n := x.1) (m := 0)
          (lt_abs.mpr (Or.inl (by omega))), mul_zero]
    rw [sum_pair (by omega)] at hs
    have hval : (∑ i : Φ, qbdMatrixGeomVec α₀ R (0, i) * qbdGen B A₀ A₁ A₂ (0, i) (0, j)) +
        ∑ i : Φ, qbdMatrixGeomVec α₀ R (1, i) * qbdGen B A₀ A₁ A₂ (1, i) (0, j) = 0 := by
      simpa only [qbdGen_zero_zero, qbdGen_down, Pi.add_apply, Pi.zero_apply, vecMul,
        dotProduct] using congr_fun (qbdMatrixGeomVec_balance_zero (B := B) hbound) j
    rwa [hval] at hs
  · have hs := hasSum_prod_levels
      (fun x : ℕ × Φ ↦ qbdMatrixGeomVec α₀ R x * qbdGen B A₀ A₁ A₂ x (m + 1, j))
      {m, m + 1, m + 2} fun x hx ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [qbdGen_zero_of_abs_gt_one B A₀ A₁ A₂ (n := x.1) (m := m + 1)
          (lt_abs.mpr (by omega)), mul_zero]
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; omega),
      sum_pair (by omega), ← add_assoc] at hs
    have hval : (∑ i : Φ, qbdMatrixGeomVec α₀ R (m, i) * qbdGen B A₀ A₁ A₂ (m, i) (m + 1, j)) +
        (∑ i : Φ, qbdMatrixGeomVec α₀ R (m + 1, i) * qbdGen B A₀ A₁ A₂ (m + 1, i) (m + 1, j)) +
        ∑ i : Φ, qbdMatrixGeomVec α₀ R (m + 2, i) * qbdGen B A₀ A₁ A₂ (m + 2, i) (m + 1, j) =
        0 := by
      simpa only [qbdMatrixGeomVec_def, qbdGen_up, qbdGen_succ_succ, qbdGen_down, Pi.add_apply,
        Pi.zero_apply, vecMul, dotProduct] using congr_fun (qbdMatrixGeomVec_balance_succ hR α₀ m) j
    rwa [hval] at hs

/-- Level-summed linear functional: if $\mathrm{sp}(R) < 1$ and $(I - R) U = I$, then
$\sum_{n=0}^\infty (\alpha_0 R^n) \cdot v = (\alpha_0 U) \cdot v$. -/
theorem hasSum_qbdMatrixGeomVec_dotProduct {R U : Matrix Φ Φ ℝ} (hr : R.realSpectralRadius < 1)
    (hRU : (1 - R) * U = 1) (α₀ v : Φ → ℝ) :
    HasSum (fun n : ℕ ↦ (α₀ ᵥ* R ^ n) ⬝ᵥ v) ((α₀ ᵥ* U) ⬝ᵥ v) := by
  have hpow := Matrix.hasSum_pow_of_realSpectralRadius_lt_one hr hRU
  simpa only [vecMul, dotProduct] using hasSum_sum fun j _ ↦
    (hasSum_sum fun i _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp hpow i) j).mul_left (α₀ i)).mul_right (v j)

/-- Nonnegative specialization of `ProbabilityTheory.hasSum_qbdMatrixGeomVec_dotProduct`. -/
theorem hasSum_qbdMatrixGeomVec_dotProduct_of_nonneg {R U : Matrix Φ Φ ℝ} (hR : ∀ i j, 0 ≤ R i j)
    (hRU : (1 - R) * U = 1) (hU : ∀ i j, 0 ≤ U i j) (α₀ v : Φ → ℝ) :
    HasSum (fun n : ℕ ↦ (α₀ ᵥ* R ^ n) ⬝ᵥ v) ((α₀ ᵥ* U) ⬝ᵥ v) :=
  hasSum_qbdMatrixGeomVec_dotProduct
    (Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hR hRU hU) hRU α₀ v

section RugDuality
variable {A₀ A₁ A₂ R G W : Matrix Φ Φ ℝ}
/-- Factored rate-matrix identity $A_0 + R U_R = 0$ where $U_R = A_1 + R A_2$. -/
theorem IsRateMatrix.add_mul_qbdAuxUOfR (hR : IsRateMatrix A₀ A₁ A₂ R) :
    A₀ + R * qbdAuxUOfR A₁ A₂ R = 0 := by
  rw [qbdAuxUOfR_def, Matrix.mul_add, ← Matrix.mul_assoc, ← sq, ← add_assoc]; exact hR

/-- If `IsRateMatrix A₀ A₁ A₂ R` and $(-U_R) W = I$, then $R = A_0 W$. -/
theorem IsRateMatrix.eq_mul_of_neg_qbdAuxUOfR_mul_eq_one (hR : IsRateMatrix A₀ A₁ A₂ R)
    (hW : (-qbdAuxUOfR A₁ A₂ R) * W = 1) : R = A₀ * W := by
  have h1 : R * (-qbdAuxUOfR A₁ A₂ R) = A₀ := by
    rw [Matrix.mul_neg]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hR.add_mul_qbdAuxUOfR)
  calc R = R * ((-qbdAuxUOfR A₁ A₂ R) * W) := by rw [hW, Matrix.mul_one]
    _ = A₀ * W := by rw [← Matrix.mul_assoc, h1]

/-- If `IsRateMatrix A₀ A₁ A₂ R` and $W (-U_R) = I$, then $R = A_0 W$. -/
theorem IsRateMatrix.eq_mul_of_mul_neg_qbdAuxUOfR_eq_one (hR : IsRateMatrix A₀ A₁ A₂ R)
    (hW : W * (-qbdAuxUOfR A₁ A₂ R) = 1) : R = A₀ * W :=
  hR.eq_mul_of_neg_qbdAuxUOfR_mul_eq_one (mul_eq_one_comm.mp hW)

/-- Explicit inverse form $R = A_0 (-U_R)^{-1}$ when $-U_R$ is a unit. -/
theorem IsRateMatrix.eq_mul_inv_neg_qbdAuxUOfR (hR : IsRateMatrix A₀ A₁ A₂ R)
    (hu : IsUnit (-qbdAuxUOfR A₁ A₂ R)) : R = A₀ * (-qbdAuxUOfR A₁ A₂ R)⁻¹ :=
  hR.eq_mul_of_neg_qbdAuxUOfR_mul_eq_one
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))

/-- Factored dual identity $U_G G + A_2 = 0$ where $U_G = A_1 + A_0 G$. -/
theorem IsDualMatrixG.qbdAuxUOfG_mul_add (hG : IsDualMatrixG A₀ A₁ A₂ G) :
    qbdAuxUOfG A₀ A₁ G * G + A₂ = 0 := by
  rw [qbdAuxUOfG_def, Matrix.add_mul, Matrix.mul_assoc, ← sq, add_comm, ← add_assoc]; exact hG

/-- If `IsDualMatrixG A₀ A₁ A₂ G` and $W (-U_G) = I$, then $G = W A_2$. -/
theorem IsDualMatrixG.eq_mul_of_mul_neg_qbdAuxUOfG_eq_one (hG : IsDualMatrixG A₀ A₁ A₂ G)
    (hW : W * (-qbdAuxUOfG A₀ A₁ G) = 1) : G = W * A₂ := by
  have h1 : (-qbdAuxUOfG A₀ A₁ G) * G = A₂ := by
    rw [Matrix.neg_mul]; exact neg_eq_iff_add_eq_zero.mpr hG.qbdAuxUOfG_mul_add
  calc G = (W * (-qbdAuxUOfG A₀ A₁ G)) * G := by rw [hW, Matrix.one_mul]
    _ = W * A₂ := by rw [Matrix.mul_assoc, h1]

/-- If `IsDualMatrixG A₀ A₁ A₂ G` and $(-U_G) W = I$, then $G = W A_2$. -/
theorem IsDualMatrixG.eq_mul_of_neg_qbdAuxUOfG_mul_eq_one (hG : IsDualMatrixG A₀ A₁ A₂ G)
    (hW : (-qbdAuxUOfG A₀ A₁ G) * W = 1) : G = W * A₂ :=
  hG.eq_mul_of_mul_neg_qbdAuxUOfG_eq_one (mul_eq_one_comm.mp hW)

/-- Explicit inverse form $G = (-U_G)^{-1} A_2$ when $-U_G$ is a unit. -/
theorem IsDualMatrixG.eq_inv_neg_qbdAuxUOfG_mul (hG : IsDualMatrixG A₀ A₁ A₂ G)
    (hu : IsUnit (-qbdAuxUOfG A₀ A₁ G)) : G = (-qbdAuxUOfG A₀ A₁ G)⁻¹ * A₂ :=
  hG.eq_mul_of_mul_neg_qbdAuxUOfG_eq_one
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))

/-- **Algebraic $G \to R$ Duality Bridge**: given `IsDualMatrixG A₀ A₁ A₂ G` and $W (-U_G) = I$,
$R = A_0 W$ satisfies $G = W A_2$, $U_R = U_G$, and `IsRateMatrix A₀ A₁ A₂ R`. -/
theorem isRateMatrix_of_isDualMatrixG (hG : IsDualMatrixG A₀ A₁ A₂ G)
    (hW : W * (-qbdAuxUOfG A₀ A₁ G) = 1) : G = W * A₂ ∧
      qbdAuxUOfR A₁ A₂ (A₀ * W) = qbdAuxUOfG A₀ A₁ G ∧ IsRateMatrix A₀ A₁ A₂ (A₀ * W) := by
  have hGW := hG.eq_mul_of_mul_neg_qbdAuxUOfG_eq_one hW
  have hU : qbdAuxUOfR A₁ A₂ (A₀ * W) = qbdAuxUOfG A₀ A₁ G := by
    rw [qbdAuxUOfR_def, qbdAuxUOfG_def, Matrix.mul_assoc, ← hGW]
  have hWU : W * qbdAuxUOfG A₀ A₁ G = -1 := neg_eq_iff_eq_neg.mp (by rwa [Matrix.mul_neg] at hW)
  refine ⟨hGW, hU, isRateMatrix_iff.mpr ?_⟩
  calc A₀ + A₀ * W * A₁ + (A₀ * W) ^ 2 * A₂
      = A₀ + (A₀ * W) * qbdAuxUOfR A₁ A₂ (A₀ * W) := by
        rw [qbdAuxUOfR_def, Matrix.mul_add, ← Matrix.mul_assoc, ← sq, add_assoc]
    _ = 0 := by rw [hU, Matrix.mul_assoc, hWU, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]

/-- **Algebraic $R \to G$ Duality Bridge**: given `IsRateMatrix A₀ A₁ A₂ R` and $(-U_R) W = I$,
$G = W A_2$ satisfies $R = A_0 W$, $U_G = U_R$, and `IsDualMatrixG A₀ A₁ A₂ G`. -/
theorem isDualMatrixG_of_isRateMatrix (hR : IsRateMatrix A₀ A₁ A₂ R)
    (hW : (-qbdAuxUOfR A₁ A₂ R) * W = 1) : R = A₀ * W ∧
      qbdAuxUOfG A₀ A₁ (W * A₂) = qbdAuxUOfR A₁ A₂ R ∧ IsDualMatrixG A₀ A₁ A₂ (W * A₂) := by
  have hRW := hR.eq_mul_of_neg_qbdAuxUOfR_mul_eq_one hW
  have hU : qbdAuxUOfG A₀ A₁ (W * A₂) = qbdAuxUOfR A₁ A₂ R := by
    rw [qbdAuxUOfG_def, qbdAuxUOfR_def, ← Matrix.mul_assoc, ← hRW]
  have hUW : qbdAuxUOfR A₁ A₂ R * W = -1 := neg_eq_iff_eq_neg.mp (by rwa [Matrix.neg_mul] at hW)
  refine ⟨hRW, hU, isDualMatrixG_iff.mpr ?_⟩
  calc A₂ + A₁ * (W * A₂) + A₀ * (W * A₂) ^ 2
      = A₂ + qbdAuxUOfG A₀ A₁ (W * A₂) * (W * A₂) := by
        rw [qbdAuxUOfG_def, Matrix.add_mul, Matrix.mul_assoc, ← sq, add_assoc]
    _ = 0 := by rw [hU, ← Matrix.mul_assoc, hUW, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
end RugDuality
end RateMatrixAndDuality

section SubBlockRatio
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total region mass $\alpha_0 (I - R)^{-1} \mathbf{1}$ of a single block-diagonal region. -/
@[expose] noncomputable def subBlockMass (α₀ : ι → ℝ) (R : Matrix ι ι ℝ) : ℝ :=
  (α₀ ᵥ* (1 - R)⁻¹) ⬝ᵥ (1 : ι → ℝ)

lemma subBlockMass_def (α₀ : ι → ℝ) (R : Matrix ι ι ℝ) :
    subBlockMass α₀ R = (α₀ ᵥ* (1 - R)⁻¹) ⬝ᵥ (1 : ι → ℝ) := rfl

@[simp, grind =] lemma subBlockMass_smul (c : ℝ) (α₀ : ι → ℝ) (R : Matrix ι ι ℝ) :
    subBlockMass (c • α₀) R = c * subBlockMass α₀ R := by
  simp only [subBlockMass_def, smul_vecMul, smul_dotProduct, smul_eq_mul]

/-- Total mass decomposition for a heterogeneous block-diagonal rate matrix
`Matrix.fromBlocks R₁ 0 0 R₂` on `ι₁ ⊕ ι₂`. -/
theorem fromBlocks_zero_totalMass_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {R₁ : Matrix ι₁ ι₁ ℝ} {R₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsUnit (1 - R₁)) (h₂ : IsUnit (1 - R₂)) (α₀₁ : ι₁ → ℝ) (α₀₂ : ι₂ → ℝ) :
    (Sum.elim α₀₁ α₀₂ ᵥ* (1 - Matrix.fromBlocks R₁ 0 0 R₂)⁻¹) ⬝ᵥ (1 : ι₁ ⊕ ι₂ → ℝ) =
      subBlockMass α₀₁ R₁ + subBlockMass α₀₂ R₂ := by
  have hsub : (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) - Matrix.fromBlocks R₁ 0 0 R₂ =
      Matrix.fromBlocks (1 - R₁) 0 0 (1 - R₂) := by
    rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [sub_eq_add_neg, neg_zero, add_zero]
  have hvec : Sum.elim α₀₁ α₀₂ ᵥ* Matrix.fromBlocks (1 - R₁)⁻¹ 0 0 (1 - R₂)⁻¹ =
      Sum.elim (α₀₁ ᵥ* (1 - R₁)⁻¹) (α₀₂ ᵥ* (1 - R₂)⁻¹) := by
    ext x; rcases x with j | j <;> simp [vecMul, dotProduct]
  rw [hsub, fromBlocks_zero_inv h₁ h₂, hvec]
  simp [dotProduct, subBlockMass_def]

/-- Normalized positive-region stationary mass ratio $m_+ / (m_+ + m_-)$. -/
@[expose] noncomputable def subBlockRatio (α₀P α₀N : ι → ℝ) (RP RN : Matrix ι ι ℝ) : ℝ :=
  subBlockMass α₀P RP / (subBlockMass α₀P RP + subBlockMass α₀N RN)

lemma subBlockRatio_def (α₀P α₀N : ι → ℝ) (RP RN : Matrix ι ι ℝ) :
    subBlockRatio α₀P α₀N RP RN =
      subBlockMass α₀P RP / (subBlockMass α₀P RP + subBlockMass α₀N RN) := rfl
section SubBlockProps
variable {RP RN : Matrix ι ι ℝ}
/-- Positive-region mass for a block-diagonal rate matrix $R = \mathrm{diag}(R^+, R^-)$. -/
theorem twoRegion_posMass_eq (hP : IsUnit (1 - RP)) (hN : IsUnit (1 - RN)) (α₀P α₀N : ι → ℝ) :
    (Sum.elim α₀P α₀N ᵥ* (1 - twoRegionBlockDiag RP RN)⁻¹) ⬝ᵥ twoRegionPosInd ι =
      subBlockMass α₀P RP := by
  rw [← twoRegionBlockDiag_one, twoRegionBlockDiag_sub, twoRegionBlockDiag_inv hP hN,
    twoRegionBlockDiag_vecMul, dotProduct_twoRegionPosInd, subBlockMass_def]

/-- Negative-region mass for a block-diagonal rate matrix $R = \mathrm{diag}(R^+, R^-)$. -/
theorem twoRegion_negMass_eq (hP : IsUnit (1 - RP)) (hN : IsUnit (1 - RN)) (α₀P α₀N : ι → ℝ) :
    (Sum.elim α₀P α₀N ᵥ* (1 - twoRegionBlockDiag RP RN)⁻¹) ⬝ᵥ twoRegionNegInd ι =
      subBlockMass α₀N RN := by
  rw [← twoRegionBlockDiag_one, twoRegionBlockDiag_sub, twoRegionBlockDiag_inv hP hN,
    twoRegionBlockDiag_vecMul, dotProduct_twoRegionNegInd, subBlockMass_def]

/-- Total mass decomposition for a block-diagonal rate matrix $R = \mathrm{diag}(R^+, R^-)$. -/
theorem twoRegion_totalMass_eq (hP : IsUnit (1 - RP)) (hN : IsUnit (1 - RN)) (α₀P α₀N : ι → ℝ) :
    (Sum.elim α₀P α₀N ᵥ* (1 - twoRegionBlockDiag RP RN)⁻¹) ⬝ᵥ (1 : ι ⊕ ι → ℝ) =
      subBlockMass α₀P RP + subBlockMass α₀N RN := by
  rw [← twoRegionPosInd_add_twoRegionNegInd, dotProduct_add,
    twoRegion_posMass_eq hP hN, twoRegion_negMass_eq hP hN]

/-- Under total normalization, positive-region mass equals `subBlockRatio`. -/
theorem twoRegion_posMass_eq_subBlockRatio (hP : IsUnit (1 - RP)) (hN : IsUnit (1 - RN))
    {α₀P α₀N : ι → ℝ}
    (hnorm : (Sum.elim α₀P α₀N ᵥ* (1 - twoRegionBlockDiag RP RN)⁻¹) ⬝ᵥ (1 : ι ⊕ ι → ℝ) = 1) :
    (Sum.elim α₀P α₀N ᵥ* (1 - twoRegionBlockDiag RP RN)⁻¹) ⬝ᵥ twoRegionPosInd ι =
      subBlockRatio α₀P α₀N RP RN := by
  rw [subBlockRatio_def, ← twoRegion_totalMass_eq hP hN, hnorm, div_one, twoRegion_posMass_eq hP hN]
end SubBlockProps
/-- Scale invariance of `ProbabilityTheory.subBlockRatio` under nonzero rescaling. -/
theorem subBlockRatio_smul {c : ℝ} (hc : c ≠ 0) (α₀P α₀N : ι → ℝ) (RP RN : Matrix ι ι ℝ) :
    subBlockRatio (c • α₀P) (c • α₀N) RP RN = subBlockRatio α₀P α₀N RP RN := by
  simp only [subBlockRatio_def, subBlockMass_smul, ← mul_add, mul_div_mul_left _ _ hc]
section RatioIdentities
variable {α₀P α₀N : ι → ℝ} {RP RN : Matrix ι ι ℝ}
/-- Reciprocal ratio form $m_+ / (m_+ + m_-) = 1 / (1 + m_- / m_+)$ when $m_+ \ne 0$. -/
theorem subBlockRatio_eq_one_div_one_add (hpos : subBlockMass α₀P RP ≠ 0) :
    subBlockRatio α₀P α₀N RP RN = 1 / (1 + subBlockMass α₀N RN / subBlockMass α₀P RP) := by
  rw [subBlockRatio_def]; field_simp [hpos]

/-- Complement identity $1 - m_+ / (m_+ + m_-) = m_- / (m_+ + m_-)$ when $m_+ + m_- \ne 0$. -/
theorem one_sub_subBlockRatio_eq (htot : subBlockMass α₀P RP + subBlockMass α₀N RN ≠ 0) :
    1 - subBlockRatio α₀P α₀N RP RN =
      subBlockMass α₀N RN / (subBlockMass α₀P RP + subBlockMass α₀N RN) := by
  rw [subBlockRatio_def]; field_simp [htot]; ring

/-- Heavy-traffic expansion identity $1 - m_+ / (m_+ + m_-) = r / (1 + r)$ with $r = m_- / m_+$. -/
theorem one_sub_subBlockRatio_eq_div (hpos : subBlockMass α₀P RP ≠ 0)
    (htot : subBlockMass α₀P RP + subBlockMass α₀N RN ≠ 0) : 1 - subBlockRatio α₀P α₀N RP RN =
      (subBlockMass α₀N RN / subBlockMass α₀P RP) /
        (1 + subBlockMass α₀N RN / subBlockMass α₀P RP) := by
  rw [one_sub_subBlockRatio_eq htot]
  have h1 : 1 + subBlockMass α₀N RN / subBlockMass α₀P RP ≠ 0 := by
    rw [ne_eq, ← div_self hpos, ← add_div, div_eq_zero_iff]; push Not; exact ⟨htot, hpos⟩
  field_simp [hpos, h1]
end RatioIdentities
end SubBlockRatio

section RankOneProj
variable {Φ : Type*}
/-- Rank-one outer product matrix $v \otimes u$ with entries $(v \otimes u)_{ij} = v_i u_j$. -/
@[expose] def rankOneProj (v u : Φ → ℝ) : Matrix Φ Φ ℝ := Matrix.vecMulVec v u

lemma rankOneProj_def (v u : Φ → ℝ) : rankOneProj v u = Matrix.vecMulVec v u := rfl

@[simp, grind =] lemma rankOneProj_apply (v u : Φ → ℝ) (i j : Φ) :
    rankOneProj v u i j = v i * u j := rfl

/-- Squaring a rank-one outer product scales it by the inner product $u \cdot v$. -/
theorem rankOneProj_mul_rankOneProj [Fintype Φ] (v u : Φ → ℝ) :
    rankOneProj v u * rankOneProj v u = (u ⬝ᵥ v) • rankOneProj v u := by
  ext i j; simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct]
  calc ∑ k : Φ, (v i * u k) * (v k * u j)
      = (v i * u j) * ∑ k : Φ, u k * v k := by rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Φ, u k * v k) * (v i * u j) := mul_comm _ _

/-- Idempotence of `ProbabilityTheory.rankOneProj` when $u \cdot v = 1$. -/
theorem rankOneProj_mul_self_of_dotProduct_eq_one [Fintype Φ] {v u : Φ → ℝ} (huv : u ⬝ᵥ v = 1) :
    rankOneProj v u * rankOneProj v u = rankOneProj v u := by
  rw [rankOneProj_mul_rankOneProj, huv, one_smul]

section RankOneResolvent
variable [Fintype Φ] [DecidableEq Φ] {v u : Φ → ℝ} {η : ℝ}
/-- Right resolvent identity $(I - \eta (v \otimes u))(I + \frac{\eta}{1 - \eta} (v \otimes u)) =
I$ for $u \cdot v = 1$ and $\eta \ne 1$. -/
theorem one_sub_smul_rankOneProj_mul (huv : u ⬝ᵥ v = 1) (hη : η ≠ 1) :
    (1 - η • rankOneProj v u) * (1 + (η / (1 - η)) • rankOneProj v u) = 1 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  have hP2 := rankOneProj_mul_self_of_dotProduct_eq_one huv
  set P := rankOneProj v u; ext i j
  have hmul : (P * P) i j = P i j := congr_fun (congr_fun hP2 i) j
  simp only [mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
  field_simp [h1]; ring

/-- Left resolvent identity for a rank-one projection. -/
theorem one_add_smul_rankOneProj_mul (huv : u ⬝ᵥ v = 1) (hη : η ≠ 1) :
    (1 + (η / (1 - η)) • rankOneProj v u) * (1 - η • rankOneProj v u) = 1 :=
  mul_eq_one_comm.mp (one_sub_smul_rankOneProj_mul huv hη)

/-- Invertibility of $I - \eta (v \otimes u)$ for $u \cdot v = 1$ and $\eta \ne 1$. -/
theorem isUnit_one_sub_smul_rankOneProj (huv : u ⬝ᵥ v = 1) (hη : η ≠ 1) :
    IsUnit (1 - η • rankOneProj v u) :=
  isUnit_iff_exists.mpr ⟨_, one_sub_smul_rankOneProj_mul huv hη,
    one_add_smul_rankOneProj_mul huv hη⟩

/-- Explicit inverse $(I - \eta (v \otimes u))^{-1} = I + \frac{\eta}{1 - \eta} (v \otimes u)$. -/
theorem inv_one_sub_smul_rankOneProj (huv : u ⬝ᵥ v = 1) (hη : η ≠ 1) :
    (1 - η • rankOneProj v u)⁻¹ = 1 + (η / (1 - η)) • rankOneProj v u :=
  Matrix.inv_eq_right_inv (one_sub_smul_rankOneProj_mul huv hη)

/-- Singular-part form $(I - \eta (v \otimes u))^{-1} = (I - v \otimes u) +
(1 - \eta)^{-1} (v \otimes u)$. -/
theorem inv_one_sub_smul_rankOneProj_eq_add (huv : u ⬝ᵥ v = 1) (hη : η ≠ 1) :
    (1 - η • rankOneProj v u)⁻¹ = (1 - rankOneProj v u) + (1 - η)⁻¹ • rankOneProj v u := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  rw [inv_one_sub_smul_rankOneProj huv hη,
    ← show (1 - η)⁻¹ - 1 = η / (1 - η) by field_simp [h1]; ring, sub_smul, one_smul]; abel
end RankOneResolvent
end RankOneProj

section ResolventDifferentiation

/-- Differentiation of a matrix-valued curve in the product topology equals entrywise
differentiation. -/
theorem hasDerivAt_matrix_iff_entrywise {Φ : Type*} {R : ℝ → Matrix Φ Φ ℝ}
    {R' : Matrix Φ Φ ℝ} {s₀ : ℝ} :
    HasDerivAt R R' s₀ ↔ ∀ i j : Φ, HasDerivAt (fun s ↦ R s i j) (R' i j) s₀ := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {L : Filter ℝ} {f : α → ℝ → ℝ}
    {c : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) L (𝓝 (c a))) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) L (𝓝 (∑ a ∈ s, c a)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [sum_empty] using tendsto_const_nhds
  | cons a s' _ ih =>
    simp only [sum_cons]
    exact (h a (mem_cons_self a s')).add (ih fun b hb ↦ h b (mem_cons_of_mem hb))

/-- Product-rule differentiation of $s \mapsto (\alpha_0(s) M(s)) \cdot v$. -/
theorem hasDerivAt_vecMul_matrix_dotProduct {Φ : Type*} [Fintype Φ]
    {α₀ : ℝ → (Φ → ℝ)} {α₀' : Φ → ℝ} {M : ℝ → Matrix Φ Φ ℝ} {M' : Matrix Φ Φ ℝ} {s₀ : ℝ}
    (hα : HasDerivAt α₀ α₀' s₀) (hM : HasDerivAt M M' s₀) (v : Φ → ℝ) :
    HasDerivAt (fun s ↦ (α₀ s ᵥ* M s) ⬝ᵥ v) ((α₀' ᵥ* M s₀) ⬝ᵥ v + (α₀ s₀ ᵥ* M') ⬝ᵥ v) s₀ := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Φ, (∑ i : Φ, α₀ s i * M s i j) * v j)
      (∑ j : Φ, (∑ i : Φ, (α₀' i * M s₀ i j + α₀ s₀ i * M' i j)) * v j) s₀ :=
    HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_pi.mp hα i).mul (hasDerivAt_matrix_iff_entrywise.mp hM i j)).mul_const (v j)
  have hval : (∑ j : Φ, (∑ i : Φ, (α₀' i * M s₀ i j + α₀ s₀ i * M' i j)) * v j) =
      (α₀' ᵥ* M s₀) ⬝ᵥ v + (α₀ s₀ ᵥ* M') ⬝ᵥ v := by
    simp only [vecMul, dotProduct, sum_add_distrib, add_mul]
  simpa only [vecMul, dotProduct, hval] using hsum

section ResolventDerivInv
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Matrix Inverse Derivative**: if `HasDerivAt A A' s₀` and `IsUnit (A s₀)`, then
$s \mapsto (A(s))^{-1}$ has derivative $-A(s_0)^{-1} A' A(s_0)^{-1}$ at $s_0$. -/
theorem hasDerivAt_matrix_inv {A : ℝ → Matrix Φ Φ ℝ} {A' : Matrix Φ Φ ℝ} {s₀ : ℝ}
    (hA : HasDerivAt A A' s₀) (hu : IsUnit (A s₀)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A s₀)⁻¹ * A' * (A s₀)⁻¹) s₀ := by
  have hdet_ne : (A s₀).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hAe := hasDerivAt_matrix_iff_entrywise.mp hA
  have hA_cont : ContinuousAt A s₀ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hAe i j).continuousAt
  have h0 : Tendsto (fun t : ℝ ↦ s₀ + t) (𝓝[≠] 0) (𝓝 s₀) := by
    simpa only [add_zero] using ((continuous_const_add s₀).tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_det : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A (s₀ + t)).det ≠ 0 :=
    h0.eventually ((continuous_id.matrix_det.continuousAt.comp hA_cont).eventually_ne hdet_ne)
  have hinv_cont : ContinuousAt (fun s ↦ (A s)⁻¹) s₀ :=
    (continuousAt_matrix_inv (A s₀)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)).comp hA_cont
  have hinv_e : ∀ i k : Φ, Tendsto (fun t : ℝ ↦ (A (s₀ + t))⁻¹ i k) (𝓝[≠] 0) (𝓝 ((A s₀)⁻¹ i k)) :=
    fun i k ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hinv_cont.tendsto.comp h0) i) k
  rw [hasDerivAt_matrix_iff_entrywise]; intro i j; rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ -(∑ l : Φ, (∑ k : Φ, (A (s₀ + t))⁻¹ i k *
      (t⁻¹ * (A (s₀ + t) k l - A s₀ k l))) * (A s₀)⁻¹ l j)) (𝓝[≠] 0)
      (𝓝 ((-(A s₀)⁻¹ * A' * (A s₀)⁻¹) i j)) := by
    simpa only [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, neg_mul, sum_neg_distrib] using
      (tendsto_sum_finset univ fun l _ ↦ (tendsto_sum_finset univ fun k _ ↦
        (hinv_e i k).mul (by
          simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hAe k l))).mul_const
        ((A s₀)⁻¹ l j)).neg
  refine hlim.congr' (hev_det.mono fun t hdt ↦ ?_)
  have hid : -((A (s₀ + t))⁻¹ * (t⁻¹ • (A (s₀ + t) - A s₀)) * (A s₀)⁻¹) =
      t⁻¹ • ((A (s₀ + t))⁻¹ - (A s₀)⁻¹) := by
    calc -((A (s₀ + t))⁻¹ * (t⁻¹ • (A (s₀ + t) - A s₀)) * (A s₀)⁻¹)
        = t⁻¹ • -((A (s₀ + t))⁻¹ * (A (s₀ + t) - A s₀) * (A s₀)⁻¹) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_neg]
      _ = t⁻¹ • -((A s₀)⁻¹ - (A (s₀ + t))⁻¹) := by
          congr 2; rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt),
            sub_mul, Matrix.one_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.mul_one]
      _ = t⁻¹ • ((A (s₀ + t))⁻¹ - (A s₀)⁻¹) := by rw [neg_sub]
  simpa only [Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul] using congr_fun (congr_fun hid i) j

/-- **Matrix Resolvent Derivative**: $s \mapsto (I - R(s))^{-1}$ has derivative
$(I - R(s_0))^{-1} R' (I - R(s_0))^{-1}$ when `IsUnit (1 - R s₀)`. -/
theorem hasDerivAt_inv_one_sub {R : ℝ → Matrix Φ Φ ℝ} {R' : Matrix Φ Φ ℝ} {s₀ : ℝ}
    (hR : HasDerivAt R R' s₀) (hu : IsUnit (1 - R s₀)) :
    HasDerivAt (fun s ↦ (1 - R s)⁻¹) ((1 - R s₀)⁻¹ * R' * (1 - R s₀)⁻¹) s₀ := by
  have hsub : HasDerivAt (fun s ↦ (1 : Matrix Φ Φ ℝ) - R s) (-R') s₀ := by
    rw [hasDerivAt_matrix_iff_entrywise] at hR ⊢
    exact fun i j ↦ (hR i j).const_sub ((1 : Matrix Φ Φ ℝ) i j)
  simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hasDerivAt_matrix_inv hsub hu

/-- Derivative of the matrix-geometric functional $s \mapsto (\alpha_0(s)(I - R(s))^{-1}) \cdot v$.
-/
theorem hasDerivAt_vecMul_inv_one_sub_dotProduct {α₀ : ℝ → (Φ → ℝ)} {α₀' : Φ → ℝ}
    {R : ℝ → Matrix Φ Φ ℝ} {R' : Matrix Φ Φ ℝ} {s₀ : ℝ} (hα : HasDerivAt α₀ α₀' s₀)
    (hR : HasDerivAt R R' s₀) (hu : IsUnit (1 - R s₀)) (v : Φ → ℝ) :
    HasDerivAt (fun s ↦ (α₀ s ᵥ* (1 - R s)⁻¹) ⬝ᵥ v) ((α₀' ᵥ* (1 - R s₀)⁻¹) ⬝ᵥ v +
      (α₀ s₀ ᵥ* ((1 - R s₀)⁻¹ * R' * (1 - R s₀)⁻¹)) ⬝ᵥ v) s₀ :=
  hasDerivAt_vecMul_matrix_dotProduct hα (hasDerivAt_inv_one_sub hR hu) v

/-- **Normalization Derivative Identity**: if $(\alpha_0(s)(I - R(s))^{-1}) \cdot \mathbf{1} = 1$
near $s_0$, then the derivative vanishes at $s_0$. -/
theorem vecMul_inv_one_sub_dotProduct_deriv_eq_zero {α₀ : ℝ → (Φ → ℝ)} {α₀' : Φ → ℝ}
    {R : ℝ → Matrix Φ Φ ℝ} {R' : Matrix Φ Φ ℝ} {s₀ : ℝ} (hα : HasDerivAt α₀ α₀' s₀)
    (hR : HasDerivAt R R' s₀) (hu : IsUnit (1 - R s₀))
    (hnorm : (fun s ↦ (α₀ s ᵥ* (1 - R s)⁻¹) ⬝ᵥ (1 : Φ → ℝ)) =ᶠ[𝓝 s₀] fun _ ↦ (1 : ℝ)) :
    (α₀' ᵥ* (1 - R s₀)⁻¹) ⬝ᵥ (1 : Φ → ℝ) +
      (α₀ s₀ ᵥ* ((1 - R s₀)⁻¹ * R' * (1 - R s₀)⁻¹)) ⬝ᵥ (1 : Φ → ℝ) = 0 :=
  (hasDerivAt_vecMul_inv_one_sub_dotProduct hα hR hu (1 : Φ → ℝ)).unique
    ((hasDerivAt_const s₀ (1 : ℝ)).congr_of_eventuallyEq hnorm)
end ResolventDerivInv
end ResolventDifferentiation

section LrMidDef
variable {Φ : Type*} [Fintype Φ]
/-- Auxiliary LR cross-product matrix $M = H L + L H$. -/
@[expose] def lrMid (H L : Matrix Φ Φ ℝ) : Matrix Φ Φ ℝ := H * L + L * H

lemma lrMid_def (H L : Matrix Φ Φ ℝ) : lrMid H L = H * L + L * H := rfl

private lemma mat_mul_nonneg {A B : Matrix Φ Φ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i j : Φ) : 0 ≤ (A * B) i j :=
  sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)
end LrMidDef

section LogarithmicReduction
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

section LrDefs
variable (A₀ A₁ A₂ B₀ B₂ : Matrix Φ Φ ℝ)
/-- Continuous-time LR initialization $(B_0, B_2) = ((-A_1)^{-1} A_0, (-A_1)^{-1} A_2)$. -/
@[expose] noncomputable def lrInit : Matrix Φ Φ ℝ × Matrix Φ Φ ℝ := ((-A₁)⁻¹ * A₀, (-A₁)⁻¹ * A₂)

lemma lrInit_def : lrInit A₀ A₁ A₂ = ((-A₁)⁻¹ * A₀, (-A₁)⁻¹ * A₂) := rfl

@[simp, grind =] lemma lrInit_fst : (lrInit A₀ A₁ A₂).1 = (-A₁)⁻¹ * A₀ := rfl

@[simp, grind =] lemma lrInit_snd : (lrInit A₀ A₁ A₂).2 = (-A₁)⁻¹ * A₂ := rfl

/-- Single LR doubling step $(H, L) \mapsto ((I - M)^{-1} H^2, (I - M)^{-1} L^2)$. -/
@[expose] noncomputable def lrStep (p : Matrix Φ Φ ℝ × Matrix Φ Φ ℝ) :
    Matrix Φ Φ ℝ × Matrix Φ Φ ℝ :=
  ((1 - lrMid p.1 p.2)⁻¹ * p.1 ^ 2, (1 - lrMid p.1 p.2)⁻¹ * p.2 ^ 2)

lemma lrStep_def (H L : Matrix Φ Φ ℝ) :
    lrStep (H, L) = ((1 - lrMid H L)⁻¹ * H ^ 2, (1 - lrMid H L)⁻¹ * L ^ 2) := rfl

/-- Sequence of LR matrix pairs $(H_k, L_k)$ starting from $(B_0, B_2)$. -/
@[expose] noncomputable def lrSeq : ℕ → Matrix Φ Φ ℝ × Matrix Φ Φ ℝ
  | 0 => (B₀, B₂)
  | k + 1 => lrStep (lrSeq k)

@[simp, grind =] lemma lrSeq_zero : lrSeq B₀ B₂ 0 = (B₀, B₂) := rfl

@[simp, grind =] lemma lrSeq_succ (k : ℕ) : lrSeq B₀ B₂ (k + 1) = lrStep (lrSeq B₀ B₂ k) := rfl

/-- Upward LR iterate $H_k$. -/
@[expose] noncomputable def lrH (k : ℕ) : Matrix Φ Φ ℝ := (lrSeq B₀ B₂ k).1

/-- Downward LR iterate $L_k$. -/
@[expose] noncomputable def lrL (k : ℕ) : Matrix Φ Φ ℝ := (lrSeq B₀ B₂ k).2

/-- Cross-product LR iterate $M_k = H_k L_k + L_k H_k$. -/
@[expose] noncomputable def lrM (k : ℕ) : Matrix Φ Φ ℝ := lrMid (lrH B₀ B₂ k) (lrL B₀ B₂ k)

@[simp, grind =] lemma lrH_zero : lrH B₀ B₂ 0 = B₀ := rfl

@[simp, grind =] lemma lrL_zero : lrL B₀ B₂ 0 = B₂ := rfl

@[simp, grind =] lemma lrM_apply (k : ℕ) :
    lrM B₀ B₂ k = lrH B₀ B₂ k * lrL B₀ B₂ k + lrL B₀ B₂ k * lrH B₀ B₂ k := rfl

@[simp, grind =] lemma lrH_succ (k : ℕ) :
    lrH B₀ B₂ (k + 1) = (1 - lrM B₀ B₂ k)⁻¹ * lrH B₀ B₂ k ^ 2 := rfl

@[simp, grind =] lemma lrL_succ (k : ℕ) :
    lrL B₀ B₂ (k + 1) = (1 - lrM B₀ B₂ k)⁻¹ * lrL B₀ B₂ k ^ 2 := rfl

/-- Running product $T_n = H_0 H_1 \cdots H_n$ in the logarithmic reduction algorithm. -/
@[expose] noncomputable def lrProdT : ℕ → Matrix Φ Φ ℝ
  | 0 => B₀
  | k + 1 => lrProdT k * lrH B₀ B₂ (k + 1)

@[simp, grind =] lemma lrProdT_zero : lrProdT B₀ B₂ 0 = B₀ := rfl

@[simp, grind =] lemma lrProdT_succ (k : ℕ) :
    lrProdT B₀ B₂ (k + 1) = lrProdT B₀ B₂ k * lrH B₀ B₂ (k + 1) := rfl

/-- Partial-sum LR approximant $G_n = L_0 + \sum_{k=0}^{n-1} T_k L_{k+1}$ to $G$. -/
@[expose] noncomputable def lrPartialSumG : ℕ → Matrix Φ Φ ℝ
  | 0 => B₂
  | k + 1 => lrPartialSumG k + lrProdT B₀ B₂ k * lrL B₀ B₂ (k + 1)

@[simp, grind =] lemma lrPartialSumG_zero : lrPartialSumG B₀ B₂ 0 = B₂ := rfl

@[simp, grind =] lemma lrPartialSumG_succ (k : ℕ) :
    lrPartialSumG B₀ B₂ (k + 1) = lrPartialSumG B₀ B₂ k + lrProdT B₀ B₂ k * lrL B₀ B₂ (k + 1) := rfl
end LrDefs

/-- Closed finite-sum expression for `ProbabilityTheory.lrPartialSumG`. -/
theorem lrPartialSumG_eq_sum (B₀ B₂ : Matrix Φ Φ ℝ) (n : ℕ) :
    lrPartialSumG B₀ B₂ n = B₂ + ∑ k ∈ range n, lrProdT B₀ B₂ k * lrL B₀ B₂ (k + 1) := by
  induction n with
  | zero => simp only [lrPartialSumG_zero, range_zero, sum_empty, add_zero]
  | succ k ih => rw [lrPartialSumG_succ, ih, sum_range_succ, add_assoc]

/-- Continuous-time reduction: `IsDualMatrixG A₀ A₁ A₂ G` and `IsUnit (-A₁)` imply
$G = B_2 + B_0 G^2$. -/
theorem eq_add_mul_sq_of_isDualMatrixG {A₀ A₁ A₂ G : Matrix Φ Φ ℝ}
    (hG : IsDualMatrixG A₀ A₁ A₂ G) (hA₁ : IsUnit (-A₁)) :
    G = (lrInit A₀ A₁ A₂).2 + (lrInit A₀ A₁ A₂).1 * G ^ 2 := by
  have h1 : (-A₁) * G = A₂ + A₀ * G ^ 2 := by
    rw [Matrix.neg_mul]; exact neg_eq_iff_add_eq_zero.mpr (by rw [← isDualMatrixG_iff.mp hG]; abel)
  have hmul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₁)
  calc G = ((-A₁)⁻¹ * (-A₁)) * G := by rw [hmul, Matrix.one_mul]
    _ = (lrInit A₀ A₁ A₂).2 + (lrInit A₀ A₁ A₂).1 * G ^ 2 := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_add, ← Matrix.mul_assoc, lrInit_fst, lrInit_snd]

/-- **Single-Step LR Doubling Identity**: $X = L + H X^2$ implies
$X^2 = L' + H' (X^2)^2$ when $I - (H L + L H)$ is a unit. -/
theorem lrStep_quadratic_invariant {H L X : Matrix Φ Φ ℝ}
    (hX : X = L + H * X ^ 2) (hu : IsUnit (1 - lrMid H L)) :
    X ^ 2 = (lrStep (H, L)).2 + (lrStep (H, L)).1 * (X ^ 2) ^ 2 := by
  have h1 : L * X = L ^ 2 + (L * H) * X ^ 2 := by
    rw [congr_arg (L * ·) hX, Matrix.mul_add, ← sq, Matrix.mul_assoc]
  have h2 : H * X * X ^ 2 = (H * L) * X ^ 2 + H ^ 2 * (X ^ 2) ^ 2 := by
    rw [congr_arg (· * X ^ 2) (congr_arg (H * ·) hX), Matrix.mul_add, ← Matrix.mul_assoc H H,
      ← sq H, Matrix.add_mul, Matrix.mul_assoc (H ^ 2), ← sq (X ^ 2)]
  have hsq : X ^ 2 = L ^ 2 + lrMid H L * X ^ 2 + H ^ 2 * (X ^ 2) ^ 2 := by
    calc X ^ 2 = X * X := sq X
      _ = (L + H * X ^ 2) * X := congr_arg (· * X) hX
      _ = L * X + H * X * X ^ 2 := by
          rw [Matrix.add_mul, Matrix.mul_assoc, ← pow_succ, pow_succ', ← Matrix.mul_assoc]
      _ = L ^ 2 + lrMid H L * X ^ 2 + H ^ 2 * (X ^ 2) ^ 2 := by
          rw [h1, h2, lrMid_def, Matrix.add_mul]; abel
  have hfactor : (1 - lrMid H L) * X ^ 2 = L ^ 2 + H ^ 2 * (X ^ 2) ^ 2 := by
    rw [sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]; exact hsq.trans (by abel)
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc X ^ 2 = ((1 - lrMid H L)⁻¹ * (1 - lrMid H L)) * X ^ 2 := by rw [hinv, Matrix.one_mul]
    _ = (lrStep (H, L)).2 + (lrStep (H, L)).1 * (X ^ 2) ^ 2 := by
        rw [Matrix.mul_assoc, hfactor, Matrix.mul_add, ← Matrix.mul_assoc, lrStep_def]

/-- **Inductive LR Doubling Invariant**: $G^{2^n} = L_n + H_n G^{2^{n+1}}$. -/
theorem lrSeq_quadratic_invariant {B₀ B₂ G : Matrix Φ Φ ℝ} (hG : G = B₂ + B₀ * G ^ 2) :
    ∀ n : ℕ, (∀ j < n, IsUnit (1 - lrM B₀ B₂ j)) →
      G ^ (2 ^ n) = lrL B₀ B₂ n + lrH B₀ B₂ n * G ^ (2 ^ (n + 1))
  | 0, _ => by simpa only [pow_zero, zero_add, pow_one, lrL_zero, lrH_zero] using hG
  | k + 1, hu => by
      have ih := lrSeq_quadratic_invariant hG k fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
      have hpow1 : (G ^ (2 ^ k)) ^ 2 = G ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]
      have hpow2 : (G ^ (2 ^ (k + 1))) ^ 2 = G ^ (2 ^ (k + 2)) := by rw [← pow_mul, ← pow_succ]
      have hstep := lrStep_quadratic_invariant (by rwa [hpow1] : G ^ (2 ^ k) =
        lrL B₀ B₂ k + lrH B₀ B₂ k * (G ^ (2 ^ k)) ^ 2) (hu k (Nat.lt_succ_self k))
      rw [hpow1, hpow2] at hstep; simpa only [lrL_succ, lrH_succ, lrStep_def, lrM] using hstep

/-- **Exact LR Telescoping Residual**: $G - G_n = T_n G^{2^{n+1}}$. -/
theorem sub_lrPartialSumG_eq {B₀ B₂ G : Matrix Φ Φ ℝ} (hG : G = B₂ + B₀ * G ^ 2) :
    ∀ n : ℕ, (∀ j < n, IsUnit (1 - lrM B₀ B₂ j)) →
      G - lrPartialSumG B₀ B₂ n = lrProdT B₀ B₂ n * G ^ (2 ^ (n + 1))
  | 0, _ => by
      rw [lrPartialSumG_zero, lrProdT_zero, zero_add, pow_one]
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hG)
  | k + 1, hu => by
      have ih := sub_lrPartialSumG_eq hG k fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
      have hinv := lrSeq_quadratic_invariant hG (k + 1) hu
      rw [lrPartialSumG_succ, lrProdT_succ, sub_add_eq_sub_sub, ih, hinv, Matrix.mul_add,
        Matrix.mul_assoc]; abel

/-- **Continuous-Time LR Residual Theorem**: for `IsDualMatrixG A₀ A₁ A₂ G` with `IsUnit (-A₁)`,
$G - G_n = T_n G^{2^{n+1}}$. -/
theorem sub_lrPartialSumG_eq_of_isDualMatrixG {A₀ A₁ A₂ G : Matrix Φ Φ ℝ}
    (hG : IsDualMatrixG A₀ A₁ A₂ G) (hA₁ : IsUnit (-A₁)) (n : ℕ)
    (hu : ∀ j < n, IsUnit (1 - lrM ((-A₁)⁻¹ * A₀) ((-A₁)⁻¹ * A₂) j)) :
    G - lrPartialSumG ((-A₁)⁻¹ * A₀) ((-A₁)⁻¹ * A₂) n =
      lrProdT ((-A₁)⁻¹ * A₀) ((-A₁)⁻¹ * A₂) n * G ^ (2 ^ (n + 1)) :=
  sub_lrPartialSumG_eq (eq_add_mul_sq_of_isDualMatrixG hG hA₁) n hu

private lemma mat_pow_nonneg {A : Matrix Φ Φ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 ≤ (A ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by rw [pow_succ]; exact mat_mul_nonneg (mat_pow_nonneg hA k) hA i j
section LrNonneg
variable {B₀ B₂ : Matrix Φ Φ ℝ}
/-- Entrywise nonnegativity of $(H_n, L_n)$ when $B_0, B_2 \ge 0$ and $(I - M_j)^{-1} \ge 0$. -/
theorem lrH_and_lrL_nonneg (hB₀ : ∀ i j, 0 ≤ B₀ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j) :
    ∀ n : ℕ, (∀ j < n, ∀ i k, 0 ≤ (1 - lrM B₀ B₂ j)⁻¹ i k) →
      (∀ i j, 0 ≤ lrH B₀ B₂ n i j) ∧ (∀ i j, 0 ≤ lrL B₀ B₂ n i j)
  | 0, _ => ⟨hB₀, hB₂⟩
  | k + 1, hres => by
      obtain ⟨hHk, hLk⟩ := lrH_and_lrL_nonneg hB₀ hB₂ k fun j hj ↦ hres j (Nat.lt_succ_of_lt hj)
      have hr := hres k (Nat.lt_succ_self k)
      exact ⟨fun i j ↦ mat_mul_nonneg hr (mat_pow_nonneg hHk 2) i j,
        fun i j ↦ mat_mul_nonneg hr (mat_pow_nonneg hLk 2) i j⟩

/-- Entrywise nonnegativity of the running product $T_n = H_0 \cdots H_n$. -/
theorem lrProdT_nonneg (hB₀ : ∀ i j, 0 ≤ B₀ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j) :
    ∀ n : ℕ, (∀ j < n, ∀ i k, 0 ≤ (1 - lrM B₀ B₂ j)⁻¹ i k) → ∀ i j, 0 ≤ lrProdT B₀ B₂ n i j
  | 0, _ => hB₀
  | k + 1, hres => fun i j ↦
      mat_mul_nonneg (lrProdT_nonneg hB₀ hB₂ k fun j hj ↦ hres j (Nat.lt_succ_of_lt hj))
        (lrH_and_lrL_nonneg hB₀ hB₂ (k + 1) hres).1 i j

/-- Stepwise entrywise monotonicity $G_k \le G_{k+1}$ of `ProbabilityTheory.lrPartialSumG`. -/
theorem lrPartialSumG_mono_step (hB₀ : ∀ i j, 0 ≤ B₀ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j) (k : ℕ)
    (hres : ∀ j < k + 1, ∀ i l, 0 ≤ (1 - lrM B₀ B₂ j)⁻¹ i l) (i j : Φ) :
    lrPartialSumG B₀ B₂ k i j ≤ lrPartialSumG B₀ B₂ (k + 1) i j := by
  rw [lrPartialSumG_succ, Matrix.add_apply]
  linarith [mat_mul_nonneg (lrProdT_nonneg hB₀ hB₂ k fun j hj ↦ hres j (Nat.lt_succ_of_lt hj))
    (lrH_and_lrL_nonneg hB₀ hB₂ (k + 1) hres).2 i j]

/-- Entrywise nonnegativity of `ProbabilityTheory.lrPartialSumG`. -/
theorem lrPartialSumG_nonneg (hB₀ : ∀ i j, 0 ≤ B₀ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j) :
    ∀ n : ℕ, (∀ j < n, ∀ i k, 0 ≤ (1 - lrM B₀ B₂ j)⁻¹ i k) → ∀ i j, 0 ≤ lrPartialSumG B₀ B₂ n i j
  | 0, _ => hB₂
  | k + 1, hres => fun i j ↦
      (lrPartialSumG_nonneg hB₀ hB₂ k (fun j hj ↦ hres j (Nat.lt_succ_of_lt hj)) i j).trans
        (lrPartialSumG_mono_step hB₀ hB₂ k hres i j)

/-- **Upper Bound by Any Nonnegative Solution**: $G_n \le G$ entrywise. -/
theorem lrPartialSumG_le_of_nonneg {G : Matrix Φ Φ ℝ} (hG : G = B₂ + B₀ * G ^ 2)
    (hGnn : ∀ i j, 0 ≤ G i j) (hB₀ : ∀ i j, 0 ≤ B₀ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j) (n : ℕ)
    (hu : ∀ j < n, IsUnit (1 - lrM B₀ B₂ j))
    (hres : ∀ j < n, ∀ i k, 0 ≤ (1 - lrM B₀ B₂ j)⁻¹ i k) (i j : Φ) :
    lrPartialSumG B₀ B₂ n i j ≤ G i j := by
  have hdiff := congr_fun (congr_fun (sub_lrPartialSumG_eq hG n hu) i) j
  have hnn := mat_mul_nonneg (lrProdT_nonneg hB₀ hB₂ n hres)
    (mat_pow_nonneg hGnn (2 ^ (n + 1))) i j
  simp only [Matrix.sub_apply] at hdiff; linarith
end LrNonneg
end LogarithmicReduction

section ConcreteWitnesses
private abbrev D1 (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![a]

private lemma diag1_one : (1 : Matrix (Fin 1) (Fin 1) ℝ) = D1 1 := by
  ext i j; fin_cases i; fin_cases j; simp [D1]

private lemma diag1_add (a b : ℝ) : D1 a + D1 b = D1 (a + b) := by
  ext i j; simp [D1, Fin.eq_zero i, Fin.eq_zero j]

private lemma diag1_sub (a b : ℝ) : D1 a - D1 b = D1 (a - b) := by
  ext i j; simp [D1, Fin.eq_zero i, Fin.eq_zero j]

private lemma diag1_mul (a b : ℝ) : D1 a * D1 b = D1 (a * b) := by
  ext i j; simp [D1, Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply]

private lemma diag1_sq (a : ℝ) : D1 a ^ 2 = D1 (a ^ 2) := by rw [sq, diag1_mul, sq]

private lemma diag1_inv {a : ℝ} (ha : a ≠ 0) : (D1 a)⁻¹ = D1 a⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [diag1_mul, mul_inv_cancel₀ ha, ← diag1_one])

private lemma one_sub_diag_fin2 (a b : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagonal ![a, b] = diagonal ![1 - a, 1 - b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma inv_diagonal_fin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = diagonal ![a⁻¹, b⁻¹] :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])

/-- Scalar `Fin 1` birth--death specialization: $R = [\lambda / \mu]$ and $U_R = [-\mu]$. -/
theorem isRateMatrix_birthDeath_fin1 {lam μ : ℝ} (hμ : μ ≠ 0) :
    IsRateMatrix (diagonal ![lam]) (diagonal ![-(lam + μ)]) (diagonal ![μ]) (diagonal ![lam / μ]) ∧
      qbdAuxUOfR (diagonal ![-(lam + μ)]) (diagonal ![μ]) (diagonal ![lam / μ]) =
        diagonal ![-μ] := by
  refine ⟨?_, ?_⟩
  · rw [isRateMatrix_iff, diag1_sq, diag1_mul, diag1_mul, diag1_add, diag1_add]
    ext i j; fin_cases i; fin_cases j; simp; field_simp [hμ]; ring
  · rw [qbdAuxUOfR_def, diag1_mul, diag1_add]
    ext i j; fin_cases i; fin_cases j; simp; field_simp [hμ]; ring

/-- Scalar `Fin 1` birth--death specialization: $G = [1]$ and $U_G = [-\mu]$. -/
theorem isDualMatrixG_birthDeath_fin1 (lam μ : ℝ) :
    IsDualMatrixG (diagonal ![lam]) (diagonal ![-(lam + μ)]) (diagonal ![μ]) 1 ∧
      qbdAuxUOfG (diagonal ![lam]) (diagonal ![-(lam + μ)]) 1 = diagonal ![-μ] := by
  refine ⟨?_, ?_⟩
  · rw [isDualMatrixG_iff, one_pow, Matrix.mul_one, Matrix.mul_one, diag1_add, diag1_add]
    ext i j; fin_cases i; fin_cases j; simp
  · rw [qbdAuxUOfG_def, Matrix.mul_one, diag1_add]; ext i j; fin_cases i; fin_cases j; simp

/-- Explicit LR iterates for scalar $M/M/1$ ($\lambda = 1, \mu = 2$, $B_0 = [1/3]$, $B_2 = [2/3]$):
$G_0 = [2/3]$, $G_1 = [14/15]$, $G_2 = [254/255]$, with residuals $1/3, 1/15, 1/255$. -/
theorem lrPartialSumG_birthDeath_fin1_iterates :
    let B₀ : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![(1 : ℝ) / 3]
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![(2 : ℝ) / 3]
    lrPartialSumG B₀ B₂ 0 0 0 = 2 / 3 ∧ lrPartialSumG B₀ B₂ 1 0 0 = 14 / 15 ∧
      lrPartialSumG B₀ B₂ 2 0 0 = 254 / 255 ∧ (1 - lrPartialSumG B₀ B₂ 0) 0 0 = 1 / 3 ∧
      (1 - lrPartialSumG B₀ B₂ 1) 0 0 = 1 / 15 ∧ (1 - lrPartialSumG B₀ B₂ 2) 0 0 = 1 / 255 := by
  intro B₀ B₂
  have hB₀ : B₀ = D1 (1 / 3) := rfl; have hB₂ : B₂ = D1 (2 / 3) := rfl
  have hM0 : 1 - lrM B₀ B₂ 0 = D1 (5 / 9) := by
    rw [lrM_apply, lrH_zero, lrL_zero, hB₀, hB₂, diag1_one, diag1_mul, diag1_mul, diag1_add,
      diag1_sub]; norm_num
  have hH1 : lrH B₀ B₂ 1 = D1 (1 / 5) := by
    rw [lrH_succ, hM0, diag1_inv (by norm_num), lrH_zero, hB₀, diag1_sq, diag1_mul]; norm_num
  have hL1 : lrL B₀ B₂ 1 = D1 (4 / 5) := by
    rw [lrL_succ, hM0, diag1_inv (by norm_num), lrL_zero, hB₂, diag1_sq, diag1_mul]; norm_num
  have hM1 : 1 - lrM B₀ B₂ 1 = D1 (17 / 25) := by
    rw [lrM_apply, hH1, hL1, diag1_one, diag1_mul, diag1_mul, diag1_add, diag1_sub]; norm_num
  have hL2 : lrL B₀ B₂ 2 = D1 (16 / 17) := by
    rw [lrL_succ, hM1, hL1, diag1_inv (by norm_num), diag1_sq, diag1_mul]; norm_num
  have hG0 : lrPartialSumG B₀ B₂ 0 0 0 = 2 / 3 := by simp [hB₂, D1]
  have hG1 : lrPartialSumG B₀ B₂ 1 0 0 = 14 / 15 := by
    rw [lrPartialSumG_succ, lrPartialSumG_zero, lrProdT_zero, hL1, hB₀, hB₂, diag1_mul, diag1_add]
    simp [D1]; norm_num
  have hG2 : lrPartialSumG B₀ B₂ 2 0 0 = 254 / 255 := by
    rw [lrPartialSumG_succ, Matrix.add_apply, hG1, lrProdT_succ, lrProdT_zero, hB₀, hH1, hL2,
      diag1_mul, diag1_mul]; simp [D1]; norm_num
  exact ⟨hG0, hG1, hG2, by simp only [Matrix.sub_apply, Matrix.one_apply_eq]; linarith,
    by simp only [Matrix.sub_apply, Matrix.one_apply_eq]; linarith,
    by simp only [Matrix.sub_apply, Matrix.one_apply_eq]; linarith⟩

/-- Non-vacuous `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.IsRateMatrix`. -/
theorem exists_isRateMatrix_fin2 :
    ∃ (A₀ A₁ A₂ R : Matrix (Fin 2) (Fin 2) ℝ), IsRateMatrix A₀ A₁ A₂ R ∧ R 0 0 ≠ R 1 1 :=
  ⟨diagonal ![1, 1], diagonal ![-3, -4], diagonal ![2, 3], diagonal ![1 / 2, 1 / 3],
    by rw [isRateMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq] <;> norm_num,
    by norm_num⟩

/-- Negative `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.IsRateMatrix`. -/
theorem exists_not_isRateMatrix_fin2 :
    ∃ (A₀ A₁ A₂ R : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsRateMatrix A₀ A₁ A₂ R :=
  ⟨diagonal ![1, 1], diagonal ![-3, -4], diagonal ![2, 3], 0, fun h ↦ by
    have h0 := congr_fun (congr_fun (isRateMatrix_iff.mp h) 0) 0; simp at h0⟩

/-- Non-vacuous `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.IsDualMatrixG`. -/
theorem exists_isDualMatrixG_fin2 :
    ∃ (A₀ A₁ A₂ G : Matrix (Fin 2) (Fin 2) ℝ), IsDualMatrixG A₀ A₁ A₂ G ∧ A₂ 0 0 ≠ A₂ 1 1 :=
  ⟨diagonal ![1, 1], diagonal ![-3, -4], diagonal ![2, 3], 1,
    by rw [isDualMatrixG_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num,
    by norm_num⟩

/-- Negative `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.IsDualMatrixG`. -/
theorem exists_not_isDualMatrixG_fin2 :
    ∃ (A₀ A₁ A₂ G : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsDualMatrixG A₀ A₁ A₂ G :=
  ⟨diagonal ![1, 1], diagonal ![-3, -4], diagonal ![2, 3], 0, fun h ↦ by
    have h0 := congr_fun (congr_fun (isDualMatrixG_iff.mp h) 0) 0; simp at h0⟩

/-- Concrete `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.subBlockRatio` ($= 42 / 73$). -/
theorem subBlockRatio_fin2_witness :
    subBlockRatio (1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
      (diagonal ![(1 : ℝ) / 2, (1 : ℝ) / 3]) (diagonal ![(1 : ℝ) / 4, (1 : ℝ) / 5]) =
      (42 : ℝ) / 73 := by
  rw [subBlockRatio_def, subBlockMass_def, subBlockMass_def, one_sub_diag_fin2, one_sub_diag_fin2,
    inv_diagonal_fin2 (by norm_num) (by norm_num), inv_diagonal_fin2 (by norm_num) (by norm_num)]
  simp only [vecMul, dotProduct, Pi.one_apply, one_mul, mul_one, Fin.sum_univ_two,
    diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Concrete `[Nontrivial]` `Fin 2` witness for `ProbabilityTheory.hasDerivAt_inv_one_sub`: for
$R(s) = \mathrm{diag}(s/2, s/3)$ at $s_0 = 1$, derivative is $\mathrm{diag}(2, 3/4)$. -/
theorem hasDerivAt_inv_one_sub_fin2_witness :
    HasDerivAt (fun s : ℝ ↦ (1 - diagonal ![s / 2, s / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹)
      (diagonal ![(2 : ℝ), (3 : ℝ) / 4]) (1 : ℝ) := by
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ diagonal ![s / 2, s / 3]
  let R' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1 / 3]
  have hR : HasDerivAt R R' 1 := by
    rw [hasDerivAt_matrix_iff_entrywise]; intro i j; fin_cases i <;> fin_cases j <;>
      first | simpa [R, R'] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
            | simpa [R, R'] using (hasDerivAt_id (1 : ℝ)).div_const 2
            | simpa [R, R'] using (hasDerivAt_id (1 : ℝ)).div_const 3
  have hmul1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - R 1) * diagonal ![2, (3 : ℝ) / 2] = 1 := by
    dsimp only [R]; rw [one_sub_diag_fin2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hval : (1 - R 1)⁻¹ * R' * (1 - R 1)⁻¹ = diagonal ![2, (3 : ℝ) / 4] := by
    dsimp only [R]; rw [one_sub_diag_fin2, inv_diagonal_fin2 (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact hval ▸
    hasDerivAt_inv_one_sub hR (isUnit_iff_exists.mpr ⟨_, hmul1, mul_eq_one_comm.mp hmul1⟩)
end ConcreteWitnesses

end ProbabilityTheory
