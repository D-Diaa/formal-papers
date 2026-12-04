module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Spectral Representation and Contraction of Normalized Ridge Residual Maps

This module develops the spectral representation, elementary rational shrinkage Lipschitz bound,
and Banach contraction fixed-point theory for the normalized squared ridge regression residual
iteration over finite real positive semidefinite kernel matrices.

## Main declarations

* `PaperLib.Matrix.ridgeResidualMap`, `PaperLib.Matrix.ridgeResidualMap_def`,
  `PaperLib.Matrix.ridgeResidualMap_nonneg`: normalized mean squared ridge regression residual
  `((card n * card m)⁻¹) * ∑ j, ∑ i, (X i j - ((K * (K + (e + κ) • 1)⁻¹) *ᵥ (X · j)) i) ^ 2`.
* `PaperLib.Matrix.ridgeResidualIter`, `PaperLib.Matrix.ridgeResidualIter_zero`,
  `PaperLib.Matrix.ridgeResidualIter_succ`: Picard iteration `t ↦ ridgeResidualIter K X κ e₀ t`
  of `e ↦ ridgeResidualMap K X e κ`.
* `PaperLib.Matrix.normalizedTargetEnergy`, `PaperLib.Matrix.normalizedTargetEnergy_def`,
  `PaperLib.Matrix.normalizedTargetEnergy_nonneg`: normalized squared Frobenius energy of `X`.
* `PaperLib.Matrix.ridgeSpectralWeight`, `PaperLib.Matrix.ridgeSpectralWeight_nonneg`,
  `PaperLib.Matrix.sum_ridgeSpectralWeight`: spectral decomposition weights along the orthonormal
  eigenbasis of a positive semidefinite matrix `K`.
* `PaperLib.Matrix.ridgeResidualMap_eq_sum_eigenvalues`, `PaperLib.Matrix.ridgeResidualMap_le`:
  exact spectral expansion and energy upper bound for `K.PosSemidef` and `0 < e + κ`.
* `PaperLib.Matrix.abs_ridgeShrinkageSq_sub_le`, `PaperLib.Matrix.abs_ridgeResidualMap_sub_le`:
  sharp `(1 / (2 * κ))` rational Lipschitz bound for `((x + κ) / (μ + x + κ)) ^ 2` and the
  resulting `(normalizedTargetEnergy X / (2 * κ))` Lipschitz bound on `[0, ∞)`.
* `PaperLib.Matrix.ridgeResidualSubMap`, `PaperLib.Matrix.ridgeResidualMap_contractingWith`,
  `PaperLib.Matrix.existsUnique_ridgeResidualFixedPoint_of_lt`,
  `PaperLib.Matrix.tendsto_ridgeResidualIter_of_lt`,
  `PaperLib.Matrix.existsUnique_ridgeResidualFixedPoint`,
  `PaperLib.Matrix.tendsto_ridgeResidualIter`: Banach contraction on `Set.Ici (0 : ℝ)`, unique
  fixed point, and geometric convergence (including the `1 / 4` contraction rate at
  `κ = 2 * normalizedTargetEnergy X`).
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal Topology
open Matrix

namespace PaperLib.Matrix

section Definitions

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Normalized squared ridge regression residual map for kernel matrix `K : Matrix m m ℝ`,
target matrix `X : Matrix m n ℝ`, regularization state `e : ℝ`, and offset `κ : ℝ`. -/
def ridgeResidualMap [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ) (e κ : ℝ) : ℝ :=
  ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ *
    ∑ j : n, ∑ i : m,
      (X i j - ((K * (K + (e + κ) • (1 : Matrix m m ℝ))⁻¹).mulVec fun r ↦ X r j) i) ^ 2

/-- Unfolding formula for `PaperLib.Matrix.ridgeResidualMap`. -/
theorem ridgeResidualMap_def [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ) (e κ : ℝ) :
    ridgeResidualMap K X e κ =
      ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ *
        ∑ j : n, ∑ i : m,
          (X i j - ((K * (K + (e + κ) • (1 : Matrix m m ℝ))⁻¹).mulVec fun r ↦ X r j) i) ^ 2 := by
  rfl

/-- `PaperLib.Matrix.ridgeResidualMap` is always nonnegative. -/
theorem ridgeResidualMap_nonneg [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ)
    (e κ : ℝ) : 0 ≤ ridgeResidualMap K X e κ := by
  rw [ridgeResidualMap_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Picard iteration of `e ↦ ridgeResidualMap K X e κ` starting from `e₀`. -/
def ridgeResidualIter [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ) (κ e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | t + 1 => ridgeResidualMap K X (ridgeResidualIter K X κ e₀ t) κ

/-- Base-case unfolding for `PaperLib.Matrix.ridgeResidualIter`. -/
@[simp, grind =]
theorem ridgeResidualIter_zero [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ)
    (κ e₀ : ℝ) :
    ridgeResidualIter K X κ e₀ 0 = e₀ := by
  rfl

/-- Step unfolding for `PaperLib.Matrix.ridgeResidualIter`. -/
@[simp, grind =]
theorem ridgeResidualIter_succ [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ)
    (κ e₀ : ℝ) (t : ℕ) :
    ridgeResidualIter K X κ e₀ (t + 1) =
      ridgeResidualMap K X (ridgeResidualIter K X κ e₀ t) κ := by
  rfl

/-- Every iterate `ridgeResidualIter K X κ e₀ t` is nonnegative whenever `0 ≤ e₀`. -/
theorem ridgeResidualIter_nonneg [DecidableEq m] (K : Matrix m m ℝ) (X : Matrix m n ℝ)
    (κ : ℝ) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (t : ℕ) :
    0 ≤ ridgeResidualIter K X κ e₀ t := by
  cases t with
  | zero => exact he₀
  | succ t => exact ridgeResidualMap_nonneg K X _ κ

/-- Normalized squared Frobenius energy `((card n * card m)⁻¹) * ∑ j, ∑ i, X i j ^ 2` of `X`. -/
def normalizedTargetEnergy (X : Matrix m n ℝ) : ℝ :=
  ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ * ∑ j : n, ∑ i : m, X i j ^ 2

/-- Unfolding formula for `PaperLib.Matrix.normalizedTargetEnergy`. -/
theorem normalizedTargetEnergy_def (X : Matrix m n ℝ) :
    normalizedTargetEnergy X =
      ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ * ∑ j : n, ∑ i : m, X i j ^ 2 := by
  rfl

/-- `PaperLib.Matrix.normalizedTargetEnergy` is always nonnegative. -/
theorem normalizedTargetEnergy_nonneg (X : Matrix m n ℝ) : 0 ≤ normalizedTargetEnergy X := by
  rw [normalizedTargetEnergy_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If `normalizedTargetEnergy X = 0`, then `ridgeResidualMap K X e κ = 0` for all `K, e, κ`. -/
theorem ridgeResidualMap_eq_zero_of_normalizedTargetEnergy_eq_zero [DecidableEq m]
    (K : Matrix m m ℝ) {X : Matrix m n ℝ} (hB : normalizedTargetEnergy X = 0) (e κ : ℝ) :
    ridgeResidualMap K X e κ = 0 := by
  rw [normalizedTargetEnergy_def, mul_eq_zero] at hB
  rcases hB with hcard | hsum
  · rw [ridgeResidualMap_def, hcard, zero_mul]
  · have hX0 : ∀ j : n, ∀ i : m, X i j = 0 := by
      intro j i
      have hj : ∑ i' : m, X i' j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
          hsum j (Finset.mem_univ j)
      have hi : X i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hj i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    rw [ridgeResidualMap_def]
    simp [hX0, show (fun _ : m ↦ (0 : ℝ)) = 0 from rfl]

end Definitions

/-! ### Spectral decomposition of the normalized ridge residual map -/

section Spectral

private lemma posDef_add_smul_one_of_posSemidef {m : Type*} [Finite m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix m m ℝ)).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  have h1 : (lam • (1 : Matrix m m ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  simpa only [add_comm] using h1.posSemidef_add hK

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

private lemma spectral_unitary_mul_transpose {K : Matrix m m ℝ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix m m ℝ) * (hK.eigenvectorUnitary : Matrix m m ℝ)ᵀ = 1 := by
  have h1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h1

private lemma spectral_unitary_transpose_mul {K : Matrix m m ℝ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix m m ℝ)ᵀ * (hK.eigenvectorUnitary : Matrix m m ℝ) = 1 := by
  have h1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h1

private lemma spectral_decomp_real {K : Matrix m m ℝ} (hK : K.IsHermitian) :
    K = (hK.eigenvectorUnitary : Matrix m m ℝ) * diagonal hK.eigenvalues *
      (hK.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  have hspec := hK.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

private lemma inv_add_smul_one_eq_spectral {K : Matrix m m ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix m m ℝ))⁻¹ =
      (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ) *
        diagonal (fun r ↦ (hK.isHermitian.eigenvalues r + lam)⁻¹) *
        (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  set U : Matrix m m ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  set μ : m → ℝ := hK.isHermitian.eigenvalues
  have hUUT : U * Uᵀ = 1 := spectral_unitary_mul_transpose hK.isHermitian
  have hUTU : Uᵀ * U = 1 := spectral_unitary_transpose_mul hK.isHermitian
  have hK_eq : K = U * diagonal μ * Uᵀ := spectral_decomp_real hK.isHermitian
  have hKlam : K + lam • (1 : Matrix m m ℝ) = U * diagonal (fun r ↦ μ r + lam) * Uᵀ := by
    have hdiag_lam : diagonal (fun _ : m ↦ lam) = lam • (1 : Matrix m m ℝ) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
    have hsmul : lam • (1 : Matrix m m ℝ) = U * diagonal (fun _ : m ↦ lam) * Uᵀ := by
      rw [hdiag_lam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    rw [hK_eq, hsmul, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  refine Matrix.inv_eq_right_inv ?_
  rw [hKlam]
  calc (U * diagonal (fun r ↦ μ r + lam) * Uᵀ) * (U * diagonal (fun r ↦ (μ r + lam)⁻¹) * Uᵀ)
      = U * (diagonal (fun r ↦ μ r + lam) * ((Uᵀ * U) * diagonal (fun r ↦ (μ r +
        lam)⁻¹))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun r ↦ (μ r + lam) * (μ r + lam)⁻¹) * Uᵀ := by
          rw [hUTU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * (1 : Matrix m m ℝ) * Uᵀ := by
          have hdiag : diagonal (fun r ↦ (μ r + lam) * (μ r + lam)⁻¹) = (1 : Matrix m m ℝ) := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext r
            have hpos : 0 < μ r + lam := add_pos_of_nonneg_of_pos (hK.eigenvalues_nonneg r) hlam
            exact mul_inv_cancel₀ hpos.ne'
          rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, hUUT]

private lemma one_sub_mul_inv_add_smul_one_eq_spectral {K : Matrix m m ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (1 : Matrix m m ℝ) - K * (K + lam • (1 : Matrix m m ℝ))⁻¹ =
      (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ) *
        diagonal (fun r ↦ lam / (hK.isHermitian.eigenvalues r + lam)) *
        (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  have hpd : (K + lam • (1 : Matrix m m ℝ)).PosDef := posDef_add_smul_one_of_posSemidef hK hlam
  let _ : Invertible (K + lam • (1 : Matrix m m ℝ)) := hpd.isUnit.invertible
  have hsub :
      (1 : Matrix m m ℝ) - K * (K + lam • (1 : Matrix m m ℝ))⁻¹ =
        lam • (K + lam • (1 : Matrix m m ℝ))⁻¹ := by
    calc (1 : Matrix m m ℝ) - K * (K + lam • (1 : Matrix m m ℝ))⁻¹
        = (K + lam • (1 : Matrix m m ℝ)) * (K + lam • (1 : Matrix m m ℝ))⁻¹ -
            K * (K + lam • (1 : Matrix m m ℝ))⁻¹ := by
            rw [Matrix.mul_inv_of_invertible]
      _ = ((K + lam • (1 : Matrix m m ℝ)) - K) * (K + lam • (1 : Matrix m m ℝ))⁻¹ := by
            rw [← Matrix.sub_mul]
      _ = (lam • (1 : Matrix m m ℝ)) * (K + lam • (1 : Matrix m m ℝ))⁻¹ := by
            rw [add_sub_cancel_left]
      _ = lam • (K + lam • (1 : Matrix m m ℝ))⁻¹ := by
            rw [Matrix.smul_mul, Matrix.one_mul]
  have hdiag_div :
      lam • diagonal (fun r ↦ (hK.isHermitian.eigenvalues r + lam)⁻¹) =
        diagonal (fun r ↦ lam / (hK.isHermitian.eigenvalues r + lam)) := by
    ext i j
    simp [Matrix.diagonal, div_eq_mul_inv]
  rw [hsub, inv_add_smul_one_eq_spectral hK hlam, ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag_div]

private lemma sum_sq_orth_mulVec {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (z : m → ℝ) :
    ∑ i : m, (U *ᵥ z) i ^ 2 = ∑ r : m, z r ^ 2 := by
  have h1 : ∑ i : m, (U *ᵥ z) i ^ 2 = (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by
    simp only [dotProduct, sq]
  have h2 : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ z)) := by
    calc (U *ᵥ z) ⬝ᵥ (U *ᵥ z)
        = ((U *ᵥ z) ᵥ* U) ⬝ᵥ z := Matrix.dotProduct_mulVec (U *ᵥ z) U z
      _ = (Uᵀ *ᵥ (U *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
      _ = z ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ z)) := dotProduct_comm _ _
  rw [h1, h2, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  simp only [dotProduct, sq]

/-- Spectral decomposition weights
`((card n * card m)⁻¹) * ∑ j, (Uᵀ *ᵥ (X · j)) r ^ 2` along the orthonormal eigenbasis `U` of a
positive semidefinite matrix `K`. -/
def ridgeSpectralWeight {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ) (r : m) : ℝ :=
  ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ *
    ∑ j : n, ((hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)ᵀ *ᵥ fun i ↦ X i j) r ^ 2

/-- Unfolding formula for `PaperLib.Matrix.ridgeSpectralWeight`. -/
theorem ridgeSpectralWeight_def {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ)
    (r : m) :
    ridgeSpectralWeight hK X r =
      ((Fintype.card n : ℝ) * (Fintype.card m : ℝ))⁻¹ *
        ∑ j : n, ((hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)ᵀ *ᵥ fun i ↦ X i j) r ^ 2 := by
  rfl

/-- Every spectral weight `ridgeSpectralWeight hK X r` is nonnegative. -/
theorem ridgeSpectralWeight_nonneg {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ)
    (r : m) : 0 ≤ ridgeSpectralWeight hK X r := by
  rw [ridgeSpectralWeight_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The spectral weights sum to `normalizedTargetEnergy X`. -/
theorem sum_ridgeSpectralWeight {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ) :
    ∑ r : m, ridgeSpectralWeight hK X r = normalizedTargetEnergy X := by
  set U : Matrix m m ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  have hUUT : U * Uᵀ = 1 := spectral_unitary_mul_transpose hK.isHermitian
  have hUTU : Uᵀ * U = 1 := spectral_unitary_transpose_mul hK.isHermitian
  simp_rw [ridgeSpectralWeight_def]
  rw [← Finset.mul_sum, Finset.sum_comm, normalizedTargetEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun i : m ↦ X i j) = U *ᵥ (Uᵀ *ᵥ fun r : m ↦ X r j) := by
    rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  have hsq : ∑ i : m, X i j ^ 2 = ∑ i : m, (U *ᵥ (Uᵀ *ᵥ fun r : m ↦ X r j)) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrFun hcol i]
  have horth : ∑ i : m, (U *ᵥ (Uᵀ *ᵥ fun r : m ↦ X r j)) i ^ 2 =
      ∑ r : m, (Uᵀ *ᵥ fun i : m ↦ X i j) r ^ 2 :=
    sum_sq_orth_mulVec hUTU (Uᵀ *ᵥ fun i : m ↦ X i j)
  exact horth.symm.trans hsq.symm

/-- Exact spectral expansion of `ridgeResidualMap K X e κ` for a positive semidefinite kernel
matrix `K` and strictly positive total regularization `0 < e + κ`. -/
theorem ridgeResidualMap_eq_sum_eigenvalues {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {e κ : ℝ} (hlam : 0 < e + κ) :
    ridgeResidualMap K X e κ =
      ∑ r : m,
        ridgeSpectralWeight hK X r *
          ((e + κ) / (hK.isHermitian.eigenvalues r + (e + κ))) ^ 2 := by
  set U : Matrix m m ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  set μ : m → ℝ := hK.isHermitian.eigenvalues
  set lam : ℝ := e + κ
  have hUTU : Uᵀ * U = 1 := spectral_unitary_transpose_mul hK.isHermitian
  have hres_mat :
      (1 : Matrix m m ℝ) - K * (K + lam • (1 : Matrix m m ℝ))⁻¹ =
        U * diagonal (fun r ↦ lam / (μ r + lam)) * Uᵀ :=
    one_sub_mul_inv_add_smul_one_eq_spectral hK hlam
  rw [ridgeResidualMap_def]
  simp_rw [ridgeSpectralWeight_def, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set v : m → ℝ := fun i ↦ X i j
  have hdiff (i : m) :
      v i - ((K * (K + lam • (1 : Matrix m m ℝ))⁻¹) *ᵥ v) i =
        (U *ᵥ (diagonal (fun r ↦ lam / (μ r + lam)) *ᵥ (Uᵀ *ᵥ v))) i := by
    have h1 :
        v i - ((K * (K + lam • (1 : Matrix m m ℝ))⁻¹) *ᵥ v) i =
          (((1 : Matrix m m ℝ) - K * (K + lam • (1 : Matrix m m ℝ))⁻¹) *ᵥ v) i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [h1, hres_mat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsum_eq :
      ∑ i : m, (X i j - ((K * (K + (e + κ) • (1 : Matrix m m ℝ))⁻¹).mulVec fun r ↦ X r j) i) ^ 2 =
        ∑ i : m, (U *ᵥ (diagonal (fun r ↦ lam / (μ r + lam)) *ᵥ (Uᵀ *ᵥ v))) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiff i]
  rw [hsum_eq, sum_sq_orth_mulVec hUTU]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Energy upper bound `ridgeResidualMap K X e κ ≤ normalizedTargetEnergy X` for `K.PosSemidef`
and `0 < e + κ`. -/
theorem ridgeResidualMap_le {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ)
    {e κ : ℝ} (hlam : 0 < e + κ) :
    ridgeResidualMap K X e κ ≤ normalizedTargetEnergy X := by
  rw [ridgeResidualMap_eq_sum_eigenvalues hK X hlam, ← sum_ridgeSpectralWeight hK X]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hμ : 0 ≤ hK.isHermitian.eigenvalues r := hK.eigenvalues_nonneg r
  have hden_pos : 0 < hK.isHermitian.eigenvalues r + (e + κ) := by linarith
  have hfrac_nonneg : 0 ≤ (e + κ) / (hK.isHermitian.eigenvalues r + (e + κ)) :=
    div_nonneg hlam.le hden_pos.le
  have hfrac_le_one : (e + κ) / (hK.isHermitian.eigenvalues r + (e + κ)) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hsq_le : ((e + κ) / (hK.isHermitian.eigenvalues r + (e + κ))) ^ 2 ≤ 1 := by
    nlinarith
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hsq_le (ridgeSpectralWeight_nonneg hK X r)

end Spectral

/-! ### Elementary rational shrinkage bound and Lipschitz estimate -/

section Lipschitz

/-- Elementary rational Lipschitz bound for the squared ridge shrinkage factor:
for `0 ≤ μ`, `0 < κ`, `0 ≤ x`, and `0 ≤ y`,
`|((x + κ) / (μ + x + κ)) ^ 2 - ((y + κ) / (μ + y + κ)) ^ 2| ≤ (1 / (2 * κ)) * |x - y|`. -/
theorem abs_ridgeShrinkageSq_sub_le {μ κ x y : ℝ}
    (hμ : 0 ≤ μ) (hκ : 0 < κ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((x + κ) / (μ + x + κ)) ^ 2 - ((y + κ) / (μ + y + κ)) ^ 2| ≤
      (1 / (2 * κ)) * |x - y| := by
  set a : ℝ := μ + x + κ
  set b : ℝ := μ + y + κ
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have ha_ge : κ ≤ a := by linarith
  have hb_ge : κ ≤ b := by linarith
  set C : ℝ := μ * ((x + κ) * b + (y + κ) * a) / (a ^ 2 * b ^ 2)
  have hid : ((x + κ) / a) ^ 2 - ((y + κ) / b) ^ 2 = (x - y) * C := by
    dsimp [C]
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [ha0, hb0]
    dsimp [a, b]
    ring
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hC_split : C = (μ * (x + κ) / a ^ 2) / b + (μ * (y + κ) / b ^ 2) / a := by
    dsimp [C]
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [ha0, hb0]
  have hterm1 : (μ * (x + κ) / a ^ 2) / b ≤ 1 / (4 * κ) := by
    have ham : 4 * (μ * (x + κ)) ≤ a ^ 2 := by
      dsimp [a]
      nlinarith [sq_nonneg (μ - (x + κ))]
    have hq : μ * (x + κ) / a ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos ha) (by norm_num)]
      linarith
    have hq_nonneg : 0 ≤ μ * (x + κ) / a ^ 2 := by positivity
    calc (μ * (x + κ) / a ^ 2) / b
        ≤ (μ * (x + κ) / a ^ 2) / κ := div_le_div_of_nonneg_left hq_nonneg hκ hb_ge
      _ ≤ (1 / 4 : ℝ) / κ := div_le_div_of_nonneg_right hq hκ.le
      _ = 1 / (4 * κ) := by ring
  have hterm2 : (μ * (y + κ) / b ^ 2) / a ≤ 1 / (4 * κ) := by
    have ham : 4 * (μ * (y + κ)) ≤ b ^ 2 := by
      dsimp [b]
      nlinarith [sq_nonneg (μ - (y + κ))]
    have hq : μ * (y + κ) / b ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hb) (by norm_num)]
      linarith
    have hq_nonneg : 0 ≤ μ * (y + κ) / b ^ 2 := by positivity
    calc (μ * (y + κ) / b ^ 2) / a
        ≤ (μ * (y + κ) / b ^ 2) / κ := div_le_div_of_nonneg_left hq_nonneg hκ ha_ge
      _ ≤ (1 / 4 : ℝ) / κ := div_le_div_of_nonneg_right hq hκ.le
      _ = 1 / (4 * κ) := by ring
  have hC_le : C ≤ 1 / (2 * κ) := by
    calc C = (μ * (x + κ) / a ^ 2) / b + (μ * (y + κ) / b ^ 2) / a := hC_split
      _ ≤ 1 / (4 * κ) + 1 / (4 * κ) := add_le_add hterm1 hterm2
      _ = 1 / (2 * κ) := by
          field_simp [hκ.ne']
          ring
  rw [hid, abs_mul, abs_of_nonneg hC_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hC_le (abs_nonneg _)

/-- Global Lipschitz bound on `[0, ∞)` for `e ↦ ridgeResidualMap K X e κ` when `K.PosSemidef`
and `0 < κ`:
`|ridgeResidualMap K X x κ - ridgeResidualMap K X y κ| ≤
  (normalizedTargetEnergy X / (2 * κ)) * |x - y|`. -/
theorem abs_ridgeResidualMap_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) (X : Matrix m n ℝ) {κ x y : ℝ}
    (hκ : 0 < κ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ridgeResidualMap K X x κ - ridgeResidualMap K X y κ| ≤
      (normalizedTargetEnergy X / (2 * κ)) * |x - y| := by
  have hxκ : 0 < x + κ := by linarith
  have hyκ : 0 < y + κ := by linarith
  rw [ridgeResidualMap_eq_sum_eigenvalues hK X hxκ, ridgeResidualMap_eq_sum_eigenvalues hK X hyκ,
    ← Finset.sum_sub_distrib]
  calc |∑ r : m,
          (ridgeSpectralWeight hK X r *
              ((x + κ) / (hK.isHermitian.eigenvalues r + (x + κ))) ^ 2 -
            ridgeSpectralWeight hK X r *
              ((y + κ) / (hK.isHermitian.eigenvalues r + (y + κ))) ^ 2)|
      ≤ ∑ r : m,
          |ridgeSpectralWeight hK X r *
              ((x + κ) / (hK.isHermitian.eigenvalues r + (x + κ))) ^ 2 -
            ridgeSpectralWeight hK X r *
              ((y + κ) / (hK.isHermitian.eigenvalues r + (y + κ))) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : m,
          ridgeSpectralWeight hK X r *
            |((x + κ) / (hK.isHermitian.eigenvalues r + (x + κ))) ^ 2 -
              ((y + κ) / (hK.isHermitian.eigenvalues r + (y + κ))) ^ 2| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (ridgeSpectralWeight_nonneg hK X r)]
    _ ≤ ∑ r : m, ridgeSpectralWeight hK X r * ((1 / (2 * κ)) * |x - y|) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (ridgeSpectralWeight_nonneg hK X r)
        simpa only [add_assoc] using
          abs_ridgeShrinkageSq_sub_le (hK.eigenvalues_nonneg r) hκ hx hy
    _ = (∑ r : m, ridgeSpectralWeight hK X r) * ((1 / (2 * κ)) * |x - y|) := by
        rw [← Finset.sum_mul]
    _ = (normalizedTargetEnergy X / (2 * κ)) * |x - y| := by
        rw [sum_ridgeSpectralWeight hK X]
        ring

end Lipschitz

/-! ### Banach contraction and Picard iteration convergence on `[0, ∞)` -/

section Contraction

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Restriction of `e ↦ ridgeResidualMap K X e κ` to the closed half-line `Set.Ici (0 : ℝ)`. -/
def ridgeResidualSubMap (K : Matrix m m ℝ) (X : Matrix m n ℝ) (κ : ℝ)
    (e : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨ridgeResidualMap K X e.1 κ, ridgeResidualMap_nonneg K X e.1 κ⟩

/-- Unfolding formula for the subtype value of `PaperLib.Matrix.ridgeResidualSubMap`. -/
@[simp, grind =]
theorem coe_ridgeResidualSubMap (K : Matrix m m ℝ) (X : Matrix m n ℝ) (κ : ℝ)
    (e : Set.Ici (0 : ℝ)) :
    (ridgeResidualSubMap K X κ e : ℝ) = ridgeResidualMap K X e.1 κ := by
  rfl

/-- When `K.PosSemidef`, `0 < κ`, and `normalizedTargetEnergy X < 2 * κ`, the restricted residual
map `ridgeResidualSubMap K X κ` is a Banach contraction on `Set.Ici (0 : ℝ)` with Lipschitz
constant `normalizedTargetEnergy X / (2 * κ)`. -/
theorem ridgeResidualMap_contractingWith {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {κ : ℝ} (hκ : 0 < κ) (hB : normalizedTargetEnergy X < 2 * κ) :
    ContractingWith
      ⟨normalizedTargetEnergy X / (2 * κ),
        div_nonneg (normalizedTargetEnergy_nonneg X) (by positivity)⟩
      (ridgeResidualSubMap K X κ) := by
  refine ⟨?_, ?_⟩
  · exact (div_lt_one (by positivity)).mpr hB
  · refine LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_ridgeResidualSubMap,
      coe_ridgeResidualSubMap]
    exact abs_ridgeResidualMap_sub_le hK X hκ e₁.2 e₂.2

/-- Any nonnegative fixed point `eStar` of `e ↦ ridgeResidualMap K X e κ` with `K.PosSemidef`
and `0 < κ` satisfies `eStar ≤ normalizedTargetEnergy X`. -/
theorem ridgeResidualFixedPoint_le {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {κ eStar : ℝ} (hκ : 0 < κ) (heStar : 0 ≤ eStar)
    (hfix : ridgeResidualMap K X eStar κ = eStar) :
    eStar ≤ normalizedTargetEnergy X := by
  rw [← hfix]
  exact ridgeResidualMap_le hK X (by linarith)

/-- Existence and uniqueness of a nonnegative fixed point of `e ↦ ridgeResidualMap K X e κ`
whenever `K.PosSemidef`, `0 < κ`, and `normalizedTargetEnergy X < 2 * κ`. -/
theorem existsUnique_ridgeResidualFixedPoint_of_lt {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {κ : ℝ} (hκ : 0 < κ) (hB : normalizedTargetEnergy X < 2 * κ) :
    ∃! eStar : ℝ, 0 ≤ eStar ∧ ridgeResidualMap K X eStar κ = eStar := by
  have hcw := ridgeResidualMap_contractingWith hK X hκ hB
  have hcomp : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hne : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  let zStar : Set.Ici (0 : ℝ) := ContractingWith.fixedPoint (ridgeResidualSubMap K X κ) hcw
  have hfix_sub : ridgeResidualSubMap K X κ zStar = zStar :=
    ContractingWith.fixedPoint_isFixedPt hcw
  refine ⟨zStar.1, ⟨zStar.2, congrArg Subtype.val hfix_sub⟩, ?_⟩
  rintro e ⟨he0, hefix⟩
  have he_sub : ridgeResidualSubMap K X κ ⟨e, he0⟩ = ⟨e, he0⟩ := Subtype.ext hefix
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hcw he_sub)

/-- Geometric convergence bound for `ridgeResidualIter K X κ e₀` toward any nonnegative fixed
point `eStar` when `K.PosSemidef`, `0 < κ`, and `0 ≤ e₀`. -/
theorem abs_ridgeResidualIter_sub_le {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {κ eStar e₀ : ℝ} (hκ : 0 < κ) (heStar : 0 ≤ eStar)
    (hfix : ridgeResidualMap K X eStar κ = eStar) (he₀ : 0 ≤ e₀) (t : ℕ) :
    |ridgeResidualIter K X κ e₀ t - eStar| ≤
      (normalizedTargetEnergy X / (2 * κ)) ^ t * |e₀ - eStar| := by
  induction t with
  | zero =>
    simp only [ridgeResidualIter_zero, pow_zero, one_mul, le_rfl]
  | succ t ih =>
    conv_lhs => rw [ridgeResidualIter_succ, ← hfix]
    have ht0 : 0 ≤ ridgeResidualIter K X κ e₀ t := ridgeResidualIter_nonneg K X κ he₀ t
    have hstep := abs_ridgeResidualMap_sub_le hK X hκ ht0 heStar
    have hL_nonneg : 0 ≤ normalizedTargetEnergy X / (2 * κ) :=
      div_nonneg (normalizedTargetEnergy_nonneg X) (by positivity)
    calc |ridgeResidualMap K X (ridgeResidualIter K X κ e₀ t) κ -
            ridgeResidualMap K X eStar κ|
        ≤ (normalizedTargetEnergy X / (2 * κ)) * |ridgeResidualIter K X κ e₀ t - eStar| := hstep
      _ ≤ (normalizedTargetEnergy X / (2 * κ)) *
            ((normalizedTargetEnergy X / (2 * κ)) ^ t * |e₀ - eStar|) :=
          mul_le_mul_of_nonneg_left ih hL_nonneg
      _ = (normalizedTargetEnergy X / (2 * κ)) ^ (t + 1) * |e₀ - eStar| := by
          rw [pow_succ', mul_assoc]

/-- Convergence of the Picard iteration `ridgeResidualIter K X κ e₀` to the unique nonnegative
fixed point `eStar` as `t → ∞` whenever `K.PosSemidef`, `0 < κ`,
`normalizedTargetEnergy X < 2 * κ`, and `0 ≤ e₀`. -/
theorem tendsto_ridgeResidualIter_of_lt {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {κ eStar e₀ : ℝ} (hκ : 0 < κ) (hB : normalizedTargetEnergy X < 2 * κ)
    (heStar : 0 ≤ eStar) (hfix : ridgeResidualMap K X eStar κ = eStar) (he₀ : 0 ≤ e₀) :
    Filter.Tendsto (ridgeResidualIter K X κ e₀) Filter.atTop (𝓝 eStar) := by
  set L : ℝ := normalizedTargetEnergy X / (2 * κ)
  have hL0 : 0 ≤ L := div_nonneg (normalizedTargetEnergy_nonneg X) (by positivity)
  have hL1 : L < 1 := (div_lt_one (by positivity)).mpr hB
  have hpow : Filter.Tendsto (fun t : ℕ ↦ L ^ t * |e₀ - eStar|) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).mul_const |e₀ - eStar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hpow
  intro t
  rw [Real.norm_eq_abs]
  exact abs_ridgeResidualIter_sub_le hK X hκ heStar hfix he₀ t

/-- Existence and uniqueness of a nonnegative fixed point of `e ↦ ridgeResidualMap K X e κ`
at the canonical offset `κ = 2 * normalizedTargetEnergy X` for any positive semidefinite
kernel matrix `K`. -/
theorem existsUnique_ridgeResidualFixedPoint {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) :
    ∃! eStar : ℝ,
      0 ≤ eStar ∧ ridgeResidualMap K X eStar (2 * normalizedTargetEnergy X) = eStar := by
  rcases eq_or_lt_of_le (normalizedTargetEnergy_nonneg X) with hB0 | hBpos
  · have hB0' : normalizedTargetEnergy X = 0 := hB0.symm
    refine ⟨0, ⟨le_rfl, ridgeResidualMap_eq_zero_of_normalizedTargetEnergy_eq_zero K hB0' 0 _⟩, ?_⟩
    rintro e ⟨_, hefix⟩
    rw [← hefix]
    exact ridgeResidualMap_eq_zero_of_normalizedTargetEnergy_eq_zero K hB0' e _
  · have hκ : 0 < 2 * normalizedTargetEnergy X := by linarith
    have hB : normalizedTargetEnergy X < 2 * (2 * normalizedTargetEnergy X) := by linarith
    exact existsUnique_ridgeResidualFixedPoint_of_lt hK X hκ hB

/-- Geometric convergence rate `(1 / 4) ^ t * |e₀ - eStar|` at the canonical offset
`κ = 2 * normalizedTargetEnergy X`. -/
theorem abs_ridgeResidualIter_sub_canonical_le {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {eStar e₀ : ℝ} (heStar : 0 ≤ eStar)
    (hfix : ridgeResidualMap K X eStar (2 * normalizedTargetEnergy X) = eStar) (he₀ : 0 ≤ e₀)
    (t : ℕ) :
    |ridgeResidualIter K X (2 * normalizedTargetEnergy X) e₀ t - eStar| ≤
      (1 / 4 : ℝ) ^ t * |e₀ - eStar| := by
  rcases eq_or_lt_of_le (normalizedTargetEnergy_nonneg X) with hB0 | hBpos
  · have hB0' : normalizedTargetEnergy X = 0 := hB0.symm
    have heStar0 : eStar = 0 := by
      rw [← hfix]
      exact ridgeResidualMap_eq_zero_of_normalizedTargetEnergy_eq_zero K hB0' eStar _
    cases t with
    | zero =>
      simp only [ridgeResidualIter_zero, pow_zero, one_mul, le_rfl]
    | succ t =>
      rw [ridgeResidualIter_succ,
        ridgeResidualMap_eq_zero_of_normalizedTargetEnergy_eq_zero K hB0' _ _, heStar0,
        sub_self, abs_zero]
      positivity
  · have hκ : 0 < 2 * normalizedTargetEnergy X := by linarith
    have hrate : normalizedTargetEnergy X / (2 * (2 * normalizedTargetEnergy X)) = 1 / 4 := by
      field_simp [hBpos.ne']
      ring
    simpa only [hrate] using abs_ridgeResidualIter_sub_le hK X hκ heStar hfix he₀ t

/-- Global convergence of the Picard iteration `ridgeResidualIter K X κ e₀` to the unique
nonnegative fixed point `eStar` at the canonical offset `κ = 2 * normalizedTargetEnergy X`
from every initial state `0 ≤ e₀`. -/
theorem tendsto_ridgeResidualIter {K : Matrix m m ℝ} (hK : K.PosSemidef)
    (X : Matrix m n ℝ) {eStar e₀ : ℝ} (heStar : 0 ≤ eStar)
    (hfix : ridgeResidualMap K X eStar (2 * normalizedTargetEnergy X) = eStar) (he₀ : 0 ≤ e₀) :
    Filter.Tendsto (ridgeResidualIter K X (2 * normalizedTargetEnergy X) e₀)
      Filter.atTop (𝓝 eStar) := by
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) ^ t * |e₀ - eStar|) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const |e₀ - eStar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hpow
  intro t
  rw [Real.norm_eq_abs]
  exact abs_ridgeResidualIter_sub_canonical_le hK X heStar hfix he₀ t

end Contraction

/-! ### Concrete two-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: for `K = 1`, `X = 1`, and canonical offset
`κ = 2 * normalizedTargetEnergy X = 1`, `K` is strictly positive definite, `K ≠ 0`, `X ≠ 0`,
`normalizedTargetEnergy X = 1 / 2`, `ridgeResidualSubMap K X 1` contracts on `Set.Ici (0 : ℝ)`
with factor `1 / 4`, and there is a unique nonnegative fixed point in `[0, 1 / 2]`. -/
private theorem ridgeResidual_finTwo_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    K.PosDef ∧
      K ≠ 0 ∧
      X ≠ 0 ∧
      normalizedTargetEnergy X = 1 / 2 ∧
      ContractingWith ⟨1 / 4, by norm_num⟩ (ridgeResidualSubMap K X 1) ∧
      ∃! eStar : ℝ, 0 ≤ eStar ∧ ridgeResidualMap K X eStar 1 = eStar := by
  intro K X
  have hK_pd : K.PosDef := Matrix.PosDef.one
  have hK_ne : K ≠ 0 := one_ne_zero
  have hX_ne : X ≠ 0 := one_ne_zero
  have hB : normalizedTargetEnergy X = 1 / 2 := by
    rw [normalizedTargetEnergy_def]
    simp [X, Fin.sum_univ_two]
    norm_num
  have hB_lt : normalizedTargetEnergy X < 2 * (1 : ℝ) := by linarith
  have hcw := ridgeResidualMap_contractingWith hK_pd.posSemidef X zero_lt_one hB_lt
  have hrate : normalizedTargetEnergy X / (2 * (1 : ℝ)) = 1 / 4 := by
    rw [hB]
    norm_num
  have hcw' : ContractingWith ⟨1 / 4, by norm_num⟩ (ridgeResidualSubMap K X 1) := by
    simpa only [hrate] using hcw
  refine ⟨hK_pd, hK_ne, hX_ne, hB, hcw', ?_⟩
  exact existsUnique_ridgeResidualFixedPoint_of_lt hK_pd.posSemidef X zero_lt_one hB_lt

/-- Offset-threshold sharpness witness on `Fin 2`: for `K = 1`, `X = (10 : ℝ) • 1`, and
`κ = 1 > 0`, we have `normalizedTargetEnergy X = 50 > 2 * κ` and
`|ridgeResidualMap K X 1 κ - ridgeResidualMap K X 0 κ| = 175 / 18 > 1 = |1 - 0|`, showing that
positivity `0 < κ` alone does not make `ridgeResidualMap K X · κ` a contraction without an offset
bound relative to `normalizedTargetEnergy X`. -/
private theorem ridgeResidual_small_offset_noncontraction_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
    let κ : ℝ := 1
    K.PosDef ∧
      K ≠ 0 ∧
      X ≠ 0 ∧
      0 < κ ∧
      normalizedTargetEnergy X = 50 ∧
      |ridgeResidualMap K X 1 κ - ridgeResidualMap K X 0 κ| = 175 / 18 ∧
      |(1 : ℝ) - 0| < |ridgeResidualMap K X 1 κ - ridgeResidualMap K X 0 κ| := by
  intro K X κ
  have hK_pd : K.PosDef := Matrix.PosDef.one
  have hK_ne : K ≠ 0 := one_ne_zero
  have hX_ne : X ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [X] at h00
  have hB : normalizedTargetEnergy X = 50 := by
    rw [normalizedTargetEnergy_def]
    simp [X, Fin.sum_univ_two]
    norm_num
  have heval (e : ℝ) (he : 0 ≤ e) :
      ridgeResidualMap K X e κ = 50 * ((e + 1) / (e + 2)) ^ 2 := by
    have hlam : 0 < e + κ := by dsimp [κ]; linarith
    rw [ridgeResidualMap_eq_sum_eigenvalues hK_pd.posSemidef X hlam]
    have hU : (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      spectral_unitary_transpose_mul hK_pd.posSemidef.isHermitian
    have heig (r : Fin 2) : hK_pd.posSemidef.isHermitian.eigenvalues r = 1 := by
      have hspec := spectral_decomp_real hK_pd.posSemidef.isHermitian
      have hdiag : diagonal hK_pd.posSemidef.isHermitian.eigenvalues = 1 := by
        calc diagonal hK_pd.posSemidef.isHermitian.eigenvalues
            = 1 * diagonal hK_pd.posSemidef.isHermitian.eigenvalues * 1 := by
                rw [Matrix.one_mul, Matrix.mul_one]
          _ = ((hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) *
                diagonal hK_pd.posSemidef.isHermitian.eigenvalues *
                ((hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                  (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ))
                    := by
                rw [hU]
          _ = (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                ((hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
                  diagonal hK_pd.posSemidef.isHermitian.eigenvalues *
                  (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
                (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
                simp only [Matrix.mul_assoc]
          _ = (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                K *
                (hK_pd.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
                rw [← hspec]
          _ = 1 := by
                dsimp [K]
                rw [Matrix.mul_one, hU]
      simpa using congrFun (congrFun hdiag r) r
    have hsum_w :
        ∑ r : Fin 2, ridgeSpectralWeight hK_pd.posSemidef X r = 50 := by
      rw [sum_ridgeSpectralWeight, hB]
    simp_rw [heig]
    rw [← Finset.sum_mul, hsum_w]
    dsimp [κ]
    ring
  have hf1 : ridgeResidualMap K X 1 κ = 200 / 9 := by
    rw [heval 1 zero_le_one]
    norm_num
  have hf0 : ridgeResidualMap K X 0 κ = 25 / 2 := by
    rw [heval 0 le_rfl]
    norm_num
  have habs : |ridgeResidualMap K X 1 κ - ridgeResidualMap K X 0 κ| = 175 / 18 := by
    rw [hf1, hf0]
    norm_num
  refine ⟨hK_pd, hK_ne, hX_ne, zero_lt_one, hB, habs, ?_⟩
  rw [habs]
  norm_num

end Witnesses

end PaperLib.Matrix
