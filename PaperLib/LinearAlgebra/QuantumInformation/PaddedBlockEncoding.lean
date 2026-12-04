/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.QuantumInformation.SparseBlockEncoding

import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Zero-Padded Rectangular Block Encodings and Register Algebra

This module develops rectangular matrix block encodings via square zero-padding into
$2^r$-dimensional qubit system registers, proving spectral-norm and Moore–Penrose pseudoinverse
preservation together with a closed algebraic calculus under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Minimal padded qubit count and tensor padding gap**: `minPadQubits m n = ⌈log₂(max m n)⌉`
   with its Galois connection `minPadQubits_le_iff`, and `paddingGap a b ∈ {0, 1}` for
   `1 ≤ a, b`.
2. **Square zero-padded rectangular matrices**: `zeroPadMatrix N A` embedding an `n × m` matrix
   into the top-left corner of an `N × N` matrix, compatibility with ring/module operations,
   transposition, conjugate transposition, and composable multiplication (`m ≤ N`), $\ell^2$
   operator-norm preservation `l2_opNorm_zeroPadMatrix`, and Moore–Penrose pseudoinverse
   commutation `pinv_zeroPadMatrix`.
3. **Zero-padded block-encoding predicate and register calculus**: `IsZeroPaddedBlockEncoding`,
   `IsExactZeroPaddedBlockEncoding`, spectral-norm bounds, two-term LCU preparation (`lcuPrepBool`,
   `sumBlockEncoding`) and multi-qubit ancilla alignment (`ancillaPadQubits`), sequential
   composition (`mulBlockEncoding`) and unitary/scalar operations, Kronecker products
   (`kroneckerBlockEncoding`) with contiguous packing and minimal tensor compression, and qubit
   register compression and extension (`projZeroQubitOp`, `compressEquiv`).
4. **Concrete witnesses and sharpness**: a `2 × 3` exact zero-padded block-encoding witness via
   Halmos dilation and dimension-bound sharpness counterexamples for norm and pseudoinverse
   preservation.

## Main definitions

- `QuantumInformation.minPadQubits`, `QuantumInformation.paddingGap`: minimal qubit count
  $\lceil \log_2(\max(m, n)) \rceil$ and tensor padding gap.
- `QuantumInformation.zeroPadMatrix`: square $N \times N$ zero-padded embedding of an $n \times m$
  matrix.
- `QuantumInformation.IsZeroPaddedBlockEncoding`,
  `QuantumInformation.IsExactZeroPaddedBlockEncoding`: approximate and exact zero-padded block
  encodings on `r` system qubits.
- `QuantumInformation.lcuPrepBool`, `QuantumInformation.sumBlockEncoding`,
  `QuantumInformation.ancillaPadQubits`, `QuantumInformation.mulBlockEncoding`,
  `QuantumInformation.kroneckerBlockEncoding`, `QuantumInformation.projZeroQubitOp`,
  `QuantumInformation.powSplitEquiv`, `QuantumInformation.compressEquiv`: circuit combinators and
  register bijections.
- `QuantumInformation.witnessRectMatrix`: concrete $2 \times 3$ complex witness matrix.

## Main results

- `QuantumInformation.minPadQubits_le_iff`, `QuantumInformation.paddingGap_eq_zero_or_one`:
  universal property of `minPadQubits` and unit bound on `paddingGap`.
- `QuantumInformation.zeroPadMatrix_mul`, `QuantumInformation.l2_opNorm_zeroPadMatrix`,
  `QuantumInformation.isMoorePenroseInverse_zeroPadMatrix`,
  `QuantumInformation.pinv_zeroPadMatrix`: algebraic composition, spectral-norm preservation, and
  Moore–Penrose pseudoinverse commutation.
- `QuantumInformation.IsZeroPaddedBlockEncoding.l2_opNorm_le`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.add`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.add_qubits`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.mul`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.kronecker`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.kronecker_minPad`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.kronecker_square_minPad`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.compress`,
  `QuantumInformation.IsZeroPaddedBlockEncoding.extend`: closed algebraic calculus for
  zero-padded block encodings.
- `QuantumInformation.l2_opNorm_zeroPadMatrix_witnessRectMatrix`,
  `QuantumInformation.isExactZeroPaddedBlockEncoding_witnessRectMatrix`,
  `QuantumInformation.l2_opNorm_zeroPadMatrix_sharpness_left`,
  `QuantumInformation.l2_opNorm_zeroPadMatrix_sharpness_right`,
  `QuantumInformation.pinv_zeroPadMatrix_sharpness_left`,
  `QuantumInformation.pinv_zeroPadMatrix_sharpness_right`: non-vacuity and sharpness witnesses.

## References

- A. Gilyén, Y. Su, G. H. Low, and N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204,
  doi:10.1145/3313276.3316366.
- G. H. Low and I. L. Chuang, *Optimal Hamiltonian Simulation by Quantum Signal Processing*,
  Phys. Rev. Lett. **118** (2017), 010501, doi:10.1103/physrevlett.118.010501.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniv. ed.,
  Cambridge University Press (2010), ISBN 978-1-107-00217-3.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
- L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309
  (2022).
- D. Camps, L. Lin, R. Van Beeumen, and C. Yang, *Explicit quantum circuits for block encodings
  of certain sparse matrices*, SIAM J. Matrix Anal. Appl. **45** (2024), no. 1, 801–827.

## Tags

quantum information, block encoding, zero-padding, LCU, Kronecker product, Moore–Penrose
pseudoinverse
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace QuantumInformation

/-! ### 1. Minimal padded qubit count and tensor padding gap -/

/-- Minimal qubit count `⌈log₂(max m n)⌉` so that `2 ^ k` accommodates an `m × n` matrix. -/
def minPadQubits (m n : ℕ) : ℕ := Nat.clog 2 (max m n)

/-- Definitional expansion of `minPadQubits`. -/
lemma minPadQubits_def : minPadQubits = fun m n : ℕ ↦ Nat.clog 2 (max m n) := by rfl

/-- Evaluation lemma for `minPadQubits`. -/
@[simp, grind =] lemma minPadQubits_apply (m n : ℕ) :
    minPadQubits m n = Nat.clog 2 (max m n) := by rfl

/-- `minPadQubits` is symmetric in its dimension arguments. -/
lemma minPadQubits_symm (m n : ℕ) : minPadQubits m n = minPadQubits n m := by
  rw [minPadQubits_apply, minPadQubits_apply, max_comm]

/-- For a square `n × n` matrix, `minPadQubits n n = Nat.clog 2 n`. -/
lemma minPadQubits_self (n : ℕ) : minPadQubits n n = Nat.clog 2 n := by
  rw [minPadQubits_apply, max_self]

/-- Left dimension bound: `m ≤ 2 ^ minPadQubits m n`. -/
theorem le_two_pow_minPadQubits_left (m n : ℕ) : m ≤ 2 ^ minPadQubits m n :=
  (le_max_left m n).trans (Nat.le_pow_clog (by norm_num) (max m n))

/-- Right dimension bound: `n ≤ 2 ^ minPadQubits m n`. -/
theorem le_two_pow_minPadQubits_right (m n : ℕ) : n ≤ 2 ^ minPadQubits m n :=
  (le_max_right m n).trans (Nat.le_pow_clog (by norm_num) (max m n))

/-- Universal characterization: `minPadQubits m n ≤ k` iff `m ≤ 2 ^ k` and `n ≤ 2 ^ k`. -/
theorem minPadQubits_le_iff (m n k : ℕ) : minPadQubits m n ≤ k ↔ m ≤ 2 ^ k ∧ n ≤ 2 ^ k := by
  rw [minPadQubits_apply, Nat.clog_le_iff_le_pow (by norm_num), max_le_iff]

/-- Excess padding qubit gap `⌈log₂ a⌉ + ⌈log₂ b⌉ - ⌈log₂ (a * b)⌉`. -/
def paddingGap (a b : ℕ) : ℕ := minPadQubits 1 a + minPadQubits 1 b - Nat.clog 2 (a * b)

/-- Definitional expansion of `paddingGap`. -/
lemma paddingGap_def :
    paddingGap = fun a b : ℕ ↦ minPadQubits 1 a + minPadQubits 1 b - Nat.clog 2 (a * b) := by rfl

/-- Evaluation lemma for `paddingGap`. -/
@[simp, grind =] lemma paddingGap_apply (a b : ℕ) :
    paddingGap a b = minPadQubits 1 a + minPadQubits 1 b - Nat.clog 2 (a * b) := by rfl

/-- For positive dimensions `1 ≤ a` and `1 ≤ b`, the tensor padding gap equals `0` or `1`. -/
theorem paddingGap_eq_zero_or_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    paddingGap a b = 0 ∨ paddingGap a b = 1 := by
  rw [paddingGap_apply, minPadQubits_apply, minPadQubits_apply, max_eq_right ha, max_eq_right hb]
  set p := Nat.clog 2 a
  set q := Nat.clog 2 b
  have hap := Nat.le_pow_clog (b := 2) (by norm_num) a
  have hbq := Nat.le_pow_clog (b := 2) (by norm_num) b
  have hle : Nat.clog 2 (a * b) ≤ p + q :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (pow_add 2 p q ▸ Nat.mul_le_mul hap hbq)
  by_cases hp0 : p = 0
  · have : a = 1 := le_antisymm (by change a ≤ 2 ^ p at hap; rwa [hp0, pow_zero] at hap) ha
    subst this
    simp [hp0, q]
  by_cases hq0 : q = 0
  · have : b = 1 := le_antisymm (by change b ≤ 2 ^ q at hbq; rwa [hq0, pow_zero] at hbq) hb
    subst this
    simp [hq0, p]
  have hpow : 2 ^ (p - 1 + (q - 1)) < a * b := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega))
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega))
  have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hpow
  omega

/-- For positive dimensions `1 ≤ a` and `1 ≤ b`, the tensor padding gap is at most `1`. -/
theorem paddingGap_le_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : paddingGap a b ≤ 1 :=
  (paddingGap_eq_zero_or_one ha hb).elim (fun h ↦ by omega) (fun h ↦ by omega)

/-! ### 2. Square zero-padded rectangular matrices -/

private lemma sum_eq_sum_of_inj {β γ M : Type*} [Fintype β] [Fintype γ] [AddCommMonoid M]
    {f : γ → β} (hf : Function.Injective f) (g : β → M) (hg : ∀ b ∉ Set.range f, g b = 0) :
    (∑ b : β, g b) = ∑ c : γ, g (f c) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ)) fun b _ hb ↦
    hg b fun ⟨c, hc⟩ ↦ hb (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩),
    Finset.sum_image fun _ _ _ _ h ↦ hf h]

private lemma l2_opNorm_submatrix_le_of_inj {β₁ β₂ γ₁ γ₂ 𝕜 : Type*} [Fintype β₁] [Fintype β₂]
    [DecidableEq β₂] [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₂] [RCLike 𝕜] {f₁ : γ₁ → β₁}
    (hf₁ : Function.Injective f₁) {f₂ : γ₂ → β₂} (hf₂ : Function.Injective f₂)
    (M : Matrix β₁ β₂ 𝕜) : ‖M.submatrix f₁ f₂‖ ≤ ‖M‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨f₂, hf₂⟩ x
  have hvec : ‖(M.submatrix f₁ f₂).toEuclideanLin x‖ ≤ ‖M.toEuclideanLin y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : γ₁,
        ((M.submatrix f₁ f₂).toEuclideanLin x).ofLp i = (M.toEuclideanLin y).ofLp (f₁ i) :=
      fun i ↦ (LinearIsometry.sum_mul_piLpExtendByZero ⟨f₂, hf₂⟩ x (M (f₁ i))).symm
    simp_rw [hcoord, ← Finset.sum_image (f := fun b ↦ ‖(M.toEuclideanLin y).ofLp b‖ ^ 2)
      (fun _ _ _ _ h ↦ hf₁ h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  simpa [y, LinearIsometry.norm_map, Matrix.toLpLin_apply] using hvec.trans (M.l2_opNorm_mulVec y)

/-- Embed an `n × m` rectangular matrix `A` into the top-left corner of an `N × N` matrix. -/
def zeroPadMatrix {𝕜 : Type*} [Zero 𝕜] {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < n then (if hj : (j : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0

/-- Definitional expansion of `zeroPadMatrix`. -/
lemma zeroPadMatrix_def {𝕜 : Type*} [Zero 𝕜] {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜) :
    zeroPadMatrix N A = Matrix.of fun i j : Fin N ↦ if hi : (i : ℕ) < n then
      (if hj : (j : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0 := by rfl

/-- Entrywise evaluation of `zeroPadMatrix`. -/
@[simp, grind =] lemma zeroPadMatrix_apply {𝕜 : Type*} [Zero 𝕜] {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin m) 𝕜) (i j : Fin N) : zeroPadMatrix N A i j = if hi : (i : ℕ) < n
      then (if hj : (j : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0 := by rfl

/-- Zero-padding the zero matrix gives the zero matrix. -/
@[simp] lemma zeroPadMatrix_zero {𝕜 : Type*} [Zero 𝕜] (n m N : ℕ) :
    zeroPadMatrix N (0 : Matrix (Fin n) (Fin m) 𝕜) = 0 := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding the `n × n` identity matrix yields the diagonal projector onto `< n`. -/
lemma zeroPadMatrix_one {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (n N : ℕ) :
    zeroPadMatrix N (1 : Matrix (Fin n) (Fin n) 𝕜) =
      Matrix.diagonal (fun i : Fin N ↦ if (i : ℕ) < n then 1 else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < n <;> simp [hi]
  · by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n <;>
      simp [hij, hi, hj, Fin.ext_iff, Fin.val_ne_of_ne hij]

/-- Zero-padding an `N × N` matrix to size `N × N` is the identity operation. -/
@[simp] lemma zeroPadMatrix_self {𝕜 : Type*} [Zero 𝕜] (N : ℕ) (A : Matrix (Fin N) (Fin N) 𝕜) :
    zeroPadMatrix N A = A := by
  ext i j
  simp [i.isLt, j.isLt]

section ZeroPadFixedDims

variable {n m : ℕ}

/-- Entry of `zeroPadMatrix N A` inside the active `n × m` block. -/
lemma zeroPadMatrix_apply_of_lt {𝕜 : Type*} [Zero 𝕜] (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜)
    {i j : Fin N} (hi : (i : ℕ) < n) (hj : (j : ℕ) < m) :
    zeroPadMatrix N A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [hi, hj]

/-- Entries of `zeroPadMatrix N A` vanish for row indices `i ≥ n`. -/
lemma zeroPadMatrix_apply_of_le_left {𝕜 : Type*} [Zero 𝕜] (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜)
    {i : Fin N} (hi : n ≤ (i : ℕ)) (j : Fin N) : zeroPadMatrix N A i j = 0 := by
  simp [not_lt.mpr hi]

/-- Entries of `zeroPadMatrix N A` vanish for column indices `j ≥ m`. -/
lemma zeroPadMatrix_apply_of_le_right {𝕜 : Type*} [Zero 𝕜] (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜)
    (i : Fin N) {j : Fin N} (hj : m ≤ (j : ℕ)) : zeroPadMatrix N A i j = 0 := by
  simp [not_lt.mpr hj]

/-- Zero-padding preserves matrix addition. -/
lemma zeroPadMatrix_add {𝕜 : Type*} [AddZeroClass 𝕜] (N : ℕ) (A B : Matrix (Fin n) (Fin m) 𝕜) :
    zeroPadMatrix N (A + B) = zeroPadMatrix N A + zeroPadMatrix N B := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding preserves matrix subtraction. -/
lemma zeroPadMatrix_sub {𝕜 : Type*} [AddGroup 𝕜] (N : ℕ) (A B : Matrix (Fin n) (Fin m) 𝕜) :
    zeroPadMatrix N (A - B) = zeroPadMatrix N A - zeroPadMatrix N B := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding commutes with matrix negation. -/
lemma zeroPadMatrix_neg {𝕜 : Type*} [AddGroup 𝕜] (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜) :
    zeroPadMatrix N (-A) = -zeroPadMatrix N A := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding commutes with scalar multiplication. -/
lemma zeroPadMatrix_smul {R 𝕜 : Type*} [Zero 𝕜] [SMulZeroClass R 𝕜] (N : ℕ) (c : R)
    (A : Matrix (Fin n) (Fin m) 𝕜) : zeroPadMatrix N (c • A) = c • zeroPadMatrix N A := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding commutes with matrix transposition. -/
lemma zeroPadMatrix_transpose {𝕜 : Type*} [Zero 𝕜] (N : ℕ) (A : Matrix (Fin n) (Fin m) 𝕜) :
    zeroPadMatrix N Aᵀ = (zeroPadMatrix N A)ᵀ := by
  ext i j
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj]

/-- Zero-padding commutes with matrix conjugate transposition. -/
lemma zeroPadMatrix_conjTranspose {𝕜 : Type*} [AddMonoid 𝕜] [StarAddMonoid 𝕜] (N : ℕ)
    (A : Matrix (Fin n) (Fin m) 𝕜) : zeroPadMatrix N Aᴴ = (zeroPadMatrix N A)ᴴ := by
  ext i j
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj]

end ZeroPadFixedDims

/-- When `m ≤ N`, zero-padding respects matrix multiplication of composable matrices. -/
theorem zeroPadMatrix_mul {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜] {n m l N : ℕ}
    (hm : m ≤ N) (A : Matrix (Fin n) (Fin m) 𝕜) (B : Matrix (Fin m) (Fin l) 𝕜) :
    zeroPadMatrix N A * zeroPadMatrix N B = zeroPadMatrix N (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < l
  · rw [zeroPadMatrix_apply_of_lt N (A * B) hi hj, Matrix.mul_apply,
      sum_eq_sum_of_inj (Fin.castLE_injective hm) _ fun k hk ↦ by
        rw [zeroPadMatrix_apply_of_le_right N A i (by_contra fun h ↦ hk ⟨⟨k, not_le.mp h⟩, rfl⟩),
          zero_mul]]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [zeroPadMatrix_apply, hi, hj, x.isLt]
  all_goals simp [zeroPadMatrix_apply, hi, hj]

/-- Zero-padding an `n × m` matrix into `N × N` (`n ≤ N`, `m ≤ N`) preserves the $\ell^2$ norm. -/
theorem l2_opNorm_zeroPadMatrix {𝕜 : Type*} [RCLike 𝕜] {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (A : Matrix (Fin n) (Fin m) 𝕜) : ‖zeroPadMatrix N A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · -- Step 1: bound `‖zeroPadMatrix N A‖ ≤ ‖A‖` by projecting input vectors onto `Fin m`.
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
    let x : EuclideanSpace 𝕜 (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ y.ofLp (Fin.castLE hm j)
    have hnx : ‖x‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_image (f := fun j ↦ ‖y.ofLp j‖ ^ 2)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hvec : ‖(zeroPadMatrix N A).toEuclideanLin y‖ ≤ ‖A.toEuclideanLin x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        sum_eq_sum_of_inj (Fin.castLE_injective hn) _ fun i hi ↦ by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            not_lt.mpr (by_contra fun h ↦ hi ⟨⟨i, not_le.mp h⟩, rfl⟩ : n ≤ (i : ℕ))]]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) ?_)
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [sum_eq_sum_of_inj (Fin.castLE_injective hm) _ fun j hj ↦ by
        simp [not_lt.mpr (by_contra fun h ↦ hj ⟨⟨j, not_le.mp h⟩, rfl⟩ : m ≤ (j : ℕ))]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [zeroPadMatrix_apply, i.isLt, j.isLt, x]
    exact hvec.trans (le_trans (by simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec x)
      (mul_le_mul_of_nonneg_left hnx (norm_nonneg A)))
  · -- Step 2: `A` is an injective submatrix of `zeroPadMatrix N A`.
    have hsub : (zeroPadMatrix N A).submatrix (Fin.castLE hn) (Fin.castLE hm) = A := by ext; simp
    simpa [hsub] using l2_opNorm_submatrix_le_of_inj
      (Fin.castLE_injective hn) (Fin.castLE_injective hm) (zeroPadMatrix N A)

section MoorePenrose

variable {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]

/-- For `n, m ≤ N`, `zeroPadMatrix N A.pinv` is a Moore–Penrose inverse of `zeroPadMatrix N A`. -/
theorem isMoorePenroseInverse_zeroPadMatrix {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (A : Matrix (Fin n) (Fin m) 𝕜) :
    Matrix.IsMoorePenroseInverse (zeroPadMatrix N A) (zeroPadMatrix N A.pinv) :=
  ⟨by rw [zeroPadMatrix_mul hm, zeroPadMatrix_mul hn, Matrix.mul_pinv_mul_self],
   by rw [zeroPadMatrix_mul hn, zeroPadMatrix_mul hm, Matrix.pinv_mul_self_mul_pinv],
   by rw [zeroPadMatrix_mul hm, Matrix.IsHermitian, ← zeroPadMatrix_conjTranspose,
       (Matrix.isHermitian_mul_pinv A).eq],
   by rw [zeroPadMatrix_mul hn, Matrix.IsHermitian, ← zeroPadMatrix_conjTranspose,
       (Matrix.isHermitian_pinv_mul A).eq]⟩

/-- Moore–Penrose pseudoinverse commutes with square zero-padding when `n ≤ N` and `m ≤ N`. -/
theorem pinv_zeroPadMatrix {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (A : Matrix (Fin n) (Fin m) 𝕜) : (zeroPadMatrix N A).pinv = zeroPadMatrix N A.pinv :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_zeroPadMatrix hn hm A)

/-- For invertible `A` with `n ≤ N`, `(zeroPadMatrix N A).pinv = zeroPadMatrix N A⁻¹`. -/
theorem pinv_zeroPadMatrix_of_isUnit {n N : ℕ} (hn : n ≤ N) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) : (zeroPadMatrix N A).pinv = zeroPadMatrix N A⁻¹ := by
  rw [pinv_zeroPadMatrix hn hn A, Matrix.IsUnit.pinv_eq_inv hA]

end MoorePenrose

/-! ### 3. Zero-padded block-encoding predicate and algebraic calculus -/

private lemma conjTranspose_mem_unitaryGroup_iff {γ : Type*} [Fintype γ] [DecidableEq γ]
    {U : Matrix γ γ ℂ} : Uᴴ ∈ Matrix.unitaryGroup γ ℂ ↔ U ∈ Matrix.unitaryGroup γ ℂ := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem_iff (U := U)

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {γ : Type*} [Fintype γ] [DecidableEq γ]
    {V : Matrix γ γ ℂ} (hV : V ∈ Matrix.unitaryGroup γ ℂ) : ‖V‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hV
  have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hV]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg V]

private lemma l2_opNorm_scale_topLeftBlock_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {a₀ : α} {s : ℝ} (hs : 0 ≤ s) {U : Matrix (α × β) (α × β) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) : ‖(s : ℂ) • topLeftBlock a₀ U‖ ≤ s := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs (l2_opNorm_topLeftBlock_le_one hU a₀)

private lemma isBlockEncoding_one_kronecker {α₁ α₂ β : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β] (a₁ : α₁) {a₂ : α₂}
    {scale ε : ℝ} {U : Matrix (α₂ × β) (α₂ × β) ℂ} {A : Matrix β β ℂ}
    (h : IsBlockEncoding a₂ scale ε U A) : IsBlockEncoding (a₁, a₂) scale ε
      (((1 : Matrix α₁ α₁ ℂ) ⊗ₖ U).reindex (Equiv.prodAssoc α₁ α₂ β).symm
        (Equiv.prodAssoc α₁ α₂ β).symm) A := by
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨h.1, h.2.1, (reindex_mem_unitaryGroup_iff _ _).mpr (Matrix.kronecker_mem_unitary
    (OneMemClass.one_mem _) h.2.2.1), ?_⟩
  have hblk : topLeftBlock (a₁, a₂) (((1 : Matrix α₁ α₁ ℂ) ⊗ₖ U).reindex
      (Equiv.prodAssoc α₁ α₂ β).symm (Equiv.prodAssoc α₁ α₂ β).symm) = topLeftBlock a₂ U := by
    ext i j; simp
  rw [hblk]
  exact h.2.2.2

private lemma isBlockEncoding_reindex_prod {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) {a₀ : α₁} {scale ε : ℝ}
    {U : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {A : Matrix β₁ β₁ ℂ}
    (h : IsBlockEncoding a₀ scale ε U A) : IsBlockEncoding (eα a₀) scale ε
      (U.reindex (eα.prodCongr eβ) (eα.prodCongr eβ)) (A.reindex eβ eβ) := by
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨h.1, h.2.1, (reindex_mem_unitaryGroup_iff _ _).mpr h.2.2.1, ?_⟩
  have hsub : A.reindex eβ eβ - (scale : ℂ) • topLeftBlock (eα a₀)
      (U.reindex (eα.prodCongr eβ) (eα.prodCongr eβ)) =
      (A - (scale : ℂ) • topLeftBlock a₀ U).submatrix eβ.symm eβ.symm := by
    ext i j; simp
  rw [hsub]
  exact (l2_opNorm_submatrix_le_of_inj eβ.symm.injective eβ.symm.injective _).trans h.2.2.2

private lemma isBlockEncoding_reindex_ancilla {α₁ α₂ β : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β] (eα : α₁ ≃ α₂) {a₀ : α₁}
    {scale ε : ℝ} {U : Matrix (α₁ × β) (α₁ × β) ℂ} {A : Matrix β β ℂ}
    (h : IsBlockEncoding a₀ scale ε U A) : IsBlockEncoding (eα a₀) scale ε
      (U.reindex (eα.prodCongr (Equiv.refl β)) (eα.prodCongr (Equiv.refl β))) A :=
  isBlockEncoding_reindex_prod eα (Equiv.refl β) h

section PredicateAndNorms

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `U` is a zero-padded `(scale, ε)`-block-encoding of `A` on `r` system qubits. -/
def IsZeroPaddedBlockEncoding (a₀ : α) (scale ε : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  n ≤ 2 ^ r ∧ m ≤ 2 ^ r ∧ IsBlockEncoding a₀ scale ε U (zeroPadMatrix (2 ^ r) A)

/-- Definitional expansion of `IsZeroPaddedBlockEncoding`. -/
lemma isZeroPaddedBlockEncoding_def (a₀ : α) (scale ε : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsZeroPaddedBlockEncoding a₀ scale ε r n m U A =
      (n ≤ 2 ^ r ∧ m ≤ 2 ^ r ∧ IsBlockEncoding a₀ scale ε U (zeroPadMatrix (2 ^ r) A)) := by rfl

/-- Characterization of `IsZeroPaddedBlockEncoding` in terms of `IsBlockEncoding`. -/
lemma isZeroPaddedBlockEncoding_iff_isBlockEncoding (a₀ : α) (scale ε : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsZeroPaddedBlockEncoding a₀ scale ε r n m U A ↔
      n ≤ 2 ^ r ∧ m ≤ 2 ^ r ∧ IsBlockEncoding a₀ scale ε U (zeroPadMatrix (2 ^ r) A) := Iff.rfl

/-- Unfolding characterization of `IsZeroPaddedBlockEncoding`. -/
@[simp, grind =] theorem isZeroPaddedBlockEncoding_iff (a₀ : α) (scale ε : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsZeroPaddedBlockEncoding a₀ scale ε r n m U A ↔ n ≤ 2 ^ r ∧ m ≤ 2 ^ r ∧ 0 ≤ scale ∧ 0 ≤ ε ∧
      U ∈ Matrix.unitaryGroup (α × Fin (2 ^ r)) ℂ ∧
      ‖zeroPadMatrix (2 ^ r) A - (scale : ℂ) • topLeftBlock a₀ U‖ ≤ ε := by
  rw [isZeroPaddedBlockEncoding_def, isBlockEncoding_iff]

/-- `U` is an exact zero-padded `scale`-block-encoding (`ε = 0`) of the `n × m` matrix `A`. -/
def IsExactZeroPaddedBlockEncoding (a₀ : α) (scale : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  IsZeroPaddedBlockEncoding a₀ scale 0 r n m U A

/-- Definitional expansion of `IsExactZeroPaddedBlockEncoding`. -/
lemma isExactZeroPaddedBlockEncoding_def (a₀ : α) (scale : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsExactZeroPaddedBlockEncoding a₀ scale r n m U A =
      IsZeroPaddedBlockEncoding a₀ scale 0 r n m U A := by rfl

/-- Unfolding characterization of `IsExactZeroPaddedBlockEncoding`. -/
@[simp, grind =] theorem isExactZeroPaddedBlockEncoding_iff (a₀ : α) (scale : ℝ) (r n m : ℕ)
    (U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsExactZeroPaddedBlockEncoding a₀ scale r n m U A ↔ n ≤ 2 ^ r ∧ m ≤ 2 ^ r ∧ 0 ≤ scale ∧
      U ∈ Matrix.unitaryGroup (α × Fin (2 ^ r)) ℂ ∧
      zeroPadMatrix (2 ^ r) A = (scale : ℂ) • topLeftBlock a₀ U := by
  simp [isExactZeroPaddedBlockEncoding_def, norm_le_zero_iff, sub_eq_zero]

/-- A zero-padded `(scale, ε)`-block-encoded rectangular matrix satisfies `‖A‖ ≤ scale + ε`. -/
theorem IsZeroPaddedBlockEncoding.l2_opNorm_le {a₀ : α} {scale ε : ℝ} {r n m : ℕ}
    {U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ} {A : Matrix (Fin n) (Fin m) ℂ}
    (h : IsZeroPaddedBlockEncoding a₀ scale ε r n m U A) : ‖A‖ ≤ scale + ε := by
  simpa [l2_opNorm_zeroPadMatrix h.1 h.2.1 A] using h.2.2.l2_opNorm_le

/-- An exact zero-padded `scale`-block-encoded rectangular matrix satisfies `‖A‖ ≤ scale`. -/
theorem IsExactZeroPaddedBlockEncoding.l2_opNorm_le {a₀ : α} {scale : ℝ} {r n m : ℕ}
    {U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ} {A : Matrix (Fin n) (Fin m) ℂ}
    (h : IsExactZeroPaddedBlockEncoding a₀ scale r n m U A) : ‖A‖ ≤ scale :=
  (IsZeroPaddedBlockEncoding.l2_opNorm_le h).trans_eq (add_zero _)

/-- Real-to-complex entrywise embedding commutes with `zeroPadMatrix`. -/
lemma zeroPadMatrix_map_ofReal {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) :
    zeroPadMatrix N (A.map Complex.ofReal) = (zeroPadMatrix N A).map Complex.ofReal := by
  ext i j
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj]

/-- Zero-padding a real matrix embedded in `ℂ` preserves its real $\ell^2$ operator norm. -/
theorem l2_opNorm_zeroPadMatrix_map_ofReal {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (A : Matrix (Fin n) (Fin m) ℝ) : ‖zeroPadMatrix N (A.map Complex.ofReal)‖ = ‖A‖ := by
  rw [l2_opNorm_zeroPadMatrix hn hm, l2_opNorm_map_ofReal]

end PredicateAndNorms

/-- Single-qubit LCU state-preparation gate `R_y(2 arccos √(α₁ / (α₁ + α₂)))`. -/
noncomputable def lcuPrepBool (α₁ α₂ : ℝ) : Matrix Bool Bool ℂ :=
  rotYBool (2 * Real.arccos (Real.sqrt (α₁ / (α₁ + α₂))))

/-- Definitional expansion of `lcuPrepBool`. -/
lemma lcuPrepBool_def (α₁ α₂ : ℝ) :
    lcuPrepBool α₁ α₂ = rotYBool (2 * Real.arccos (Real.sqrt (α₁ / (α₁ + α₂)))) := by rfl

/-- `lcuPrepBool α₁ α₂` is unitary for all real weights `α₁, α₂`. -/
theorem lcuPrepBool_mem_unitaryGroup (α₁ α₂ : ℝ) :
    lcuPrepBool α₁ α₂ ∈ Matrix.unitaryGroup Bool ℂ := rotYBool_mem_unitaryGroup _

/-- Two-term LCU circuit on `Bool × (α × β)` multiplexing `U₁` (`|0⟩`) and `U₂` (`|1⟩`). -/
noncomputable def sumBlockEncoding {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (α₁ α₂ : ℝ) (U₁ U₂ : Matrix (α × β) (α × β) ℂ) :
    Matrix (Bool × (α × β)) (Bool × (α × β)) ℂ :=
  ((lcuPrepBool α₁ α₂)ᴴ ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) *
    (controlledGate (fun b : Bool ↦ b = false) U₁ * controlledGate (fun b : Bool ↦ b = true) U₂) *
    (lcuPrepBool α₁ α₂ ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ))

/-- Definitional expansion of `sumBlockEncoding`. -/
lemma sumBlockEncoding_def {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (α₁ α₂ : ℝ) (U₁ U₂ : Matrix (α × β) (α × β) ℂ) : sumBlockEncoding α₁ α₂ U₁ U₂ =
      ((lcuPrepBool α₁ α₂)ᴴ ⊗ₖ (1 : Matrix (α × β) (α × β) ℂ)) * (controlledGate (· = false) U₁ *
        controlledGate (· = true) U₂) * (lcuPrepBool α₁ α₂ ⊗ₖ 1) := by rfl

/-- `sumBlockEncoding α₁ α₂ U₁ U₂` is unitary whenever `U₁` and `U₂` are unitary. -/
theorem sumBlockEncoding_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (α₁ α₂ : ℝ) {U₁ U₂ : Matrix (α × β) (α × β) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (α × β) ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup (α × β) ℂ) :
    sumBlockEncoding α₁ α₂ U₁ U₂ ∈ Matrix.unitaryGroup (Bool × (α × β)) ℂ :=
  mul_mem
    (mul_mem (Matrix.kronecker_mem_unitary
        (conjTranspose_mem_unitaryGroup_iff.mpr (lcuPrepBool_mem_unitaryGroup α₁ α₂))
        (OneMemClass.one_mem _))
      (mul_mem (controlledGate_mem_unitaryGroup _ hU₁) (controlledGate_mem_unitaryGroup _ hU₂)))
    (Matrix.kronecker_mem_unitary (lcuPrepBool_mem_unitaryGroup α₁ α₂) (OneMemClass.one_mem _))

private lemma sumBlockEncoding_topLeftBlock {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a₀ : α) {scale₁ scale₂ : ℝ} (hs₁ : 0 ≤ scale₁)
    (hs₂ : 0 ≤ scale₂) (U₁ U₂ : Matrix (α × β) (α × β) ℂ) :
    ((scale₁ + scale₂ : ℝ) : ℂ) • topLeftBlock (false, a₀) ((sumBlockEncoding scale₁ scale₂
      U₁ U₂).reindex (Equiv.prodAssoc Bool α β).symm (Equiv.prodAssoc Bool α β).symm) =
      (scale₁ : ℂ) • topLeftBlock a₀ U₁ + (scale₂ : ℂ) • topLeftBlock a₀ U₂ := by
  let P := lcuPrepBool scale₁ scale₂
  let p := scale₁ / (scale₁ + scale₂)
  -- Step 1: decompose `sumBlockEncoding` using computational-basis projectors.
  have hsum : sumBlockEncoding scale₁ scale₂ U₁ U₂ =
      (Pᴴ * proj0Bool * P) ⊗ₖ U₁ + (Pᴴ * proj1Bool * P) ⊗ₖ U₂ := by
    rw [sumBlockEncoding_def, controlledGate_false_eq, controlledGate_true_eq]
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, proj0Bool_mul_proj1Bool,
      proj1Bool_mul_proj0Bool, proj0Bool_mul_self, proj1Bool_mul_self, Matrix.zero_kronecker,
      Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
    exact add_comm _ _
  -- Step 2: evaluate the `(false, false)` weights of the preparation conjugation.
  have hsp := add_nonneg hs₁ hs₂
  have hp0 : 0 ≤ p := div_nonneg hs₁ hsp
  have hp1 : p ≤ 1 := (eq_or_lt_of_le hsp).elim (fun h ↦ by simp [p, ← h])
    fun h ↦ (div_le_one h).mpr (by linarith)
  have hM0 : (Pᴴ * proj0Bool * P) false false = (p : ℂ) := by
    simp [Matrix.mul_apply, P, lcuPrepBool_def, p,
      Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp1),
      ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hM1 : (Pᴴ * proj1Bool * P) false false = ((1 - p : ℝ) : ℂ) := by
    have hP1 : P true false = (Real.sqrt (1 - p) : ℂ) := by
      rw [show P = rotYBool (2 * Real.arccos (Real.sqrt p)) from rfl, rotYBool_true_false,
        mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos, Real.sq_sqrt hp0]
    simp [Matrix.mul_apply, hP1, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  -- Step 3: assemble the `(false, a₀)` block entrywise.
  ext i j
  simp only [Matrix.smul_apply, topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, hsum, Matrix.add_apply, Matrix.kronecker_apply, hM0,
    hM1, smul_eq_mul]
  rcases eq_or_lt_of_le hsp with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : scale₁ = 0 ∧ scale₂ = 0 := ⟨by linarith, by linarith⟩
    simp
  · simp only [p, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add]
    field_simp [(by exact_mod_cast hpos.ne' : (scale₁ : ℂ) + scale₂ ≠ 0)]
    ring

/-- **LCU sum of block encodings**: `sumBlockEncoding scale₁ scale₂ U₁ U₂` gives a
`(scale₁ + scale₂, ε₁ + ε₂)`-block-encoding of `A₁ + A₂` with one additional `Bool` ancilla. -/
theorem IsBlockEncoding.add_of_lcu {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {a₀ : α} {scale₁ scale₂ ε₁ ε₂ : ℝ} {U₁ U₂ : Matrix (α × β) (α × β) ℂ}
    {A₁ A₂ : Matrix β β ℂ} (h₁ : IsBlockEncoding a₀ scale₁ ε₁ U₁ A₁)
    (h₂ : IsBlockEncoding a₀ scale₂ ε₂ U₂ A₂) :
    IsBlockEncoding (false, a₀) (scale₁ + scale₂) (ε₁ + ε₂)
      ((sumBlockEncoding scale₁ scale₂ U₁ U₂).reindex
        (Equiv.prodAssoc Bool α β).symm (Equiv.prodAssoc Bool α β).symm) (A₁ + A₂) := by
  rw [isBlockEncoding_iff] at h₁ h₂ ⊢
  refine ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2.1 h₂.2.1,
    (reindex_mem_unitaryGroup_iff _ _).mpr (sumBlockEncoding_mem_unitaryGroup _ _ h₁.2.2.1
      h₂.2.2.1), ?_⟩
  rw [sumBlockEncoding_topLeftBlock a₀ h₁.1 h₂.1 U₁ U₂, sub_add_eq_sub_sub, add_sub_right_comm,
    add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h₁.2.2.2 h₂.2.2.2)

/-- **LCU sum of zero-padded block encodings** on a common system register `Fin (2 ^ r)`. -/
theorem IsZeroPaddedBlockEncoding.add {α : Type*} [Fintype α] [DecidableEq α] {a₀ : α}
    {scale₁ scale₂ ε₁ ε₂ : ℝ} {r n m : ℕ}
    {U₁ U₂ : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ} {A₁ A₂ : Matrix (Fin n) (Fin m) ℂ}
    (h₁ : IsZeroPaddedBlockEncoding a₀ scale₁ ε₁ r n m U₁ A₁)
    (h₂ : IsZeroPaddedBlockEncoding a₀ scale₂ ε₂ r n m U₂ A₂) :
    IsZeroPaddedBlockEncoding (false, a₀) (scale₁ + scale₂) (ε₁ + ε₂) r n m
      ((sumBlockEncoding scale₁ scale₂ U₁ U₂).reindex
        (Equiv.prodAssoc Bool α (Fin (2 ^ r))).symm (Equiv.prodAssoc Bool α (Fin (2 ^ r))).symm)
      (A₁ + A₂) :=
  ⟨h₁.1, h₁.2.1, by rw [zeroPadMatrix_add]; exact h₁.2.2.add_of_lcu h₂.2.2⟩

/-- Equivalence `(Fin (b - a) → Bool) × (Fin a → Bool) ≃ (Fin b → Bool)` for `a ≤ b`. -/
def padQubitsEquiv {a b : ℕ} (hab : a ≤ b) :
    (Fin (b - a) → Bool) × (Fin a → Bool) ≃ (Fin b → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin (b - a)) (Fin a) Bool).symm.trans (Equiv.arrowCongr
    (finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hab)).toEquiv) (Equiv.refl Bool))

/-- Definitional expansion of `padQubitsEquiv`. -/
lemma padQubitsEquiv_def {a b : ℕ} (hab : a ≤ b) :
    padQubitsEquiv hab =
      (Equiv.sumArrowEquivProdArrow (Fin (b - a)) (Fin a) Bool).symm.trans (Equiv.arrowCongr
        (finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hab)).toEquiv)
        (Equiv.refl Bool)) := by rfl

/-- Embeds a matrix on `(Fin a → Bool) × β` into `(Fin b → Bool) × β` (`a ≤ b`). -/
def ancillaPadQubits {β : Type*} {a b : ℕ} (hab : a ≤ b)
    (U : Matrix ((Fin a → Bool) × β) ((Fin a → Bool) × β) ℂ) :
    Matrix ((Fin b → Bool) × β) ((Fin b → Bool) × β) ℂ :=
  ((1 ⊗ₖ U).reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).reindex
    ((padQubitsEquiv hab).prodCongr (Equiv.refl β))
    ((padQubitsEquiv hab).prodCongr (Equiv.refl β))

/-- Definitional expansion of `ancillaPadQubits`. -/
lemma ancillaPadQubits_def {β : Type*} {a b : ℕ} (hab : a ≤ b)
    (U : Matrix ((Fin a → Bool) × β) ((Fin a → Bool) × β) ℂ) : ancillaPadQubits hab U =
      ((1 ⊗ₖ U).reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).reindex
        ((padQubitsEquiv hab).prodCongr (Equiv.refl β))
        ((padQubitsEquiv hab).prodCongr (Equiv.refl β)) := by rfl

/-- Extending a block encoding from `a` to `b ≥ a` ancilla qubits preserves `(scale, ε)`. -/
theorem IsBlockEncoding.ancillaPadQubits {β : Type*} [Fintype β] [DecidableEq β] {a b : ℕ}
    (hab : a ≤ b) {scale ε : ℝ} {U : Matrix ((Fin a → Bool) × β) ((Fin a → Bool) × β) ℂ}
    {A : Matrix β β ℂ} (h : IsBlockEncoding (fun _ : Fin a ↦ false) scale ε U A) :
    IsBlockEncoding (fun _ : Fin b ↦ false) scale ε (ancillaPadQubits hab U) A :=
  (show padQubitsEquiv hab (fun _ ↦ false, fun _ ↦ false) = fun _ ↦ false by
    ext i
    dsimp [padQubitsEquiv]
    cases (finSumFinEquiv.trans (Fin.castOrderIso
      (Nat.sub_add_cancel hab)).toEquiv).symm i <;> simp [Equiv.sumArrowEquivProdArrow]) ▸
    isBlockEncoding_reindex_ancilla (padQubitsEquiv hab)
      (isBlockEncoding_one_kronecker (fun _ : Fin (b - a) ↦ false) h)

/-- Extending a zero-padded block encoding from `a` ancilla qubits to `b ≥ a` ancilla qubits. -/
theorem IsZeroPaddedBlockEncoding.ancillaPadQubits {a b r n m : ℕ} (hab : a ≤ b)
    {scale ε : ℝ} {U : Matrix ((Fin a → Bool) × Fin (2 ^ r)) ((Fin a → Bool) × Fin (2 ^ r)) ℂ}
    {A : Matrix (Fin n) (Fin m) ℂ}
    (h : IsZeroPaddedBlockEncoding (fun _ : Fin a ↦ false) scale ε r n m U A) :
    IsZeroPaddedBlockEncoding (fun _ : Fin b ↦ false) scale ε r n m
      (QuantumInformation.ancillaPadQubits hab U) A :=
  ⟨h.1, h.2.1, h.2.2.ancillaPadQubits hab⟩

/-- **Multi-qubit LCU sum**: two zero-padded block encodings on `Fin a₁ → Bool` and
`Fin a₂ → Bool` ancillas combine using `max a₁ a₂ + 1` ancilla qubits in reference state `|0⟩`. -/
theorem IsZeroPaddedBlockEncoding.add_qubits {a₁ a₂ r n m : ℕ}
    {a₀₁ : Fin a₁ → Bool} {a₀₂ : Fin a₂ → Bool} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {U₁ : Matrix ((Fin a₁ → Bool) × Fin (2 ^ r)) ((Fin a₁ → Bool) × Fin (2 ^ r)) ℂ}
    {U₂ : Matrix ((Fin a₂ → Bool) × Fin (2 ^ r)) ((Fin a₂ → Bool) × Fin (2 ^ r)) ℂ}
    {A₁ A₂ : Matrix (Fin n) (Fin m) ℂ} (h₁ : IsZeroPaddedBlockEncoding a₀₁ scale₁ ε₁ r n m U₁ A₁)
    (h₂ : IsZeroPaddedBlockEncoding a₀₂ scale₂ ε₂ r n m U₂ A₂) :
    ∃ W : Matrix ((Fin (max a₁ a₂ + 1) → Bool) × Fin (2 ^ r))
        ((Fin (max a₁ a₂ + 1) → Bool) × Fin (2 ^ r)) ℂ,
      IsZeroPaddedBlockEncoding (fun _ ↦ false) (scale₁ + scale₂) (ε₁ + ε₂) r n m W
        (A₁ + A₂) := by
  let flip {a : ℕ} (v : Fin a → Bool) : (Fin a → Bool) ≃ (Fin a → Bool) :=
    ⟨fun x i ↦ xor (x i) (v i), fun x i ↦ xor (x i) (v i),
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  let bCons (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun w ↦ (w 0, fun i ↦ w i.succ),
      fun _ ↦ rfl, fun _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl))⟩
  have hf {a : ℕ} (v : Fin a → Bool) : flip v v = fun _ ↦ false := by ext; simp [flip]
  have hsum :=
    ((hf a₀₁ ▸ isBlockEncoding_reindex_ancilla (flip a₀₁) h₁.2.2).ancillaPadQubits
      (le_max_left a₁ a₂)).add_of_lcu
      ((hf a₀₂ ▸ isBlockEncoding_reindex_ancilla (flip a₀₂) h₂.2.2).ancillaPadQubits
        (le_max_right a₁ a₂))
  exact ⟨_, h₁.1, h₁.2.1, (funext (Fin.cases rfl (fun _ ↦ rfl)) : bCons (max a₁ a₂)
    (false, fun _ ↦ false) = fun _ ↦ false) ▸ isBlockEncoding_reindex_ancilla (bCons _)
      (by rwa [← zeroPadMatrix_add] at hsum)⟩

section Product

variable {α₁ α₂ β : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
  [Fintype β]

/-- Product block-encoding circuit on `(α₁ × α₂) × β` composing `U₁` (`α₁ × β`) after `U₂`. -/
def mulBlockEncoding (U₁ : Matrix (α₁ × β) (α₁ × β) ℂ) (U₂ : Matrix (α₂ × β) (α₂ × β) ℂ) :
    Matrix ((α₁ × α₂) × β) ((α₁ × α₂) × β) ℂ :=
  let e₁ : (α₁ × β) × α₂ ≃ (α₁ × α₂) × β := ⟨fun ((a₁, i), a₂) ↦ ((a₁, a₂), i),
    fun ((a₁, a₂), i) ↦ ((a₁, i), a₂), fun ((_, _), _) ↦ rfl, fun ((_, _), _) ↦ rfl⟩
  (U₁ ⊗ₖ 1).reindex e₁ e₁ *
    (1 ⊗ₖ U₂).reindex (Equiv.prodAssoc α₁ α₂ β).symm (Equiv.prodAssoc α₁ α₂ β).symm

/-- Definitional expansion of `mulBlockEncoding`. -/
lemma mulBlockEncoding_def (U₁ : Matrix (α₁ × β) (α₁ × β) ℂ) (U₂ : Matrix (α₂ × β) (α₂ × β) ℂ) :
    mulBlockEncoding U₁ U₂ =
      let e₁ : (α₁ × β) × α₂ ≃ (α₁ × α₂) × β := ⟨fun ((a₁, i), a₂) ↦ ((a₁, a₂), i),
        fun ((a₁, a₂), i) ↦ ((a₁, i), a₂), fun ((_, _), _) ↦ rfl, fun ((_, _), _) ↦ rfl⟩
      (U₁ ⊗ₖ 1).reindex e₁ e₁ *
        (1 ⊗ₖ U₂).reindex (Equiv.prodAssoc α₁ α₂ β).symm (Equiv.prodAssoc α₁ α₂ β).symm := by rfl

/-- `mulBlockEncoding U₁ U₂` is unitary whenever `U₁` and `U₂` are unitary. -/
theorem mulBlockEncoding_mem_unitaryGroup [DecidableEq β] {U₁ : Matrix (α₁ × β) (α₁ × β) ℂ}
    {U₂ : Matrix (α₂ × β) (α₂ × β) ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × β) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × β) ℂ) :
    mulBlockEncoding U₁ U₂ ∈ Matrix.unitaryGroup ((α₁ × α₂) × β) ℂ :=
  mul_mem
    ((reindex_mem_unitaryGroup_iff _ _).mpr
      (Matrix.kronecker_mem_unitary hU₁ (OneMemClass.one_mem _)))
    ((reindex_mem_unitaryGroup_iff _ _).mpr
      (Matrix.kronecker_mem_unitary (OneMemClass.one_mem _) hU₂))

/-- **Product of block encodings (general error bound)**: `mulBlockEncoding U₁ U₂` is a
`(scale₁ * scale₂, scale₁ * ε₂ + ε₁ * ‖B‖)`-block-encoding of `A * B`. -/
theorem IsBlockEncoding.mul_of_kron [DecidableEq β] {a₁ : α₁} {a₂ : α₂}
    {scale₁ scale₂ ε₁ ε₂ : ℝ} {U₁ : Matrix (α₁ × β) (α₁ × β) ℂ}
    {U₂ : Matrix (α₂ × β) (α₂ × β) ℂ} {A B : Matrix β β ℂ}
    (h₁ : IsBlockEncoding a₁ scale₁ ε₁ U₁ A) (h₂ : IsBlockEncoding a₂ scale₂ ε₂ U₂ B) :
    IsBlockEncoding (a₁, a₂) (scale₁ * scale₂) (scale₁ * ε₂ + ε₁ * ‖B‖)
      (mulBlockEncoding U₁ U₂) (A * B) := by
  rw [isBlockEncoding_iff] at h₁ h₂ ⊢
  refine ⟨mul_nonneg h₁.1 h₂.1,
    add_nonneg (mul_nonneg h₁.1 h₂.2.1) (mul_nonneg h₁.2.1 (norm_nonneg B)),
    mulBlockEncoding_mem_unitaryGroup h₁.2.2.1 h₂.2.2.1, ?_⟩
  have htop : topLeftBlock (a₁, a₂) (mulBlockEncoding U₁ U₂) =
      topLeftBlock a₁ U₁ * topLeftBlock a₂ U₂ := by
    ext i j
    simp [topLeftBlock_apply, mulBlockEncoding_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
  have hsplit : A * B - ((scale₁ * scale₂ : ℝ) : ℂ) • (topLeftBlock a₁ U₁ * topLeftBlock a₂ U₂) =
      ((scale₁ : ℂ) • topLeftBlock a₁ U₁) * (B - (scale₂ : ℂ) • topLeftBlock a₂ U₂) +
        (A - (scale₁ : ℂ) • topLeftBlock a₁ U₁) * B := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul,
      mul_comm (scale₂ : ℂ)]
    abel
  rw [htop, hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (l2_opNorm_scale_topLeftBlock_le h₁.1 h₁.2.2.1)
      h₂.2.2.2 (norm_nonneg _) h₁.1))
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h₁.2.2.2 (norm_nonneg B))))

/-- **Product of block encodings (subnormalized bound)**: under `‖B‖ ≤ scale₂`,
`mulBlockEncoding U₁ U₂` achieves error `scale₁ * ε₂ + scale₂ * ε₁`. -/
theorem IsBlockEncoding.mul_of_kron_of_norm_le [DecidableEq β] {a₁ : α₁} {a₂ : α₂}
    {scale₁ scale₂ ε₁ ε₂ : ℝ} {U₁ : Matrix (α₁ × β) (α₁ × β) ℂ}
    {U₂ : Matrix (α₂ × β) (α₂ × β) ℂ} {A B : Matrix β β ℂ}
    (h₁ : IsBlockEncoding a₁ scale₁ ε₁ U₁ A) (h₂ : IsBlockEncoding a₂ scale₂ ε₂ U₂ B)
    (hB : ‖B‖ ≤ scale₂) : IsBlockEncoding (a₁, a₂) (scale₁ * scale₂)
      (scale₁ * ε₂ + scale₂ * ε₁) (mulBlockEncoding U₁ U₂) (A * B) := by
  have hm := h₁.mul_of_kron h₂
  rw [isBlockEncoding_iff] at h₁ h₂ hm ⊢
  exact ⟨hm.1, add_nonneg (mul_nonneg h₁.1 h₂.2.1) (mul_nonneg h₂.1 h₁.2.1), hm.2.2.1,
    hm.2.2.2.trans (add_le_add le_rfl (by nlinarith [h₁.2.1]))⟩

end Product

section ZeroPadMul

variable {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]

/-- **Product of zero-padded rectangular block encodings** of `A` and `B`. -/
theorem IsZeroPaddedBlockEncoding.mul {a₁ : α₁} {a₂ : α₂} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {r n m l : ℕ} {U₁ : Matrix (α₁ × Fin (2 ^ r)) (α₁ × Fin (2 ^ r)) ℂ}
    {U₂ : Matrix (α₂ × Fin (2 ^ r)) (α₂ × Fin (2 ^ r)) ℂ}
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (h₁ : IsZeroPaddedBlockEncoding a₁ scale₁ ε₁ r n m U₁ A)
    (h₂ : IsZeroPaddedBlockEncoding a₂ scale₂ ε₂ r m l U₂ B) :
    IsZeroPaddedBlockEncoding (a₁, a₂) (scale₁ * scale₂) (scale₁ * ε₂ + ε₁ * ‖B‖) r n l
      (mulBlockEncoding U₁ U₂) (A * B) := ⟨h₁.1, h₂.2.1, by
  rw [← zeroPadMatrix_mul h₁.2.1 A B, ← l2_opNorm_zeroPadMatrix h₂.1 h₂.2.1 B]
  exact h₁.2.2.mul_of_kron h₂.2.2⟩

/-- **Product of zero-padded block encodings (subnormalized bound)** under `‖B‖ ≤ scale₂`. -/
theorem IsZeroPaddedBlockEncoding.mul_of_norm_le {a₁ : α₁} {a₂ : α₂} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {r n m l : ℕ} {U₁ : Matrix (α₁ × Fin (2 ^ r)) (α₁ × Fin (2 ^ r)) ℂ}
    {U₂ : Matrix (α₂ × Fin (2 ^ r)) (α₂ × Fin (2 ^ r)) ℂ}
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin l) ℂ}
    (h₁ : IsZeroPaddedBlockEncoding a₁ scale₁ ε₁ r n m U₁ A)
    (h₂ : IsZeroPaddedBlockEncoding a₂ scale₂ ε₂ r m l U₂ B) (hB : ‖B‖ ≤ scale₂) :
    IsZeroPaddedBlockEncoding (a₁, a₂) (scale₁ * scale₂) (scale₁ * ε₂ + scale₂ * ε₁) r n l
      (mulBlockEncoding U₁ U₂) (A * B) := ⟨h₁.1, h₂.2.1, by
  rw [← zeroPadMatrix_mul h₁.2.1 A B]
  exact h₁.2.2.mul_of_kron_of_norm_le h₂.2.2 (by rwa [l2_opNorm_zeroPadMatrix h₂.1 h₂.2.1 B])⟩

end ZeroPadMul

section UnitaryOps

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Left multiplication of a block-encoded matrix `A` by a system unitary `V`. -/
theorem IsBlockEncoding.unitary_mul {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A V : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    IsBlockEncoding a₀ scale ε (((1 : Matrix α α ℂ) ⊗ₖ V) * U) (V * A) := by
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨h.1, h.2.1, mul_mem (Matrix.kronecker_mem_unitary (OneMemClass.one_mem _) hV) h.2.2.1, ?_⟩
  have hblk : topLeftBlock a₀ (((1 : Matrix α α ℂ) ⊗ₖ V) * U) = V * topLeftBlock a₀ U := by
    ext i j
    simp [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [hblk, ← mul_smul_comm, ← mul_sub]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_le_one_of_mem_unitaryGroup hV)).trans
      h.2.2.2)

/-- Conjugate transpose of a block-encoded matrix `A` is encoded by `Uᴴ`. -/
theorem IsBlockEncoding.conjTranspose {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) :
    IsBlockEncoding a₀ scale ε Uᴴ Aᴴ := by
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨h.1, h.2.1, conjTranspose_mem_unitaryGroup_iff.mpr h.2.2.1, ?_⟩
  have hsub : Aᴴ - (scale : ℂ) • topLeftBlock a₀ Uᴴ = (A - (scale : ℂ) • topLeftBlock a₀ U)ᴴ := by
    simp [topLeftBlock_conjTranspose]
  rw [hsub]
  exact (Matrix.l2_opNorm_conjTranspose _).le.trans h.2.2.2

/-- Right multiplication of a block-encoded matrix `A` by a system unitary `V`. -/
theorem IsBlockEncoding.mul_unitary {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A V : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    IsBlockEncoding a₀ scale ε (U * ((1 : Matrix α α ℂ) ⊗ₖ V)) (A * V) := by
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker] using
    (h.conjTranspose.unitary_mul (conjTranspose_mem_unitaryGroup_iff.mpr hV)).conjTranspose

/-- Unitary conjugation `V * A * Vᴴ` of a block-encoded matrix `A`. -/
theorem IsBlockEncoding.unitary_conj {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A V : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    IsBlockEncoding a₀ scale ε
      (((1 : Matrix α α ℂ) ⊗ₖ V) * U * ((1 : Matrix α α ℂ) ⊗ₖ Vᴴ)) (V * A * Vᴴ) :=
  (h.unitary_mul hV).mul_unitary (conjTranspose_mem_unitaryGroup_iff.mpr hV)

/-- Real scalar contraction `c • A` (`|c| ≤ 1`) via a single `R_y(2 arccos c)` ancilla qubit. -/
theorem IsBlockEncoding.smul_of_abs_le_one {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) {c : ℝ} (hc : |c| ≤ 1) :
    IsBlockEncoding (false, a₀) scale ε ((rotYBool (2 * Real.arccos c) ⊗ₖ U).reindex
      (Equiv.prodAssoc Bool α β).symm (Equiv.prodAssoc Bool α β).symm) ((c : ℂ) • A) := by
  rw [isBlockEncoding_iff] at h ⊢
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  refine ⟨h.1, h.2.1, (reindex_mem_unitaryGroup_iff _ _).mpr
    (Matrix.kronecker_mem_unitary (rotYBool_mem_unitaryGroup _) h.2.2.1), ?_⟩
  have hblk : topLeftBlock (false, a₀) ((rotYBool (2 * Real.arccos c) ⊗ₖ U).reindex
      (Equiv.prodAssoc Bool α β).symm (Equiv.prodAssoc Bool α β).symm) =
      (c : ℂ) • topLeftBlock a₀ U := by
    ext i j
    simp [rotYBool_false_false, Real.cos_arccos hc₁ hc₂]
  rw [hblk, smul_comm, ← smul_sub, norm_smul, Complex.norm_real]
  simpa [Real.norm_eq_abs] using (mul_le_of_le_one_left (norm_nonneg _) hc).trans h.2.2.2

end UnitaryOps

/-- Reindexes `U₁ ⊗ₖ U₂` from `(α₁ × β₁) × (α₂ × β₂)` to `(α₁ × α₂) × (β₁ × β₂)`. -/
def kroneckerBlockEncoding {α₁ α₂ β₁ β₂ : Type*} (U₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (U₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ :=
  (U₁ ⊗ₖ U₂).reindex (Equiv.prodProdProdComm α₁ β₁ α₂ β₂) (Equiv.prodProdProdComm α₁ β₁ α₂ β₂)

/-- Definitional expansion of `kroneckerBlockEncoding`. -/
lemma kroneckerBlockEncoding_def {α₁ α₂ β₁ β₂ : Type*} (U₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (U₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) : kroneckerBlockEncoding U₁ U₂ = (U₁ ⊗ₖ U₂).reindex
      (Equiv.prodProdProdComm α₁ β₁ α₂ β₂) (Equiv.prodProdProdComm α₁ β₁ α₂ β₂) := by rfl

section KroneckerUnitary

variable {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
  [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]

/-- `kroneckerBlockEncoding U₁ U₂` is unitary whenever `U₁` and `U₂` are unitary. -/
theorem kroneckerBlockEncoding_mem_unitaryGroup {U₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ}
    {U₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × β₁) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × β₂) ℂ) :
    kroneckerBlockEncoding U₁ U₂ ∈ Matrix.unitaryGroup ((α₁ × α₂) × (β₁ × β₂)) ℂ :=
  (reindex_mem_unitaryGroup_iff _ _).mpr (Matrix.kronecker_mem_unitary hU₁ hU₂)

/-- **Kronecker product of block encodings**: `kroneckerBlockEncoding U₁ U₂` encodes
`A₁ ⊗ₖ A₂`. -/
theorem IsBlockEncoding.kronecker {a₁ : α₁} {a₂ : α₂} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {U₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {U₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    {A₁ : Matrix β₁ β₁ ℂ} {A₂ : Matrix β₂ β₂ ℂ}
    (h₁ : IsBlockEncoding a₁ scale₁ ε₁ U₁ A₁) (h₂ : IsBlockEncoding a₂ scale₂ ε₂ U₂ A₂) :
    IsBlockEncoding (a₁, a₂) (scale₁ * scale₂) (scale₁ * ε₂ + scale₂ * ε₁ + ε₁ * ε₂)
      (kroneckerBlockEncoding U₁ U₂) (A₁ ⊗ₖ A₂) := by
  rw [isBlockEncoding_iff] at h₁ h₂ ⊢
  refine ⟨mul_nonneg h₁.1 h₂.1,
    add_nonneg (add_nonneg (mul_nonneg h₁.1 h₂.2.1) (mul_nonneg h₂.1 h₁.2.1))
      (mul_nonneg h₁.2.1 h₂.2.1),
    kroneckerBlockEncoding_mem_unitaryGroup h₁.2.2.1 h₂.2.2.1, ?_⟩
  set T₁ := topLeftBlock a₁ U₁
  set T₂ := topLeftBlock a₂ U₂
  set B₁ := A₁ - (scale₁ : ℂ) • T₁
  set B₂ := A₂ - (scale₂ : ℂ) • T₂
  have htop : topLeftBlock (a₁, a₂) (kroneckerBlockEncoding U₁ U₂) = T₁ ⊗ₖ T₂ := by rfl
  have hsplit : A₁ ⊗ₖ A₂ - ((scale₁ * scale₂ : ℝ) : ℂ) • (T₁ ⊗ₖ T₂) =
      ((scale₁ : ℂ) • T₁) ⊗ₖ B₂ + B₁ ⊗ₖ ((scale₂ : ℂ) • T₂) + B₁ ⊗ₖ B₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [B₁, B₂]
    ring
  rw [htop, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    rw [Matrix.l2_opNorm_kronecker]
  · exact mul_le_mul (l2_opNorm_scale_topLeftBlock_le h₁.1 h₁.2.2.1) h₂.2.2.2 (norm_nonneg _) h₁.1
  · exact (mul_le_mul h₁.2.2.2 (l2_opNorm_scale_topLeftBlock_le h₂.1 h₂.2.2.1)
      (norm_nonneg _) h₁.2.1).trans_eq (mul_comm _ _)
  · exact mul_le_mul h₁.2.2.2 h₂.2.2.2 (norm_nonneg _) h₁.2.1

end KroneckerUnitary

private noncomputable def embeddingSwapPerm {K N : ℕ} (f g : Fin K ↪ Fin N) :
    Equiv.Perm (Fin N) := by
  classical
  have h (u : Fin K ↪ Fin N) : Fintype.card {x : Fin N // x ∉ Set.range u} = N - K := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Fintype.card_congr (Equiv.ofInjective u u.injective).symm).trans (Fintype.card_fin K)]
  exact (Equiv.sumCompl (· ∈ Set.range f)).symm.trans
    ((Equiv.sumCongr
      ((Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective))
      (Fintype.equivOfCardEq ((h f).trans (h g).symm))).trans
      (Equiv.sumCompl (· ∈ Set.range g)))

private lemma embeddingSwapPerm_apply {K N : ℕ} (f g : Fin K ↪ Fin N) (k : Fin K) :
    embeddingSwapPerm f g (f k) = g k := by
  classical
  simp [embeddingSwapPerm]

private lemma embeddingSwapPerm_notMem {K N : ℕ} (f g : Fin K ↪ Fin N) {y : Fin N}
    (hy : y ∉ Set.range f) : embeddingSwapPerm f g y ∉ Set.range g := by
  classical
  dsimp [embeddingSwapPerm]
  rw [show (Equiv.sumCompl (· ∈ Set.range f)).symm y = Sum.inr ⟨y, hy⟩
    from by dsimp [Equiv.sumCompl]; split_ifs; rfl]
  simp [Equiv.sumCompl, Subtype.prop (p := (· ∉ Set.range g))]

private lemma permMatrix_mul_conjTranspose_apply {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [StarRing R] (σ τ : Equiv.Perm γ) (M : Matrix γ γ R) (p q : γ) :
    (σ.permMatrix R * M * (τ.permMatrix R)ᴴ) p q = M (σ p) (τ q) := by
  rw [Matrix.conjTranspose_permMatrix, Matrix.mul_assoc]
  change (σ.permMatrix R *ᵥ fun i ↦ (M i ᵥ* (τ⁻¹).permMatrix R) q) p = _
  simp [Matrix.permMatrix_mulVec, Matrix.vecMul_permMatrix, Equiv.Perm.inv_def]

/-- Diagonal-controlled single-ancilla bit-flip unitary on `Bool × Fin (2 ^ k)`. -/
def projZeroQubitOp (k : ℕ) : Matrix (Bool × Fin (2 ^ k)) (Bool × Fin (2 ^ k)) ℂ :=
  Matrix.of fun (b₁, q₁) (b₂, q₂) ↦
    if q₁ = q₂ ∧ b₁ = (if (q₂ : ℕ) = 0 then b₂ else !b₂) then 1 else 0

/-- Definitional expansion of `projZeroQubitOp`. -/
lemma projZeroQubitOp_def (k : ℕ) : projZeroQubitOp k = Matrix.of fun (b₁, q₁) (b₂, q₂) ↦
    if q₁ = q₂ ∧ b₁ = (if (q₂ : ℕ) = 0 then b₂ else !b₂) then 1 else 0 := by rfl

/-- Entrywise evaluation of `projZeroQubitOp`. -/
@[simp, grind =] lemma projZeroQubitOp_apply (k : ℕ) (b₁ b₂ : Bool) (q₁ q₂ : Fin (2 ^ k)) :
    projZeroQubitOp k (b₁, q₁) (b₂, q₂) =
      if q₁ = q₂ ∧ b₁ = (if (q₂ : ℕ) = 0 then b₂ else !b₂) then 1 else 0 := by rfl

/-- `projZeroQubitOp k` is unitary for every `k : ℕ`. -/
theorem projZeroQubitOp_mem_unitaryGroup (k : ℕ) :
    projZeroQubitOp k ∈ Matrix.unitaryGroup (Bool × Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨b₁, q₁⟩ ⟨b₂, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply,
    Finset.sum_eq_single q₁ (fun q _ hq ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hq.symm])
      (by simp)]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [Fintype.sum_bool, projZeroQubitOp_apply, Matrix.conjTranspose_apply, Prod.ext_iff,
      and_true]
    cases b₁ <;> cases b₂ <;> by_cases h0 : (q₁ : ℕ) = 0 <;> simp [h0]
  · simp [hq, Ne.symm hq]

/-- `projZeroQubitOp k` is an exact `(1, 0)`-block-encoding of `|0⟩⟨0|` on `Fin (2 ^ k)`. -/
theorem isExactBlockEncoding_projZeroQubitOp (k : ℕ) :
    IsExactBlockEncoding false 1 (projZeroQubitOp k)
      (Matrix.single (0 : Fin (2 ^ k)) (0 : Fin (2 ^ k)) 1) :=
  isExactBlockEncoding_of_entry_eq zero_le_one (projZeroQubitOp_mem_unitaryGroup k) fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Fin.ext_iff, eq_comm]

/-- Canonical equivalence `Fin (2 ^ (r - t)) × Fin (2 ^ t) ≃ Fin (2 ^ r)` for `t ≤ r`. -/
def powSplitEquiv {t r : ℕ} (htr : t ≤ r) : Fin (2 ^ (r - t)) × Fin (2 ^ t) ≃ Fin (2 ^ r) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by rw [← pow_add, Nat.sub_add_cancel htr])).toEquiv

/-- Definitional expansion of `powSplitEquiv`. -/
lemma powSplitEquiv_def {t r : ℕ} (htr : t ≤ r) :
    powSplitEquiv htr =
      finProdFinEquiv.trans
        (Fin.castOrderIso (by rw [← pow_add, Nat.sub_add_cancel htr])).toEquiv := by rfl

/-- Reindexing `α × Fin (2 ^ r) ≃ (α × Fin (2 ^ (r - t))) × Fin (2 ^ t)` for `t ≤ r`. -/
def compressEquiv (α : Type*) {t r : ℕ} (htr : t ≤ r) :
    α × Fin (2 ^ r) ≃ (α × Fin (2 ^ (r - t))) × Fin (2 ^ t) :=
  ((Equiv.refl α).prodCongr (powSplitEquiv htr).symm).trans
    (Equiv.prodAssoc α (Fin (2 ^ (r - t))) (Fin (2 ^ t))).symm

/-- Definitional expansion of `compressEquiv`. -/
lemma compressEquiv_def (α : Type*) {t r : ℕ} (htr : t ≤ r) :
    compressEquiv α htr =
      ((Equiv.refl α).prodCongr (powSplitEquiv htr).symm).trans
        (Equiv.prodAssoc α (Fin (2 ^ (r - t))) (Fin (2 ^ t))).symm := by rfl

/-- **Register compression**: when `t ≤ r` and `n, m ≤ 2 ^ t`, reindexing `U` along
`compressEquiv α htr` yields a zero-padded `(scale, ε)`-block-encoding on `t` system qubits. -/
theorem IsZeroPaddedBlockEncoding.compress {α : Type*} [Fintype α] [DecidableEq α] {a₀ : α}
    {scale ε : ℝ} {t r n m : ℕ} (htr : t ≤ r) (hn : n ≤ 2 ^ t) (hm : m ≤ 2 ^ t)
    {U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ} {A : Matrix (Fin n) (Fin m) ℂ}
    (h : IsZeroPaddedBlockEncoding a₀ scale ε r n m U A) :
    IsZeroPaddedBlockEncoding (a₀, (0 : Fin (2 ^ (r - t)))) scale ε t n m
      (U.reindex (compressEquiv α htr) (compressEquiv α htr)) A := by
  rw [isZeroPaddedBlockEncoding_iff] at h ⊢
  rcases h with ⟨-, -, hs, hε, hU, herr⟩
  have hle : 2 ^ t ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) htr
  refine ⟨hn, hm, hs, hε, (reindex_mem_unitaryGroup_iff _ _).mpr hU, ?_⟩
  have hsub : zeroPadMatrix (2 ^ t) A - (scale : ℂ) • topLeftBlock (a₀, (0 : Fin (2 ^ (r - t))))
      (U.reindex (compressEquiv α htr) (compressEquiv α htr)) =
      (zeroPadMatrix (2 ^ r) A - (scale : ℂ) • topLeftBlock a₀ U).submatrix
        (Fin.castLE hle) (Fin.castLE hle) := by
    ext i j
    simp [compressEquiv, show ∀ k : Fin (2 ^ t), powSplitEquiv htr (0, k) = Fin.castLE hle k
      from fun k ↦ Fin.ext (by simp [powSplitEquiv])]
  rw [hsub]
  exact (l2_opNorm_submatrix_le_of_inj (Fin.castLE_injective hle) (Fin.castLE_injective hle)
    _).trans herr

/-- **Register extension (`r < s`)**: embeds a zero-padded block encoding on `r` system qubits
into `s > r` system qubits by adding a single `Bool` ancilla via `projZeroQubitOp (s - r)`. -/
theorem IsZeroPaddedBlockEncoding.extend_lt {α : Type*} [Fintype α] [DecidableEq α] {a₀ : α}
    {scale ε : ℝ} {r s n m : ℕ} (hrs : r < s)
    {U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ} {A : Matrix (Fin n) (Fin m) ℂ}
    (h : IsZeroPaddedBlockEncoding a₀ scale ε r n m U A) :
    IsZeroPaddedBlockEncoding (false, a₀) scale ε s n m
      ((kroneckerBlockEncoding (projZeroQubitOp (s - r)) U).reindex
        ((Equiv.refl (Bool × α)).prodCongr (powSplitEquiv hrs.le))
        ((Equiv.refl (Bool × α)).prodCongr (powSplitEquiv hrs.le))) A := by
  rcases h with ⟨hn, hm, hBE⟩
  -- Step 1: form the Kronecker block encoding of `|0⟩⟨0| ⊗ pad_{2^r}(A)`.
  have hx := (isExactBlockEncoding_iff _ _ _ _).mp (isExactBlockEncoding_projZeroQubitOp (s - r))
  have hx0 : IsBlockEncoding false 1 0 (projZeroQubitOp (s - r)) (Matrix.single 0 0 1) :=
    (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hx.1, le_rfl, hx.2.1, by rw [← hx.2.2]; simp⟩
  have hk' := isBlockEncoding_reindex_prod (Equiv.refl (Bool × α)) (powSplitEquiv hrs.le)
    (by simpa [one_mul, zero_mul, add_zero, mul_zero] using hx0.kronecker hBE)
  -- Step 2: identify the reindexed tensor product with `zeroPadMatrix (2 ^ s) A`.
  have hpad : (Matrix.single (0 : Fin (2 ^ (s - r))) 0 (1 : ℂ) ⊗ₖ
        zeroPadMatrix (2 ^ r) A).reindex (powSplitEquiv hrs.le) (powSplitEquiv hrs.le) =
      zeroPadMatrix (2 ^ s) A := by
    ext i j
    obtain ⟨⟨qi, ri⟩, rfl⟩ := (powSplitEquiv hrs.le).surjective i
    obtain ⟨⟨qj, rj⟩, rfl⟩ := (powSplitEquiv hrs.le).surjective j
    have hval {q : Fin (2 ^ (s - r))} {t : Fin (2 ^ r)} (hq : q ≠ 0) :
        2 ^ r ≤ (powSplitEquiv hrs.le (q, t) : ℕ) := by
      change 2 ^ r ≤ (t : ℕ) + 2 ^ r * (q : ℕ)
      nlinarith [Nat.pos_of_ne_zero (Fin.val_ne_of_ne hq)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Equiv.symm_apply_apply]
    by_cases hqi : qi = 0 <;> by_cases hqj : qj = 0
    · subst hqi hqj
      simp [powSplitEquiv]
    · simp [not_lt.mpr (hm.trans (hval hqj)), hqi, Ne.symm hqj]
    all_goals simp [not_lt.mpr (hn.trans (hval hqi)), Ne.symm hqi]
  rw [hpad] at hk'
  exact ⟨hn.trans (Nat.pow_le_pow_right (by norm_num) hrs.le),
    hm.trans (Nat.pow_le_pow_right (by norm_num) hrs.le), hk'⟩

/-- **Register extension (`r ≤ s`)**: adds `0` ancilla qubits when `r = s`, `1` when `r < s`. -/
theorem IsZeroPaddedBlockEncoding.extend {α : Type*} [Fintype α] [DecidableEq α] {a₀ : α}
    {scale ε : ℝ} {r s n m : ℕ} (hrs : r ≤ s) {U : Matrix (α × Fin (2 ^ r)) (α × Fin (2 ^ r)) ℂ}
    {A : Matrix (Fin n) (Fin m) ℂ} (h : IsZeroPaddedBlockEncoding a₀ scale ε r n m U A) :
    ∃ W : Matrix (((Fin (if r = s then 0 else 1) → Bool) × α) × Fin (2 ^ s))
        (((Fin (if r = s then 0 else 1) → Bool) × α) × Fin (2 ^ s)) ℂ,
      IsZeroPaddedBlockEncoding (fun _ ↦ false, a₀) scale ε s n m W A := by
  by_cases heq : r = s
  · subst heq
    let eCast := (Equiv.arrowCongr (Fin.castOrderIso
      (by simp : 0 = if r = r then 0 else 1)).toEquiv (Equiv.refl Bool)).prodCongr (Equiv.refl α)
    exact ⟨_, h.1, h.2.1, (rfl : eCast (fun _ ↦ false, a₀) = (fun _ ↦ false, a₀)) ▸
      isBlockEncoding_reindex_ancilla eCast (isBlockEncoding_one_kronecker _ h.2.2)⟩
  · have hex := h.extend_lt (lt_of_le_of_ne hrs heq)
    let eCast := ((Equiv.funUnique (Fin 1) Bool).symm.trans (Equiv.arrowCongr (Fin.castOrderIso
      (by simp [heq] : 1 = if r = s then 0 else 1)).toEquiv
      (Equiv.refl Bool))).prodCongr (Equiv.refl α)
    exact ⟨_, hex.1, hex.2.1, (by ext ⟨i, _⟩ <;> rfl : eCast (false, a₀) = (fun _ ↦ false, a₀)) ▸
      isBlockEncoding_reindex_ancilla eCast hex.2.2⟩

private def prodPadEmbed {a b R₁ R₂ N : ℕ} (ha : a ≤ R₁) (hb : b ≤ R₂)
    (eProd : Fin R₁ × Fin R₂ ≃ Fin N) : Fin (a * b) ↪ Fin N where
  toFun x := eProd (Fin.castLE ha (finProdFinEquiv.symm x).1,
    Fin.castLE hb (finProdFinEquiv.symm x).2)
  inj' x y hxy := by
    have hp := Prod.ext_iff.mp (eProd.injective hxy)
    exact finProdFinEquiv.symm.injective (Prod.ext
      (Fin.ext (by simpa using congrArg Fin.val hp.1))
      (Fin.ext (by simpa using congrArg Fin.val hp.2)))

private lemma notMem_range_prodPadEmbed {a b R₁ R₂ N : ℕ} (ha : a ≤ R₁) (hb : b ≤ R₂)
    (eProd : Fin R₁ × Fin R₂ ≃ Fin N) {y : Fin N}
    (hy : y ∉ Set.range (prodPadEmbed ha hb eProd)) :
    a ≤ ((eProd.symm y).1 : ℕ) ∨ b ≤ ((eProd.symm y).2 : ℕ) := by
  by_contra hlt
  push Not at hlt
  refine hy ⟨finProdFinEquiv (⟨_, hlt.1⟩, ⟨_, hlt.2⟩), eProd.symm.injective ?_⟩
  change eProd.symm (eProd (Fin.castLE ha (finProdFinEquiv.symm (finProdFinEquiv _)).1,
    Fin.castLE hb (finProdFinEquiv.symm (finProdFinEquiv _)).2)) = eProd.symm y
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  ext <;> rfl

section ZeroPadKronecker

variable {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]

/-- **Kronecker product of zero-padded block encodings**: conjugates the Kronecker product by
unitary permutations on `Fin (2 ^ (r₁ + r₂))` to pack `(n * l) × (m * k)` contiguously. -/
theorem IsZeroPaddedBlockEncoding.kronecker {a₁ : α₁} {a₂ : α₂} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {r₁ r₂ n m l k : ℕ} {U₁ : Matrix (α₁ × Fin (2 ^ r₁)) (α₁ × Fin (2 ^ r₁)) ℂ}
    {U₂ : Matrix (α₂ × Fin (2 ^ r₂)) (α₂ × Fin (2 ^ r₂)) ℂ} {A₁ : Matrix (Fin n) (Fin m) ℂ}
    {A₂ : Matrix (Fin l) (Fin k) ℂ} (h₁ : IsZeroPaddedBlockEncoding a₁ scale₁ ε₁ r₁ n m U₁ A₁)
    (h₂ : IsZeroPaddedBlockEncoding a₂ scale₂ ε₂ r₂ l k U₂ A₂) :
    ∃ W : Matrix ((α₁ × α₂) × Fin (2 ^ (r₁ + r₂))) ((α₁ × α₂) × Fin (2 ^ (r₁ + r₂))) ℂ,
      IsZeroPaddedBlockEncoding (a₁, a₂) (scale₁ * scale₂) (scale₁ * ε₂ + scale₂ * ε₁ + ε₁ * ε₂)
        (r₁ + r₂) (n * l) (m * k) W ((A₁ ⊗ₖ A₂).reindex finProdFinEquiv finProdFinEquiv) := by
  rcases h₁ with ⟨hn, hm, hBE₁⟩
  rcases h₂ with ⟨hl, hk, hBE₂⟩
  -- Step 1: build row and column permutations packing the active Kronecker block to the top-left.
  have hnl : n * l ≤ 2 ^ (r₁ + r₂) := pow_add 2 r₁ r₂ ▸ Nat.mul_le_mul hn hl
  have hmk : m * k ≤ 2 ^ (r₁ + r₂) := pow_add 2 r₁ r₂ ▸ Nat.mul_le_mul hm hk
  let eProd : Fin (2 ^ r₁) × Fin (2 ^ r₂) ≃ Fin (2 ^ (r₁ + r₂)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_add 2 r₁ r₂).symm).toEquiv
  let fRow := prodPadEmbed hn hl eProd
  let fCol := prodPadEmbed hm hk eProd
  let σ := embeddingSwapPerm (Fin.castLEEmb hnl) fRow
  let τ := embeddingSwapPerm (Fin.castLEEmb hmk) fCol
  -- Step 2: apply left/right permutation unitaries to `hBE₁.kronecker hBE₂`.
  have hk1 := ((isBlockEncoding_reindex_prod (Equiv.refl (α₁ × α₂)) eProd
    (hBE₁.kronecker hBE₂)).unitary_mul (Matrix.permMatrix_mem_unitary σ)).mul_unitary
    (conjTranspose_mem_unitaryGroup_iff.mpr (Matrix.permMatrix_mem_unitary τ))
  -- Step 3: verify entrywise agreement with `zeroPadMatrix (2 ^ (r₁ + r₂))`.
  have hpad : σ.permMatrix ℂ * ((zeroPadMatrix (2 ^ r₁) A₁ ⊗ₖ
        zeroPadMatrix (2 ^ r₂) A₂).reindex eProd eProd) * (τ.permMatrix ℂ)ᴴ =
      zeroPadMatrix (2 ^ (r₁ + r₂)) ((A₁ ⊗ₖ A₂).reindex finProdFinEquiv finProdFinEquiv) := by
    ext p q
    rw [permMatrix_mul_conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kronecker_apply]
    by_cases hp : (p : ℕ) < n * l <;> by_cases hq : (q : ℕ) < m * k
    · obtain ⟨⟨i₁, i₂⟩, hi⟩ := finProdFinEquiv.surjective ⟨p, hp⟩
      obtain ⟨⟨j₁, j₂⟩, hj⟩ := finProdFinEquiv.surjective ⟨q, hq⟩
      rw [show σ p = fRow ⟨p, hp⟩ from embeddingSwapPerm_apply (Fin.castLEEmb hnl) fRow ⟨p, hp⟩,
        show τ q = fCol ⟨q, hq⟩ from embeddingSwapPerm_apply (Fin.castLEEmb hmk) fCol ⟨q, hq⟩]
      simp [fRow, fCol, prodPadEmbed, hp, hq, ← hi, ← hj, Nat.add_mul_div_left _ _ i₂.pos,
        Nat.add_mul_div_left _ _ j₂.pos, Nat.div_eq_of_lt i₂.isLt, Nat.div_eq_of_lt j₂.isLt,
        Nat.mod_eq_of_lt i₂.isLt, Nat.mod_eq_of_lt j₂.isLt]
    · have hnot : τ q ∉ Set.range fCol := embeddingSwapPerm_notMem (Fin.castLEEmb hmk) fCol
        (y := q) (by rintro ⟨y, hy⟩; exact hq (hy ▸ y.isLt))
      rcases notMem_range_prodPadEmbed hm hk eProd hnot with h | h <;>
        simp [zeroPadMatrix_apply, hq, not_lt.mpr h]
    all_goals
      have hnot : σ p ∉ Set.range fRow := embeddingSwapPerm_notMem (Fin.castLEEmb hnl) fRow
        (y := p) (by rintro ⟨y, hy⟩; exact hp (hy ▸ y.isLt))
      rcases notMem_range_prodPadEmbed hn hl eProd hnot with h | h <;>
        simp [zeroPadMatrix_apply, hp, not_lt.mpr h]
  rw [hpad] at hk1
  exact ⟨_, hnl, hmk, hk1⟩

/-- **Minimally padded Kronecker product**: compresses `kronecker` down to
`t = minPadQubits (n * l) (m * k)` system qubits using `r₁ + r₂ - t` extra ancilla qubits. -/
theorem IsZeroPaddedBlockEncoding.kronecker_minPad {a₁ : α₁} {a₂ : α₂} {scale₁ scale₂ ε₁ ε₂ : ℝ}
    {r₁ r₂ n m l k : ℕ} {U₁ : Matrix (α₁ × Fin (2 ^ r₁)) (α₁ × Fin (2 ^ r₁)) ℂ}
    {U₂ : Matrix (α₂ × Fin (2 ^ r₂)) (α₂ × Fin (2 ^ r₂)) ℂ} {A₁ : Matrix (Fin n) (Fin m) ℂ}
    {A₂ : Matrix (Fin l) (Fin k) ℂ} (h₁ : IsZeroPaddedBlockEncoding a₁ scale₁ ε₁ r₁ n m U₁ A₁)
    (h₂ : IsZeroPaddedBlockEncoding a₂ scale₂ ε₂ r₂ l k U₂ A₂) :
    let t := minPadQubits (n * l) (m * k)
    ∃ W : Matrix (((α₁ × α₂) × Fin (2 ^ (r₁ + r₂ - t))) × Fin (2 ^ t))
        (((α₁ × α₂) × Fin (2 ^ (r₁ + r₂ - t))) × Fin (2 ^ t)) ℂ,
      IsZeroPaddedBlockEncoding ((a₁, a₂), (0 : Fin (2 ^ (r₁ + r₂ - t))))
        (scale₁ * scale₂) (scale₁ * ε₂ + scale₂ * ε₁ + ε₁ * ε₂) t (n * l) (m * k) W
        ((A₁ ⊗ₖ A₂).reindex finProdFinEquiv finProdFinEquiv) := by
  intro t
  obtain ⟨W₀, hW₀⟩ := h₁.kronecker h₂
  exact ⟨_, hW₀.compress ((minPadQubits_le_iff _ _ _).mpr ⟨pow_add 2 r₁ r₂ ▸
    Nat.mul_le_mul h₁.1 h₂.1, pow_add 2 r₁ r₂ ▸ Nat.mul_le_mul h₁.2.1 h₂.2.1⟩)
    (le_two_pow_minPadQubits_left _ _) (le_two_pow_minPadQubits_right _ _)⟩

/-- **Minimally padded square Kronecker product**: for `1 ≤ n, l` at minimal qubit padding,
`kronecker_minPad` incurs at most `paddingGap n l ≤ 1` extra ancilla qubit. -/
theorem IsZeroPaddedBlockEncoding.kronecker_square_minPad {a₁ : α₁} {a₂ : α₂}
    {scale₁ scale₂ ε₁ ε₂ : ℝ} {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    {U₁ : Matrix (α₁ × Fin (2 ^ minPadQubits n n)) (α₁ × Fin (2 ^ minPadQubits n n)) ℂ}
    {U₂ : Matrix (α₂ × Fin (2 ^ minPadQubits l l)) (α₂ × Fin (2 ^ minPadQubits l l)) ℂ}
    {A₁ : Matrix (Fin n) (Fin n) ℂ} {A₂ : Matrix (Fin l) (Fin l) ℂ}
    (h₁ : IsZeroPaddedBlockEncoding a₁ scale₁ ε₁ (minPadQubits n n) n n U₁ A₁)
    (h₂ : IsZeroPaddedBlockEncoding a₂ scale₂ ε₂ (minPadQubits l l) l l U₂ A₂) :
    ∃ W : Matrix (((α₁ × α₂) × Fin (2 ^ paddingGap n l)) × Fin (2 ^ minPadQubits (n * l) (n * l)))
        (((α₁ × α₂) × Fin (2 ^ paddingGap n l)) × Fin (2 ^ minPadQubits (n * l) (n * l))) ℂ,
      IsZeroPaddedBlockEncoding ((a₁, a₂), (0 : Fin (2 ^ paddingGap n l)))
        (scale₁ * scale₂) (scale₁ * ε₂ + scale₂ * ε₁ + ε₁ * ε₂)
        (minPadQubits (n * l) (n * l)) (n * l) (n * l) W
        ((A₁ ⊗ₖ A₂).reindex finProdFinEquiv finProdFinEquiv) ∧ paddingGap n l ≤ 1 := by
  have hgap : minPadQubits n n + minPadQubits l l - minPadQubits (n * l) (n * l) =
      paddingGap n l := by
    simp [max_eq_right hn, max_eq_right hl]
  obtain ⟨W₀, hW₀⟩ := h₁.kronecker_minPad h₂
  let eAnc := (Equiv.refl (α₁ × α₂)).prodCongr (Fin.castOrderIso (congrArg (2 ^ ·) hgap)).toEquiv
  exact ⟨_, ⟨hW₀.1, hW₀.2.1, (Prod.ext rfl (Fin.ext rfl) : eAnc ((a₁, a₂), 0) = ((a₁, a₂), 0)) ▸
    isBlockEncoding_reindex_ancilla eAnc hW₀.2.2⟩, paddingGap_le_one hn hl⟩

end ZeroPadKronecker

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- Concrete `2 × 3` rectangular witness matrix `[[1/2, 0, 0], [0, 0, 1]]` over `ℂ`. -/
noncomputable def witnessRectMatrix : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), 0, 0; 0, 0, (1 : ℂ)]

/-- Definitional expansion of `witnessRectMatrix`. -/
lemma witnessRectMatrix_def :
    witnessRectMatrix = !![(1 / 2 : ℂ), 0, 0; 0, 0, (1 : ℂ)] := by rfl

private lemma witnessRectMatrix_perm_eq : Matrix.diagonal ![(1 / 2 : ℂ), 1, 0, 0] *
    (Equiv.Perm.permMatrix ℂ (Equiv.swap (1 : Fin 4) (2 : Fin 4)))ᴴ =
    zeroPadMatrix 4 witnessRectMatrix := by
  ext i j
  rw [← Matrix.one_mul (Matrix.diagonal _), ← Matrix.permMatrix_one (R := ℂ) (n := Fin 4),
    permMatrix_mul_conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessRectMatrix, Equiv.swap_apply_def]

private lemma norm_witnessDiag_le : ‖Matrix.diagonal ![(1 / 2 : ℂ), 1, 0, 0]‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> norm_num

/-- `zeroPadMatrix 4 witnessRectMatrix` preserves the $\ell^2$ operator norm and equals `1`. -/
theorem l2_opNorm_zeroPadMatrix_witnessRectMatrix :
    ‖zeroPadMatrix 4 witnessRectMatrix‖ = ‖witnessRectMatrix‖ ∧ ‖witnessRectMatrix‖ = 1 := by
  have hnorm := l2_opNorm_zeroPadMatrix (by decide : 2 ≤ 4) (by decide : 3 ≤ 4) witnessRectMatrix
  have hle : ‖zeroPadMatrix 4 witnessRectMatrix‖ ≤ 1 := witnessRectMatrix_perm_eq ▸
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul norm_witnessDiag_le (by
      rw [Matrix.conjTranspose_permMatrix]; exact Matrix.permMatrix_l2_opNorm_le _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact ⟨hnorm, le_antisymm (hnorm ▸ hle) (by
    simpa [witnessRectMatrix] using Matrix.norm_apply_le_l2_opNorm witnessRectMatrix 1 2)⟩

/-- **Positive `2 × 3` zero-padded block-encoding witness** via Halmos dilation on `Fin 4`. -/
theorem isExactZeroPaddedBlockEncoding_witnessRectMatrix :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)
    let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 1, 0, 0]
    IsExactZeroPaddedBlockEncoding (0 : Fin 2) 1 2 2 3
      (halmosBlockUnitary B * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (Equiv.Perm.permMatrix ℂ σ)ᴴ))
      witnessRectMatrix ∧ minPadQubits 2 3 = 2 := by
  intro σ B
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hx := (isExactBlockEncoding_iff _ _ _ _).mp (isUnitaryBlockEncoding_halmosBlockUnitary
    hB zero_lt_one norm_witnessDiag_le).isExactBlockEncoding
  simp only [inv_one, Complex.ofReal_one, one_smul] at hx
  have hExact : IsBlockEncoding (0 : Fin 2) 1 0 (halmosBlockUnitary B) B :=
    (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hx.1, le_rfl, hx.2.1, by rw [← hx.2.2]; simp⟩
  have hmul := witnessRectMatrix_perm_eq ▸ hExact.mul_unitary
    (conjTranspose_mem_unitaryGroup_iff.mpr (Matrix.permMatrix_mem_unitary σ))
  exact ⟨⟨by decide, by decide, hmul⟩, by rw [minPadQubits_apply]; decide⟩

/-- **Left dimension sharpness for `l2_opNorm_zeroPadMatrix`** (`n = 2, r = 0`). -/
theorem l2_opNorm_zeroPadMatrix_sharpness_left :
    ∃ A : Matrix (Fin 2) (Fin 1) ℂ, ‖zeroPadMatrix (2 ^ 0) A‖ ≠ ‖A‖ := by
  refine ⟨!![0; (1 : ℂ)], ?_⟩
  have h1 := Matrix.norm_apply_le_l2_opNorm !![(0 : ℂ); 1] 1 0
  have hpad : zeroPadMatrix (2 ^ 0) !![(0 : ℂ); 1] = 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hpad, norm_zero]
  simp at h1
  linarith

/-- **Right dimension sharpness for `l2_opNorm_zeroPadMatrix`** (`m = 2, r = 0`). -/
theorem l2_opNorm_zeroPadMatrix_sharpness_right :
    ∃ A : Matrix (Fin 1) (Fin 2) ℂ, ‖zeroPadMatrix (2 ^ 0) A‖ ≠ ‖A‖ := by
  refine ⟨!![0, (1 : ℂ)], ?_⟩
  have h1 := Matrix.norm_apply_le_l2_opNorm !![(0 : ℂ), 1] 0 1
  have hpad : zeroPadMatrix (2 ^ 0) !![(0 : ℂ), 1] = 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hpad, norm_zero]
  simp at h1
  linarith

section PinvSharpness

open scoped ComplexOrder

private lemma pinv_ones_col :
    (!![(1 : ℂ); 1] : Matrix (Fin 2) (Fin 1) ℂ).pinv = !![(1 / 2 : ℂ), 1 / 2] :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply],
     by ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
     by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩

/-- **Left dimension sharpness for `pinv_zeroPadMatrix`** (`n = 2, r = 0`). -/
theorem pinv_zeroPadMatrix_sharpness_left : ∃ A : Matrix (Fin 2) (Fin 1) ℂ,
      (zeroPadMatrix (2 ^ 0) A).pinv ≠ zeroPadMatrix (2 ^ 0) A.pinv := by
  refine ⟨!![(1 : ℂ); 1], fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  have hpad : zeroPadMatrix (2 ^ 0) !![(1 : ℂ); 1] = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hpad, Matrix.pinv_one, pinv_ones_col] at h00
  simp at h00

/-- **Right dimension sharpness for `pinv_zeroPadMatrix`** (`m = 2, r = 0`). -/
theorem pinv_zeroPadMatrix_sharpness_right : ∃ A : Matrix (Fin 1) (Fin 2) ℂ,
      (zeroPadMatrix (2 ^ 0) A).pinv ≠ zeroPadMatrix (2 ^ 0) A.pinv := by
  refine ⟨!![(1 : ℂ); 1]ᴴ, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  have hpad : zeroPadMatrix (2 ^ 0) (!![(1 : ℂ); 1]ᴴ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hpad, Matrix.pinv_one, Matrix.pinv_conjTranspose, pinv_ones_col] at h00
  simp at h00

end PinvSharpness

end QuantumInformation
