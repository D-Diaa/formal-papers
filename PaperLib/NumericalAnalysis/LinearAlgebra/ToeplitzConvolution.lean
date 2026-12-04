module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic

/-!
# Doubly Block-Toeplitz Representation of Valid 2D Convolution

This module develops the matrix-algebraic theory of valid two-dimensional convolution and its
exact equivalence with doubly block-Toeplitz matrix multiplication and affine neural network
layers.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.conv2dValid`: valid-mode 2D cross-correlation
  `(X * K)_{i, j} = ∑_{p, q} K_{p, q} X_{i + p, j + q}` over an arbitrary semiring `R`
  (for `0 < mK ≤ mX`, `0 < nK ≤ nX`).
- `PaperLib.Matrix.toep2d`: the `((mX - mK + 1) * (nX - nK + 1)) × (mX * nX)` doubly
  block-Toeplitz convolution matrix associated with a 2D kernel `K`.
- `PaperLib.NeuralNetwork.conv2dAsLayer`: packaging of a 2D kernel matrix as a single-channel,
  zero-bias `PaperLib.NeuralNetwork.Conv2DLayer`.
- `PaperLib.NeuralNetwork.convFilterAffineLayer`: single-filter 2D convolutional layer with
  spatial bias realized as an `AffineLayer`.
- `PaperLib.NeuralNetwork.multiFilterConvAffineLayer`: multi-filter 2D convolutional layer with
  spatial bias matrices stacked vertically into a single `AffineLayer`.

## Main results

- `PaperLib.Matrix.vecFin_transpose_finProdFinEquiv`, `PaperLib.Matrix.vecFin_transpose_apply`:
  row-major matrix vectorization helpers expressing flattening of `X` as `Matrix.vecFin Xᵀ`.
- `PaperLib.Matrix.conv2dValid_add_left`, `PaperLib.Matrix.conv2dValid_add_right`,
  `PaperLib.Matrix.conv2dValid_smul_left`, `PaperLib.Matrix.conv2dValid_smul_right`:
  bilinearity of valid 2D convolution.
- `PaperLib.Matrix.toep2d_shift_invariant`: simultaneous spatial translation invariance of the
  doubly block-Toeplitz matrix `toep2d`.
- `PaperLib.Matrix.vecRow_conv2dValid_eq_toep2d_mulVec`: exact matrix-vector identity
  `Matrix.vecFin (conv2dValid ... X K)ᵀ = (toep2d ... K).mulVec (Matrix.vecFin Xᵀ)`.
- `PaperLib.NeuralNetwork.conv2dValid_eq_conv2DLayer_validEval`: entrywise agreement between
  `PaperLib.Matrix.conv2dValid` and `PaperLib.NeuralNetwork.Conv2DLayer.validEval`.
- `PaperLib.NeuralNetwork.convFilterAffineLayer_eval`,
  `PaperLib.NeuralNetwork.multiFilterConvAffineLayer_eval_block`: evaluation identities for
  single-filter and multi-filter convolutional affine layers.

## References

- Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed.,
  Johns Hopkins University Press, Baltimore, MD, 2013, ISBN 978-1-4214-0794-4,
  DOI 10.56021/9781421407944.
- Michael K. Ng, Raymond H. Chan, and Wun-Cheung Tang, *A Fast Algorithm for Deblurring Models
  with Neumann Boundary Conditions*, SIAM Journal on Scientific Computing, 1999,
  DOI 10.1137/s1064827598341384.
-/

public section

namespace PaperLib.Matrix

open scoped _root_.Matrix

/-! ### Row-Major Vectorization Helpers -/

section RowMajorHelpers

/-- Row-major vectorization `Matrix.vecFin Xᵀ` evaluates at `finProdFinEquiv (r, c)` to
`X r c`. -/
lemma vecFin_transpose_finProdFinEquiv {R : Type*} {m n : ℕ} (X : _root_.Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    _root_.Matrix.vecFin Xᵀ (finProdFinEquiv (r, c)) = X r c := by
  simp [_root_.Matrix.vecFin_apply]

/-- Row-major vectorization `Matrix.vecFin Xᵀ` at index `k` accesses row
`(finProdFinEquiv.symm k).1` and column `(finProdFinEquiv.symm k).2` of `X`. -/
lemma vecFin_transpose_apply {R : Type*} {m n : ℕ} (X : _root_.Matrix (Fin m) (Fin n) R)
    (k : Fin (m * n)) :
    _root_.Matrix.vecFin Xᵀ k = X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

end RowMajorHelpers

/-! ### Valid 2D Convolution (`conv2dValid`) -/

section Conv2dValid

/-- For `0 < mK ≤ mX`, `i : Fin (mX - mK + 1)`, and `p : Fin mK`, the shifted index
`i + p` lies strictly below `mX`. -/
lemma valid_offset_lt {mX mK : ℕ} (hmK : 0 < mK) (hm : mK ≤ mX)
    (i : Fin (mX - mK + 1)) (p : Fin mK) :
    i.val + p.val < mX := by
  have _hi : i.val < mX - mK + 1 := i.isLt
  have _hp : p.val < mK := p.isLt
  have _hmK : 0 < mK := hmK
  omega

/-- Valid 2D convolution `(X * K)` of an `mX × nX` input matrix `X` with an `mK × nK` kernel `K`
(`0 < mK ≤ mX`, `0 < nK ≤ nX`), producing an `(mX - mK + 1) × (nX - nK + 1)` matrix with
`(i, j)` entry `∑ p, ∑ q, K p q * X (i + p) (j + q)`. -/
def conv2dValid {R : Type*} [AddCommMonoid R] [Mul R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) R :=
  _root_.Matrix.of fun i j ↦
    ∑ p : Fin mK, ∑ q : Fin nK,
      K p q * X ⟨i.val + p.val, valid_offset_lt hmK hm i p⟩
        ⟨j.val + q.val, valid_offset_lt hnK hn j q⟩

/-- Definitional formula for `PaperLib.Matrix.conv2dValid`. -/
lemma conv2dValid_def {R : Type*} [AddCommMonoid R] [Mul R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    conv2dValid hmK hnK hm hn X K =
      _root_.Matrix.of fun i j ↦
        ∑ p : Fin mK, ∑ q : Fin nK,
          K p q * X ⟨i.val + p.val, valid_offset_lt hmK hm i p⟩
            ⟨j.val + q.val, valid_offset_lt hnK hn j q⟩ := by
  unfold conv2dValid
  rfl

/-- Entrywise evaluation formula for `PaperLib.Matrix.conv2dValid`. -/
@[simp]
lemma conv2dValid_apply {R : Type*} [AddCommMonoid R] [Mul R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R)
    (i : Fin (mX - mK + 1)) (j : Fin (nX - nK + 1)) :
    conv2dValid hmK hnK hm hn X K i j =
      ∑ p : Fin mK, ∑ q : Fin nK,
        K p q * X ⟨i.val + p.val, valid_offset_lt hmK hm i p⟩
          ⟨j.val + q.val, valid_offset_lt hnK hn j q⟩ := by
  unfold conv2dValid
  rfl

/-- `conv2dValid` is additive in the input matrix `X`. -/
theorem conv2dValid_add_left {R : Type*} [NonUnitalNonAssocSemiring R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X Y : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    conv2dValid hmK hnK hm hn (X + Y) K =
      conv2dValid hmK hnK hm hn X K + conv2dValid hmK hnK hm hn Y K := by
  ext i j
  simp [conv2dValid_apply, mul_add, Finset.sum_add_distrib]

/-- `conv2dValid` is additive in the kernel matrix `K`. -/
theorem conv2dValid_add_right {R : Type*} [NonUnitalNonAssocSemiring R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) R) (K L : _root_.Matrix (Fin mK) (Fin nK) R) :
    conv2dValid hmK hnK hm hn X (K + L) =
      conv2dValid hmK hnK hm hn X K + conv2dValid hmK hnK hm hn X L := by
  ext i j
  simp [conv2dValid_apply, add_mul, Finset.sum_add_distrib]

/-- `conv2dValid` respects scalar multiplication on the input matrix `X`. -/
theorem conv2dValid_smul_left {R : Type*} [CommSemiring R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (a : R) (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    conv2dValid hmK hnK hm hn (a • X) K = a • conv2dValid hmK hnK hm hn X K := by
  ext i j
  simp only [conv2dValid_apply, _root_.Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  exact mul_left_comm _ _ _

/-- `conv2dValid` respects scalar multiplication on the kernel matrix `K`. -/
theorem conv2dValid_smul_right {R : Type*} [NonUnitalSemiring R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (a : R) (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    conv2dValid hmK hnK hm hn X (a • K) = a • conv2dValid hmK hnK hm hn X K := by
  ext i j
  simp only [conv2dValid_apply, _root_.Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  exact mul_assoc _ _ _

end Conv2dValid

/-! ### Doubly Block-Toeplitz Convolution Matrix (`toep2d`) -/

section Toep2d

/-- If `i ≤ r < i + mK`, then `r - i < mK`. -/
lemma sub_lt_of_in_window {mX mK : ℕ} (hmK : 0 < mK) (hm : mK ≤ mX)
    {i : Fin (mX - mK + 1)} {r : Fin mX} (hir : i.val ≤ r.val) (hrm : r.val < i.val + mK) :
    r.val - i.val < mK := by
  have _hmK : 0 < mK := hmK
  have _hm : mK ≤ mX := hm
  omega

/-- The `((mX - mK + 1) * (nX - nK + 1)) × (mX * nX)` doubly block-Toeplitz matrix
representing valid 2D convolution by an `mK × nK` kernel `K` on an `mX × nX` input. Row `outIdx`
corresponds to output coordinate `(i, j) = finProdFinEquiv.symm outIdx` and column `inIdx`
corresponds to input coordinate `(r, c) = finProdFinEquiv.symm inIdx`. -/
def toep2d {R : Type*} [Zero R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    _root_.Matrix (Fin ((mX - mK + 1) * (nX - nK + 1))) (Fin (mX * nX)) R :=
  _root_.Matrix.of fun outIdx inIdx ↦
    let ij := finProdFinEquiv.symm outIdx
    let rc := finProdFinEquiv.symm inIdx
    if h : ij.1.val ≤ rc.1.val ∧ rc.1.val < ij.1.val + mK ∧
        ij.2.val ≤ rc.2.val ∧ rc.2.val < ij.2.val + nK then
      K ⟨rc.1.val - ij.1.val, sub_lt_of_in_window hmK hm h.1 h.2.1⟩
        ⟨rc.2.val - ij.2.val, sub_lt_of_in_window hnK hn h.2.2.1 h.2.2.2⟩
    else 0

/-- Definitional formula for `PaperLib.Matrix.toep2d`. -/
lemma toep2d_def {R : Type*} [Zero R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    toep2d hmK hnK hm hn K =
      _root_.Matrix.of fun outIdx inIdx ↦
        let ij := finProdFinEquiv.symm outIdx
        let rc := finProdFinEquiv.symm inIdx
        if h : ij.1.val ≤ rc.1.val ∧ rc.1.val < ij.1.val + mK ∧
            ij.2.val ≤ rc.2.val ∧ rc.2.val < ij.2.val + nK then
          K ⟨rc.1.val - ij.1.val, sub_lt_of_in_window hmK hm h.1 h.2.1⟩
            ⟨rc.2.val - ij.2.val, sub_lt_of_in_window hnK hn h.2.2.1 h.2.2.2⟩
        else 0 := by
  unfold toep2d
  rfl

/-- Entrywise evaluation formula for `PaperLib.Matrix.toep2d`. -/
@[simp]
lemma toep2d_apply {R : Type*} [Zero R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) R)
    (outIdx : Fin ((mX - mK + 1) * (nX - nK + 1))) (inIdx : Fin (mX * nX)) :
    toep2d hmK hnK hm hn K outIdx inIdx =
      let ij := finProdFinEquiv.symm outIdx
      let rc := finProdFinEquiv.symm inIdx
      if h : ij.1.val ≤ rc.1.val ∧ rc.1.val < ij.1.val + mK ∧
          ij.2.val ≤ rc.2.val ∧ rc.2.val < ij.2.val + nK then
        K ⟨rc.1.val - ij.1.val, sub_lt_of_in_window hmK hm h.1 h.2.1⟩
          ⟨rc.2.val - ij.2.val, sub_lt_of_in_window hnK hn h.2.2.1 h.2.2.2⟩
      else 0 := by
  unfold toep2d
  rfl

/-- Explicit entry formula for `PaperLib.Matrix.toep2d` indexed by output coordinates `(i, j)`
and input coordinates `(r, c)`. -/
lemma toep2d_finProdFinEquiv {R : Type*} [Zero R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) R)
    (i : Fin (mX - mK + 1)) (j : Fin (nX - nK + 1)) (r : Fin mX) (c : Fin nX) :
    toep2d hmK hnK hm hn K (finProdFinEquiv (i, j)) (finProdFinEquiv (r, c)) =
      if h : i.val ≤ r.val ∧ r.val < i.val + mK ∧
          j.val ≤ c.val ∧ c.val < j.val + nK then
        K ⟨r.val - i.val, sub_lt_of_in_window hmK hm h.1 h.2.1⟩
          ⟨c.val - j.val, sub_lt_of_in_window hnK hn h.2.2.1 h.2.2.2⟩
      else 0 := by
  simp [toep2d_apply]

/-- Doubly block-Toeplitz diagonal-constant property: simultaneously translating output
coordinates `(i, j)` and input coordinates `(r, c)` by `(Δr, Δc)` leaves the entry of `toep2d`
unchanged. -/
theorem toep2d_shift_invariant {R : Type*} [Zero R] {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) R)
    (i i' : Fin (mX - mK + 1)) (j j' : Fin (nX - nK + 1))
    (r r' : Fin mX) (c c' : Fin nX) (Δr Δc : ℕ)
    (hi : i'.val = i.val + Δr) (hr : r'.val = r.val + Δr)
    (hj : j'.val = j.val + Δc) (hc : c'.val = c.val + Δc) :
    toep2d hmK hnK hm hn K (finProdFinEquiv (i', j')) (finProdFinEquiv (r', c')) =
      toep2d hmK hnK hm hn K (finProdFinEquiv (i, j)) (finProdFinEquiv (r, c)) := by
  simp only [toep2d_finProdFinEquiv]
  have hiff :
      (i'.val ≤ r'.val ∧ r'.val < i'.val + mK ∧ j'.val ≤ c'.val ∧ c'.val < j'.val + nK) ↔
        (i.val ≤ r.val ∧ r.val < i.val + mK ∧ j.val ≤ c.val ∧ c.val < j.val + nK) := by
    omega
  split_ifs with h₁ h₂ h₂
  · congr 1 <;> ext <;> dsimp <;> omega
  · exact False.elim (h₂ (hiff.mp h₁))
  · exact False.elim (h₁ (hiff.mpr h₂))
  · rfl

end Toep2d

/-! ### Doubly Block-Toeplitz Matrix-Vector Representation of 2D Convolution -/

section MulVecBridge

private lemma sum_fin_offset_ite {R : Type*} [AddCommMonoid R] {mX mK : ℕ}
    (hmK : 0 < mK) (hm : mK ≤ mX) (i : Fin (mX - mK + 1)) (f : Fin mX → R) :
    (∑ r : Fin mX, if i.val ≤ r.val ∧ r.val < i.val + mK then f r else 0) =
      ∑ p : Fin mK, f ⟨i.val + p.val, valid_offset_lt hmK hm i p⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun p : Fin mK ↦ ⟨i.val + p.val, valid_offset_lt hmK hm i p⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left p.isLt _⟩
  · intro p₁ _ p₂ _ h
    ext
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨⟨r.val - i.val, sub_lt_of_in_window hmK hm hr.1 hr.2⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext
    dsimp
    omega

/-- For any `mX × nX` input matrix `X` and `mK × nK` kernel `K` (`0 < mK ≤ mX`, `0 < nK ≤ nX`)
over a non-unital non-associative semiring `R`, the row-major vectorization of `conv2dValid`
equals the matrix-vector product of `toep2d` with `Matrix.vecFin Xᵀ`. -/
theorem vecRow_conv2dValid_eq_toep2d_mulVec {R : Type*} [NonUnitalNonAssocSemiring R]
    {mX nX mK nK : ℕ} (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) R) (K : _root_.Matrix (Fin mK) (Fin nK) R) :
    _root_.Matrix.vecFin (conv2dValid hmK hnK hm hn X K)ᵀ =
      (toep2d hmK hnK hm hn K).mulVec (_root_.Matrix.vecFin Xᵀ) := by
  ext outIdx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective outIdx
  rw [vecFin_transpose_finProdFinEquiv, conv2dValid_apply, _root_.Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner : ∀ (r : Fin mX) (c : Fin nX),
      toep2d hmK hnK hm hn K (finProdFinEquiv (i, j)) (finProdFinEquiv (r, c)) *
          _root_.Matrix.vecFin Xᵀ (finProdFinEquiv (r, c)) =
        if i.val ≤ r.val ∧ r.val < i.val + mK then
          if j.val ≤ c.val ∧ c.val < j.val + nK then
            K ⟨(r.val - i.val) % mK, Nat.mod_lt _ hmK⟩
              ⟨(c.val - j.val) % nK, Nat.mod_lt _ hnK⟩ * X r c
          else 0
        else 0 := by
    intro r c
    rw [vecFin_transpose_finProdFinEquiv, toep2d_finProdFinEquiv]
    split_ifs
    · congr 2 <;> ext <;> dsimp <;> exact (Nat.mod_eq_of_lt (by omega)).symm
    all_goals first | exact zero_mul _ | (exfalso; tauto)
  simp_rw [hinner]
  have houter : ∀ r : Fin mX,
      (∑ c : Fin nX,
        if i.val ≤ r.val ∧ r.val < i.val + mK then
          if j.val ≤ c.val ∧ c.val < j.val + nK then
            K ⟨(r.val - i.val) % mK, Nat.mod_lt _ hmK⟩
              ⟨(c.val - j.val) % nK, Nat.mod_lt _ hnK⟩ * X r c
          else 0
        else 0) =
      if i.val ≤ r.val ∧ r.val < i.val + mK then
        ∑ q : Fin nK,
          K ⟨(r.val - i.val) % mK, Nat.mod_lt _ hmK⟩ q *
            X r ⟨j.val + q.val, valid_offset_lt hnK hn j q⟩
      else 0 := by
    intro r
    by_cases hir : i.val ≤ r.val ∧ r.val < i.val + mK
    · simp only [hir, and_self, ↓reduceIte]
      rw [sum_fin_offset_ite hnK hn j]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq : (j.val + q.val - j.val) % nK = q.val := by
        have hlt : j.val + q.val - j.val < nK := by have := q.isLt; omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      congr 2
      ext
      exact hq
    · simp [hir]
  simp_rw [houter]
  rw [sum_fin_offset_ite hmK hm i]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hp : (i.val + p.val - i.val) % mK = p.val := by
    have hlt : i.val + p.val - i.val < mK := by have := p.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  congr 1
  congr 1
  ext
  exact hp.symm

end MulVecBridge

end PaperLib.Matrix

namespace PaperLib.NeuralNetwork

open _root_.NeuralNetwork
open scoped _root_.Matrix

/-! ### Bridges to `Conv2DLayer` and `AffineLayer` -/

section ConvLayerBridges

/-- Packages a 2D kernel matrix `K : Matrix (Fin mK) (Fin nK) ℝ` as a single-channel, zero-bias
`PaperLib.NeuralNetwork.Conv2DLayer 1 1 mK nK`. -/
def conv2dAsLayer {mK nK : ℕ} (K : _root_.Matrix (Fin mK) (Fin nK) ℝ) :
    Conv2DLayer 1 1 mK nK where
  kernel := fun _ p q _ ↦ K p q
  bias := 0

/-- Definitional formula for `PaperLib.NeuralNetwork.conv2dAsLayer`. -/
lemma conv2dAsLayer_def {mK nK : ℕ} (K : _root_.Matrix (Fin mK) (Fin nK) ℝ) :
    conv2dAsLayer K = { kernel := fun _ p q _ ↦ K p q, bias := 0 } := by
  unfold conv2dAsLayer
  rfl

/-- Kernel accessor for `PaperLib.NeuralNetwork.conv2dAsLayer`. -/
@[simp]
lemma conv2dAsLayer_kernel {mK nK : ℕ} (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (c : Fin 1) (p : Fin mK) (q : Fin nK) (i : Fin 1) :
    (conv2dAsLayer K).kernel c p q i = K p q := by
  unfold conv2dAsLayer
  rfl

/-- Bias accessor for `PaperLib.NeuralNetwork.conv2dAsLayer`. -/
@[simp]
lemma conv2dAsLayer_bias {mK nK : ℕ} (K : _root_.Matrix (Fin mK) (Fin nK) ℝ) (c : Fin 1) :
    (conv2dAsLayer K).bias c = 0 := by
  unfold conv2dAsLayer
  rfl

/-- `PaperLib.Matrix.conv2dValid` agrees entrywise with valid-mode evaluation of
`conv2dAsLayer K` on the single-channel tensor `(fun r c _ ↦ X r c)`. -/
theorem conv2dValid_eq_conv2DLayer_validEval {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) ℝ) (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (i : Fin (mX - mK + 1)) (j : Fin (nX - nK + 1)) :
    PaperLib.Matrix.conv2dValid hmK hnK hm hn X K i j =
      (conv2dAsLayer K).validEval (fun r c _ ↦ X r c)
        ⟨i.val, by rw [validOutDim_def]; omega⟩
        ⟨j.val, by rw [validOutDim_def]; omega⟩
        0 := by
  simp [PaperLib.Matrix.conv2dValid_apply, Conv2DLayer.validEval_apply]

/-- Single-filter 2D convolutional layer with filter `K` and bias matrix `B` packaged as an
`AffineLayer` with weight `PaperLib.Matrix.toep2d hmK hnK hm hn K` and bias
`Matrix.vecFin Bᵀ`. -/
def convFilterAffineLayer {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    AffineLayer (mX * nX) ((mX - mK + 1) * (nX - nK + 1)) where
  weight := PaperLib.Matrix.toep2d hmK hnK hm hn K
  bias := _root_.Matrix.vecFin Bᵀ

/-- Definitional formula for `PaperLib.NeuralNetwork.convFilterAffineLayer`. -/
lemma convFilterAffineLayer_def {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    convFilterAffineLayer hmK hnK hm hn K B =
      { weight := PaperLib.Matrix.toep2d hmK hnK hm hn K, bias := _root_.Matrix.vecFin Bᵀ } := by
  unfold convFilterAffineLayer
  rfl

/-- Weight matrix accessor for `PaperLib.NeuralNetwork.convFilterAffineLayer`. -/
@[simp]
lemma convFilterAffineLayer_weight {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    (convFilterAffineLayer hmK hnK hm hn K B).weight =
      PaperLib.Matrix.toep2d hmK hnK hm hn K := by
  unfold convFilterAffineLayer
  rfl

/-- Bias vector accessor for `PaperLib.NeuralNetwork.convFilterAffineLayer`. -/
@[simp]
lemma convFilterAffineLayer_bias {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    (convFilterAffineLayer hmK hnK hm hn K B).bias = _root_.Matrix.vecFin Bᵀ := by
  unfold convFilterAffineLayer
  rfl

/-- Evaluating `convFilterAffineLayer hmK hnK hm hn K B` on `Matrix.vecFin Xᵀ` produces
`Matrix.vecFin (PaperLib.Matrix.conv2dValid hmK hnK hm hn X K + B)ᵀ`. -/
theorem convFilterAffineLayer_eval {mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) ℝ) (K : _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    (convFilterAffineLayer hmK hnK hm hn K B).eval (_root_.Matrix.vecFin Xᵀ) =
      _root_.Matrix.vecFin (PaperLib.Matrix.conv2dValid hmK hnK hm hn X K + B)ᵀ := by
  rw [AffineLayer.eval_def, convFilterAffineLayer_weight, convFilterAffineLayer_bias,
    ← PaperLib.Matrix.vecRow_conv2dValid_eq_toep2d_mulVec, _root_.Matrix.transpose_add,
    _root_.Matrix.vecFin_add]

/-- Multi-filter 2D convolutional layer with `r` filters `K : Fin r → Matrix (Fin mK) (Fin nK) ℝ`
and bias matrices `B : Fin r → Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ`, stacked
vertically via `finProdFinEquiv` into a single `AffineLayer`. -/
def multiFilterConvAffineLayer {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Fin r → _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    AffineLayer (mX * nX) (r * ((mX - mK + 1) * (nX - nK + 1))) where
  weight := _root_.Matrix.of fun row inIdx ↦
    let fo := finProdFinEquiv.symm row
    PaperLib.Matrix.toep2d hmK hnK hm hn (K fo.1) fo.2 inIdx
  bias := fun row ↦
    let fo := finProdFinEquiv.symm row
    _root_.Matrix.vecFin (B fo.1)ᵀ fo.2

/-- Definitional formula for `PaperLib.NeuralNetwork.multiFilterConvAffineLayer`. -/
lemma multiFilterConvAffineLayer_def {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Fin r → _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ) :
    multiFilterConvAffineLayer hmK hnK hm hn K B =
      { weight := _root_.Matrix.of fun row inIdx ↦
          let fo := finProdFinEquiv.symm row
          PaperLib.Matrix.toep2d hmK hnK hm hn (K fo.1) fo.2 inIdx
        bias := fun row ↦
          let fo := finProdFinEquiv.symm row
          _root_.Matrix.vecFin (B fo.1)ᵀ fo.2 } := by
  unfold multiFilterConvAffineLayer
  rfl

/-- Weight entry formula for `PaperLib.NeuralNetwork.multiFilterConvAffineLayer` at block index
`finProdFinEquiv (f, outIdx)`. -/
@[simp]
lemma multiFilterConvAffineLayer_weight_finProdFinEquiv {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Fin r → _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ)
    (f : Fin r) (outIdx : Fin ((mX - mK + 1) * (nX - nK + 1))) (inIdx : Fin (mX * nX)) :
    (multiFilterConvAffineLayer hmK hnK hm hn K B).weight (finProdFinEquiv (f, outIdx)) inIdx =
      PaperLib.Matrix.toep2d hmK hnK hm hn (K f) outIdx inIdx := by
  simp only [multiFilterConvAffineLayer, _root_.Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Bias entry formula for `PaperLib.NeuralNetwork.multiFilterConvAffineLayer` at block index
`finProdFinEquiv (f, outIdx)`. -/
@[simp]
lemma multiFilterConvAffineLayer_bias_finProdFinEquiv {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (K : Fin r → _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ)
    (f : Fin r) (outIdx : Fin ((mX - mK + 1) * (nX - nK + 1))) :
    (multiFilterConvAffineLayer hmK hnK hm hn K B).bias (finProdFinEquiv (f, outIdx)) =
      _root_.Matrix.vecFin (B f)ᵀ outIdx := by
  simp only [multiFilterConvAffineLayer, finProdFinEquiv.symm_apply_apply]

/-- For every filter index `f : Fin r`, the `f`-th output block of `multiFilterConvAffineLayer`
evaluated at `Matrix.vecFin Xᵀ` equals
`Matrix.vecFin (PaperLib.Matrix.conv2dValid hmK hnK hm hn X (K f) + B f)ᵀ`. -/
theorem multiFilterConvAffineLayer_eval_block {r mX nX mK nK : ℕ}
    (hmK : 0 < mK) (hnK : 0 < nK) (hm : mK ≤ mX) (hn : nK ≤ nX)
    (X : _root_.Matrix (Fin mX) (Fin nX) ℝ)
    (K : Fin r → _root_.Matrix (Fin mK) (Fin nK) ℝ)
    (B : Fin r → _root_.Matrix (Fin (mX - mK + 1)) (Fin (nX - nK + 1)) ℝ)
    (f : Fin r) :
    (fun outIdx ↦
      (multiFilterConvAffineLayer hmK hnK hm hn K B).eval (_root_.Matrix.vecFin Xᵀ)
        (finProdFinEquiv (f, outIdx))) =
      _root_.Matrix.vecFin (PaperLib.Matrix.conv2dValid hmK hnK hm hn X (K f) + B f)ᵀ := by
  ext outIdx
  rw [AffineLayer.eval_apply, multiFilterConvAffineLayer_bias_finProdFinEquiv,
    ← convFilterAffineLayer_eval hmK hnK hm hn X (K f) (B f),
    AffineLayer.eval_apply, convFilterAffineLayer_weight,
    convFilterAffineLayer_bias, _root_.Matrix.mulVec, _root_.Matrix.mulVec, dotProduct, dotProduct]
  simp only [multiFilterConvAffineLayer_weight_finProdFinEquiv]

end ConvLayerBridges

end PaperLib.NeuralNetwork
