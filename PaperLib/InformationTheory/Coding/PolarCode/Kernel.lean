/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Non-Binary Polar Kernels, Butterfly Factorization, and Polar Linear Codes

This module develops the algebraic and combinatorial foundations of non-binary polar codes over an
arbitrary field $F$:

1. **Non-binary $2 \times 2$ polar kernel and Kronecker transform**:
   `PaperLib.InformationTheory.polarKernelMatrix` defines the $2 \times 2$ lower-triangular kernel
   $G_2(\gamma) = \begin{pmatrix} 1 & 0 \\ 1 & \gamma \end{pmatrix}$ acting on row vectors by
   $(u_0, u_1) \mapsto (u_0 + u_1, \gamma u_1)$, together with its explicit inverse
   `PaperLib.InformationTheory.polarKernelMatrixInv` when $\gamma \neq 0$, its determinant
   `PaperLib.InformationTheory.det_polarKernelMatrix`, the big-endian binary coordinate equivalence
   `PaperLib.InformationTheory.polarBitsEquiv`, and the $n$-fold Kronecker polar transform matrix
   `PaperLib.InformationTheory.nonbinaryPolarTransformMatrix` ($N = 2^n$).
2. **Butterfly schedule indices and bit-insertion partition**:
   `PaperLib.InformationTheory.butterflyUpperIndex` ($\theta_t^{l-1} = 2t - (t \bmod 2^{n-l})$) and
   `PaperLib.InformationTheory.butterflyLowerIndex`
   ($\phi_t^{l-1} = 2^{n-l} + 2t - (t \bmod 2^{n-l})$) index the paired wires at stage
   $l \in \{1, \dots, n\}$ and kernel instance $t \in \{0, \dots, 2^{n-1} - 1\}$. We prove strict
   ordering and range bounds, the big-endian bit-insertion characterization
   `PaperLib.InformationTheory.polarBitsEquiv_insertNth` at coordinate $k = l - 1$, and the stage
   wire bijection `PaperLib.InformationTheory.butterflyIndexEquiv`.
3. **Heterogeneous butterfly stages and Butterfly Factorization Theorem**:
   `PaperLib.InformationTheory.butterflyStageVec` applies $N / 2$ local two-input kernels with stage
   coefficients $\gamma^{(l)} : \mathrm{Fin}(2^{n-1}) \to F$, and
   `PaperLib.InformationTheory.polarButterflyEncode` composes stages $l = n$ down to $l = 1$. Both
   maps are injective when all kernel coefficients are nonzero, and for constant $\gamma$,
   `PaperLib.InformationTheory.polarButterflyEncode_const_eq_vecMul` proves
   $u^{(0)} = u \, G_N(\gamma)$.
4. **Non-binary polar linear codes and constituent subcodes**:
   `PaperLib.InformationTheory.nonbinaryPolarCode` defines
   $\mathcal{C}(F, n, \gamma, \mathcal{A}_D) \le F^{\mathrm{Fin}(2^n)}$ as the image of messages
   supported on $\mathcal{A}_D$ under right multiplication by $G_N(\gamma)$, establishing its
   generator-matrix presentation, linear encoding equivalence
   `PaperLib.InformationTheory.nonbinaryPolarCodeEncodingEquiv`, dimension
   `PaperLib.InformationTheory.finrank_nonbinaryPolarCode`, cardinality
   `PaperLib.InformationTheory.card_nonbinaryPolarCode`, and the rate-$0$, rate-$1$, and
   characteristic-$2$ repetition constituent codes.

## Main declarations

* `PaperLib.InformationTheory.polarKernelMatrix`,
  `PaperLib.InformationTheory.polarKernelMatrix_def`,
  `PaperLib.InformationTheory.polarKernelMatrix_apply`,
  `PaperLib.InformationTheory.vecMul_polarKernelMatrix`,
  `PaperLib.InformationTheory.det_polarKernelMatrix`,
  `PaperLib.InformationTheory.polarKernelMatrixInv`,
  `PaperLib.InformationTheory.polarKernelMatrixInv_def`,
  `PaperLib.InformationTheory.polarKernelMatrixInv_apply`,
  `PaperLib.InformationTheory.polarKernelMatrix_mul_inv`,
  `PaperLib.InformationTheory.inv_mul_polarKernelMatrix`,
  `PaperLib.InformationTheory.isUnit_polarKernelMatrix`.
* `PaperLib.InformationTheory.polarBitsEquiv`, `PaperLib.InformationTheory.polarBitsEquiv_def`,
  `PaperLib.InformationTheory.polarBitsEquiv_apply`,
  `PaperLib.InformationTheory.polarBitsEquiv_symm_apply`.
* `PaperLib.InformationTheory.nonbinaryPolarTransformMatrix`,
  `PaperLib.InformationTheory.nonbinaryPolarTransformMatrix_def`,
  `PaperLib.InformationTheory.nonbinaryPolarTransformMatrix_apply`,
  `PaperLib.InformationTheory.nonbinaryPolarTransformMatrix_mul_inv`,
  `PaperLib.InformationTheory.inv_mul_nonbinaryPolarTransformMatrix`,
  `PaperLib.InformationTheory.isUnit_nonbinaryPolarTransformMatrix`.
* `PaperLib.InformationTheory.butterflyUpperIndex`,
  `PaperLib.InformationTheory.butterflyUpperIndex_def`,
  `PaperLib.InformationTheory.butterflyLowerIndex`,
  `PaperLib.InformationTheory.butterflyLowerIndex_def`,
  `PaperLib.InformationTheory.butterflyUpperIndex_lt_lower`,
  `PaperLib.InformationTheory.butterflyLowerIndex_lt`,
  `PaperLib.InformationTheory.butterflyUpperIndex_lt`,
  `PaperLib.InformationTheory.polarBitsEquiv_insertNth`,
  `PaperLib.InformationTheory.butterflyIndexEquiv`,
  `PaperLib.InformationTheory.butterflyIndexEquiv_apply`,
  `PaperLib.InformationTheory.butterflyIndexEquiv_symm_apply`.
* `PaperLib.InformationTheory.butterflyStageVec`,
  `PaperLib.InformationTheory.butterflyStageVec_def`,
  `PaperLib.InformationTheory.butterflyStageVec_theta`,
  `PaperLib.InformationTheory.butterflyStageVec_phi`,
  `PaperLib.InformationTheory.butterflyStageVec_injective`,
  `PaperLib.InformationTheory.polarButterflyEncode`,
  `PaperLib.InformationTheory.polarButterflyEncode_def`,
  `PaperLib.InformationTheory.polarButterflyEncode_injective`,
  `PaperLib.InformationTheory.polarButterflyEncode_const_eq_vecMul`.
* `PaperLib.InformationTheory.nonbinaryPolarCode`,
  `PaperLib.InformationTheory.nonbinaryPolarCode_def`,
  `PaperLib.InformationTheory.mem_nonbinaryPolarCode_iff`,
  `PaperLib.InformationTheory.isGeneratorMatrix_nonbinaryPolarCode`,
  `PaperLib.InformationTheory.nonbinaryPolarCodeEncodingEquiv`,
  `PaperLib.InformationTheory.coe_nonbinaryPolarCodeEncodingEquiv_apply`,
  `PaperLib.InformationTheory.nonbinaryPolarCodeEncodingEquiv_symm_apply`,
  `PaperLib.InformationTheory.finrank_nonbinaryPolarCode`,
  `PaperLib.InformationTheory.card_nonbinaryPolarCode`,
  `PaperLib.InformationTheory.natCard_nonbinaryPolarCode`,
  `PaperLib.InformationTheory.nonbinaryPolarCode_empty`,
  `PaperLib.InformationTheory.nonbinaryPolarCode_univ`,
  `PaperLib.InformationTheory.nonbinaryPolarCode_singleton_last`,
  `PaperLib.InformationTheory.nonbinaryPolarCode_singleton_last_eq_span`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### 1. Non-Binary Polar Kernel Matrix and Kronecker Transform -/

section KernelAndTransform

/-- The $2 \times 2$ non-binary polar kernel matrix
$G_2(\gamma) = \begin{pmatrix} 1 & 0 \\ 1 & \gamma \end{pmatrix}$ over a field $F$, acting on row
vectors via $(u_0, u_1) \mapsto (u_0 + u_1, \gamma u_1)$. -/
def polarKernelMatrix {F : Type*} [Field F] (γ : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else γ)

/-- Explicit `Matrix.of` formula for `PaperLib.InformationTheory.polarKernelMatrix`. -/
theorem polarKernelMatrix_def {F : Type*} [Field F] (γ : F) :
    polarKernelMatrix γ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else γ) :=
  (rfl)

@[simp]
theorem polarKernelMatrix_apply {F : Type*} [Field F] (γ : F) (i j : Fin 2) :
    polarKernelMatrix γ i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else γ) :=
  (rfl)

/-- Right multiplication of a row vector $(u_0, u_1)$ by `polarKernelMatrix γ` yields
$(u_0 + u_1, \gamma u_1)$. -/
@[simp]
theorem vecMul_polarKernelMatrix {F : Type*} [Field F] (γ : F) (u : Fin 2 → F) :
    Matrix.vecMul u (polarKernelMatrix γ) = ![u 0 + u 1, γ * u 1] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, mul_comm]

/-- The determinant of `polarKernelMatrix γ` is $\gamma$. -/
@[simp]
theorem det_polarKernelMatrix {F : Type*} [Field F] (γ : F) :
    (polarKernelMatrix γ).det = γ := by
  rw [Matrix.det_fin_two]
  simp

/-- The explicit inverse matrix
$G_2(\gamma)^{-1} = \begin{pmatrix} 1 & 0 \\ -\gamma^{-1} & \gamma^{-1} \end{pmatrix}$
of the $2 \times 2$ polar kernel when $\gamma \neq 0$. -/
def polarKernelMatrixInv {F : Type*} [Field F] (γ : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -γ⁻¹ else γ⁻¹)

/-- Explicit `Matrix.of` formula for `PaperLib.InformationTheory.polarKernelMatrixInv`. -/
theorem polarKernelMatrixInv_def {F : Type*} [Field F] (γ : F) :
    polarKernelMatrixInv γ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -γ⁻¹ else γ⁻¹) :=
  (rfl)

@[simp]
theorem polarKernelMatrixInv_apply {F : Type*} [Field F] (γ : F) (i j : Fin 2) :
    polarKernelMatrixInv γ i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -γ⁻¹ else γ⁻¹) :=
  (rfl)

/-- When $\gamma \neq 0$, `polarKernelMatrixInv γ` is a right inverse to
`polarKernelMatrix γ`. -/
theorem polarKernelMatrix_mul_inv {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) :
    polarKernelMatrix γ * polarKernelMatrixInv γ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hγ]

/-- When $\gamma \neq 0$, `polarKernelMatrixInv γ` is a left inverse to
`polarKernelMatrix γ`. -/
theorem inv_mul_polarKernelMatrix {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) :
    polarKernelMatrixInv γ * polarKernelMatrix γ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hγ]

/-- When $\gamma \neq 0$, `polarKernelMatrix γ` is a unit in `Matrix (Fin 2) (Fin 2) F`. -/
theorem isUnit_polarKernelMatrix {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) :
    IsUnit (polarKernelMatrix γ) :=
  ⟨⟨polarKernelMatrix γ, polarKernelMatrixInv γ,
    polarKernelMatrix_mul_inv hγ, inv_mul_polarKernelMatrix hγ⟩, rfl⟩

/-- The big-endian binary expansion of any $n$-bit tuple `v : Fin n → Fin 2` is strictly less than
$2^n$. -/
theorem polarBits_lt (n : ℕ) (v : Fin n → Fin 2) :
    ∑ k : Fin n, (v k).val * 2 ^ (n - 1 - k.val) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    have htail_eq :
        (∑ k : Fin n, (v k.succ).val * 2 ^ (n - (k.val + 1))) =
          ∑ k : Fin n, (v k.succ).val * 2 ^ (n - 1 - k.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n - (k.val + 1) = n - 1 - k.val by omega]
    have htail : ∑ k : Fin n, (v k.succ).val * 2 ^ (n - (k.val + 1)) < 2 ^ n :=
      htail_eq ▸ ih (fun k ↦ v k.succ)
    have hv0 : (v 0).val ≤ 1 := Nat.lt_succ_iff.mp (v 0).isLt
    calc
      (v 0).val * 2 ^ n + ∑ k : Fin n, (v k.succ).val * 2 ^ (n - (k.val + 1))
        ≤ 1 * 2 ^ n + ∑ k : Fin n, (v k.succ).val * 2 ^ (n - (k.val + 1)) := by gcongr
      _ < 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

private lemma div_pow_mod_two_eq_mod_div {m n d : ℕ} (hd : d + 1 ≤ n) :
    (m / 2 ^ d) % 2 = ((m % 2 ^ n) / 2 ^ d) % 2 := by
  have hpow : 2 ^ n = 2 ^ d * (2 * 2 ^ (n - (d + 1))) := by
    rw [mul_comm 2, ← pow_succ, ← pow_add]
    congr 1
    omega
  conv_lhs =>
    rw [← Nat.div_add_mod m (2 ^ n), hpow, mul_assoc,
      Nat.mul_add_div (by positivity), mul_assoc, Nat.mul_add_mod, ← hpow]

private lemma polarBits_leftInv (n : ℕ) (v : Fin n → Fin 2) :
    (fun k : Fin n ↦
      ⟨((∑ j : Fin n, (v j).val * 2 ^ (n - 1 - j.val)) / 2 ^ (n - 1 - k.val)) % 2,
        Nat.mod_lt _ (by decide)⟩) = v := by
  ext k
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    set T := ∑ j : Fin n, (v j.succ).val * 2 ^ (n - (j.val + 1))
    have hT_eq : T = ∑ j : Fin n, (v j.succ).val * 2 ^ (n - 1 - j.val) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - (j.val + 1) = n - 1 - j.val by omega]
    have hT : T < 2 ^ n := hT_eq ▸ polarBits_lt n (fun j ↦ v j.succ)
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.sub_zero]
      rw [mul_comm (v 0).val, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hT, add_zero,
        Nat.mod_eq_of_lt (v 0).isLt]
    | succ k' =>
      simp only [Fin.val_succ]
      rw [show n - (k'.val + 1) = n - 1 - k'.val by omega]
      have hd : (n - 1 - k'.val) + 1 ≤ n := by omega
      rw [div_pow_mod_two_eq_mod_div hd, mul_comm (v 0).val, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hT, hT_eq]
      exact ih (fun j ↦ v j.succ) k'

private lemma polarBits_rightInv (n : ℕ) (m : Fin (2 ^ n)) :
    (⟨∑ k : Fin n, ((m.val / 2 ^ (n - 1 - k.val)) % 2) * 2 ^ (n - 1 - k.val),
      polarBits_lt n (fun k ↦ ⟨(m.val / 2 ^ (n - 1 - k.val)) % 2,
        Nat.mod_lt _ (by decide)⟩)⟩ : Fin (2 ^ n)) = m := by
  ext
  dsimp only
  rcases m with ⟨m, hm⟩
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [Nat.lt_one_iff.mp hm]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    have hdiv : m / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hm
    rw [Nat.mod_eq_of_lt hdiv]
    have htail :
        (∑ k : Fin n, ((m / 2 ^ (n - (k.val + 1))) % 2) * 2 ^ (n - (k.val + 1))) = m % 2 ^ n := by
      have hcongr :
          (∑ k : Fin n, ((m / 2 ^ (n - (k.val + 1))) % 2) * 2 ^ (n - (k.val + 1))) =
            ∑ k : Fin n, (((m % 2 ^ n) / 2 ^ (n - 1 - k.val)) % 2) * 2 ^ (n - 1 - k.val) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show n - (k.val + 1) = n - 1 - k.val by omega,
          div_pow_mod_two_eq_mod_div (n := n) (by omega)]
      rw [hcongr]
      exact ih (m % 2 ^ n) (Nat.mod_lt m (by positivity))
    rw [htail, Nat.div_add_mod']

/-- The big-endian binary expansion equivalence `(Fin n → Fin 2) ≃ Fin (2 ^ n)` mapping
$v \mapsto \sum_{k=0}^{n-1} v_k \, 2^{n - 1 - k}$. -/
def polarBitsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2 ^ n) where
  toFun v := ⟨∑ k : Fin n, (v k).val * 2 ^ (n - 1 - k.val), polarBits_lt n v⟩
  invFun m k := ⟨(m.val / 2 ^ (n - 1 - k.val)) % 2, Nat.mod_lt _ (by decide)⟩
  left_inv := polarBits_leftInv n
  right_inv := polarBits_rightInv n

/-- Explicit definition of `PaperLib.InformationTheory.polarBitsEquiv`. -/
theorem polarBitsEquiv_def (n : ℕ) (v : Fin n → Fin 2) :
    polarBitsEquiv n v =
      ⟨∑ k : Fin n, (v k).val * 2 ^ (n - 1 - k.val), polarBits_lt n v⟩ :=
  (rfl)

@[simp]
theorem polarBitsEquiv_apply (n : ℕ) (v : Fin n → Fin 2) :
    (polarBitsEquiv n v : ℕ) = ∑ k : Fin n, (v k).val * 2 ^ (n - 1 - k.val) :=
  (rfl)

@[simp]
theorem polarBitsEquiv_symm_apply (n : ℕ) (m : Fin (2 ^ n)) (k : Fin n) :
    (polarBitsEquiv n).symm m k =
      ⟨(m.val / 2 ^ (n - 1 - k.val)) % 2, Nat.mod_lt _ (by decide)⟩ :=
  (rfl)

/-- The $n$-fold polar transform matrix
$G_N(\gamma) \in F^{\mathrm{Fin}(2^n) \times \mathrm{Fin}(2^n)}$ ($N = 2^n$), obtained by
transporting `(polarKernelMatrix γ).kroneckerPower (Fin n)` along `(polarBitsEquiv n).symm`. -/
def nonbinaryPolarTransformMatrix {F : Type*} [Field F] (n : ℕ) (γ : F) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F :=
  ((polarKernelMatrix γ).kroneckerPower (Fin n)).submatrix
    (polarBitsEquiv n).symm (polarBitsEquiv n).symm

/-- Explicit `Matrix.submatrix` formula for
`PaperLib.InformationTheory.nonbinaryPolarTransformMatrix`. -/
theorem nonbinaryPolarTransformMatrix_def {F : Type*} [Field F] (n : ℕ) (γ : F) :
    nonbinaryPolarTransformMatrix n γ =
      ((polarKernelMatrix γ).kroneckerPower (Fin n)).submatrix
        (polarBitsEquiv n).symm (polarBitsEquiv n).symm :=
  (rfl)

theorem nonbinaryPolarTransformMatrix_apply {F : Type*} [Field F] (n : ℕ) (γ : F)
    (i j : Fin (2 ^ n)) :
    nonbinaryPolarTransformMatrix n γ i j =
      ∏ k : Fin n, polarKernelMatrix γ ((polarBitsEquiv n).symm i k)
        ((polarBitsEquiv n).symm j k) := by
  simp [nonbinaryPolarTransformMatrix]

/-- When $\gamma \neq 0$, `nonbinaryPolarTransformMatrix n γ` is a unit in
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F`. -/
theorem isUnit_nonbinaryPolarTransformMatrix {F : Type*} [Field F] (n : ℕ) {γ : F} (hγ : γ ≠ 0) :
    IsUnit (nonbinaryPolarTransformMatrix n γ) := by
  let invMat : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F :=
    ((polarKernelMatrixInv γ).kroneckerPower (Fin n)).submatrix
      (polarBitsEquiv n).symm (polarBitsEquiv n).symm
  refine ⟨⟨nonbinaryPolarTransformMatrix n γ, invMat, ?_, ?_⟩, rfl⟩
  · simp [nonbinaryPolarTransformMatrix, invMat, ← Matrix.kroneckerPower_mul,
      polarKernelMatrix_mul_inv hγ]
  · simp [nonbinaryPolarTransformMatrix, invMat, ← Matrix.kroneckerPower_mul,
      inv_mul_polarKernelMatrix hγ]

/-- When $\gamma \neq 0$,
`nonbinaryPolarTransformMatrix n γ * (nonbinaryPolarTransformMatrix n γ)⁻¹ = 1`. -/
theorem nonbinaryPolarTransformMatrix_mul_inv {F : Type*} [Field F] (n : ℕ) {γ : F}
    (hγ : γ ≠ 0) :
    nonbinaryPolarTransformMatrix n γ * (nonbinaryPolarTransformMatrix n γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nonbinaryPolarTransformMatrix n hγ))

/-- When $\gamma \neq 0$,
`(nonbinaryPolarTransformMatrix n γ)⁻¹ * nonbinaryPolarTransformMatrix n γ = 1`. -/
theorem inv_mul_nonbinaryPolarTransformMatrix {F : Type*} [Field F] (n : ℕ) {γ : F}
    (hγ : γ ≠ 0) :
    (nonbinaryPolarTransformMatrix n γ)⁻¹ * nonbinaryPolarTransformMatrix n γ = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nonbinaryPolarTransformMatrix n hγ))

end KernelAndTransform

/-! ### 2. Butterfly Schedule Indices, Bit Insertion, and Wire Bijection -/

section ButterflySchedule

/-- The upper wire index $\theta_t^{l-1} = 2t - (t \bmod 2^{n-l})$ of butterfly kernel $(l, t)$ at
block exponent $n$. -/
def butterflyUpperIndex (n l t : ℕ) : ℕ :=
  2 * t - t % 2 ^ (n - l)

/-- Explicit formula for `PaperLib.InformationTheory.butterflyUpperIndex`. -/
theorem butterflyUpperIndex_def (n l t : ℕ) :
    butterflyUpperIndex n l t = 2 * t - t % 2 ^ (n - l) :=
  (rfl)

/-- The lower wire index $\phi_t^{l-1} = 2^{n-l} + 2t - (t \bmod 2^{n-l})$ of butterfly kernel
$(l, t)$ at block exponent $n$. -/
def butterflyLowerIndex (n l t : ℕ) : ℕ :=
  2 ^ (n - l) + 2 * t - t % 2 ^ (n - l)

/-- Explicit formula for `PaperLib.InformationTheory.butterflyLowerIndex`. -/
theorem butterflyLowerIndex_def (n l t : ℕ) :
    butterflyLowerIndex n l t = 2 ^ (n - l) + 2 * t - t % 2 ^ (n - l) :=
  (rfl)

/-- The upper wire index is strictly smaller than the lower wire index:
$\theta_t^{l-1} < \phi_t^{l-1}$. -/
theorem butterflyUpperIndex_lt_lower (n l t : ℕ) :
    butterflyUpperIndex n l t < butterflyLowerIndex n l t := by
  have hmod : t % 2 ^ (n - l) ≤ t := Nat.mod_le t _
  have hpow : 1 ≤ 2 ^ (n - l) := Nat.one_le_two_pow
  rw [butterflyUpperIndex_def, butterflyLowerIndex_def]
  omega

/-- For $1 \le l \le n$ and $t < 2^{n-1}$, the lower wire index satisfies $\phi_t^{l-1} < 2^n$. -/
theorem butterflyLowerIndex_lt (n l t : ℕ) (hl : 1 ≤ l ∧ l ≤ n) (ht : t < 2 ^ (n - 1)) :
    butterflyLowerIndex n l t < 2 ^ n := by
  set d := n - l
  set q := t / 2 ^ d
  set r := t % 2 ^ d
  have hpow_n1 : 2 ^ (n - 1) = 2 ^ (l - 1) * 2 ^ d := by
    rw [← pow_add]
    congr 1
    omega
  have hq : q < 2 ^ (l - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow_n1]
    exact ht
  have hr : r < 2 ^ d := Nat.mod_lt t (by positivity)
  have hpow_n : 2 ^ n = 2 * 2 ^ (l - 1) * 2 ^ d := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have ht_decomp : t = q * 2 ^ d + r := (Nat.div_add_mod' t (2 ^ d)).symm
  have hr_eq : t % 2 ^ d = r := rfl
  rw [butterflyLowerIndex_def, hr_eq]
  conv_lhs =>
    arg 1
    arg 2
    rw [ht_decomp]
  have hsub : 2 ^ d + 2 * (q * 2 ^ d + r) - r = (2 * q + 1) * 2 ^ d + r := by
    have hle : r ≤ 2 ^ d + 2 * (q * 2 ^ d + r) := by omega
    zify [hle]
    ring
  rw [hsub]
  calc
    (2 * q + 1) * 2 ^ d + r
      < (2 * q + 1) * 2 ^ d + 2 ^ d := by omega
    _ = 2 * (q + 1) * 2 ^ d := by ring
    _ ≤ 2 * 2 ^ (l - 1) * 2 ^ d := by gcongr; exact Nat.succ_le_of_lt hq
    _ = 2 ^ n := hpow_n.symm

/-- For $1 \le l \le n$ and $t < 2^{n-1}$, the upper wire index satisfies $\theta_t^{l-1} < 2^n$. -/
theorem butterflyUpperIndex_lt (n l t : ℕ) (hl : 1 ≤ l ∧ l ≤ n) (ht : t < 2 ^ (n - 1)) :
    butterflyUpperIndex n l t < 2 ^ n :=
  (butterflyUpperIndex_lt_lower n l t).trans (butterflyLowerIndex_lt n l t hl ht)

private lemma polarBitsEquiv_insertNth_zero (m : ℕ) (k : Fin (m + 1)) (w : Fin m → Fin 2) :
    (polarBitsEquiv (m + 1) (k.insertNth 0 w) : ℕ) =
      butterflyUpperIndex (m + 1) (k.val + 1) (polarBitsEquiv m w) := by
  induction m with
  | zero =>
    cases k using Fin.cases with
    | zero =>
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp [butterflyUpperIndex]
    | succ k' => exact k'.elim0
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.insertNth_zero', Fin.val_zero, zero_add]
      set t := (polarBitsEquiv (m + 1) w : ℕ)
      have ht : t < 2 ^ (m + 1) := (polarBitsEquiv (m + 1) w).isLt
      have hup : butterflyUpperIndex (m + 2) 1 t = t := by
        rw [butterflyUpperIndex_def, show m + 2 - 1 = m + 1 by omega, Nat.mod_eq_of_lt ht]
        omega
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, zero_mul, Nat.sub_zero, Fin.cons_succ,
        Fin.val_succ, Nat.add_sub_cancel, zero_add]
      have htail :
          ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - (x.val + 1)) = t := by
        change ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - (x.val + 1)) =
          ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m + 1 - (x.val + 1) = m + 1 - 1 - x.val by omega]
      rw [htail, hup]
    | succ k' =>
      have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
      conv_lhs => rw [hw, Fin.insertNth_succ_cons]
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Fin.cons_succ, Fin.val_succ,
        Nat.add_sub_cancel]
      have hih := ih k' (Fin.tail w)
      have htail1 :
          ∑ x : Fin (m + 1),
              (Fin.insertNth (α := fun _ ↦ Fin 2) k' 0 (Fin.tail w) x).val *
                2 ^ (m + 1 - (x.val + 1)) =
            (polarBitsEquiv (m + 1) (Fin.insertNth (α := fun _ ↦ Fin 2) k' 0 (Fin.tail w)) :
              ℕ) := by
        change ∑ x : Fin (m + 1),
            (Fin.insertNth (α := fun _ ↦ Fin 2) k' 0 (Fin.tail w) x).val *
              2 ^ (m + 1 - (x.val + 1)) =
          ∑ x : Fin (m + 1),
            (Fin.insertNth (α := fun _ ↦ Fin 2) k' 0 (Fin.tail w) x).val *
              2 ^ (m + 1 - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m + 1 - (x.val + 1) = m + 1 - 1 - x.val by omega]
      rw [htail1, hih]
      set t' := (polarBitsEquiv m (Fin.tail w) : ℕ)
      have ht : (polarBitsEquiv (m + 1) w : ℕ) = (w 0).val * 2 ^ m + t' := by
        conv_lhs => rw [hw, polarBitsEquiv_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Fin.cons_succ, Fin.val_succ,
          Nat.add_sub_cancel]
        congr 1
        change ∑ x : Fin m, (Fin.tail w x).val * 2 ^ (m - (x.val + 1)) =
          ∑ x : Fin m, (Fin.tail w x).val * 2 ^ (m - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m - (x.val + 1) = m - 1 - x.val by omega]
      set d := m - k'.val
      have hd_eq1 : m + 2 - (k'.val + 1 + 1) = d := by omega
      have hd_eq2 : m + 1 - (k'.val + 1) = d := by omega
      have hpow_m : 2 ^ m = 2 ^ (m - d) * 2 ^ d := by
        rw [← pow_add]
        congr 1
        omega
      have hmod : ((w 0).val * 2 ^ m + t') % 2 ^ d = t' % 2 ^ d := by
        rw [hpow_m, ← mul_assoc, Nat.mul_add_mod_self_right]
      have hmod_le : t' % 2 ^ d ≤ t' := Nat.mod_le t' _
      rw [ht]
      simp only [butterflyUpperIndex_def, hd_eq1, hd_eq2, hmod]
      have h1 : t' % 2 ^ d ≤ 2 * t' := by omega
      have h2 : t' % 2 ^ d ≤ 2 * ((w 0).val * 2 ^ m + t') := by omega
      zify [h1, h2]
      rw [pow_succ' (2 : ℤ) m]
      ring

private lemma polarBitsEquiv_insertNth_one (m : ℕ) (k : Fin (m + 1)) (w : Fin m → Fin 2) :
    (polarBitsEquiv (m + 1) (k.insertNth 1 w) : ℕ) =
      butterflyLowerIndex (m + 1) (k.val + 1) (polarBitsEquiv m w) := by
  induction m with
  | zero =>
    cases k using Fin.cases with
    | zero =>
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp [butterflyLowerIndex]
    | succ k' => exact k'.elim0
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.insertNth_zero', Fin.val_zero, zero_add]
      set t := (polarBitsEquiv (m + 1) w : ℕ)
      have ht : t < 2 ^ (m + 1) := (polarBitsEquiv (m + 1) w).isLt
      have hlo : butterflyLowerIndex (m + 2) 1 t = 2 ^ (m + 1) + t := by
        rw [butterflyLowerIndex_def, show m + 2 - 1 = m + 1 by omega, Nat.mod_eq_of_lt ht]
        omega
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_one, one_mul, Fin.val_zero, Nat.sub_zero, Fin.cons_succ,
        Fin.val_succ, Nat.add_sub_cancel]
      have htail :
          ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - (x.val + 1)) = t := by
        change ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - (x.val + 1)) =
          ∑ x : Fin (m + 1), (w x).val * 2 ^ (m + 1 - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m + 1 - (x.val + 1) = m + 1 - 1 - x.val by omega]
      rw [htail, hlo]
    | succ k' =>
      have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
      conv_lhs => rw [hw, Fin.insertNth_succ_cons]
      rw [polarBitsEquiv_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Fin.cons_succ, Fin.val_succ,
        Nat.add_sub_cancel]
      have hih := ih k' (Fin.tail w)
      have htail1 :
          ∑ x : Fin (m + 1),
              (Fin.insertNth (α := fun _ ↦ Fin 2) k' 1 (Fin.tail w) x).val *
                2 ^ (m + 1 - (x.val + 1)) =
            (polarBitsEquiv (m + 1) (Fin.insertNth (α := fun _ ↦ Fin 2) k' 1 (Fin.tail w)) :
              ℕ) := by
        change ∑ x : Fin (m + 1),
            (Fin.insertNth (α := fun _ ↦ Fin 2) k' 1 (Fin.tail w) x).val *
              2 ^ (m + 1 - (x.val + 1)) =
          ∑ x : Fin (m + 1),
            (Fin.insertNth (α := fun _ ↦ Fin 2) k' 1 (Fin.tail w) x).val *
              2 ^ (m + 1 - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m + 1 - (x.val + 1) = m + 1 - 1 - x.val by omega]
      rw [htail1, hih]
      set t' := (polarBitsEquiv m (Fin.tail w) : ℕ)
      have ht : (polarBitsEquiv (m + 1) w : ℕ) = (w 0).val * 2 ^ m + t' := by
        conv_lhs => rw [hw, polarBitsEquiv_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Fin.cons_succ, Fin.val_succ,
          Nat.add_sub_cancel]
        congr 1
        change ∑ x : Fin m, (Fin.tail w x).val * 2 ^ (m - (x.val + 1)) =
          ∑ x : Fin m, (Fin.tail w x).val * 2 ^ (m - 1 - x.val)
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show m - (x.val + 1) = m - 1 - x.val by omega]
      set d := m - k'.val
      have hd_eq1 : m + 2 - (k'.val + 1 + 1) = d := by omega
      have hd_eq2 : m + 1 - (k'.val + 1) = d := by omega
      have hpow_m : 2 ^ m = 2 ^ (m - d) * 2 ^ d := by
        rw [← pow_add]
        congr 1
        omega
      have hmod : ((w 0).val * 2 ^ m + t') % 2 ^ d = t' % 2 ^ d := by
        rw [hpow_m, ← mul_assoc, Nat.mul_add_mod_self_right]
      have hmod_le : t' % 2 ^ d ≤ t' := Nat.mod_le t' _
      rw [ht]
      simp only [butterflyLowerIndex_def, hd_eq1, hd_eq2, hmod]
      have h1 : t' % 2 ^ d ≤ 2 ^ d + 2 * t' := by omega
      have h2 : t' % 2 ^ d ≤ 2 ^ d + 2 * ((w 0).val * 2 ^ m + t') := by omega
      zify [h1, h2]
      rw [pow_succ' (2 : ℤ) m]
      ring

/-- Big-endian bit-insertion characterization: inserting bit $b \in \mathrm{Fin}\, 2$ at coordinate
$k \in \mathrm{Fin}(m + 1)$ (corresponding to stage $l = k + 1$) into an $m$-bit tuple $w$ produces
the upper wire index $\theta_t^{k}$ when $b = 0$ and the lower wire index $\phi_t^{k}$ when $b = 1$,
where $t = \mathrm{polarBitsEquiv}\; m\; w$. -/
theorem polarBitsEquiv_insertNth (m : ℕ) (k : Fin (m + 1)) (b : Fin 2) (w : Fin m → Fin 2) :
    (polarBitsEquiv (m + 1) (k.insertNth b w) : ℕ) =
      if b = 0 then butterflyUpperIndex (m + 1) (k.val + 1) (polarBitsEquiv m w)
      else butterflyLowerIndex (m + 1) (k.val + 1) (polarBitsEquiv m w) := by
  cases b using Fin.cases with
  | zero =>
    rw [polarBitsEquiv_insertNth_zero]
    rfl
  | succ b' =>
    cases b' using Fin.cases with
    | zero =>
      have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
      rw [h1, polarBitsEquiv_insertNth_one]
      rfl
    | succ b'' => exact b''.elim0

private lemma nat_decomp_two_pow (x d : ℕ) :
    x = (x / 2 ^ (d + 1)) * 2 ^ (d + 1) + ((x / 2 ^ d) % 2) * 2 ^ d + x % 2 ^ d := by
  have h1 : x = (x / 2 ^ d) * 2 ^ d + x % 2 ^ d := (Nat.div_add_mod' x (2 ^ d)).symm
  have h2 : x / 2 ^ d = (x / 2 ^ (d + 1)) * 2 + (x / 2 ^ d) % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod' (x / 2 ^ d) 2).symm
  conv_lhs => rw [h1, h2]
  ring

/-- The kernel index component of the inverse stage-$l$ butterfly map lies in
$\mathrm{Fin}(2^{n-1})$. -/
theorem butterflyIndexEquiv_fst_lt {n l : ℕ} (hl : 1 ≤ l ∧ l ≤ n) (i : Fin (2 ^ n)) :
    (i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l) < 2 ^ (n - 1) := by
  have hq : i.val / 2 ^ (n - l + 1) < 2 ^ (l - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow : 2 ^ (l - 1) * 2 ^ (n - l + 1) = 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have hr : i.val % 2 ^ (n - l) < 2 ^ (n - l) := Nat.mod_lt _ (by positivity)
  have hpow2 : 2 ^ (l - 1) * 2 ^ (n - l) = 2 ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l)
      < (i.val / 2 ^ (n - l + 1) + 1) * 2 ^ (n - l) := by
        rw [add_mul, one_mul]
        omega
    _ ≤ 2 ^ (l - 1) * 2 ^ (n - l) := Nat.mul_le_mul_right _ hq
    _ = 2 ^ (n - 1) := hpow2

private lemma butterflyIndexEquiv_leftInv (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (p : Fin (2 ^ (n - 1)) × Fin 2) :
    (fun i : Fin (2 ^ n) ↦
      (⟨(i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l),
          butterflyIndexEquiv_fst_lt hl i⟩,
        ⟨(i.val / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩))
      (if p.2 = 0 then
        ⟨butterflyUpperIndex n l p.1.val, butterflyUpperIndex_lt n l p.1.val hl p.1.isLt⟩
      else
        ⟨butterflyLowerIndex n l p.1.val, butterflyLowerIndex_lt n l p.1.val hl p.1.isLt⟩) = p := by
  rcases p with ⟨⟨t, ht⟩, b⟩
  set d := n - l
  set q := t / 2 ^ d
  set r := t % 2 ^ d
  have ht_decomp : t = q * 2 ^ d + r := (Nat.div_add_mod' t (2 ^ d)).symm
  have ht_mod : t % 2 ^ (n - l) = r := rfl
  have hr : r < 2 ^ d := Nat.mod_lt t (by positivity)
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
  cases b using Fin.cases with
  | zero =>
    have hup : butterflyUpperIndex n l t = q * 2 ^ (d + 1) + r := by
      rw [butterflyUpperIndex_def, ht_mod]
      conv_lhs =>
        arg 1
        arg 2
        rw [ht_decomp]
      have hle : r ≤ 2 * (q * 2 ^ d + r) := by omega
      zify [hle]
      rw [pow_succ' (2 : ℤ) d]
      ring
    have hdiv1 : (q * 2 ^ (d + 1) + r) / 2 ^ (d + 1) = q := by
      rw [mul_comm q (2 ^ (d + 1)), Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod1 : (q * 2 ^ (d + 1) + r) % 2 ^ d = r := by
      rw [hpow, ← mul_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv2 : (q * 2 ^ (d + 1) + r) / 2 ^ d = 2 * q := by
      rw [hpow, ← mul_assoc, mul_comm (q * 2) (2 ^ d), Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hr, add_zero, mul_comm]
    change Prod.mk
      (⟨(butterflyUpperIndex n l t / 2 ^ (n - l + 1)) * 2 ^ (n - l) +
          butterflyUpperIndex n l t % 2 ^ (n - l),
        butterflyIndexEquiv_fst_lt hl
          ⟨butterflyUpperIndex n l t, butterflyUpperIndex_lt n l t hl ht⟩⟩ :
        Fin (2 ^ (n - 1)))
      (⟨(butterflyUpperIndex n l t / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
      (⟨t, ht⟩, (0 : Fin 2))
    have hd_eq : n - l = d := rfl
    ext
    · dsimp only
      rw [hd_eq]
      simp [hup, hdiv1, hmod1, ← ht_decomp]
    · dsimp only
      rw [hd_eq]
      simp [hup, hdiv2]
  | succ b' =>
    cases b' using Fin.cases with
    | zero =>
      have hlo : butterflyLowerIndex n l t = q * 2 ^ (d + 1) + 2 ^ d + r := by
        rw [butterflyLowerIndex_def, ht_mod]
        conv_lhs =>
          arg 1
          arg 2
          rw [ht_decomp]
        have hd_eq : n - l = d := rfl
        rw [hd_eq]
        have hle : r ≤ 2 ^ d + 2 * (q * 2 ^ d + r) := by omega
        zify [hle]
        rw [pow_succ' (2 : ℤ) d]
        ring
      have hdiv1 : (q * 2 ^ (d + 1) + 2 ^ d + r) / 2 ^ (d + 1) = q := by
        rw [add_assoc, mul_comm q (2 ^ (d + 1)), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hmod1 : (q * 2 ^ (d + 1) + 2 ^ d + r) % 2 ^ d = r := by
        have hrew : q * 2 ^ (d + 1) + 2 ^ d + r = (q * 2 + 1) * 2 ^ d + r := by
          rw [hpow]
          ring
        rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hdiv2 : (q * 2 ^ (d + 1) + 2 ^ d + r) / 2 ^ d = 2 * q + 1 := by
        have hrew : q * 2 ^ (d + 1) + 2 ^ d + r = 2 ^ d * (2 * q + 1) + r := by
          rw [hpow]
          ring
        rw [hrew, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero]
      change Prod.mk
        (⟨(butterflyLowerIndex n l t / 2 ^ (n - l + 1)) * 2 ^ (n - l) +
            butterflyLowerIndex n l t % 2 ^ (n - l),
          butterflyIndexEquiv_fst_lt hl
            ⟨butterflyLowerIndex n l t, butterflyLowerIndex_lt n l t hl ht⟩⟩ :
          Fin (2 ^ (n - 1)))
        (⟨(butterflyLowerIndex n l t / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        (⟨t, ht⟩, (1 : Fin 2))
      have hd_eq : n - l = d := rfl
      ext
      · dsimp only
        rw [hd_eq]
        simp [hlo, hdiv1, hmod1, ← ht_decomp]
      · dsimp only
        rw [hd_eq]
        simp [hlo, hdiv2]
    | succ b'' => exact b''.elim0

private lemma butterflyIndexEquiv_rightInv (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n) (i : Fin (2 ^ n)) :
    (if (⟨(i.val / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 then
      (⟨butterflyUpperIndex n l ((i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l)),
        butterflyUpperIndex_lt n l _ hl (butterflyIndexEquiv_fst_lt hl i)⟩ : Fin (2 ^ n))
    else
      ⟨butterflyLowerIndex n l ((i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l)),
        butterflyLowerIndex_lt n l _ hl (butterflyIndexEquiv_fst_lt hl i)⟩) = i := by
  ext
  set d := n - l
  set q := i.val / 2 ^ (d + 1)
  set r := i.val % 2 ^ d
  set t := q * 2 ^ d + r
  have hr : r < 2 ^ d := Nat.mod_lt i.val (by positivity)
  have ht_mod : t % 2 ^ d = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hdecomp := nat_decomp_two_pow i.val d
  rcases Nat.mod_two_eq_zero_or_one (i.val / 2 ^ d) with hb | hb
  · have hcond : (⟨(i.val / 2 ^ d) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
      Fin.ext hb
    split_ifs with h
    · change butterflyUpperIndex n l t = i.val
      rw [butterflyUpperIndex_def, ht_mod]
      have hle : r ≤ 2 * (q * 2 ^ d + r) := by omega
      have hi_nat : q * 2 ^ (d + 1) + r = i.val := by
        have hdec := hdecomp
        rw [hb, zero_mul, add_zero] at hdec
        exact hdec.symm
      have hiZ : (q : ℤ) * 2 ^ (d + 1) + r = i.val := by exact_mod_cast hi_nat
      dsimp only [t]
      zify [hle]
      rw [← hiZ, pow_succ' (2 : ℤ) d]
      ring
    · exact absurd hcond h
  · have hcond : ¬((⟨(i.val / 2 ^ d) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0) := by
      intro h
      have hv := congrArg Fin.val h
      simp [hb] at hv
    split_ifs with h
    · exact absurd h hcond
    · change butterflyLowerIndex n l t = i.val
      rw [butterflyLowerIndex_def, ht_mod]
      have hle : r ≤ 2 ^ d + 2 * (q * 2 ^ d + r) := by omega
      have hi_nat : q * 2 ^ (d + 1) + 2 ^ d + r = i.val := by
        have hdec := hdecomp
        rw [hb, one_mul] at hdec
        exact hdec.symm
      have hiZ : (q : ℤ) * 2 ^ (d + 1) + 2 ^ d + r = i.val := by exact_mod_cast hi_nat
      have hd_eq : n - l = d := rfl
      rw [hd_eq]
      dsimp only [t]
      zify [hle]
      rw [← hiZ, pow_succ' (2 : ℤ) d]
      ring

/-- For $1 \le l \le n$, the stage-$l$ butterfly wire bijection
`Fin (2 ^ (n - 1)) × Fin 2 ≃ Fin (2 ^ n)` sending $(t, 0) \mapsto \theta_t^{l-1}$ and
$(t, 1) \mapsto \phi_t^{l-1}$. -/
def butterflyIndexEquiv (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n) :
    Fin (2 ^ (n - 1)) × Fin 2 ≃ Fin (2 ^ n) where
  toFun p :=
    if p.2 = 0 then
      ⟨butterflyUpperIndex n l p.1.val, butterflyUpperIndex_lt n l p.1.val hl p.1.isLt⟩
    else
      ⟨butterflyLowerIndex n l p.1.val, butterflyLowerIndex_lt n l p.1.val hl p.1.isLt⟩
  invFun i :=
    (⟨(i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l),
        butterflyIndexEquiv_fst_lt hl i⟩,
      ⟨(i.val / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := butterflyIndexEquiv_leftInv n l hl p
  right_inv i := butterflyIndexEquiv_rightInv n l hl i

@[simp]
theorem butterflyIndexEquiv_apply (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (p : Fin (2 ^ (n - 1)) × Fin 2) :
    (butterflyIndexEquiv n l hl p : ℕ) =
      if p.2 = 0 then butterflyUpperIndex n l p.1.val else butterflyLowerIndex n l p.1.val := by
  change Fin.val
    (if p.2 = 0 then
      (⟨butterflyUpperIndex n l p.1.val, butterflyUpperIndex_lt n l p.1.val hl p.1.isLt⟩ :
        Fin (2 ^ n))
    else
      ⟨butterflyLowerIndex n l p.1.val, butterflyLowerIndex_lt n l p.1.val hl p.1.isLt⟩) = _
  by_cases h : p.2 = 0 <;> simp [h]

@[simp]
theorem butterflyIndexEquiv_symm_apply (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n) (i : Fin (2 ^ n)) :
    (butterflyIndexEquiv n l hl).symm i =
      (⟨(i.val / 2 ^ (n - l + 1)) * 2 ^ (n - l) + i.val % 2 ^ (n - l),
          butterflyIndexEquiv_fst_lt hl i⟩,
        ⟨(i.val / 2 ^ (n - l)) % 2, Nat.mod_lt _ (by decide)⟩) :=
  (rfl)

end ButterflySchedule

/-! ### 3. Heterogeneous Butterfly Stages and Butterfly Factorization Theorem -/

section ButterflyEncode

/-- The layer-$l$ butterfly stage operator $B_l(\gamma) : F^{\mathrm{Fin}(2^n)} \to
F^{\mathrm{Fin}(2^n)}$ ($1 \le l \le n$) mapping $u$ to $w$ with
$w(\theta_t^{l-1}) = u(\theta_t^{l-1}) + u(\phi_t^{l-1})$ and
$w(\phi_t^{l-1}) = \gamma_t \, u(\phi_t^{l-1})$ for all $t \in \mathrm{Fin}(2^{n-1})$. -/
def butterflyStageVec {F : Type*} [Field F] (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (γ : Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) : Fin (2 ^ n) → F :=
  fun i ↦
    let p := (butterflyIndexEquiv n l hl).symm i
    let upper := butterflyIndexEquiv n l hl (p.1, 0)
    let lower := butterflyIndexEquiv n l hl (p.1, 1)
    if p.2 = 0 then u upper + u lower else γ p.1 * u lower

/-- Explicit definition of `PaperLib.InformationTheory.butterflyStageVec`. -/
theorem butterflyStageVec_def {F : Type*} [Field F] (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (γ : Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) (i : Fin (2 ^ n)) :
    butterflyStageVec n l hl γ u i =
      let p := (butterflyIndexEquiv n l hl).symm i
      let upper := butterflyIndexEquiv n l hl (p.1, 0)
      let lower := butterflyIndexEquiv n l hl (p.1, 1)
      if p.2 = 0 then u upper + u lower else γ p.1 * u lower :=
  (rfl)

/-- Action of `butterflyStageVec` on the upper wire $\theta_t^{l-1}$ of kernel $t$. -/
@[simp]
theorem butterflyStageVec_theta {F : Type*} [Field F] (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (γ : Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) (t : Fin (2 ^ (n - 1))) :
    butterflyStageVec n l hl γ u
        ⟨butterflyUpperIndex n l t.val, butterflyUpperIndex_lt n l t.val hl t.isLt⟩ =
      u ⟨butterflyUpperIndex n l t.val, butterflyUpperIndex_lt n l t.val hl t.isLt⟩ +
        u ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ := by
  have h : (butterflyIndexEquiv n l hl).symm
      ⟨butterflyUpperIndex n l t.val, butterflyUpperIndex_lt n l t.val hl t.isLt⟩ = (t, 0) :=
    (butterflyIndexEquiv n l hl).symm_apply_apply (t, 0)
  rw [butterflyStageVec_def]
  dsimp only
  rw [h]
  rfl

/-- Action of `butterflyStageVec` on the lower wire $\phi_t^{l-1}$ of kernel $t$. -/
@[simp]
theorem butterflyStageVec_phi {F : Type*} [Field F] (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    (γ : Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) (t : Fin (2 ^ (n - 1))) :
    butterflyStageVec n l hl γ u
        ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ =
      γ t * u ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ := by
  have h : (butterflyIndexEquiv n l hl).symm
      ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ = (t, 1) :=
    (butterflyIndexEquiv n l hl).symm_apply_apply (t, 1)
  rw [butterflyStageVec_def]
  dsimp only
  rw [h]
  rfl

/-- When all stage kernel coefficients $\gamma_t$ are nonzero, `butterflyStageVec` is injective. -/
theorem butterflyStageVec_injective {F : Type*} [Field F] (n l : ℕ) (hl : 1 ≤ l ∧ l ≤ n)
    {γ : Fin (2 ^ (n - 1)) → F} (hγ : ∀ t, γ t ≠ 0) :
    Function.Injective (butterflyStageVec n l hl γ) := by
  intro u₁ u₂ hu
  ext i
  rw [← (butterflyIndexEquiv n l hl).apply_symm_apply i]
  rcases (butterflyIndexEquiv n l hl).symm i with ⟨t, b⟩
  have hlower :
      u₁ ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ =
        u₂ ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩ := by
    have hphi := congrFun hu
      ⟨butterflyLowerIndex n l t.val, butterflyLowerIndex_lt n l t.val hl t.isLt⟩
    rw [butterflyStageVec_phi, butterflyStageVec_phi] at hphi
    exact mul_left_cancel₀ (hγ t) hphi
  fin_cases b
  · have htheta := congrFun hu
      ⟨butterflyUpperIndex n l t.val, butterflyUpperIndex_lt n l t.val hl t.isLt⟩
    rw [butterflyStageVec_theta, butterflyStageVec_theta, hlower] at htheta
    exact add_right_cancel htheta
  · exact hlower

/-- Sequential butterfly encoder composing `butterflyStageVec` from stage $l = n$ down to
stage $l = 1$ with stage-dependent kernel coefficients $\gamma^{(l)}$. -/
def polarButterflyEncode {F : Type*} [Field F] (n : ℕ)
    (γ : (l : Fin n) → Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) : Fin (2 ^ n) → F :=
  Fin.foldr n
    (fun k w ↦ butterflyStageVec n (k.val + 1) ⟨Nat.succ_pos k.val, k.isLt⟩ (γ k) w) u

/-- Explicit `Fin.foldr` formula for `PaperLib.InformationTheory.polarButterflyEncode`. -/
theorem polarButterflyEncode_def {F : Type*} [Field F] (n : ℕ)
    (γ : (l : Fin n) → Fin (2 ^ (n - 1)) → F) (u : Fin (2 ^ n) → F) :
    polarButterflyEncode n γ u =
      Fin.foldr n
        (fun k w ↦ butterflyStageVec n (k.val + 1) ⟨Nat.succ_pos k.val, k.isLt⟩ (γ k) w) u :=
  (rfl)

/-- When every stage and kernel coefficient $\gamma^{(l)}_t$ is nonzero,
`polarButterflyEncode` is injective. -/
theorem polarButterflyEncode_injective {F : Type*} [Field F] (n : ℕ)
    {γ : (l : Fin n) → Fin (2 ^ (n - 1)) → F} (hγ : ∀ l t, γ l t ≠ 0) :
    Function.Injective (polarButterflyEncode n γ) := by
  have hfold : ∀ (m : ℕ) (hm : m ≤ n), Function.Injective
      (Fin.foldr m fun (k : Fin m) w ↦
        butterflyStageVec n (k.val + 1) ⟨Nat.succ_pos k.val, by omega⟩
          (γ ⟨k.val, by omega⟩) w) := by
    intro m hm
    induction m with
    | zero =>
      intro u₁ u₂ hu
      simpa using hu
    | succ m ih =>
      intro u₁ u₂ hu
      rw [Fin.foldr_succ_last, Fin.foldr_succ_last] at hu
      have hinj1 := ih (Nat.le_of_succ_le hm) hu
      exact butterflyStageVec_injective n (m + 1) ⟨Nat.succ_pos m, hm⟩ (hγ ⟨m, hm⟩) hinj1
  exact hfold n le_rfl

private lemma butterflyStageVec_const_polarBitsEquiv {F : Type*} [Field F] (m : ℕ)
    (k : Fin (m + 1)) (γ : F) (w : Fin (2 ^ (m + 1)) → F) (v : Fin (m + 1) → Fin 2) :
    butterflyStageVec (m + 1) (k.val + 1) ⟨Nat.succ_pos k.val, k.isLt⟩ (fun _ ↦ γ) w
        (polarBitsEquiv (m + 1) v) =
      ∑ a : Fin 2,
        w (polarBitsEquiv (m + 1) (Function.update v k a)) * polarKernelMatrix γ a (v k) := by
  set hl : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ m + 1 := ⟨Nat.succ_pos k.val, k.isLt⟩
  set t : Fin (2 ^ m) := polarBitsEquiv m (k.removeNth v)
  have hup :
      (⟨butterflyUpperIndex (m + 1) (k.val + 1) t.val,
          butterflyUpperIndex_lt (m + 1) (k.val + 1) t.val hl t.isLt⟩ :
        Fin (2 ^ (m + 1))) =
        polarBitsEquiv (m + 1) (Function.update v k 0) := by
    ext
    have hins := polarBitsEquiv_insertNth m k 0 (k.removeNth v)
    have hupd : k.insertNth 0 (k.removeNth v) = Function.update v k 0 :=
      Fin.insertNth_eq_iff.mpr ⟨by simp, by simp⟩
    simpa [t, hupd] using hins.symm
  have hlo :
      (⟨butterflyLowerIndex (m + 1) (k.val + 1) t.val,
          butterflyLowerIndex_lt (m + 1) (k.val + 1) t.val hl t.isLt⟩ :
        Fin (2 ^ (m + 1))) =
        polarBitsEquiv (m + 1) (Function.update v k 1) := by
    ext
    have hins := polarBitsEquiv_insertNth m k 1 (k.removeNth v)
    have hupd : k.insertNth 1 (k.removeNth v) = Function.update v k 1 :=
      Fin.insertNth_eq_iff.mpr ⟨by simp, by simp⟩
    simpa [t, hupd] using hins.symm
  rcases hvk : v k with ⟨b, hb⟩
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · have hvk0 : (⟨0, hb⟩ : Fin 2) = 0 := rfl
    have hv : polarBitsEquiv (m + 1) v =
        ⟨butterflyUpperIndex (m + 1) (k.val + 1) t.val,
          butterflyUpperIndex_lt (m + 1) (k.val + 1) t.val hl t.isLt⟩ := by
      rw [hup, Function.update_eq_self_iff.mpr (hvk.trans hvk0).symm]
    rw [hv, butterflyStageVec_theta, hup, hlo, Fin.sum_univ_two, hvk0]
    simp
  · have hvk1 : (⟨1, hb⟩ : Fin 2) = 1 := rfl
    have hv : polarBitsEquiv (m + 1) v =
        ⟨butterflyLowerIndex (m + 1) (k.val + 1) t.val,
          butterflyLowerIndex_lt (m + 1) (k.val + 1) t.val hl t.isLt⟩ := by
      rw [hlo, Function.update_eq_self_iff.mpr (hvk.trans hvk1).symm]
    rw [hv, butterflyStageVec_phi, hlo, Fin.sum_univ_two, hvk1]
    simp [mul_comm]

private def updateCoordSwapEquiv {m : ℕ} (k₀ : Fin (m + 1)) :
    (Fin (m + 1) → Fin 2) × Fin 2 ≃ (Fin (m + 1) → Fin 2) × Fin 2 where
  toFun p := (Function.update p.1 k₀ p.2, p.1 k₀)
  invFun p := (Function.update p.1 k₀ p.2, p.1 k₀)
  left_inv p := by
    ext j
    · by_cases hj : j = k₀ <;> simp [hj]
    · simp
  right_inv p := by
    ext j
    · by_cases hj : j = k₀ <;> simp [hj]
    · simp

private lemma foldr_butterflyStageVec_const_succ {F : Type*} [Field F] (m : ℕ) (γ : F) :
    ∀ (s : ℕ) (hs : s ≤ m + 1) (w : Fin (2 ^ (m + 1)) → F) (v : Fin (m + 1) → Fin 2),
      (Fin.foldr s (fun (k : Fin s) x ↦
          butterflyStageVec (m + 1) (k.val + 1) ⟨Nat.succ_pos k.val, by omega⟩ (fun _ ↦ γ) x) w)
          (polarBitsEquiv (m + 1) v) =
        ∑ u' : Fin (m + 1) → Fin 2, w (polarBitsEquiv (m + 1) u') *
          ∏ k : Fin (m + 1),
            if k.val < s then polarKernelMatrix γ (u' k) (v k)
            else if u' k = v k then 1 else 0 := by
  intro s
  induction s with
  | zero =>
    intro _ w v
    simp only [Fin.foldr_zero, Nat.not_lt_zero, ↓reduceIte, Fintype.prod_boole, ← funext_iff,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  | succ s ih =>
    intro hs w v
    rw [Fin.foldr_succ_last]
    set k₀ : Fin (m + 1) := ⟨s, hs⟩
    set w' := butterflyStageVec (m + 1) (s + 1) ⟨Nat.succ_pos s, hs⟩ (fun _ ↦ γ) w
    have hih := ih (Nat.le_of_succ_le hs) w' v
    simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
    rw [hih]
    have hstage : ∀ u' : Fin (m + 1) → Fin 2,
        w' (polarBitsEquiv (m + 1) u') =
          ∑ a : Fin 2,
            w (polarBitsEquiv (m + 1) (Function.update u' k₀ a)) *
              polarKernelMatrix γ a (u' k₀) :=
      fun u' ↦ butterflyStageVec_const_polarBitsEquiv m k₀ γ w u'
    simp_rw [hstage, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hpair :
        (∑ a : Fin 2, ∑ u' : Fin (m + 1) → Fin 2,
          w (polarBitsEquiv (m + 1) (Function.update u' k₀ a)) * polarKernelMatrix γ a (u' k₀) *
            ∏ k : Fin (m + 1), if k.val < s then polarKernelMatrix γ (u' k) (v k)
              else if u' k = v k then 1 else 0) =
        ∑ p : (Fin (m + 1) → Fin 2) × Fin 2,
          w (polarBitsEquiv (m + 1) (Function.update p.1 k₀ p.2)) *
            polarKernelMatrix γ p.2 (p.1 k₀) *
            ∏ k : Fin (m + 1), if k.val < s then polarKernelMatrix γ (p.1 k) (v k)
              else if p.1 k = v k then 1 else 0 :=
      (Fintype.sum_prod_type_right (fun p : (Fin (m + 1) → Fin 2) × Fin 2 ↦
        w (polarBitsEquiv (m + 1) (Function.update p.1 k₀ p.2)) *
          polarKernelMatrix γ p.2 (p.1 k₀) *
          ∏ k : Fin (m + 1), if k.val < s then polarKernelMatrix γ (p.1 k) (v k)
            else if p.1 k = v k then 1 else 0)).symm
    rw [hpair, Fintype.sum_equiv (updateCoordSwapEquiv k₀) _
      (fun p ↦ w (polarBitsEquiv (m + 1) p.1) * polarKernelMatrix γ (p.1 k₀) p.2 *
        ∏ k : Fin (m + 1),
          if k.val < s then polarKernelMatrix γ (Function.update p.1 k₀ p.2 k) (v k)
          else if Function.update p.1 k₀ p.2 k = v k then 1 else 0)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u'' _ ↦ ?_
      have hsplit : ∀ b : Fin 2,
          (∏ k : Fin (m + 1),
            if k.val < s then polarKernelMatrix γ (Function.update u'' k₀ b k) (v k)
            else if Function.update u'' k₀ b k = v k then 1 else 0) =
          (if b = v k₀ then (1 : F) else 0) *
            ∏ k ∈ Finset.univ.erase k₀,
              if k.val < s + 1 then polarKernelMatrix γ (u'' k) (v k)
              else if u'' k = v k then 1 else 0 := by
        intro b
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        congr 1
        · simp [k₀]
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          have hval_ne : k.val ≠ s := fun h ↦ hne (Fin.ext h)
          rw [Function.update_of_ne hne]
          simp only [show (k.val < s) ↔ (k.val < s + 1) by omega]
      simp_rw [hsplit, mul_assoc, ← Finset.mul_sum]
      have hb_sum :
          (∑ b : Fin 2, polarKernelMatrix γ (u'' k₀) b * if b = v k₀ then (1 : F) else 0) =
            polarKernelMatrix γ (u'' k₀) (v k₀) := by
        simp
      congr 1
      have hpull :
          (∑ b : Fin 2, polarKernelMatrix γ (u'' k₀) b * ((if b = v k₀ then (1 : F) else 0) *
            ∏ k ∈ Finset.univ.erase k₀,
              if k.val < s + 1 then polarKernelMatrix γ (u'' k) (v k)
              else if u'' k = v k then 1 else 0)) =
          (∑ b : Fin 2, polarKernelMatrix γ (u'' k₀) b * if b = v k₀ then (1 : F) else 0) *
            ∏ k ∈ Finset.univ.erase k₀,
              if k.val < s + 1 then polarKernelMatrix γ (u'' k) (v k)
              else if u'' k = v k then 1 else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hpull, hb_sum, ← Finset.mul_prod_erase Finset.univ
        (fun k : Fin (m + 1) ↦
          if k.val < s + 1 then polarKernelMatrix γ (u'' k) (v k)
          else if u'' k = v k then 1 else 0)
        (Finset.mem_univ k₀)]
      simp [k₀]
    · intro p
      simp [updateCoordSwapEquiv]

/-- **Butterfly Factorization Theorem**: composing the $n$ uniform butterfly stages with constant
kernel coefficient $\gamma$ from $l = n$ down to $l = 1$ computes right vector-matrix
multiplication $u \mapsto u \, G_N(\gamma)$ by the $n$-fold Kronecker polar transform matrix. -/
theorem polarButterflyEncode_const_eq_vecMul {F : Type*} [Field F] (n : ℕ) (γ : F)
    (u : Fin (2 ^ n) → F) :
    polarButterflyEncode n (fun _ _ ↦ γ) u =
      Matrix.vecMul u (nonbinaryPolarTransformMatrix n γ) := by
  cases n with
  | zero =>
    ext j
    fin_cases j
    simp [polarButterflyEncode, Matrix.vecMul, dotProduct, nonbinaryPolarTransformMatrix_apply]
  | succ m =>
    ext j
    rw [← (polarBitsEquiv (m + 1)).apply_symm_apply j]
    set v := (polarBitsEquiv (m + 1)).symm j
    have hmain := foldr_butterflyStageVec_const_succ m γ (m + 1) le_rfl u v
    have hfold_eq :
        polarButterflyEncode (m + 1) (fun _ _ ↦ γ) u =
          Fin.foldr (m + 1) (fun (k : Fin (m + 1)) x ↦
            butterflyStageVec (m + 1) (k.val + 1) ⟨Nat.succ_pos k.val, by omega⟩
              (fun _ ↦ γ) x) u :=
      rfl
    rw [hfold_eq, hmain]
    have hprod : ∀ u' : Fin (m + 1) → Fin 2,
        (∏ k : Fin (m + 1),
          if k.val < m + 1 then polarKernelMatrix γ (u' k) (v k)
          else if u' k = v k then 1 else 0) =
        ∏ k : Fin (m + 1), polarKernelMatrix γ (u' k) (v k) := by
      intro u'
      refine Finset.prod_congr rfl fun k _ ↦ by simp [k.isLt]
    simp_rw [hprod]
    have hsum :
        (∑ x : Fin (m + 1) → Fin 2,
          u (polarBitsEquiv (m + 1) x) * ∏ k : Fin (m + 1), polarKernelMatrix γ (x k) (v k)) =
        ∑ x : Fin (m + 1) → Fin 2,
          u (polarBitsEquiv (m + 1) x) *
            nonbinaryPolarTransformMatrix (m + 1) γ (polarBitsEquiv (m + 1) x)
              (polarBitsEquiv (m + 1) v) := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      simp only [nonbinaryPolarTransformMatrix_apply, Equiv.symm_apply_apply]
    rw [hsum, Equiv.sum_comp (polarBitsEquiv (m + 1))
      (fun i : Fin (2 ^ (m + 1)) ↦
        u i * nonbinaryPolarTransformMatrix (m + 1) γ i (polarBitsEquiv (m + 1) v))]
    rfl

end ButterflyEncode

/-! ### 4. Non-Binary Polar Linear Codes and Constituent Subcodes -/

section PolarLinearCode

/-- The non-binary polar linear code $\mathcal{C}(F, n, \gamma, \mathcal{A}_D) \le
F^{\mathrm{Fin}(2^n)}$ of block length $N = 2^n$ with information set
$\mathcal{A}_D \subseteq \mathrm{Fin}(2^n)$, defined as the image of message vectors supported on
$\mathcal{A}_D$ under right multiplication by `nonbinaryPolarTransformMatrix n γ`. -/
def nonbinaryPolarCode (F : Type*) [Field F] (n : ℕ) (γ : F)
    (infoSet : Finset (Fin (2 ^ n))) : TauCeti.LinearCode F (Fin (2 ^ n)) :=
  Submodule.map (nonbinaryPolarTransformMatrix n γ).vecMulLinear
    { carrier := { u : Fin (2 ^ n) → F | ∀ i ∉ infoSet, u i = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
      smul_mem' := fun c u hu i hi ↦ by simp [hu i hi] }

/-- Explicit `Submodule.map` definition of `PaperLib.InformationTheory.nonbinaryPolarCode`. -/
theorem nonbinaryPolarCode_def (F : Type*) [Field F] (n : ℕ) (γ : F)
    (infoSet : Finset (Fin (2 ^ n))) :
    nonbinaryPolarCode F n γ infoSet =
      Submodule.map (nonbinaryPolarTransformMatrix n γ).vecMulLinear
        { carrier := { u : Fin (2 ^ n) → F | ∀ i ∉ infoSet, u i = 0 }
          zero_mem' := fun _ _ ↦ rfl
          add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
          smul_mem' := fun c u hu i hi ↦ by simp [hu i hi] } :=
  (rfl)

/-- A word $x \in F^{\mathrm{Fin}(2^n)}$ belongs to `nonbinaryPolarCode F n γ infoSet` if and
only if $x = u \, G_N(\gamma)$ for some $u$ vanishing outside `infoSet`. -/
theorem mem_nonbinaryPolarCode_iff {F : Type*} [Field F] {n : ℕ} {γ : F}
    {infoSet : Finset (Fin (2 ^ n))} {x : Fin (2 ^ n) → F} :
    x ∈ nonbinaryPolarCode F n γ infoSet ↔
      ∃ u : Fin (2 ^ n) → F, (∀ i ∉ infoSet, u i = 0) ∧
        Matrix.vecMul u (nonbinaryPolarTransformMatrix n γ) = x := by
  simp [nonbinaryPolarCode]

/-- The row-submatrix of `nonbinaryPolarTransformMatrix n γ` indexed by `infoSet` is a generator
matrix for `nonbinaryPolarCode F n γ infoSet`. -/
theorem isGeneratorMatrix_nonbinaryPolarCode (F : Type*) [Field F] (n : ℕ) (γ : F)
    (infoSet : Finset (Fin (2 ^ n))) :
    (nonbinaryPolarCode F n γ infoSet).IsGeneratorMatrix
      ((nonbinaryPolarTransformMatrix n γ).submatrix
        (Subtype.val : infoSet → Fin (2 ^ n)) id) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  ext x
  simp only [Matrix.mem_generatedBy_iff, mem_nonbinaryPolarCode_iff]
  constructor
  · rintro ⟨a, rfl⟩
    let u : Fin (2 ^ n) → F := fun i ↦ if hi : i ∈ infoSet then a ⟨i, hi⟩ else 0
    refine ⟨u, fun i hi ↦ by simp [u, hi], ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    have hattach :
        (∑ i : infoSet, a i * nonbinaryPolarTransformMatrix n γ i.1 j) =
          ∑ i ∈ infoSet.attach, u i.1 * nonbinaryPolarTransformMatrix n γ i.1 j := by
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, i.2]
    rw [hattach,
      Finset.sum_attach infoSet (fun i ↦ u i * nonbinaryPolarTransformMatrix n γ i j)]
    refine (Finset.sum_subset (Finset.subset_univ infoSet) fun i _ hi ↦ ?_).symm
    dsimp only [u]
    split_ifs
    exact zero_mul _
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ u i.1, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    change (∑ i ∈ infoSet.attach, u i.1 * nonbinaryPolarTransformMatrix n γ i.1 j) = _
    rw [Finset.sum_attach infoSet (fun i ↦ u i * nonbinaryPolarTransformMatrix n γ i j)]
    refine Finset.sum_subset (Finset.subset_univ infoSet) fun i _ hi ↦ ?_
    rw [hu i hi, zero_mul]

/-- When $\gamma \neq 0$, restricting polar encoding $u \mapsto u \, G_N(\gamma)$ to messages
supported on `infoSet` yields an $F$-linear isomorphism
`(infoSet → F) ≃ₗ[F] nonbinaryPolarCode F n γ infoSet`. -/
noncomputable def nonbinaryPolarCodeEncodingEquiv (F : Type*) [Field F] (n : ℕ) {γ : F}
    (hγ : γ ≠ 0) (infoSet : Finset (Fin (2 ^ n))) :
    (infoSet → F) ≃ₗ[F] nonbinaryPolarCode F n γ infoSet where
  toFun m :=
    ⟨Matrix.vecMul (fun i ↦ if hi : i ∈ infoSet then m ⟨i, hi⟩ else 0)
        (nonbinaryPolarTransformMatrix n γ),
      mem_nonbinaryPolarCode_iff.mpr ⟨_, fun i hi ↦ by simp [hi], rfl⟩⟩
  map_add' m₁ m₂ := by
    ext j
    have hfun :
        (fun i ↦ if hi : i ∈ infoSet then (m₁ + m₂) ⟨i, hi⟩ else 0) =
          (fun i ↦ if hi : i ∈ infoSet then m₁ ⟨i, hi⟩ else 0) +
            (fun i ↦ if hi : i ∈ infoSet then m₂ ⟨i, hi⟩ else 0) := by
      ext i
      by_cases hi : i ∈ infoSet <;> simp [hi]
    change Matrix.vecMul (fun i ↦ if hi : i ∈ infoSet then (m₁ + m₂) ⟨i, hi⟩ else 0)
        (nonbinaryPolarTransformMatrix n γ) j = _
    rw [hfun, Matrix.add_vecMul]
    rfl
  map_smul' c m := by
    ext j
    have hfun :
        (fun i ↦ if hi : i ∈ infoSet then (c • m) ⟨i, hi⟩ else 0) =
          c • (fun i ↦ if hi : i ∈ infoSet then m ⟨i, hi⟩ else 0) := by
      ext i
      by_cases hi : i ∈ infoSet <;> simp [hi]
    change Matrix.vecMul (fun i ↦ if hi : i ∈ infoSet then (c • m) ⟨i, hi⟩ else 0)
        (nonbinaryPolarTransformMatrix n γ) j = _
    rw [hfun, Matrix.smul_vecMul]
    rfl
  invFun x i := Matrix.vecMul x.1 (nonbinaryPolarTransformMatrix n γ)⁻¹ i.1
  left_inv m := by
    ext ⟨i, hi⟩
    dsimp only
    rw [Matrix.vecMul_vecMul, nonbinaryPolarTransformMatrix_mul_inv n hγ, Matrix.vecMul_one]
    simp [hi]
  right_inv x := by
    ext j
    obtain ⟨u, hu, hx⟩ := mem_nonbinaryPolarCode_iff.mp x.2
    have hvec : Matrix.vecMul x.1 (nonbinaryPolarTransformMatrix n γ)⁻¹ = u := by
      rw [← hx, Matrix.vecMul_vecMul, nonbinaryPolarTransformMatrix_mul_inv n hγ,
        Matrix.vecMul_one]
    have hfun : (fun i ↦ if hi : i ∈ infoSet then Matrix.vecMul x.1
        (nonbinaryPolarTransformMatrix n γ)⁻¹ i else 0) = u := by
      ext i
      rw [hvec]
      split_ifs with hi
      · rfl
      · exact (hu i hi).symm
    dsimp only
    rw [hfun, hx]

@[simp]
theorem coe_nonbinaryPolarCodeEncodingEquiv_apply (F : Type*) [Field F] (n : ℕ) {γ : F}
    (hγ : γ ≠ 0) (infoSet : Finset (Fin (2 ^ n))) (m : infoSet → F) :
    (nonbinaryPolarCodeEncodingEquiv F n hγ infoSet m : Fin (2 ^ n) → F) =
      Matrix.vecMul (fun i ↦ if hi : i ∈ infoSet then m ⟨i, hi⟩ else 0)
        (nonbinaryPolarTransformMatrix n γ) :=
  (rfl)

@[simp]
theorem nonbinaryPolarCodeEncodingEquiv_symm_apply (F : Type*) [Field F] (n : ℕ) {γ : F}
    (hγ : γ ≠ 0) (infoSet : Finset (Fin (2 ^ n)))
    (x : nonbinaryPolarCode F n γ infoSet) (i : infoSet) :
    (nonbinaryPolarCodeEncodingEquiv F n hγ infoSet).symm x i =
      Matrix.vecMul x.1 (nonbinaryPolarTransformMatrix n γ)⁻¹ i.1 :=
  (rfl)

/-- When $\gamma \neq 0$, the dimension of `nonbinaryPolarCode F n γ infoSet` equals
`infoSet.card`. -/
@[simp]
theorem finrank_nonbinaryPolarCode (F : Type*) [Field F] (n : ℕ) {γ : F} (hγ : γ ≠ 0)
    (infoSet : Finset (Fin (2 ^ n))) :
    Module.finrank F (nonbinaryPolarCode F n γ infoSet) = infoSet.card := by
  rw [← (nonbinaryPolarCodeEncodingEquiv F n hγ infoSet).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- When $F$ is finite and $\gamma \neq 0$, `nonbinaryPolarCode F n γ infoSet` has cardinality
`(Fintype.card F) ^ infoSet.card`. -/
theorem card_nonbinaryPolarCode (F : Type*) [Field F] [Fintype F] (n : ℕ) {γ : F} (hγ : γ ≠ 0)
    (infoSet : Finset (Fin (2 ^ n))) [Fintype (nonbinaryPolarCode F n γ infoSet)] :
    Fintype.card (nonbinaryPolarCode F n γ infoSet) = (Fintype.card F) ^ infoSet.card := by
  rw [Fintype.card_congr (nonbinaryPolarCodeEncodingEquiv F n hγ infoSet).symm.toEquiv,
    Fintype.card_fun, Fintype.card_coe]

/-- When $F$ is finite and $\gamma \neq 0$, `Nat.card (nonbinaryPolarCode F n γ infoSet)` equals
`(Fintype.card F) ^ infoSet.card`. -/
theorem natCard_nonbinaryPolarCode (F : Type*) [Field F] [Fintype F] (n : ℕ) {γ : F} (hγ : γ ≠ 0)
    (infoSet : Finset (Fin (2 ^ n))) :
    Nat.card (nonbinaryPolarCode F n γ infoSet) = (Fintype.card F) ^ infoSet.card := by
  rw [Nat.card_congr (nonbinaryPolarCodeEncodingEquiv F n hγ infoSet).symm.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Rate-$0$ constituent: when `infoSet = ∅`, `nonbinaryPolarCode F n γ ∅ = ⊥`. -/
@[simp]
theorem nonbinaryPolarCode_empty (F : Type*) [Field F] (n : ℕ) (γ : F) :
    nonbinaryPolarCode F n γ ∅ = ⊥ := by
  ext x
  simp only [mem_nonbinaryPolarCode_iff, Finset.notMem_empty, not_false_eq_true,
    forall_true_left, Submodule.mem_bot]
  constructor
  · rintro ⟨u, hu, rfl⟩
    ext j
    simp [Matrix.vecMul, dotProduct, hu]
  · rintro rfl
    exact ⟨0, fun _ ↦ rfl, Matrix.zero_vecMul _⟩

/-- Rate-$1$ constituent: when $\gamma \neq 0$ and `infoSet = Finset.univ`,
`nonbinaryPolarCode F n γ Finset.univ = ⊤`. -/
@[simp]
theorem nonbinaryPolarCode_univ (F : Type*) [Field F] (n : ℕ) {γ : F} (hγ : γ ≠ 0) :
    nonbinaryPolarCode F n γ Finset.univ = ⊤ := by
  ext x
  simp only [mem_nonbinaryPolarCode_iff, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, true_and, Submodule.mem_top, iff_true]
  refine ⟨Matrix.vecMul x (nonbinaryPolarTransformMatrix n γ)⁻¹, ?_⟩
  rw [Matrix.vecMul_vecMul, inv_mul_nonbinaryPolarTransformMatrix n hγ, Matrix.vecMul_one]

private lemma polarBitsEquiv_all_ones (n : ℕ) :
    (polarBitsEquiv n (fun _ : Fin n ↦ 1) : ℕ) = 2 ^ n - 1 := by
  rw [polarBitsEquiv_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_one, one_mul, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    simp only [Fin.val_one, one_mul] at ih
    have htail : ∑ x : Fin n, 2 ^ (n - (x.val + 1)) = 2 ^ n - 1 := by
      have hcongr :
          ∑ x : Fin n, 2 ^ (n - (x.val + 1)) = ∑ x : Fin n, 2 ^ (n - 1 - x.val) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show n - (x.val + 1) = n - 1 - x.val by omega]
      exact hcongr.trans ih
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega

/-- Repetition constituent: with $\gamma = 1$ and $n \ge 1$, the polar code with singleton
information set `{⟨2 ^ n - 1, _⟩}` consists precisely of constant words `fun _ ↦ c`. -/
theorem nonbinaryPolarCode_singleton_last (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (2 ^ n) → F} :
    x ∈ nonbinaryPolarCode F n 1
        {⟨2 ^ n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide)
          (Nat.le_self_pow (by omega) 2)) Nat.one_pos⟩} ↔
      ∃ c : F, x = fun _ ↦ c := by
  let lastIdx : Fin (2 ^ n) :=
    ⟨2 ^ n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide)
      (Nat.le_self_pow (by omega) 2)) Nat.one_pos⟩
  have hrow : ∀ j : Fin (2 ^ n), nonbinaryPolarTransformMatrix n (1 : F) lastIdx j = 1 := by
    intro j
    have hsymm : (polarBitsEquiv n).symm lastIdx = fun _ : Fin n ↦ 1 := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (polarBitsEquiv_all_ones n).symm
    simp only [nonbinaryPolarTransformMatrix_apply, hsymm]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rcases (polarBitsEquiv n).symm j k with ⟨b, hb⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp
    · simp
  rw [mem_nonbinaryPolarCode_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u lastIdx, funext fun j ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single lastIdx
      (fun i _ hi ↦ by
        have hi' : i ∉ ({lastIdx} : Finset (Fin (2 ^ n))) := by simp [hi]
        rw [hu i hi', zero_mul])
      (fun h ↦ absurd (Finset.mem_univ lastIdx) h), hrow, mul_one]
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ if i = lastIdx then c else 0, fun i hi ↦ ?_, funext fun j ↦ ?_⟩
    · have hne : i ≠ lastIdx := by
        intro h
        apply hi
        simp [lastIdx, h]
      dsimp only
      split_ifs with h
      · exact absurd h hne
      · rfl
    · simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single lastIdx
        (fun i _ hi ↦ by
          have hite : (if i = lastIdx then c else (0 : F)) = 0 := by
            split_ifs with h
            · exact absurd h hi
            · rfl
          rw [hite, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ lastIdx) h)]
      have hite0 : (if lastIdx = lastIdx then c else (0 : F)) = c := by
        split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [hite0, hrow, mul_one]

/-- With $\gamma = 1$ and $n \ge 1$, the polar code with singleton information set
`{⟨2 ^ n - 1, _⟩}` equals the $1$-dimensional span of the all-ones word. -/
theorem nonbinaryPolarCode_singleton_last_eq_span (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    nonbinaryPolarCode F n 1
        {⟨2 ^ n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide)
          (Nat.le_self_pow (by omega) 2)) Nat.one_pos⟩} =
      Submodule.span F {fun _ : Fin (2 ^ n) ↦ 1} := by
  ext x
  rw [nonbinaryPolarCode_singleton_last F hn, Submodule.mem_span_singleton]
  refine exists_congr fun c ↦ ?_
  have hconst : (c • fun _ : Fin (2 ^ n) ↦ (1 : F)) = fun _ ↦ c := by
    ext i
    simp
  rw [hconst, eq_comm]

end PolarLinearCode

end PaperLib.InformationTheory
