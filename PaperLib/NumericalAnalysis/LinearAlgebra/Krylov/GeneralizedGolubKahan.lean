module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Generalized Golub–Kahan Bidiagonalization, Hybrid Regularization, and Woodbury Updates

Algebraic, variational, and covariance-update theory for Generalized Golub–Kahan (`GenGK`) lower
bidiagonalization, Generalized Hybrid Regularization (`GenHyBR`), and low-rank Woodbury posterior
covariance approximation over `ℝ`: rectangular `(k + 1) × k` lower bidiagonal matrices
(`Matrix.rectLowerBidiag`), `k`-step `R`- and `Q`-weighted decompositions (`Matrix.IsGenGolubKahan`)
with prefix restriction, three-term recurrences, normal-operator Lanczos tridiagonalization, and
`Module.End.krylovSubspace` containment, exact `GenHyBR` Tikhonov objective reduction and strict
unique minimization (`Matrix.genHybrCoeff`, `Matrix.genHybrApprox`), and low-rank `GenGK`–Woodbury
posterior covariance identity and diagonal variance reduction (`Matrix.woodburyFilterDiag`).

## Main declarations

* `Matrix.rectLowerBidiag`, `Matrix.isLowerBidiagonal_rectLowerBidiag`,
  `Matrix.rectLowerBidiag_transpose`, `Matrix.rectLowerBidiag_last_row`,
  `Matrix.rectLowerBidiag_submatrix_prefix`.
* `Matrix.IsGenGolubKahan`, `Matrix.IsGenGolubKahan.prefix`,
  `Matrix.IsGenGolubKahan.compression_eq`, `Matrix.IsGenGolubKahan.lanczos_tridiag`,
  `Matrix.IsGenGolubKahan.col_V_mem_krylovSubspace`.
* `Matrix.genHybrCoeff`, `Matrix.genHybrApprox`, `Matrix.IsGenGolubKahan.tikhonov_objective_eq`,
  `Matrix.projected_tikhonov_genHybrCoeff_lt_of_ne`, `Matrix.IsGenGolubKahan.isLeast_genHybrApprox`,
  `Matrix.IsGenGolubKahan.genHybrApprox_objective_lt_of_ne`.
* `Matrix.woodburyFilterDiag`, `Matrix.woodbury_posterior_cov_eq`,
  `Matrix.posDef_woodbury_posterior_cov`, `Matrix.woodbury_posterior_cov_diag_pos`,
  `Matrix.woodbury_posterior_cov_diag_le`, `Matrix.exists_isGenGolubKahan_and_not_fin_two`.
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Rectangular `(k + 1) × k` lower bidiagonal matrices -/

section RectLowerBidiagZero
variable {R : Type*} [Zero R] {k : ℕ} (γ δ : Fin k → R)

/-- Explicit rectangular `(k + 1) × k` lower bidiagonal matrix with main diagonal `γ` at
`(j.castSucc, j)` and first subdiagonal `δ` at `(j.succ, j)`. -/
def rectLowerBidiag : Matrix (Fin (k + 1)) (Fin k) R :=
  of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then γ j else if (i : ℕ) = (j : ℕ) + 1 then δ j else 0

/-- Definitional expansion of `Matrix.rectLowerBidiag`. -/
theorem rectLowerBidiag_def : rectLowerBidiag γ δ = of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then γ j else if (i : ℕ) = (j : ℕ) + 1 then δ j else 0 := rfl

@[simp, grind =] theorem rectLowerBidiag_apply_diag (j : Fin k) :
    rectLowerBidiag γ δ j.castSucc j = γ j := by simp [rectLowerBidiag]

@[simp, grind =] theorem rectLowerBidiag_apply_subdiag (j : Fin k) :
    rectLowerBidiag γ δ j.succ j = δ j := by simp [rectLowerBidiag]

/-- Main-diagonal entry `(i, j)` of `Matrix.rectLowerBidiag γ δ` when `(i : ℕ) = (j : ℕ)`. -/
theorem rectLowerBidiag_apply_of_eq {i : Fin (k + 1)} {j : Fin k} (hij : (i : ℕ) = (j : ℕ)) :
    rectLowerBidiag γ δ i j = γ j := by simp [rectLowerBidiag, hij]

/-- Subdiagonal entry `(i, j)` of `Matrix.rectLowerBidiag γ δ` when `(i : ℕ) = (j : ℕ) + 1`. -/
theorem rectLowerBidiag_apply_of_eq_add_one {i : Fin (k + 1)} {j : Fin k}
    (hij : (i : ℕ) = (j : ℕ) + 1) : rectLowerBidiag γ δ i j = δ j := by simp [rectLowerBidiag, hij]

/-- Off-band entries of `Matrix.rectLowerBidiag γ δ` vanish. -/
theorem rectLowerBidiag_apply_of_ne {i : Fin (k + 1)} {j : Fin k}
    (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    rectLowerBidiag γ δ i j = 0 := by simp [rectLowerBidiag, hij.1, hij.2]

/-- `Matrix.rectLowerBidiag γ δ` satisfies `Matrix.IsLowerBidiagonal`. -/
theorem isLowerBidiagonal_rectLowerBidiag : (rectLowerBidiag γ δ).IsLowerBidiagonal :=
  isLowerBidiagonal_iff.mpr fun _ _ hij ↦ rectLowerBidiag_apply_of_ne γ δ hij

/-- The transpose of `Matrix.rectLowerBidiag γ δ` is `Matrix.rectUpperBidiag γ δ`. -/
theorem rectLowerBidiag_transpose : (rectLowerBidiag γ δ)ᵀ = rectUpperBidiag γ δ := by
  rw [rectLowerBidiag_def, rectUpperBidiag_def]; ext j i; rfl

/-- Entry `(Fin.last k, j)` in the last row of `Matrix.rectLowerBidiag γ δ`. -/
theorem rectLowerBidiag_apply_last (j : Fin k) :
    rectLowerBidiag γ δ (Fin.last k) j = if (j : ℕ) + 1 = k then δ j else 0 := by
  have hjne : (Fin.last k : ℕ) ≠ (j : ℕ) := by have := j.2; simp [Fin.val_last]; omega
  split_ifs with hlast
  · exact rectLowerBidiag_apply_of_eq_add_one γ δ (by simp [hlast])
  · exact rectLowerBidiag_apply_of_ne γ δ ⟨hjne, by simp [Fin.val_last]; omega⟩

/-- Leading `(j + 1) × j` submatrix identity for `Matrix.rectLowerBidiag γ δ` when `j ≤ k`. -/
@[simp] theorem rectLowerBidiag_submatrix_prefix {j : ℕ} (hjk : j ≤ k) :
    (rectLowerBidiag γ δ).submatrix (Fin.castLE (Nat.add_le_add_right hjk 1)) (Fin.castLE hjk) =
      rectLowerBidiag (fun c : Fin j ↦ γ (Fin.castLE hjk c))
        (fun c : Fin j ↦ δ (Fin.castLE hjk c)) := by ext r c; simp [rectLowerBidiag]
end RectLowerBidiagZero

section RectLowerBidiagAlg
/-- For any `γ δ : Fin k → R`, `(rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ` is tridiagonal. -/
theorem isTridiagonal_transpose_rectLowerBidiag_mul_self {R : Type*} [NonUnitalNonAssocSemiring R]
    {k : ℕ} (γ δ : Fin k → R) :
    ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ).IsTridiagonal := by
  have hB := (isUpperBidiagonal_rectUpperBidiag γ δ).isTridiagonal_mul_transpose_self
  rwa [← rectLowerBidiag_transpose, transpose_transpose] at hB

/-- Last-row formula for `Matrix.rectLowerBidiag γ δ`. -/
theorem rectLowerBidiag_last_row {R : Type*} [Semiring R] {k : ℕ} (γ δ : Fin k → R) :
    (fun j ↦ rectLowerBidiag γ δ (Fin.last k) j) =
      if hk : 0 < k then
        δ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1
      else 0 := by
  split_ifs with hk
  · ext j; rw [rectLowerBidiag_apply_last, Pi.smul_apply, smul_eq_mul]
    split_ifs with hlast
    · obtain rfl : j = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := Fin.ext (by dsimp; omega); simp
    · rw [Pi.single_eq_of_ne (fun e ↦ hlast (by have := congrArg Fin.val e; dsimp at this; omega)),
        mul_zero]
  · obtain rfl : k = 0 := by omega
    ext j; exact Fin.elim0 j

/-- Last-row formula for `Matrix.rectLowerBidiag γ δ` when `0 < k`. -/
theorem rectLowerBidiag_last_row_of_pos {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k)
    (γ δ : Fin k → R) : (fun j ↦ rectLowerBidiag γ δ (Fin.last k) j) =
      δ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1 := by
  simpa [hk] using rectLowerBidiag_last_row γ δ

/-- Column action of `Matrix.rectLowerBidiag γ δ` on `Pi.single j 1`. -/
theorem rectLowerBidiag_mulVec_single_one {R : Type*} [Semiring R] {k : ℕ}
    (γ δ : Fin k → R) (j : Fin k) : rectLowerBidiag γ δ *ᵥ Pi.single j 1 =
      γ j • Pi.single j.castSucc 1 + δ j • Pi.single j.succ 1 := by
  ext i
  rw [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hi0 : i = j.castSucc
  · subst hi0; simp [show j.castSucc ≠ j.succ from fun h ↦ by simpa using congrArg Fin.val h]
  · by_cases hi1 : i = j.succ
    · subst hi1; simp [show j.succ ≠ j.castSucc from fun h ↦ by simpa using congrArg Fin.val h]
    · rw [rectLowerBidiag_apply_of_ne γ δ ⟨fun h ↦ hi0 (Fin.ext h), fun h ↦ hi1 (Fin.ext h)⟩,
        Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, mul_zero, mul_zero, add_zero]
end RectLowerBidiagAlg

/-! ### 2. Generalized Golub–Kahan decomposition, recurrences, compression, and Krylov subspaces -/

section GenGolubKahan
/-- `k`-step Generalized Golub–Kahan (`GenGK`) lower bidiagonalization relations for
`F : Matrix (Fin m) (Fin n) ℝ` with weight matrices `R` and `Q` starting from `b : Fin m → ℝ`. -/
def IsGenGolubKahan {m n k : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (γ : Fin k → ℝ) (δ₁ : ℝ) (δ : Fin k → ℝ) (γNext : ℝ) (vNext : Fin n → ℝ) : Prop :=
  Uᵀ * R * U = 1 ∧ Vᵀ * Q * V = 1 ∧ Vᵀ *ᵥ (Q *ᵥ vNext) = 0 ∧
  δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b ∧ F * Q * V = U * rectLowerBidiag γ δ ∧
  Fᵀ * R * U = V * (rectLowerBidiag γ δ)ᵀ + γNext • vecMulVec vNext (Pi.single (Fin.last k) 1)

/-- Definitional expansion of `Matrix.IsGenGolubKahan`. -/
theorem isGenGolubKahan_def {m n k : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (γ : Fin k → ℝ) (δ₁ : ℝ) (δ : Fin k → ℝ) (γNext : ℝ) (vNext : Fin n → ℝ) :
    IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext ↔
      Uᵀ * R * U = 1 ∧ Vᵀ * Q * V = 1 ∧ Vᵀ *ᵥ (Q *ᵥ vNext) = 0 ∧
      δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b ∧ F * Q * V = U * rectLowerBidiag γ δ ∧
      Fᵀ * R * U =
        V * (rectLowerBidiag γ δ)ᵀ + γNext • vecMulVec vNext (Pi.single (Fin.last k) 1) := Iff.rfl

@[simp, grind =] theorem isGenGolubKahan_iff {m n k : ℕ} {F : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {γ : Fin k → ℝ} {δ₁ : ℝ} {δ : Fin k → ℝ} {γNext : ℝ} {vNext : Fin n → ℝ} :
    IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext ↔
      Uᵀ * R * U = 1 ∧ Vᵀ * Q * V = 1 ∧ Vᵀ *ᵥ (Q *ᵥ vNext) = 0 ∧
      δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b ∧ F * Q * V = U * rectLowerBidiag γ δ ∧
      Fᵀ * R * U =
        V * (rectLowerBidiag γ δ)ᵀ + γNext • vecMulVec vNext (Pi.single (Fin.last k) 1) := Iff.rfl

/-- Standard Euclidean specialization (`R = 1`, `Q = 1`) of `Matrix.IsGenGolubKahan`. -/
theorem isGenGolubKahan_one_one_iff {m n k : ℕ} {F : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {γ : Fin k → ℝ} {δ₁ : ℝ} {δ : Fin k → ℝ} {γNext : ℝ} {vNext : Fin n → ℝ} :
    IsGenGolubKahan F 1 1 b U V γ δ₁ δ γNext vNext ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Vᵀ *ᵥ vNext = 0 ∧
      δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b ∧ F * V = U * rectLowerBidiag γ δ ∧
      Fᵀ * U = V * (rectLowerBidiag γ δ)ᵀ + γNext • vecMulVec vNext (Pi.single (Fin.last k) 1) := by
  simp

/-- `Q`-self-adjointness of `Fᵀ * R * F * Q` when `R.IsSymm` and `Q.IsSymm`. -/
theorem isSymm_mul_transpose_mul_mul_mul {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsSymm) (hQ : Q.IsSymm) : (Q * (Fᵀ * R * F * Q)).IsSymm := by
  rw [IsSymm]; simp only [transpose_mul, transpose_transpose, hR.eq, hQ.eq, Matrix.mul_assoc]

namespace IsGenGolubKahan
section Projections
variable {m n k : ℕ} {F : Matrix (Fin m) (Fin n) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
  {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
  {γ : Fin k → ℝ} {δ₁ : ℝ} {δ : Fin k → ℝ} {γNext : ℝ} {vNext : Fin n → ℝ}

/-- `R`-orthonormality of the left basis columns (`Uᵀ * R * U = 1`). -/
theorem transpose_U_mul_R_mul_self (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Uᵀ * R * U = 1 := h.1

/-- `Q`-orthonormality of the right basis columns (`Vᵀ * Q * V = 1`). -/
theorem transpose_V_mul_Q_mul_self (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Vᵀ * Q * V = 1 := h.2.1

/-- `Q`-orthogonality of `vNext` against `V` (`Vᵀ *ᵥ (Q *ᵥ vNext) = 0`). -/
theorem transpose_V_mulVec_Q_mulVec_vNext (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Vᵀ *ᵥ (Q *ᵥ vNext) = 0 := h.2.2.1

/-- Initial scaled residual condition (`δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b`). -/
theorem smul_U_zero (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    δ₁ • (fun i ↦ U i ⟨0, Nat.succ_pos k⟩) = b := h.2.2.2.1

/-- Column-`0` form of the initial scaled residual condition (`δ₁ • U.col 0 = b`). -/
theorem smul_col_U_zero (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    δ₁ • U.col 0 = b := h.2.2.2.1

/-- Forward `GenGK` matrix relation `F * Q * V = U * rectLowerBidiag γ δ`. -/
theorem mul_Q_mul_V (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    F * Q * V = U * rectLowerBidiag γ δ := h.2.2.2.2.1

/-- Adjoint `GenGK` matrix relation `Fᵀ * R * U = V * B_kᵀ + γNext • vNext e_kᵀ`. -/
theorem transpose_F_mul_R_mul_U (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Fᵀ * R * U =
      V * (rectLowerBidiag γ δ)ᵀ + γNext • vecMulVec vNext (Pi.single (Fin.last k) 1) :=
  h.2.2.2.2.2

private lemma sum_fin_eq_sum_castLE {a b : ℕ} (hab : a ≤ b) (g : Fin b → ℝ)
    (hg : ∀ x : Fin b, a ≤ (x : ℕ) → g x = 0) :
    ∑ x : Fin b, g x = ∑ r : Fin a, g (Fin.castLE hab r) := by
  have hflt : (Finset.univ : Finset (Fin b)).filter (fun x : Fin b ↦ (x : ℕ) < a) =
      Finset.univ.image (Fin.castLE hab) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.2⟩
  rw [← Finset.sum_filter_of_ne (p := fun x : Fin b ↦ (x : ℕ) < a)
      (fun x _ hx ↦ not_le.mp fun hle ↦ hx (hg x hle)),
    hflt, Finset.sum_image (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e)]

/-- Prefix restriction of `Matrix.IsGenGolubKahan` from step `k` to any `j ≤ k`. -/
theorem «prefix» {j : ℕ} (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (hjk : j ≤ k) :
    IsGenGolubKahan F R Q b (U.submatrix id (Fin.castLE (Nat.add_le_add_right hjk 1)))
      (V.submatrix id (Fin.castLE hjk)) (fun r : Fin j ↦ γ (Fin.castLE hjk r)) δ₁
      (fun r : Fin j ↦ δ (Fin.castLE hjk r)) (if hj : j < k then γ ⟨j, hj⟩ else γNext)
      (if hj : j < k then V.col ⟨j, hj⟩ else vNext) := by
  have hjk1 : j + 1 ≤ k + 1 := Nat.add_le_add_right hjk 1
  set Uj := U.submatrix id (Fin.castLE hjk1); set Vj := V.submatrix id (Fin.castLE hjk)
  set γj : Fin j → ℝ := fun r ↦ γ (Fin.castLE hjk r)
  set δj : Fin j → ℝ := fun r ↦ δ (Fin.castLE hjk r)
  have hUj : Ujᵀ * R * Uj = 1 := ext fun r s ↦ by
    simpa [Uj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_U_mul_R_mul_self (Fin.castLE hjk1 r) (Fin.castLE hjk1 s)
  have hVj : Vjᵀ * Q * Vj = 1 := ext fun r s ↦ by
    simpa [Vj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_V_mul_Q_mul_self (Fin.castLE hjk r) (Fin.castLE hjk s)
  have horth : Vjᵀ *ᵥ (Q *ᵥ (if hj : j < k then V.col ⟨j, hj⟩ else vNext)) = 0 := by
    split_ifs with hj
    · rw [← mulVec_single_one V ⟨j, hj⟩, mulVec_mulVec, mulVec_mulVec,
        show Vjᵀ * Q * V = (Vᵀ * Q * V).submatrix (Fin.castLE hjk) id from
          ext fun r s ↦ by simp [Vj, Matrix.mul_apply], h.transpose_V_mul_Q_mul_self]; ext r
      rw [mulVec_single_one, col_apply, submatrix_apply, id_eq, Matrix.one_apply_ne
        (show Fin.castLE hjk r ≠ ⟨j, hj⟩ from fun e ↦ by
          have := congrArg Fin.val e; dsimp at this; omega), Pi.zero_apply]
    · ext r; simpa [Vj, mulVec, dotProduct] using
        congrFun h.transpose_V_mulVec_Q_mulVec_vNext (Fin.castLE hjk r)
  have hFQVj : F * Q * Vj = Uj * rectLowerBidiag γj δj := ext fun p c ↦ by
    rw [show (F * Q * Vj) p c = (F * Q * V) p (Fin.castLE hjk c) by simp [Vj, Matrix.mul_apply],
      Matrix.ext_iff.mpr h.mul_Q_mul_V p (Fin.castLE hjk c), Matrix.mul_apply, Matrix.mul_apply,
      sum_fin_eq_sum_castLE hjk1 _ fun x hx ↦ by
        rw [rectLowerBidiag_apply_of_ne γ δ ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero]]
    exact Finset.sum_congr rfl fun r _ ↦ congrArg (U p (Fin.castLE hjk1 r) * ·)
      (Matrix.ext_iff.mpr (rectLowerBidiag_submatrix_prefix γ δ hjk) r c)
  have hFtRUj : Fᵀ * R * Uj = Vj * (rectLowerBidiag γj δj)ᵀ +
      (if hj : j < k then γ ⟨j, hj⟩ else γNext) •
        vecMulVec (if hj : j < k then V.col ⟨j, hj⟩ else vNext) (Pi.single (Fin.last j) 1) := by
    rcases eq_or_lt_of_le hjk with rfl | hj
    · simp only [lt_irrefl, ↓reduceDIte]; ext p c
      simpa [Uj, Vj, γj, δj, Matrix.mul_apply] using
        Matrix.ext_iff.mpr h.transpose_F_mul_R_mul_U p c
    · simp only [hj, ↓reduceDIte]; ext p c
      have hcne : Fin.castLE hjk1 c ≠ Fin.last k := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega
      rw [show (Fᵀ * R * Uj) p c = (Fᵀ * R * U) p (Fin.castLE hjk1 c) by
          simp [Uj, Matrix.mul_apply],
        Matrix.ext_iff.mpr h.transpose_F_mul_R_mul_U p (Fin.castLE hjk1 c), Matrix.add_apply,
        show (γNext • vecMulVec vNext (Pi.single (Fin.last k) 1)) p (Fin.castLE hjk1 c) = 0 by
          simp [vecMulVec_apply, Pi.single_eq_of_ne hcne],
        add_zero, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        sum_fin_eq_sum_castLE (Nat.succ_le_of_lt hj) _ fun r hr ↦ by
          rw [transpose_apply, rectLowerBidiag_apply_of_ne γ δ ⟨by dsimp; omega, by dsimp; omega⟩,
            mul_zero],
        Fin.sum_univ_castSucc,
        show Fin.castLE (Nat.succ_le_of_lt hj) (Fin.last j) = ⟨j, hj⟩ from Fin.ext (by simp)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ congrArg (V p (Fin.castLE hjk r) * ·)
        (Matrix.ext_iff.mpr (rectLowerBidiag_submatrix_prefix γ δ hjk) c r)) ?_
      by_cases hcj : c = Fin.last j
      · subst hcj; rw [transpose_apply, rectLowerBidiag_apply_of_eq γ δ (by simp)]
        simp [vecMulVec_apply, col_apply, mul_comm]
      · rw [transpose_apply, rectLowerBidiag_apply_of_ne γ δ
          ⟨fun e ↦ hcj (Fin.ext e), by have := c.2; dsimp; omega⟩, mul_zero]
        simp [vecMulVec_apply, Pi.single_eq_of_ne hcj]
  exact ⟨hUj, hVj, horth, h.smul_U_zero, hFQVj, hFtRUj⟩

/-- Forward recurrence `F *ᵥ (Q *ᵥ V.col j) = γ j • U.col j.castSucc + δ j • U.col j.succ`. -/
theorem mulVec_Q_mulVec_col_V (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (j : Fin k) :
    F *ᵥ (Q *ᵥ V.col j) = γ j • U.col j.castSucc + δ j • U.col j.succ := by
  rw [← mulVec_single_one V j, mulVec_mulVec, mulVec_mulVec, h.mul_Q_mul_V, ← mulVec_mulVec,
    rectLowerBidiag_mulVec_single_one, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one,
    mulVec_single_one]

/-- Adjoint recurrence at column `0` of `U`. -/
theorem transpose_F_mulVec_R_mulVec_col_U_zero
    (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Fᵀ *ᵥ (R *ᵥ U.col 0) =
      if hk : 0 < k then γ ⟨0, hk⟩ • V.col ⟨0, hk⟩ else γNext • vNext := by
  rw [← mulVec_single_one U 0, mulVec_mulVec, mulVec_mulVec, h.transpose_F_mul_R_mul_U,
    add_mulVec, ← mulVec_mulVec]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [lt_irrefl, ↓reduceDIte]
    have hV0 : V *ᵥ ((rectLowerBidiag γ δ)ᵀ *ᵥ Pi.single 0 1) = 0 := by
      ext p; rw [mulVec_apply_eq_sum]; exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 r
    rw [hV0, zero_add]; ext p; simp [vecMulVec_apply]
  · simp only [hk, ↓reduceDIte]
    have hne : (0 : Fin (k + 1)) ≠ Fin.last k := fun e ↦ by
      have := congrArg Fin.val e; simp at this; omega
    have hrem : (γNext • vecMulVec vNext (Pi.single (Fin.last k) 1)) *ᵥ Pi.single 0 1 = 0 := by
      ext p; simp [vecMulVec_apply, Pi.single_eq_of_ne hne]
    have hcol : (rectLowerBidiag γ δ)ᵀ *ᵥ Pi.single 0 1 = γ ⟨0, hk⟩ • Pi.single ⟨0, hk⟩ 1 := by
      ext r; rw [mulVec_single_one, col_apply, transpose_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : r = ⟨0, hk⟩
      · subst hr; rw [rectLowerBidiag_apply_of_eq γ δ (by simp), Pi.single_eq_same, mul_one]
      · rw [rectLowerBidiag_apply_of_ne γ δ ⟨fun e ↦ hr (Fin.ext (by simpa using e.symm)), by simp⟩,
          Pi.single_eq_of_ne hr, mul_zero]
    rw [hrem, add_zero, hcol, mulVec_smul, mulVec_single_one]

/-- Adjoint columnwise recurrence at column `0` when `0 < k`. -/
theorem transpose_F_mulVec_R_mulVec_col_U_zero_of_pos
    (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (hk : 0 < k) :
    Fᵀ *ᵥ (R *ᵥ U.col 0) = γ ⟨0, hk⟩ • V.col ⟨0, hk⟩ := by
  simpa [hk] using h.transpose_F_mulVec_R_mulVec_col_U_zero

/-- Adjoint columnwise recurrence at column `0` when `k = 0`. -/
theorem transpose_F_mulVec_R_mulVec_col_U_zero_of_eq_zero
    (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (hk : k = 0) :
    Fᵀ *ᵥ (R *ᵥ U.col 0) = γNext • vNext := by
  subst hk; simpa using h.transpose_F_mulVec_R_mulVec_col_U_zero

/-- Adjoint columnwise three-term recurrence at `j.succ` (`j : Fin k`). -/
theorem transpose_F_mulVec_R_mulVec_col_U_succ
    (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (j : Fin k) :
    Fᵀ *ᵥ (R *ᵥ U.col j.succ) = δ j • V.col j +
      if hj : (j : ℕ) + 1 < k then γ ⟨(j : ℕ) + 1, hj⟩ • V.col ⟨(j : ℕ) + 1, hj⟩
      else γNext • vNext := by
  rw [← mulVec_single_one U j.succ, mulVec_mulVec, mulVec_mulVec, h.transpose_F_mul_R_mul_U,
    add_mulVec, ← mulVec_mulVec]
  split_ifs with hj
  · have hne : j.succ ≠ Fin.last k := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    have hrem : (γNext • vecMulVec vNext (Pi.single (Fin.last k) 1)) *ᵥ Pi.single j.succ 1 = 0 := by
      ext p; simp [vecMulVec_apply, Pi.single_eq_of_ne hne]
    have hcol : (rectLowerBidiag γ δ)ᵀ *ᵥ Pi.single j.succ 1 =
        δ j • Pi.single j 1 + γ ⟨(j : ℕ) + 1, hj⟩ • Pi.single ⟨(j : ℕ) + 1, hj⟩ 1 := by
      ext r; rw [mulVec_single_one, col_apply, transpose_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hr0 : r = j
      · subst hr0; simp [Pi.single_eq_of_ne (show r ≠ ⟨(r : ℕ) + 1, hj⟩ from fun e ↦ by
          have := congrArg Fin.val e; dsimp at this; omega)]
      · by_cases hr1 : r = ⟨(j : ℕ) + 1, hj⟩
        · subst hr1
          rw [rectLowerBidiag_apply_of_eq γ δ (by simp), Pi.single_eq_of_ne hr0, mul_zero, zero_add,
            Pi.single_eq_same, mul_one]
        · rw [rectLowerBidiag_apply_of_ne γ δ ⟨fun e ↦ hr1 (Fin.ext (by simpa using e.symm)),
              fun e ↦ hr0 (Fin.ext (by simp at e; omega))⟩,
            Pi.single_eq_of_ne hr0, Pi.single_eq_of_ne hr1, mul_zero, mul_zero, add_zero]
    rw [hrem, add_zero, hcol, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one,
      mulVec_single_one]
  · have hlast : j.succ = Fin.last k := Fin.ext (by have := j.2; simp; omega)
    rw [hlast]
    have hrem : (γNext • vecMulVec vNext (Pi.single (Fin.last k) 1)) *ᵥ Pi.single (Fin.last k) 1 =
        γNext • vNext := by ext p; simp [vecMulVec_apply]
    have hcol : (rectLowerBidiag γ δ)ᵀ *ᵥ Pi.single (Fin.last k) 1 = δ j • Pi.single j 1 := by
      ext r; rw [mulVec_single_one, col_apply, transpose_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hr : r = j
      · subst hr; rw [← hlast, rectLowerBidiag_apply_subdiag, Pi.single_eq_same, mul_one]
      · rw [rectLowerBidiag_apply_of_ne γ δ ⟨by have := r.2; simp; omega,
            by simp [show k ≠ (r : ℕ) + 1 from fun e ↦ hr (Fin.ext (by have := j.2; omega))]⟩,
          Pi.single_eq_of_ne hr, mul_zero]
    rw [hrem, hcol, mulVec_smul, mulVec_single_one]

/-- Exact `GenGK` normal-operator compression:
`Vᵀ * Q * Fᵀ * R * F * Q * V = (rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ`. -/
theorem compression_eq (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) :
    Vᵀ * Q * Fᵀ * R * F * Q * V = (rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ := by
  have hVQ_vNext : Vᵀ * Q * vecMulVec vNext (Pi.single (Fin.last k) 1) = 0 := by
    ext r c; have hr := congrFun h.transpose_V_mulVec_Q_mulVec_vNext r
    rw [mulVec_mulVec, mulVec_apply_eq_sum, Pi.zero_apply] at hr
    let eLast : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1
    rw [Matrix.mul_apply, Matrix.zero_apply, show (∑ p, (Vᵀ * Q) r p * vecMulVec vNext eLast p c) =
        (∑ p, (Vᵀ * Q) r p * vNext p) * eLast c by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [vecMulVec_apply, mul_assoc],
      hr, zero_mul]
  calc Vᵀ * Q * Fᵀ * R * F * Q * V
      = (Vᵀ * Q) * ((Fᵀ * R * U) * rectLowerBidiag γ δ) := by
          simp only [Matrix.mul_assoc, h.mul_Q_mul_V]
    _ = (rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ := by
          rw [h.transpose_F_mul_R_mul_U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
            Matrix.mul_smul]
          simp only [← Matrix.mul_assoc, h.transpose_V_mul_Q_mul_self, Matrix.one_mul, hVQ_vNext,
            Matrix.zero_mul, smul_zero, add_zero]

/-- Lanczos tridiagonalization of `Fᵀ * R * F * Q` (`0 < k`). -/
theorem lanczos_tridiag (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (hk : 0 < k) :
    (Fᵀ * R * F * Q) * V = V * ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ) +
      (γNext * δ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
        vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) := by
  set idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hrank1 : vecMulVec vNext (Pi.single (Fin.last k) 1) * rectLowerBidiag γ δ =
      δ idx • vecMulVec vNext (Pi.single idx 1) := by
    ext p c; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)
      (fun r _ hr ↦ by rw [vecMulVec_apply, Pi.single_eq_of_ne hr, mul_zero, zero_mul])
      (fun hc ↦ absurd (Finset.mem_univ _) hc), vecMulVec_apply, Pi.single_eq_same, mul_one,
      congrFun (rectLowerBidiag_last_row_of_pos hk γ δ) c, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; ring
  calc (Fᵀ * R * F * Q) * V
      = (Fᵀ * R * U) * rectLowerBidiag γ δ := by simp only [Matrix.mul_assoc, h.mul_Q_mul_V]
    _ = V * ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ) +
          (γNext * δ idx) • vecMulVec vNext (Pi.single idx 1) := by
          rw [h.transpose_F_mul_R_mul_U, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hrank1,
            smul_smul]

/-- Krylov subspace containment of every column `V.col j` prior to `GenGK` breakdown. -/
theorem col_V_mem_krylovSubspace (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext)
    (hδ₁ : δ₁ ≠ 0) (hγ : ∀ i, γ i ≠ 0) (hδ : ∀ i : Fin k, (i : ℕ) + 1 < k → δ i ≠ 0)
    (j : Fin k) :
    V.col j ∈ Module.End.krylovSubspace (Matrix.toLin' (Fᵀ * R * F * Q)) ((Fᵀ * R) *ᵥ b) k := by
  let f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' (Fᵀ * R * F * Q); set v₀ := (Fᵀ * R) *ᵥ b
  have hmap : ∀ {s : ℕ} {x : Fin n → ℝ},
      x ∈ Module.End.krylovSubspace f v₀ s → f x ∈ Module.End.krylovSubspace f v₀ (s + 1) := by
    intro s x hx; rw [Module.End.krylovSubspace_def] at hx ⊢
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact add_mem hu hw)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨p, hp, rfl⟩
    rw [show f ((f ^ p) v₀) = (f ^ (p + 1)) v₀ by rw [pow_succ', mul_apply_eq_comp]]
    exact Submodule.subset_span ⟨p + 1, Nat.succ_lt_succ hp, rfl⟩
  suffices hstrong : ∀ s : ℕ, ∀ hs : s < k,
      V.col ⟨s, hs⟩ ∈ Module.End.krylovSubspace f v₀ (s + 1) from
    Module.End.krylovSubspace_mono f v₀ j.2 (hstrong j.1 j.2)
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs; rcases s with _ | p
    · have hb_eq : v₀ = (δ₁ * γ ⟨0, hs⟩) • V.col ⟨0, hs⟩ := by
        dsimp [v₀]; rw [← h.smul_col_U_zero, mulVec_smul, ← mulVec_mulVec,
          h.transpose_F_mulVec_R_mulVec_col_U_zero_of_pos hs, smul_smul]
      rw [show V.col ⟨0, hs⟩ = (δ₁ * γ ⟨0, hs⟩)⁻¹ • v₀ by
        rw [hb_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero hδ₁ (hγ ⟨0, hs⟩)), one_smul]]
      exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self (le_refl 1))
    · have hp_lt : p < k := Nat.lt_of_succ_lt hs
      have hvp := ih p (Nat.lt_succ_self p) hp_lt
      have hvp2 := Module.End.krylovSubspace_mono f v₀ (Nat.le_succ (p + 1)) hvp
      have hadj : f (V.col ⟨p, hp_lt⟩) =
          γ ⟨p, hp_lt⟩ • (Fᵀ *ᵥ (R *ᵥ U.col (⟨p, hp_lt⟩ : Fin k).castSucc)) +
            δ ⟨p, hp_lt⟩ • (Fᵀ *ᵥ (R *ᵥ U.col (⟨p, hp_lt⟩ : Fin k).succ)) := by
        simpa only [f, toLin'_apply, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
          using congrArg (fun w ↦ Fᵀ *ᵥ (R *ᵥ w)) (h.mulVec_Q_mulVec_col_V ⟨p, hp_lt⟩)
      have hU_prev : Fᵀ *ᵥ (R *ᵥ U.col (⟨p, hp_lt⟩ : Fin k).castSucc) ∈
          Module.End.krylovSubspace f v₀ (p + 2) := by
        rcases p with _ | q
        · change Fᵀ *ᵥ (R *ᵥ U.col 0) ∈ Module.End.krylovSubspace f v₀ 2
          rw [h.transpose_F_mulVec_R_mulVec_col_U_zero_of_pos hp_lt]
          exact Submodule.smul_mem _ _ hvp2
        · have hq_lt : q < k := by omega
          rw [show (⟨q + 1, hp_lt⟩ : Fin k).castSucc = (⟨q, hq_lt⟩ : Fin k).succ from rfl,
            h.transpose_F_mulVec_R_mulVec_col_U_succ ⟨q, hq_lt⟩]
          simp only [hp_lt, ↓reduceDIte]
          exact add_mem
            (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono f v₀ (by omega)
              (ih q (by omega) hq_lt)))
            (Submodule.smul_mem _ _ hvp2)
      have hU_succ := h.transpose_F_mulVec_R_mulVec_col_U_succ ⟨p, hp_lt⟩
      simp only [hs, ↓reduceDIte] at hU_succ; rw [hU_succ, smul_add, smul_smul, smul_smul] at hadj
      have hcomb : (δ ⟨p, hp_lt⟩ * γ ⟨p + 1, hs⟩) • V.col ⟨p + 1, hs⟩ = f (V.col ⟨p, hp_lt⟩) -
          γ ⟨p, hp_lt⟩ • (Fᵀ *ᵥ (R *ᵥ U.col (⟨p, hp_lt⟩ : Fin k).castSucc)) -
          (δ ⟨p, hp_lt⟩ * δ ⟨p, hp_lt⟩) • V.col ⟨p, hp_lt⟩ := by
        ext i; have hi := congrFun hadj i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
      have hmem : (δ ⟨p, hp_lt⟩ * γ ⟨p + 1, hs⟩) • V.col ⟨p + 1, hs⟩ ∈
          Module.End.krylovSubspace f v₀ (p + 2) := by
        rw [hcomb]; exact sub_mem (sub_mem (hmap hvp) (Submodule.smul_mem _ _ hU_prev))
          (Submodule.smul_mem _ _ hvp2)
      have hinv := Submodule.smul_mem _ (δ ⟨p, hp_lt⟩ * γ ⟨p + 1, hs⟩)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hδ ⟨p, hp_lt⟩ hs) (hγ ⟨p + 1, hs⟩)),
        one_smul] at hinv
end Projections
end IsGenGolubKahan
end GenGolubKahan

/-! ### 3. Exact `GenHyBR` Tikhonov objective reduction and strict unique minimizer -/

section GenHyBR
private lemma euclid_norm_sq_sub_single {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (u : Fin k → ℝ) (δ₁ : ℝ) :
    ‖B.toEuclideanLin (WithLp.toLp 2 u) - δ₁ • EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1‖ ^ 2 =
      (B *ᵥ u - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) ⬝ᵥ
        (B *ᵥ u - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single, Pi.single_apply, Real.norm_eq_abs, sq]

private lemma euclid_norm_sq_toLp {p : ℕ} (u : Fin p → ℝ) : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

/-- Projected `GenHyBR` Tikhonov coefficient vector. -/
noncomputable def genHybrCoeff {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ regSq : ℝ) : Fin k → ℝ :=
  (((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1)⁻¹ * (rectLowerBidiag γ δ)ᵀ) *ᵥ
    (δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1)

/-- Definitional expansion of `Matrix.genHybrCoeff`. -/
theorem genHybrCoeff_def {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ regSq : ℝ) :
    genHybrCoeff γ δ δ₁ regSq =
      (((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1)⁻¹ * (rectLowerBidiag γ δ)ᵀ) *ᵥ
        (δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := rfl

@[simp, grind =] theorem genHybrCoeff_zero_delta {k : ℕ} (γ δ : Fin k → ℝ) (regSq : ℝ) :
    genHybrCoeff γ δ 0 regSq = 0 := by simp [genHybrCoeff]

/-- Full-space `GenHyBR` approximate solution `mPr + Q *ᵥ (V *ᵥ genHybrCoeff γ δ δ₁ regSq)`. -/
noncomputable def genHybrApprox {n k : ℕ} (mPr : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (γ δ : Fin k → ℝ) (δ₁ regSq : ℝ) : Fin n → ℝ :=
  mPr + Q *ᵥ (V *ᵥ genHybrCoeff γ δ δ₁ regSq)

/-- Definitional expansion of `Matrix.genHybrApprox`. -/
theorem genHybrApprox_def {n k : ℕ} (mPr : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (γ δ : Fin k → ℝ) (δ₁ regSq : ℝ) :
    genHybrApprox mPr Q V γ δ δ₁ regSq = mPr + Q *ᵥ (V *ᵥ genHybrCoeff γ δ δ₁ regSq) := rfl

@[simp, grind =] theorem genHybrApprox_zero_steps {n : ℕ} (mPr : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin 0) ℝ) (γ δ : Fin 0 → ℝ)
    (δ₁ regSq : ℝ) : genHybrApprox mPr Q V γ δ δ₁ regSq = mPr := by ext i; simp [genHybrApprox]

/-- For `0 < regSq`, `(rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1` is positive
definite. -/
theorem posDef_transpose_rectLowerBidiag_mul_self_add_smul_one {k : ℕ} (γ δ : Fin k → ℝ)
    {regSq : ℝ} (hreg : 0 < regSq) :
    ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1).PosDef :=
  PosDef.posSemidef_add (by simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (rectLowerBidiag γ δ)) (PosDef.one.smul hreg)

/-- For `0 < regSq`, `(rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1` is nonsingular. -/
theorem isUnit_transpose_rectLowerBidiag_mul_self_add_smul_one {k : ℕ} (γ δ : Fin k → ℝ)
    {regSq : ℝ} (hreg : 0 < regSq) :
    IsUnit ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1) :=
  (posDef_transpose_rectLowerBidiag_mul_self_add_smul_one γ δ hreg).isUnit

/-- Projected Tikhonov normal equations satisfied by `Matrix.genHybrCoeff` when `0 < regSq`. -/
theorem normal_eq_genHybrCoeff {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ : ℝ) {regSq : ℝ} (hreg : 0 < regSq) :
    ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1) *ᵥ genHybrCoeff γ δ δ₁ regSq =
      (rectLowerBidiag γ δ)ᵀ *ᵥ (δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
  have hdet : IsUnit ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ + regSq • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_rectLowerBidiag_mul_self_add_smul_one γ δ hreg)
  rw [genHybrCoeff_def, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Exact quadratic excess identity for the projected `GenHyBR` Tikhonov objective (`0 < regSq`). -/
theorem projected_tikhonov_sub_genHybrCoeff {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ : ℝ) {regSq : ℝ}
    (hreg : 0 < regSq) (z : Fin k → ℝ) :
    let zStar := genHybrCoeff γ δ δ₁ regSq; let B := rectLowerBidiag γ δ
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    ((1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 z) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 z‖ ^ 2) -
      ((1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 zStar) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 zStar‖ ^ 2) =
      (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 (z - zStar))‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 (z - zStar)‖ ^ 2 := by
  intro zStar B e₀; set d : Fin (k + 1) → ℝ := δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1
  set w := z - zStar; have hz : z = zStar + w := (add_sub_cancel zStar z).symm
  have hB0 : ‖B.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 = (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := by
    simpa [toEuclideanLin, toLpLin_apply] using euclid_norm_sq_toLp (B *ᵥ w)
  have hstat : Bᵀ *ᵥ (B *ᵥ zStar - d) + regSq • zStar = 0 := by
    rw [mulVec_sub, sub_add_eq_add_sub, show Bᵀ *ᵥ (B *ᵥ zStar) + regSq • zStar =
      (Bᵀ * B + regSq • 1) *ᵥ zStar by rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec],
      normal_eq_genHybrCoeff γ δ δ₁ hreg, sub_self]
  have hcross : (B *ᵥ zStar - d) ⬝ᵥ (B *ᵥ w) + regSq * (zStar ⬝ᵥ w) = 0 := by
    have h0 : w ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ zStar - d) + regSq • zStar) = 0 := by rw [hstat, dotProduct_zero]
    rwa [dotProduct_add, dotProduct_mulVec, vecMul_transpose, dotProduct_comm (B *ᵥ w),
      dotProduct_smul, smul_eq_mul, dotProduct_comm w zStar] at h0
  have h1 : (B *ᵥ z - d) ⬝ᵥ (B *ᵥ z - d) = (B *ᵥ zStar - d) ⬝ᵥ (B *ᵥ zStar - d) +
      2 * ((B *ᵥ zStar - d) ⬝ᵥ (B *ᵥ w)) + (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := by
    rw [show B *ᵥ z - d = (B *ᵥ zStar - d) + B *ᵥ w by rw [hz, mulVec_add]; abel, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_comm (B *ᵥ w) (B *ᵥ zStar - d)]; ring
  have h2 : z ⬝ᵥ z = zStar ⬝ᵥ zStar + 2 * (zStar ⬝ᵥ w) + w ⬝ᵥ w := by
    conv_lhs => rw [hz]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w zStar]; ring
  rw [euclid_norm_sq_sub_single B z δ₁, euclid_norm_sq_sub_single B zStar δ₁, hB0,
    euclid_norm_sq_toLp z, euclid_norm_sq_toLp zStar, euclid_norm_sq_toLp w, h1, h2]; linarith

/-- Global minimization (`IsLeast`) of the projected `GenHyBR` objective by `genHybrCoeff`. -/
theorem isLeast_projected_tikhonov_genHybrCoeff {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ : ℝ) {regSq : ℝ}
    (hreg : 0 < regSq) :
    let obj : (Fin k → ℝ) → ℝ := fun z ↦
      (1 / 2 : ℝ) * ‖(rectLowerBidiag γ δ).toEuclideanLin (WithLp.toLp 2 z) -
          δ₁ • EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 z‖ ^ 2
    IsLeast (Set.range obj) (obj (genHybrCoeff γ δ δ₁ regSq)) := by
  intro obj; refine ⟨⟨genHybrCoeff γ δ δ₁ regSq, rfl⟩, ?_⟩; rintro _ ⟨z, rfl⟩
  have hex := projected_tikhonov_sub_genHybrCoeff γ δ δ₁ hreg z; dsimp only [obj] at hex ⊢
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      ‖(rectLowerBidiag γ δ).toEuclideanLin (WithLp.toLp 2 (z - genHybrCoeff γ δ δ₁ regSq))‖ ^ 2 +
      (regSq / 2) * ‖WithLp.toLp 2 (z - genHybrCoeff γ δ δ₁ regSq)‖ ^ 2 := by positivity
  linarith

/-- Strict global minimization of the projected `GenHyBR` objective (`0 < regSq`). -/
theorem projected_tikhonov_genHybrCoeff_lt_of_ne {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ : ℝ) {regSq : ℝ}
    (hreg : 0 < regSq) {z : Fin k → ℝ} (hz : z ≠ genHybrCoeff γ δ δ₁ regSq) :
    let zStar := genHybrCoeff γ δ δ₁ regSq; let B := rectLowerBidiag γ δ
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 zStar) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 zStar‖ ^ 2 <
      (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 z) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 z‖ ^ 2 := by
  intro zStar B e₀
  have hex := projected_tikhonov_sub_genHybrCoeff γ δ δ₁ hreg z; dsimp only at hex
  have hw_ne : WithLp.toLp 2 (z - zStar) ≠ 0 := fun h0 ↦
    hz (sub_eq_zero.mp (congrArg (WithLp.ofLp (p := 2)) h0))
  have hpos : 0 < ‖WithLp.toLp 2 (z - zStar)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 (z - zStar))‖ ^ 2 := by positivity
  nlinarith

/-- Uniqueness characterization of `Matrix.genHybrCoeff` (`0 < regSq`). -/
theorem projected_tikhonov_eq_iff_eq_genHybrCoeff {k : ℕ} (γ δ : Fin k → ℝ) (δ₁ : ℝ) {regSq : ℝ}
    (hreg : 0 < regSq) (z : Fin k → ℝ) :
    let zStar := genHybrCoeff γ δ δ₁ regSq; let B := rectLowerBidiag γ δ
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 z) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 z‖ ^ 2 =
      (1 / 2 : ℝ) * ‖B.toEuclideanLin (WithLp.toLp 2 zStar) - δ₁ • e₀‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 zStar‖ ^ 2 ↔ z = zStar :=
  ⟨fun heq ↦ by
    by_contra hne; exact (projected_tikhonov_genHybrCoeff_lt_of_ne γ δ δ₁ hreg hne).ne' heq,
   fun h ↦ by dsimp only; rw [h]⟩

namespace IsGenGolubKahan
variable {m n k : ℕ} {F : Matrix (Fin m) (Fin n) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {y : Fin m → ℝ} {mPr : Fin n → ℝ}
  {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
  {γ : Fin k → ℝ} {δ₁ : ℝ} {δ : Fin k → ℝ} {γNext : ℝ} {vNext : Fin n → ℝ}

/-- Exact `GenHyBR` residual factorization on `mPr + Q *ᵥ (V *ᵥ z)`. -/
theorem residual_eq (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext)
    (z : Fin k → ℝ) : F *ᵥ (mPr + Q *ᵥ (V *ᵥ z)) - y =
      U *ᵥ (rectLowerBidiag γ δ *ᵥ z - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
  have hb : y - F *ᵥ mPr = U *ᵥ (δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
    rw [mulVec_smul, mulVec_single_one]; exact h.smul_U_zero.symm
  have hFQVz : F *ᵥ (Q *ᵥ (V *ᵥ z)) = U *ᵥ (rectLowerBidiag γ δ *ᵥ z) := by
    rw [mulVec_mulVec, mulVec_mulVec, h.mul_Q_mul_V, ← mulVec_mulVec]
  calc F *ᵥ (mPr + Q *ᵥ (V *ᵥ z)) - y
      = F *ᵥ (Q *ᵥ (V *ᵥ z)) - (y - F *ᵥ mPr) := by rw [mulVec_add]; abel
    _ = U *ᵥ (rectLowerBidiag γ δ *ᵥ z - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
          rw [hFQVz, hb, ← mulVec_sub]

/-- `GenHyBR` data-misfit isometry on `mApprox := mPr + Q *ᵥ (V *ᵥ z)`. -/
theorem misfit_isometry (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext)
    (z : Fin k → ℝ) :
    let mApprox := mPr + Q *ᵥ (V *ᵥ z)
    (F *ᵥ mApprox - y) ⬝ᵥ (R *ᵥ (F *ᵥ mApprox - y)) =
      (rectLowerBidiag γ δ *ᵥ z - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) ⬝ᵥ
        (rectLowerBidiag γ δ *ᵥ z - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1) := by
  intro mApprox; set w := rectLowerBidiag γ δ *ᵥ z - δ₁ • Pi.single ⟨0, Nat.succ_pos k⟩ 1
  rw [show F *ᵥ mApprox - y = U *ᵥ w from h.residual_eq z]
  calc (U *ᵥ w) ⬝ᵥ (R *ᵥ (U *ᵥ w))
      = (w ᵥ* Uᵀ) ⬝ᵥ ((R * U) *ᵥ w) := by rw [vecMul_transpose, mulVec_mulVec]
    _ = w ⬝ᵥ ((Uᵀ * R * U) *ᵥ w) := by rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = w ⬝ᵥ w := by rw [h.transpose_U_mul_R_mul_self, one_mulVec]

/-- `GenHyBR` prior-norm isometry: when `Q.PosDef`, `(mApprox - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (mApprox - mPr))`
equals `z ⬝ᵥ z` for `mApprox := mPr + Q *ᵥ (V *ᵥ z)`. -/
theorem prior_norm_isometry {b : Fin m → ℝ}
    (h : IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) (hQ : Q.PosDef)
    (mPr : Fin n → ℝ) (z : Fin k → ℝ) :
    let mApprox := mPr + Q *ᵥ (V *ᵥ z)
    (mApprox - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (mApprox - mPr)) = z ⬝ᵥ z := by
  intro mApprox; have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  set v := V *ᵥ z; rw [show mApprox - mPr = Q *ᵥ v from add_sub_cancel_left mPr (Q *ᵥ v)]
  calc (Q *ᵥ v) ⬝ᵥ (Q⁻¹ *ᵥ (Q *ᵥ v))
      = (Q *ᵥ v) ⬝ᵥ ((Q⁻¹ * Q) *ᵥ v) := by rw [mulVec_mulVec v Q⁻¹ Q]
    _ = v ⬝ᵥ (Q *ᵥ v) := by rw [nonsing_inv_mul Q hQ_det, one_mulVec, dotProduct_comm]
    _ = (z ᵥ* Vᵀ) ⬝ᵥ ((Q * V) *ᵥ z) := by dsimp [v]; rw [vecMul_transpose, mulVec_mulVec]
    _ = z ⬝ᵥ ((Vᵀ * Q * V) *ᵥ z) := by rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = z ⬝ᵥ z := by rw [h.transpose_V_mul_Q_mul_self, one_mulVec]

/-- Exact `GenHyBR` Tikhonov objective reduction identity on `mApprox := mPr + Q *ᵥ (V *ᵥ z)`. -/
theorem tikhonov_objective_eq
    (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext) (hQ : Q.PosDef)
    (regSq : ℝ) (z : Fin k → ℝ) :
    let mApprox := mPr + Q *ᵥ (V *ᵥ z)
    (1 / 2 : ℝ) * ((F *ᵥ mApprox - y) ⬝ᵥ (R *ᵥ (F *ᵥ mApprox - y))) +
        (regSq / 2) * ((mApprox - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (mApprox - mPr))) =
      (1 / 2 : ℝ) * ‖(rectLowerBidiag γ δ).toEuclideanLin (WithLp.toLp 2 z) -
          δ₁ • EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1‖ ^ 2 +
        (regSq / 2) * ‖WithLp.toLp 2 z‖ ^ 2 := by
  intro mApprox; have hmis := h.misfit_isometry z; have hpri := h.prior_norm_isometry hQ mPr z
  dsimp only at hmis hpri; rw [hmis, hpri, euclid_norm_sq_sub_single, euclid_norm_sq_toLp]

/-- Full-space `GenHyBR` subspace optimality (`IsLeast`) over `{mPr + Q *ᵥ (V *ᵥ z) | z}`. -/
theorem isLeast_genHybrApprox
    (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext) (hQ : Q.PosDef)
    {regSq : ℝ} (hreg : 0 < regSq) :
    let fullObj : (Fin n → ℝ) → ℝ := fun x ↦
      (1 / 2 : ℝ) * ((F *ᵥ x - y) ⬝ᵥ (R *ᵥ (F *ᵥ x - y))) +
        (regSq / 2) * ((x - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (x - mPr)))
    IsLeast (fullObj '' {x | ∃ z : Fin k → ℝ, x = mPr + Q *ᵥ (V *ᵥ z)})
      (fullObj (genHybrApprox mPr Q V γ δ δ₁ regSq)) := by
  intro fullObj
  refine ⟨⟨genHybrApprox mPr Q V γ δ δ₁ regSq, ⟨genHybrCoeff γ δ δ₁ regSq, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; dsimp only [fullObj, genHybrApprox_def]
  rw [h.tikhonov_objective_eq hQ regSq z,
    h.tikhonov_objective_eq hQ regSq (genHybrCoeff γ δ δ₁ regSq)]
  exact (isLeast_projected_tikhonov_genHybrCoeff γ δ δ₁ hreg).2 ⟨z, rfl⟩

/-- Strict unique minimization of `Matrix.genHybrApprox` over `{mPr + Q *ᵥ (V *ᵥ z) | z}`. -/
theorem genHybrApprox_objective_lt_of_ne
    (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext) (hQ : Q.PosDef)
    {regSq : ℝ} (hreg : 0 < regSq) {x : Fin n → ℝ}
    (hx : ∃ z : Fin k → ℝ, x = mPr + Q *ᵥ (V *ᵥ z))
    (hne : x ≠ genHybrApprox mPr Q V γ δ δ₁ regSq) :
    let mStar := genHybrApprox mPr Q V γ δ δ₁ regSq
    (1 / 2 : ℝ) * ((F *ᵥ mStar - y) ⬝ᵥ (R *ᵥ (F *ᵥ mStar - y))) +
        (regSq / 2) * ((mStar - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (mStar - mPr))) <
      (1 / 2 : ℝ) * ((F *ᵥ x - y) ⬝ᵥ (R *ᵥ (F *ᵥ x - y))) +
        (regSq / 2) * ((x - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (x - mPr))) := by
  intro mStar; obtain ⟨z, rfl⟩ := hx
  have hz_ne : z ≠ genHybrCoeff γ δ δ₁ regSq := fun hz ↦ hne (by rw [genHybrApprox_def, hz])
  dsimp only [mStar]; rw [genHybrApprox_def,
    h.tikhonov_objective_eq hQ regSq (genHybrCoeff γ δ δ₁ regSq),
    h.tikhonov_objective_eq hQ regSq z]
  exact projected_tikhonov_genHybrCoeff_lt_of_ne γ δ δ₁ hreg hz_ne

/-- Equality characterization on `{mPr + Q *ᵥ (V *ᵥ z) | z}` for `Matrix.genHybrApprox`. -/
theorem genHybrApprox_objective_eq_iff
    (h : IsGenGolubKahan F R Q (y - F *ᵥ mPr) U V γ δ₁ δ γNext vNext) (hQ : Q.PosDef)
    {regSq : ℝ} (hreg : 0 < regSq) {x : Fin n → ℝ}
    (hx : ∃ z : Fin k → ℝ, x = mPr + Q *ᵥ (V *ᵥ z)) :
    let mStar := genHybrApprox mPr Q V γ δ δ₁ regSq
    (1 / 2 : ℝ) * ((F *ᵥ x - y) ⬝ᵥ (R *ᵥ (F *ᵥ x - y))) +
        (regSq / 2) * ((x - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (x - mPr))) =
      (1 / 2 : ℝ) * ((F *ᵥ mStar - y) ⬝ᵥ (R *ᵥ (F *ᵥ mStar - y))) +
        (regSq / 2) * ((mStar - mPr) ⬝ᵥ (Q⁻¹ *ᵥ (mStar - mPr))) ↔ x = mStar :=
  ⟨fun heq ↦ by
    by_contra hne; exact (h.genHybrApprox_objective_lt_of_ne hQ hreg hx hne).ne' heq,
   fun heq ↦ by rw [heq]⟩
end IsGenGolubKahan
end GenHyBR

/-! ### 4. Low-rank `GenGK`–Woodbury posterior covariance formula and variance reduction -/

section WoodburyCovariance
/-- If `Q.PosDef`, `Vᵀ * Q * V = 1`, and `Wᵀ * W = 1`, then `Z = Q * V * W` satisfies
`Zᵀ * Q⁻¹ * Z = 1`. -/
theorem transpose_mul_inv_mul_eq_one_of_Q_orthonormal {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {V : Matrix (Fin n) (Fin k) ℝ}
    (hV : Vᵀ * Q * V = 1) {W : Matrix (Fin k) (Fin k) ℝ} (hW : Wᵀ * W = 1) :
    (Q * V * W)ᵀ * Q⁻¹ * (Q * V * W) = 1 := by
  have hQ_symm : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1.eq
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  calc (Q * V * W)ᵀ * Q⁻¹ * (Q * V * W)
      = Wᵀ * Vᵀ * (Q * Q⁻¹) * Q * V * W := by simp only [transpose_mul, hQ_symm, Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one]; simp [Matrix.mul_assoc, hV, hW]

/-- Under `Q.IsSymm` and `(rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ = W * diagonal φ * Wᵀ`,
`Z = Q * V * W` satisfies
`Z * diagonal φ * Zᵀ = Q * V * ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ) * Vᵀ * Q`. -/
theorem mul_diagonal_mul_transpose_eq_of_eigendecomp {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (V : Matrix (Fin n) (Fin k) ℝ)
    {W : Matrix (Fin k) (Fin k) ℝ} {γ δ φ : Fin k → ℝ}
    (hB : (rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ = W * diagonal φ * Wᵀ) :
    (Q * V * W) * diagonal φ * (Q * V * W)ᵀ =
      Q * V * ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ) * Vᵀ * Q := by
  calc (Q * V * W) * diagonal φ * (Q * V * W)ᵀ
      = Q * V * (W * diagonal φ * Wᵀ) * Vᵀ * Qᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q * V * ((rectLowerBidiag γ δ)ᵀ * rectLowerBidiag γ δ) * Vᵀ * Q := by rw [hB, hQ.eq]

/-- Low-rank Woodbury posterior covariance filter diagonal `fun i ↦ μ⁻¹ * φ i / (φ i + μ)`. -/
noncomputable def woodburyFilterDiag {k : ℕ} (φ : Fin k → ℝ) (μ : ℝ) : Fin k → ℝ :=
  fun i ↦ μ⁻¹ * φ i / (φ i + μ)

/-- Definitional expansion of `Matrix.woodburyFilterDiag`. -/
theorem woodburyFilterDiag_def {k : ℕ} (φ : Fin k → ℝ) (μ : ℝ) :
    woodburyFilterDiag φ μ = fun i ↦ μ⁻¹ * φ i / (φ i + μ) := rfl

@[simp, grind =] theorem woodburyFilterDiag_apply {k : ℕ} (φ : Fin k → ℝ) (μ : ℝ) (i : Fin k) :
    woodburyFilterDiag φ μ i = μ⁻¹ * φ i / (φ i + μ) := rfl

/-- Nonnegativity of `Matrix.woodburyFilterDiag φ μ` when `0 ≤ φ i` and `0 < μ`. -/
theorem woodburyFilterDiag_nonneg {k : ℕ} {φ : Fin k → ℝ} {μ : ℝ}
    (hφ : ∀ i, 0 ≤ φ i) (hμ : 0 < μ) (i : Fin k) : 0 ≤ woodburyFilterDiag φ μ i :=
  div_nonneg (mul_nonneg (inv_nonneg.mpr hμ.le) (hφ i)) (add_nonneg (hφ i) hμ.le)

/-- For `Q.PosDef`, `∀ i, 0 ≤ φ i`, and `0 < μ`, `Z * diagonal φ * Zᵀ + μ • Q` is positive
definite. -/
theorem posDef_mul_diagonal_mul_transpose_add_smul {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (Z : Matrix (Fin n) (Fin k) ℝ)
    {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) :
    (Z * diagonal φ * Zᵀ + μ • Q).PosDef :=
  PosDef.posSemidef_add (by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hφ).mul_mul_conjTranspose_same Z) (hQ.smul hμ)

/-- For `Q.PosDef`, `∀ i, 0 ≤ φ i`, and `0 < μ`, `Z * diagonal φ * Zᵀ + μ • Q` is nonsingular. -/
theorem isUnit_mul_diagonal_mul_transpose_add_smul {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (Z : Matrix (Fin n) (Fin k) ℝ)
    {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (Z * diagonal φ * Zᵀ + μ • Q) :=
  (posDef_mul_diagonal_mul_transpose_add_smul hQ Z hφ hμ).isUnit

/-- Exact `GenGK`–Woodbury posterior covariance identity:
`Q * (Z * diagonal φ * Zᵀ + μ • Q)⁻¹ * Q = μ⁻¹ • Q - Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ`. -/
theorem woodbury_posterior_cov_eq {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : Zᵀ * Q⁻¹ * Z = 1)
    {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) :
    Q * (Z * diagonal φ * Zᵀ + μ • Q)⁻¹ * Q =
      μ⁻¹ • Q - Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ := by
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  set D := diagonal φ; set Fdiag := diagonal (woodburyFilterDiag φ μ)
  set Cpost := μ⁻¹ • Q - Z * Fdiag * Zᵀ
  have hdiag_cancel : μ⁻¹ • D - D * Fdiag - μ • Fdiag = 0 := by
    dsimp only [D, Fdiag]; ext i j; rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.zero_apply, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq,
        diagonal_apply_eq, smul_eq_mul, smul_eq_mul, woodburyFilterDiag_apply]
      have hpos : φ i + μ ≠ 0 := (add_pos_of_nonneg_of_pos (hφ i) hμ).ne'
      field_simp [hpos]; ring
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.zero_apply, diagonal_mul_diagonal, diagonal_apply_ne _ hij, diagonal_apply_ne _ hij,
        diagonal_apply_ne _ hij]; simp
  have hinv : (Z * D * Zᵀ + μ • Q)⁻¹ = Q⁻¹ * Cpost * Q⁻¹ := by
    refine inv_eq_right_inv ?_
    have hcand : Q⁻¹ * Cpost * Q⁻¹ = μ⁻¹ • Q⁻¹ - Q⁻¹ * Z * Fdiag * Zᵀ * Q⁻¹ := by
      dsimp only [Cpost]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        nonsing_inv_mul Q hQ_det, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have h1 : (Z * D * Zᵀ) * (μ⁻¹ • Q⁻¹ - Q⁻¹ * Z * Fdiag * Zᵀ * Q⁻¹) =
        Z * (μ⁻¹ • D - D * Fdiag) * Zᵀ * Q⁻¹ := by
      rw [show (Z * D * Zᵀ) * (μ⁻¹ • Q⁻¹ - Q⁻¹ * Z * Fdiag * Zᵀ * Q⁻¹) =
        Z * (μ⁻¹ • D) * Zᵀ * Q⁻¹ - Z * D * (Zᵀ * Q⁻¹ * Z) * Fdiag * Zᵀ * Q⁻¹ by
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
        hZ, Matrix.mul_one]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h2 : (μ • Q) * (μ⁻¹ • Q⁻¹ - Q⁻¹ * Z * Fdiag * Zᵀ * Q⁻¹) =
        1 - Z * (μ • Fdiag) * Zᵀ * Q⁻¹ := by
      rw [Matrix.mul_sub, smul_mul_smul_comm, mul_inv_cancel₀ hμ.ne', one_smul, Matrix.smul_mul]
      simp only [← Matrix.mul_assoc, mul_nonsing_inv Q hQ_det, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hcand, Matrix.add_mul, h1, h2,
      show Z * (μ⁻¹ • D - D * Fdiag) * Zᵀ * Q⁻¹ + (1 - Z * (μ • Fdiag) * Zᵀ * Q⁻¹) =
        1 + Z * (μ⁻¹ • D - D * Fdiag - μ • Fdiag) * Zᵀ * Q⁻¹ by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel,
      hdiag_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  rw [hinv, show Q * (Q⁻¹ * Cpost * Q⁻¹) * Q = (Q * Q⁻¹) * Cpost * (Q⁻¹ * Q) by
    simp only [Matrix.mul_assoc], mul_nonsing_inv Q hQ_det, nonsing_inv_mul Q hQ_det,
    Matrix.one_mul, Matrix.mul_one]

/-- Positive definiteness of `Q * (Z * diagonal φ * Zᵀ + μ • Q)⁻¹ * Q`. -/
theorem posDef_woodbury_posterior_cov {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (Z : Matrix (Fin n) (Fin k) ℝ) {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) :
    (Q * (Z * diagonal φ * Zᵀ + μ • Q)⁻¹ * Q).PosDef := by
  have hQ_symm : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1.eq
  have h1 : (Qᴴ * (Z * diagonal φ * Zᵀ + μ • Q)⁻¹ * Q).PosDef :=
    (posDef_mul_diagonal_mul_transpose_add_smul hQ Z hφ hμ).inv.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr hQ.isUnit)
  rwa [conjTranspose_eq_transpose_of_trivial, hQ_symm] at h1

/-- Positive semidefiniteness of `Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ`. -/
theorem posSemidef_mul_diagonal_woodburyFilterDiag_mul_transpose {n k : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) :
    (Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal (woodburyFilterDiag_nonneg hφ hμ)).mul_mul_conjTranspose_same Z

/-- Strict positivity of every posterior variance diagonal entry. -/
theorem woodbury_posterior_cov_diag_pos {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : Zᵀ * Q⁻¹ * Z = 1)
    {φ : Fin k → ℝ} (hφ : ∀ i, 0 ≤ φ i) {μ : ℝ} (hμ : 0 < μ) (i : Fin n) :
    0 < (μ⁻¹ • Q - Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ) i i := by
  rw [← woodbury_posterior_cov_eq hQ hZ hφ hμ]
  exact (posDef_woodbury_posterior_cov hQ Z hφ hμ).diag_pos

/-- Diagonal variance reduction `(μ⁻¹ • Q - Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ) i i ≤
μ⁻¹ * Q i i`. -/
theorem woodbury_posterior_cov_diag_le {n k : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) {φ : Fin k → ℝ} (hφ : ∀ r, 0 ≤ φ r) {μ : ℝ} (hμ : 0 < μ)
    (i : Fin n) : (μ⁻¹ • Q - Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ) i i ≤ μ⁻¹ * Q i i := by
  have hnn : 0 ≤ (Z * diagonal (woodburyFilterDiag φ μ) * Zᵀ) i i :=
    (posSemidef_mul_diagonal_woodburyFilterDiag_mul_transpose Z hφ hμ).diag_nonneg
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; linarith
end WoodburyCovariance

/-! ### 5. Concrete `Fin 2` positive, negative, and breakdown-sharpness witnesses -/

section Witnesses
/-- Explicit `Fin 2` positive and negative witnesses for `Matrix.IsGenGolubKahan` with non-identity
positive-definite weight matrices `R = diagonal ![1, 4]` and `Q = diagonal ![1, 2]`. -/
theorem exists_isGenGolubKahan_and_not_fin_two :
    (∃ (F R Q : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
        (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
        (γ : Fin 1 → ℝ) (δ₁ : ℝ) (δ : Fin 1 → ℝ) (γNext : ℝ) (vNext : Fin 2 → ℝ),
      R.PosDef ∧ Q.PosDef ∧ R ≠ 1 ∧ Q ≠ 1 ∧ γ 0 ≠ 0 ∧ δ 0 ≠ 0 ∧ δ₁ ≠ 0 ∧
      IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) ∧
    (∃ (F R Q : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
        (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
        (γ : Fin 1 → ℝ) (δ₁ : ℝ) (δ : Fin 1 → ℝ) (γNext : ℝ) (vNext : Fin 2 → ℝ),
      ¬ IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext) := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := of ![![(3 : ℝ), 0], ![1, 1 / 2]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]; let b : Fin 2 → ℝ := ![2, 0]
  let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 2]
  let V : Matrix (Fin 2) (Fin 1) ℝ := of ![![(1 : ℝ)], ![0]]
  let γ : Fin 1 → ℝ := ![3]; let δ : Fin 1 → ℝ := ![2]; let vNext : Fin 2 → ℝ := ![0, 1]
  have hR : R.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hGK : IsGenGolubKahan F R Q b U V γ 2 δ 1 vNext := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; (fin_cases i <;> fin_cases j <;>
        simp [U, R, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
    · ext i j; fin_cases i; fin_cases j; simp [V, Q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i; fin_cases i; simp [V, Q, vNext, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [U, b]
    · ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      fin_cases j; fin_cases i <;>
        simp [F, Q, V, U, γ, δ, rectLowerBidiag, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, vecMulVec_apply]
      (fin_cases i <;> fin_cases j <;>
        simp [F, R, U, V, γ, δ, vNext, rectLowerBidiag, Matrix.mul_apply, Fin.sum_univ_two]) <;>
        norm_num
  refine ⟨⟨F, R, Q, b, U, V, γ, 2, δ, 1, vNext, hR, hQ,
      fun h ↦ by have h1 := Matrix.ext_iff.mpr h 1 1; simp [R] at h1,
      fun h ↦ by have h1 := Matrix.ext_iff.mpr h 1 1; simp [Q] at h1,
      by simp [γ], by simp [δ], by norm_num, hGK⟩,
    ⟨F, R, Q, b, 0, V, γ, 2, δ, 1, vNext, fun h ↦ ?_⟩⟩
  have h0 := Matrix.ext_iff.mpr h.transpose_U_mul_R_mul_self 0 0; norm_num at h0

/-- Sharpness witness on `Fin 2`: when `γ 0 = 0` despite `δ₁ ≠ 0`, `V.col 0` need not lie in
`Module.End.krylovSubspace (Matrix.toLin' (Fᵀ * R * F * Q)) ((Fᵀ * R) *ᵥ b) 1`. -/
theorem exists_isGenGolubKahan_krylov_breakdown_fin_two :
    ∃ (F R Q : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (γ : Fin 1 → ℝ) (δ₁ : ℝ) (δ : Fin 1 → ℝ) (γNext : ℝ) (vNext : Fin 2 → ℝ),
      IsGenGolubKahan F R Q b U V γ δ₁ δ γNext vNext ∧ δ₁ ≠ 0 ∧
      V.col 0 ∉ Module.End.krylovSubspace (Matrix.toLin' (Fᵀ * R * F * Q)) ((Fᵀ * R) *ᵥ b) 1 := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := of ![![(1 : ℝ)], ![0]]
  have hB0 : rectLowerBidiag (0 : Fin 1 → ℝ) 0 = 0 := by ext i j; simp [rectLowerBidiag]
  refine ⟨0, 1, 1, ![1, 0], 1, V, 0, 1, 0, 0, 0, ?_, one_ne_zero, ?_⟩
  · refine ⟨by simp, ?_, by simp, ?_, by simp [hB0], by simp [hB0]⟩
    · ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i; rw [one_smul]; fin_cases i <;> simp
  · simp only [transpose_zero, Matrix.zero_mul, zero_mulVec,
      Module.End.krylovSubspace_zero_right, Submodule.mem_bot]
    intro h0; have h1 := congrFun h0 0; simp [V, col_apply] at h1
end Witnesses

end Matrix
